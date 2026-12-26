#![forbid(unsafe_code)]
//! Shared subprocess runner enforcing process-group isolation, kill-on-drop, explicit deadlines,
//! drained stdout/stderr pipes, concurrency bounding, and structured tool errors.
//!
//! All production subprocess invocations across Kayo crates route through this crate so no
//! orphaned child processes or unbounded pipe deadlocks can leak out of a tool invocation.
//!
//! Invariant I-PG: every reap of a process-group leader is preceded by `killpg(pgid)` while the
//! leader is still unreaped (alive or zombie). An unreaped leader pins its PID (which is also the
//! PGID), so the signal can only reach our own group, and after any reap no member of the group
//! survives. `killpg` is never sent after a reap, because the PGID may then name an unrelated
//! group. Children that call `setsid`/`setpgid` escape the group and are out of scope.

use std::collections::VecDeque;
use std::ffi::{OsStr, OsString};
use std::io::{Read as _, Write as _};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStderr, ChildStdin, ChildStdout, ExitStatus, Stdio};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, OnceLock, PoisonError};
use std::time::{Duration, Instant};

use thiserror::Error;

pub mod env_config;
pub mod source;
pub mod tools;

pub use source::{
    FsSourceProvider, GitIndexSourceProvider, GitRevSourceProvider, SourceError, SourceProvider,
};

/// Default wall-clock deadline applied by [`run`] when a caller does not specify an explicit
/// timeout. [`StreamingChild`] enforces only an explicit [`ProcessSpec::timeout`].
pub const DEFAULT_TIMEOUT: Duration = Duration::from_secs(120);

/// Default number of trailing stderr bytes retained under [`StderrMode::DrainTail`].
pub const DEFAULT_STDERR_TAIL_BYTES: usize = 64 * 1024;

/// Default per-stream capture bound applied by [`run`] to stdout and to stderr.
pub const DEFAULT_MAX_CAPTURE_BYTES: usize = 256 * 1024 * 1024;

const STDERR_EOF_GRACE: Duration = Duration::from_millis(250);
const STDERR_CHUNK_BYTES: usize = 8 * 1024;
const CAPTURE_CHUNK_BYTES: usize = 64 * 1024;
/// Bound on how long [`run`] waits for its pipes to reach EOF after the process group is gone.
/// Only a `setsid`/`setpgid` escapee that inherited a pipe can hold one open past that point.
const PIPE_EOF_GRACE: Duration = Duration::from_secs(2);
const CAPTURE_POLL: Duration = Duration::from_millis(100);
const POLL_BACKOFF_MIN: Duration = Duration::from_millis(1);
const POLL_BACKOFF_MAX: Duration = Duration::from_millis(50);

/// Structured error returned by [`run`] and [`StreamingChild::spawn`].
#[derive(Debug, Error)]
pub enum ProcessError {
    /// Executable was not found on `PATH` or at the specified path.
    #[error("executable `{program}` not found: {detail}")]
    NotFound {
        /// Program name or path that failed to spawn.
        program: String,
        /// Underlying OS error string.
        detail: String,
    },
    /// Spawning the child process failed for a reason other than `NotFound`.
    #[error("failed to spawn `{program}`: {detail}")]
    SpawnFailed {
        /// Program name or path.
        program: String,
        /// Underlying OS error string.
        detail: String,
    },
    /// The child process exceeded its explicit wall-clock deadline and its process group was killed.
    #[error("`{program}` timed out after {:.2}s", timeout.as_secs_f64())]
    TimedOut {
        /// Program name or path.
        program: String,
        /// Configured deadline.
        timeout: Duration,
        /// Partial captured stdout prior to kill.
        stdout: String,
        /// Partial captured stderr prior to kill.
        stderr: String,
    },
    /// Waiting on or communicating with the child process failed.
    #[error("I/O error while running `{program}`: {detail}")]
    Io {
        /// Program name or path.
        program: String,
        /// Underlying OS error string.
        detail: String,
    },
    /// A captured stream exceeded [`ProcessSpec::max_capture_bytes`]; the process group was
    /// killed.
    #[error("`{program}` {stream} exceeded the {limit}-byte capture limit")]
    OutputLimitExceeded {
        /// Program name or path.
        program: String,
        /// `"stdout"` or `"stderr"`.
        stream: &'static str,
        /// Configured per-stream capture bound.
        limit: usize,
    },
}

impl ProcessError {
    /// Returns `true` when the failure indicates a missing host executable.
    #[must_use]
    pub const fn is_not_found(&self) -> bool {
        matches!(self, Self::NotFound { .. })
    }

    /// Returns `true` when the subprocess exceeded its wall-clock deadline.
    #[must_use]
    pub const fn is_timed_out(&self) -> bool {
        matches!(self, Self::TimedOut { .. })
    }
}

/// Captured output from a completed subprocess run.
#[derive(Debug, Clone)]
pub struct ProcessOutput {
    /// Process exit status.
    pub status: ExitStatus,
    /// Complete drained stdout bytes.
    pub stdout: Vec<u8>,
    /// Complete drained stderr bytes.
    pub stderr: Vec<u8>,
}

impl ProcessOutput {
    /// Returns `true` iff the child exited with status code 0.
    #[must_use]
    pub fn success(&self) -> bool {
        self.status.success()
    }

    /// Lossy UTF-8 view of stdout.
    #[must_use]
    pub fn stdout_lossy(&self) -> String {
        String::from_utf8_lossy(&self.stdout).into_owned()
    }

    /// Lossy UTF-8 view of stderr.
    #[must_use]
    pub fn stderr_lossy(&self) -> String {
        String::from_utf8_lossy(&self.stderr).into_owned()
    }
}

/// Disposition of a [`StreamingChild`]'s standard error stream. [`run`] always drains stderr
/// completely and ignores this setting.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StderrMode {
    /// stderr is piped and handed out by [`StreamingChild::take_stderr`]; the caller must drain
    /// it concurrently with stdout or the child may block on a full pipe.
    Piped,
    /// stderr is connected to the null device.
    Null,
    /// stderr is drained by a detached background thread retaining only the trailing bytes,
    /// readable through [`StreamingChild::stderr_tail`].
    DrainTail {
        /// Maximum number of trailing stderr bytes retained.
        max_bytes: usize,
    },
}

impl Default for StderrMode {
    fn default() -> Self {
        Self::DrainTail {
            max_bytes: DEFAULT_STDERR_TAIL_BYTES,
        }
    }
}

/// Declarative specification for a subprocess execution.
#[derive(Debug, Clone)]
pub struct ProcessSpec {
    program: OsString,
    args: Vec<OsString>,
    current_dir: Option<PathBuf>,
    envs: Vec<(OsString, OsString)>,
    env_removes: Vec<OsString>,
    stdin_bytes: Option<Vec<u8>>,
    timeout: Option<Duration>,
    stderr_mode: StderrMode,
    max_capture_bytes: usize,
    use_semaphore: bool,
}

impl ProcessSpec {
    /// Create a new subprocess specification for `program` with no explicit timeout
    /// ([`run`] then applies [`DEFAULT_TIMEOUT`]) and the default [`StderrMode`].
    #[must_use]
    pub fn new(program: impl AsRef<OsStr>) -> Self {
        Self {
            program: program.as_ref().to_os_string(),
            args: Vec::new(),
            current_dir: None,
            envs: Vec::new(),
            env_removes: Vec::new(),
            stdin_bytes: None,
            timeout: None,
            stderr_mode: StderrMode::default(),
            max_capture_bytes: DEFAULT_MAX_CAPTURE_BYTES,
            use_semaphore: true,
        }
    }

    /// Append a single command-line argument.
    #[must_use]
    pub fn arg(mut self, arg: impl AsRef<OsStr>) -> Self {
        self.args.push(arg.as_ref().to_os_string());
        self
    }

    /// Append multiple command-line arguments.
    #[must_use]
    pub fn args<I, S>(mut self, args: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: AsRef<OsStr>,
    {
        for a in args {
            self.args.push(a.as_ref().to_os_string());
        }
        self
    }

    /// Set the working directory for the child process.
    #[must_use]
    pub fn current_dir(mut self, dir: impl Into<PathBuf>) -> Self {
        self.current_dir = Some(dir.into());
        self
    }

    /// Set an environment variable on the child process.
    #[must_use]
    pub fn env(mut self, key: impl AsRef<OsStr>, val: impl AsRef<OsStr>) -> Self {
        self.envs
            .push((key.as_ref().to_os_string(), val.as_ref().to_os_string()));
        self
    }

    /// Remove an environment variable from the child process.
    #[must_use]
    pub fn env_remove(mut self, key: impl AsRef<OsStr>) -> Self {
        self.env_removes.push(key.as_ref().to_os_string());
        self
    }

    /// Provide stdin payload bytes to feed to the child process before closing stdin.
    #[must_use]
    pub fn stdin_bytes(mut self, bytes: impl Into<Vec<u8>>) -> Self {
        self.stdin_bytes = Some(bytes.into());
        self
    }

    /// Set an explicit wall-clock deadline, measured from spawn.
    ///
    /// [`run`] kills the process group and returns [`ProcessError::TimedOut`] once it elapses.
    /// [`StreamingChild`] kills the process group from a watchdog thread once it elapses, which
    /// unblocks pending pipe reads with EOF; [`StreamingChild::wait`] and
    /// [`StreamingChild::try_wait`] then report [`std::io::ErrorKind::TimedOut`].
    #[must_use]
    pub const fn timeout(mut self, timeout: Duration) -> Self {
        self.timeout = Some(timeout);
        self
    }

    /// Select how a [`StreamingChild`] handles stderr.
    #[must_use]
    pub const fn stderr_mode(mut self, mode: StderrMode) -> Self {
        self.stderr_mode = mode;
        self
    }

    /// Bound the bytes [`run`] captures from each of stdout and stderr.
    ///
    /// Once either stream exceeds `max_bytes`, [`run`] kills the process group and returns
    /// [`ProcessError::OutputLimitExceeded`].
    #[must_use]
    pub const fn max_capture_bytes(mut self, max_bytes: usize) -> Self {
        self.max_capture_bytes = max_bytes;
        self
    }

    /// Bypass the global concurrency semaphore (only for lightweight probes).
    #[must_use]
    pub const fn without_concurrency_limit(mut self) -> Self {
        self.use_semaphore = false;
        self
    }

    /// Execute this specification to completion via [`run`].
    ///
    /// # Errors
    /// Returns [`ProcessError`] if the binary is missing, fails to spawn, times out, or fails I/O.
    pub fn run(&self) -> Result<ProcessOutput, ProcessError> {
        run(self)
    }

    fn program_display(&self) -> String {
        self.program.to_string_lossy().into_owned()
    }

    fn run_timeout(&self) -> Duration {
        self.timeout.unwrap_or(DEFAULT_TIMEOUT)
    }

    #[expect(
        clippy::disallowed_types,
        reason = "kayo-process is the sole sanctioned owner of std::process::Command"
    )]
    fn build_command(&self) -> std::process::Command {
        let mut cmd = std::process::Command::new(&self.program);
        cmd.args(&self.args);
        if let Some(dir) = &self.current_dir {
            cmd.current_dir(dir);
        }
        for key in &self.env_removes {
            cmd.env_remove(key);
        }
        for (k, v) in &self.envs {
            cmd.env(k, v);
        }
        #[cfg(unix)]
        {
            use std::os::unix::process::CommandExt as _;
            cmd.process_group(0);
        }
        cmd
    }
}

fn spawn_error(program: &str, err: &std::io::Error) -> ProcessError {
    if err.kind() == std::io::ErrorKind::NotFound {
        ProcessError::NotFound {
            program: program.to_owned(),
            detail: err.to_string(),
        }
    } else {
        ProcessError::SpawnFailed {
            program: program.to_owned(),
            detail: err.to_string(),
        }
    }
}

struct Semaphore {
    state: Mutex<usize>,
    cvar: Condvar,
    max: usize,
}

impl Semaphore {
    fn global() -> &'static Self {
        static SEM: OnceLock<Semaphore> = OnceLock::new();
        SEM.get_or_init(|| {
            let max = env_config::max_subprocesses().unwrap_or_else(|| {
                std::thread::available_parallelism()
                    .map_or(8, |n| n.get().saturating_mul(2))
                    .clamp(8, 64)
            });
            Self {
                state: Mutex::new(0),
                cvar: Condvar::new(),
                max,
            }
        })
    }

    fn acquire(&'static self) -> SemaphorePermit {
        let mut guard = self
            .state
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        while *guard >= self.max {
            guard = self
                .cvar
                .wait(guard)
                .unwrap_or_else(PoisonError::into_inner);
        }
        *guard += 1;
        drop(guard);
        SemaphorePermit { sem: self }
    }
}

struct SemaphorePermit {
    sem: &'static Semaphore,
}

impl Drop for SemaphorePermit {
    fn drop(&mut self) {
        let mut guard = self
            .sem
            .state
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        *guard = guard.saturating_sub(1);
        drop(guard);
        self.sem.cvar.notify_one();
    }
}

/// Best-effort termination of an entire Unix process group (`-pgid`) in 100% safe Rust
/// via direct `killpg` syscalls (zero subprocess spawning).
///
/// Callers must only pass the PGID of a group whose leader is still unreaped (invariant I-PG).
pub fn kill_process_group(pgid: u32) {
    #[cfg(unix)]
    {
        let Ok(raw) = i32::try_from(pgid) else {
            return;
        };
        let Some(group_id) = rustix::process::Pid::from_raw(raw) else {
            return;
        };
        let _ = rustix::process::kill_process_group(group_id, rustix::process::Signal::TERM);
        let _ = rustix::process::kill_process_group(group_id, rustix::process::Signal::KILL);
    }
    #[cfg(not(unix))]
    {
        let _ = pgid;
    }
}

#[cfg(unix)]
fn leader_exited_nowait(pgid: u32) -> std::io::Result<bool> {
    let Ok(raw) = i32::try_from(pgid) else {
        return Err(std::io::Error::other("process id out of range"));
    };
    let Some(leader_id) = rustix::process::Pid::from_raw(raw) else {
        return Err(std::io::Error::other("invalid process id"));
    };
    let opts = rustix::process::WaitIdOptions::EXITED
        | rustix::process::WaitIdOptions::NOHANG
        | rustix::process::WaitIdOptions::NOWAIT;
    match rustix::process::waitid(rustix::process::WaitId::Pid(leader_id), opts) {
        Ok(Some(_)) => Ok(true),
        Ok(None) => Ok(false),
        Err(err) => Err(std::io::Error::from_raw_os_error(err.raw_os_error())),
    }
}

/// Reports whether the group leader has exited. On Unix the leader is left an unreaped zombie
/// (`WNOWAIT`), so its PID keeps pinning the PGID until the caller reaps it.
#[cfg(unix)]
fn leader_exited(_child: &mut Child, pgid: u32) -> std::io::Result<bool> {
    leader_exited_nowait(pgid)
}

#[cfg(not(unix))]
fn leader_exited(child: &mut Child, _pgid: u32) -> std::io::Result<bool> {
    child.try_wait().map(|status| status.is_some())
}

#[cfg(target_os = "linux")]
fn open_pidfd(pid: u32) -> Option<rustix::fd::OwnedFd> {
    let raw = i32::try_from(pid).ok()?;
    let pid = rustix::process::Pid::from_raw(raw)?;
    rustix::process::pidfd_open(pid, rustix::process::PidfdFlags::empty()).ok()
}

/// Blocks until the group leader may have exited. Uses `poll` on a pidfd where available
/// (Linux >= 5.3) and otherwise falls back to exponential backoff sleeps capped at 50 ms.
struct ExitWaiter {
    #[cfg(target_os = "linux")]
    pidfd: Option<rustix::fd::OwnedFd>,
    backoff: Duration,
}

impl ExitWaiter {
    fn new(pid: u32) -> Self {
        #[cfg(not(target_os = "linux"))]
        let _ = pid;
        Self {
            #[cfg(target_os = "linux")]
            pidfd: open_pidfd(pid),
            backoff: POLL_BACKOFF_MIN,
        }
    }

    /// Parks the calling thread until the leader may have exited or `timeout` elapses
    /// (`None` parks without a bound when a pidfd is available). Spurious returns are allowed;
    /// callers re-check [`leader_exited`].
    fn park(&mut self, timeout: Option<Duration>) {
        #[cfg(target_os = "linux")]
        if let Some(fd) = self.pidfd.as_ref() {
            let ts = timeout.and_then(|t| rustix::event::Timespec::try_from(t).ok());
            let mut fds = [rustix::event::PollFd::new(
                fd,
                rustix::event::PollFlags::IN,
            )];
            let failed = match rustix::event::poll(&mut fds, ts.as_ref()) {
                Ok(_) => false,
                Err(err) => err != rustix::io::Errno::INTR,
            };
            if !failed {
                return;
            }
            self.pidfd = None;
        }
        let step = timeout.map_or(self.backoff, |t| t.min(self.backoff));
        std::thread::sleep(step);
        self.backoff = self.backoff.saturating_mul(2).min(POLL_BACKOFF_MAX);
    }
}

struct ProcessGroupGuard {
    child: Option<Child>,
    pgid: u32,
}

impl ProcessGroupGuard {
    fn new(child: Child) -> Self {
        let pgid = child.id();
        Self {
            child: Some(child),
            pgid,
        }
    }

    fn child_mut(&mut self) -> Option<&mut Child> {
        self.child.as_mut()
    }

    fn kill_and_reap(&mut self) {
        if let Some(mut child) = self.child.take() {
            kill_process_group(self.pgid);
            let _ = child.kill();
            let _ = child.wait();
        }
    }

    fn disarm(&mut self) {
        self.child = None;
    }
}

impl Drop for ProcessGroupGuard {
    fn drop(&mut self) {
        self.kill_and_reap();
    }
}

#[derive(Default)]
struct CaptureState {
    bytes: Vec<u8>,
    done: bool,
    overflow: bool,
}

/// Bytes drained from one child pipe by a detached reader thread, bounded by `max`.
struct Capture {
    state: Mutex<CaptureState>,
    eof: Condvar,
    max: usize,
}

impl Capture {
    fn lock(&self) -> MutexGuard<'_, CaptureState> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn overflowed(&self) -> bool {
        self.lock().overflow
    }

    /// Waits until the reader reaches EOF or `deadline` passes.
    #[expect(
        clippy::significant_drop_tightening,
        reason = "mutex guard is passed into Condvar::wait_timeout across loop iterations"
    )]
    fn wait_eof_until(&self, deadline: Instant) {
        let mut state = self.lock();
        while !state.done {
            let remaining = deadline.saturating_duration_since(Instant::now());
            if remaining.is_zero() {
                break;
            }
            state = self
                .eof
                .wait_timeout(state, remaining)
                .unwrap_or_else(PoisonError::into_inner)
                .0;
        }
    }

    fn take(&self) -> Vec<u8> {
        std::mem::take(&mut self.lock().bytes)
    }
}

/// Spawns a detached reader for `pipe`. The thread is never joined: a `setsid` escapee holding
/// the pipe open must not block [`run`]. Bytes past `max` are drained and discarded so the child
/// never blocks on a full pipe, and the overflow is recorded.
fn spawn_capture<R: std::io::Read + Send + 'static>(
    pipe: Option<R>,
    max: usize,
    name: String,
) -> std::io::Result<Arc<Capture>> {
    let capture = Arc::new(Capture {
        state: Mutex::new(CaptureState::default()),
        eof: Condvar::new(),
        max,
    });
    let Some(mut pipe) = pipe else {
        capture.lock().done = true;
        return Ok(capture);
    };
    let sink = Arc::clone(&capture);
    std::thread::Builder::new().name(name).spawn(move || {
        let mut chunk = vec![0_u8; CAPTURE_CHUNK_BYTES];
        loop {
            match pipe.read(&mut chunk) {
                Ok(0) => break,
                Ok(n) => {
                    let mut state = sink.lock();
                    let room = sink.max.saturating_sub(state.bytes.len());
                    state.bytes.extend_from_slice(&chunk[..n.min(room)]);
                    state.overflow |= n > room;
                }
                Err(err) if err.kind() == std::io::ErrorKind::Interrupted => {}
                Err(_) => break,
            }
        }
        sink.lock().done = true;
        sink.eof.notify_all();
    })?;
    Ok(capture)
}

/// Joins a detached helper thread if it signals completion before `deadline`; otherwise leaves
/// it detached.
fn join_until(
    handle: std::thread::JoinHandle<()>,
    done: &std::sync::mpsc::Receiver<()>,
    deadline: Instant,
) {
    let remaining = deadline.saturating_duration_since(Instant::now());
    if !matches!(
        done.recv_timeout(remaining),
        Err(std::sync::mpsc::RecvTimeoutError::Timeout)
    ) {
        let _ = handle.join();
    }
}

/// Run a subprocess to completion with process-group isolation, drained stdout/stderr pipes,
/// concurrency bounding, kill-on-drop safety, and an explicit wall-clock deadline.
///
/// Each captured stream is bounded by [`ProcessSpec::max_capture_bytes`]. Once the process group
/// is gone, the pipes are given [`PIPE_EOF_GRACE`] to reach EOF; a `setsid`/`setpgid` escapee
/// that still holds a pipe open past that bound is abandoned, and [`run`] returns what was
/// captured so far.
///
/// # Errors
/// Returns [`ProcessError`] if the binary is missing, fails to spawn, times out, exceeds its
/// capture bound, or fails I/O.
#[expect(
    clippy::too_many_lines,
    reason = "single owner of the spawn, wait, kill, and bounded-drain sequence (I-PG)"
)]
pub fn run(spec: &ProcessSpec) -> Result<ProcessOutput, ProcessError> {
    let _permit = spec.use_semaphore.then(|| Semaphore::global().acquire());
    let program = spec.program_display();
    let timeout = spec.run_timeout();
    let mut cmd = spec.build_command();
    cmd.stdin(if spec.stdin_bytes.is_some() {
        Stdio::piped()
    } else {
        Stdio::null()
    })
    .stdout(Stdio::piped())
    .stderr(Stdio::piped());

    let child = cmd.spawn().map_err(|err| spawn_error(&program, &err))?;
    let deadline = Instant::now().checked_add(timeout);
    let mut guard = ProcessGroupGuard::new(child);
    let pgid = guard.pgid;
    let io_error = |err: std::io::Error| ProcessError::Io {
        program: program.clone(),
        detail: err.to_string(),
    };

    let child_stdin = guard.child_mut().and_then(|c| c.stdin.take());
    let child_stdout = guard.child_mut().and_then(|c| c.stdout.take());
    let child_stderr = guard.child_mut().and_then(|c| c.stderr.take());

    let stdin_thread = match spec.stdin_bytes.clone() {
        Some(bytes) => {
            let (done_tx, done_rx) = std::sync::mpsc::channel();
            let handle = std::thread::Builder::new()
                .name(format!("kayo-stdin-{pgid}"))
                .spawn(move || {
                    if let Some(mut stdin) = child_stdin {
                        let _ = stdin.write_all(&bytes);
                        let _ = stdin.flush();
                    }
                    let _ = done_tx.send(());
                })
                .map_err(io_error)?;
            Some((handle, done_rx))
        }
        None => None,
    };
    let max = spec.max_capture_bytes;
    let stdout_capture =
        spawn_capture(child_stdout, max, format!("kayo-stdout-{pgid}")).map_err(io_error)?;
    let stderr_capture =
        spawn_capture(child_stderr, max, format!("kayo-stderr-{pgid}")).map_err(io_error)?;
    let overflowed_stream = || {
        if stdout_capture.overflowed() {
            Some("stdout")
        } else if stderr_capture.overflowed() {
            Some("stderr")
        } else {
            None
        }
    };

    let mut waiter = ExitWaiter::new(pgid);
    let mut outcome: std::io::Result<Option<ExitStatus>> = Ok(None);
    let mut overflow = None;
    while let Some(child) = guard.child_mut() {
        match leader_exited(child, pgid) {
            Ok(true) => {
                kill_process_group(pgid);
                outcome = guard.child_mut().map(Child::wait).transpose();
                guard.disarm();
                break;
            }
            Ok(false) => {}
            Err(err) => {
                guard.kill_and_reap();
                outcome = Err(err);
                break;
            }
        }
        if let Some(stream) = overflowed_stream() {
            guard.kill_and_reap();
            overflow = Some(stream);
            break;
        }
        let remaining = deadline.map(|d| d.saturating_duration_since(Instant::now()));
        if remaining.is_some_and(|r| r.is_zero()) {
            guard.kill_and_reap();
            break;
        }
        waiter.park(Some(remaining.map_or(CAPTURE_POLL, |r| r.min(CAPTURE_POLL))));
    }

    let now = Instant::now();
    let drain_deadline = now.checked_add(PIPE_EOF_GRACE).unwrap_or(now);
    stdout_capture.wait_eof_until(drain_deadline);
    stderr_capture.wait_eof_until(drain_deadline);
    if let Some((handle, done)) = stdin_thread {
        join_until(handle, &done, drain_deadline);
    }
    let overflow = overflow.or_else(overflowed_stream);
    let stdout = stdout_capture.take();
    let stderr = stderr_capture.take();

    if let Some(stream) = overflow {
        return Err(ProcessError::OutputLimitExceeded {
            program,
            stream,
            limit: max,
        });
    }
    let status = match outcome {
        Ok(Some(status)) => status,
        Ok(None) => {
            return Err(ProcessError::TimedOut {
                program,
                timeout,
                stdout: String::from_utf8_lossy(&stdout).into_owned(),
                stderr: String::from_utf8_lossy(&stderr).into_owned(),
            });
        }
        Err(err) => {
            return Err(ProcessError::Io {
                program,
                detail: err.to_string(),
            });
        }
    };

    Ok(ProcessOutput {
        status,
        stdout,
        stderr,
    })
}

#[derive(Default)]
struct GroupState {
    reaped: bool,
    timed_out: bool,
}

/// Reap state shared between a [`StreamingChild`] and its deadline watchdog. `killpg` is only
/// ever sent while holding `state` with `reaped == false`, which upholds I-PG across threads.
struct GroupShared {
    pgid: u32,
    state: Mutex<GroupState>,
    cvar: Condvar,
}

impl GroupShared {
    fn lock(&self) -> MutexGuard<'_, GroupState> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }
}

fn spawn_deadline_watchdog(group: &Arc<GroupShared>, deadline: Instant) -> std::io::Result<()> {
    let group = Arc::clone(group);
    std::thread::Builder::new()
        .name(format!("kayo-deadline-{}", group.pgid))
        .spawn(move || {
            let mut state = group.lock();
            while !state.reaped {
                let remaining = deadline.saturating_duration_since(Instant::now());
                if remaining.is_zero() {
                    state.timed_out = true;
                    kill_process_group(group.pgid);
                    break;
                }
                state = group
                    .cvar
                    .wait_timeout(state, remaining)
                    .unwrap_or_else(PoisonError::into_inner)
                    .0;
            }
            drop(state);
        })
        .map(drop)
}

struct TailBuf {
    bytes: VecDeque<u8>,
    max: usize,
    done: bool,
}

impl TailBuf {
    fn push(&mut self, chunk: &[u8]) {
        self.bytes.extend(chunk);
        let excess = self.bytes.len().saturating_sub(self.max);
        if excess > 0 {
            self.bytes.drain(..excess);
        }
    }
}

struct StderrTail {
    buf: Mutex<TailBuf>,
    eof: Condvar,
}

impl StderrTail {
    fn lock(&self) -> MutexGuard<'_, TailBuf> {
        self.buf.lock().unwrap_or_else(PoisonError::into_inner)
    }
}

/// Spawns a detached drain thread. It is never joined: a `setsid` escapee holding the pipe must
/// not block [`StreamingChild`]'s `Drop`.
fn spawn_stderr_drain(
    mut stderr: ChildStderr,
    max_bytes: usize,
    pgid: u32,
) -> std::io::Result<Arc<StderrTail>> {
    let tail = Arc::new(StderrTail {
        buf: Mutex::new(TailBuf {
            bytes: VecDeque::new(),
            max: max_bytes,
            done: false,
        }),
        eof: Condvar::new(),
    });
    let sink = Arc::clone(&tail);
    std::thread::Builder::new()
        .name(format!("kayo-stderr-{pgid}"))
        .spawn(move || {
            let mut chunk = vec![0_u8; STDERR_CHUNK_BYTES];
            loop {
                match stderr.read(&mut chunk) {
                    Ok(0) => break,
                    Ok(n) => sink.lock().push(&chunk[..n]),
                    Err(err) if err.kind() == std::io::ErrorKind::Interrupted => {}
                    Err(_) => break,
                }
            }
            sink.lock().done = true;
            sink.eof.notify_all();
        })?;
    Ok(tail)
}

/// Interactive long-lived subprocess with piped stdin/stdout, configurable stderr handling
/// ([`StderrMode`]), an optional wall-clock deadline, process-group isolation, and
/// kill-group-on-drop safety (invariant I-PG).
pub struct StreamingChild {
    child: Child,
    pgid: u32,
    status: Option<ExitStatus>,
    group: Arc<GroupShared>,
    waiter: ExitWaiter,
    stderr_tail: Option<Arc<StderrTail>>,
    _permit: Option<SemaphorePermit>,
}

impl std::fmt::Debug for StreamingChild {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("StreamingChild")
            .field("pgid", &self.pgid)
            .field("status", &self.status)
            .field("timed_out", &self.timed_out())
            .finish_non_exhaustive()
    }
}

impl StreamingChild {
    /// Spawn an interactive child with piped stdin and stdout in its own process group.
    ///
    /// stderr follows [`ProcessSpec::stderr_mode`]. When [`ProcessSpec::timeout`] is set, a
    /// watchdog thread kills the process group once the deadline elapses.
    ///
    /// # Errors
    /// Returns [`ProcessError`] if the binary is missing, fails to spawn, or a helper thread
    /// cannot be started (the child is then killed and reaped).
    pub fn spawn(spec: &ProcessSpec) -> Result<Self, ProcessError> {
        let permit = spec.use_semaphore.then(|| Semaphore::global().acquire());
        let program = spec.program_display();
        let mut cmd = spec.build_command();
        cmd.stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(match spec.stderr_mode {
                StderrMode::Null => Stdio::null(),
                StderrMode::Piped | StderrMode::DrainTail { .. } => Stdio::piped(),
            });
        let child = cmd.spawn().map_err(|err| spawn_error(&program, &err))?;
        let deadline = spec.timeout.and_then(|t| Instant::now().checked_add(t));
        let pgid = child.id();
        let mut this = Self {
            child,
            pgid,
            status: None,
            group: Arc::new(GroupShared {
                pgid,
                state: Mutex::new(GroupState::default()),
                cvar: Condvar::new(),
            }),
            waiter: ExitWaiter::new(pgid),
            stderr_tail: None,
            _permit: permit,
        };
        if let StderrMode::DrainTail { max_bytes } = spec.stderr_mode
            && let Some(stderr) = this.child.stderr.take()
        {
            let tail = spawn_stderr_drain(stderr, max_bytes, pgid)
                .map_err(|err| spawn_error(&program, &err))?;
            this.stderr_tail = Some(tail);
        }
        if let Some(deadline) = deadline {
            spawn_deadline_watchdog(&this.group, deadline)
                .map_err(|err| spawn_error(&program, &err))?;
        }
        Ok(this)
    }

    /// Returns the OS process identifier (and Unix process group ID) of the child.
    #[must_use]
    pub fn id(&self) -> u32 {
        self.pgid
    }

    /// Take ownership of the child's stdin pipe.
    pub fn take_stdin(&mut self) -> Option<ChildStdin> {
        self.child.stdin.take()
    }

    /// Take ownership of the child's stdout pipe.
    pub fn take_stdout(&mut self) -> Option<ChildStdout> {
        self.child.stdout.take()
    }

    /// Take ownership of the child's stderr pipe. Returns `None` unless the child was spawned
    /// with [`StderrMode::Piped`].
    pub fn take_stderr(&mut self) -> Option<ChildStderr> {
        self.child.stderr.take()
    }

    /// Returns `true` once the deadline watchdog has killed the process group.
    #[must_use]
    pub fn timed_out(&self) -> bool {
        self.group.lock().timed_out
    }

    /// Lossy UTF-8 snapshot of the retained stderr tail under [`StderrMode::DrainTail`]
    /// (empty in other modes). Once the child has been reaped this waits up to 250 ms for the
    /// drain thread to reach EOF so the snapshot includes the child's final output.
    #[must_use]
    pub fn stderr_tail(&self) -> String {
        let Some(tail) = &self.stderr_tail else {
            return String::new();
        };
        let mut buf = tail.lock();
        if self.status.is_some() && !buf.done {
            buf = tail
                .eof
                .wait_timeout_while(buf, STDERR_EOF_GRACE, |b| !b.done)
                .unwrap_or_else(PoisonError::into_inner)
                .0;
        }
        let (front, back) = buf.bytes.as_slices();
        let mut bytes = Vec::with_capacity(front.len() + back.len());
        bytes.extend_from_slice(front);
        bytes.extend_from_slice(back);
        drop(buf);
        String::from_utf8_lossy(&bytes).into_owned()
    }

    /// Poll whether the child has exited without blocking. When it has, the remaining process
    /// group is killed before the leader is reaped (I-PG).
    ///
    /// # Errors
    /// Returns an I/O error if querying child status fails, or
    /// [`std::io::ErrorKind::TimedOut`] if the child was killed by its deadline.
    pub fn try_wait(&mut self) -> std::io::Result<Option<ExitStatus>> {
        if let Some(status) = self.status {
            return self.finish(status).map(Some);
        }
        if !leader_exited(&mut self.child, self.pgid)? {
            return Ok(None);
        }
        self.reap_exited_leader().map(Some)
    }

    /// Wait for the child to exit, then kill the remaining process group before reaping the
    /// leader (I-PG).
    ///
    /// # Errors
    /// Returns an I/O error if waiting fails, or [`std::io::ErrorKind::TimedOut`] if the child
    /// was killed by its deadline.
    pub fn wait(&mut self) -> std::io::Result<ExitStatus> {
        if let Some(status) = self.status {
            return self.finish(status);
        }
        while !leader_exited(&mut self.child, self.pgid)? {
            self.waiter.park(None);
        }
        self.reap_exited_leader()
    }

    /// Terminate the entire process group and reap the child process. A no-op once the leader
    /// has been reaped, because the group was already killed at reap time (I-PG).
    pub fn kill_and_reap(&mut self) {
        if self.status.is_some() {
            return;
        }
        let mut state = self.group.lock();
        if state.reaped {
            return;
        }
        kill_process_group(self.pgid);
        let _ = self.child.kill();
        if let Ok(status) = self.child.wait() {
            self.status = Some(status);
        }
        state.reaped = true;
        drop(state);
        self.group.cvar.notify_all();
    }

    fn reap_exited_leader(&mut self) -> std::io::Result<ExitStatus> {
        let mut state = self.group.lock();
        if state.reaped {
            return Err(std::io::Error::other("child process was already reaped"));
        }
        kill_process_group(self.pgid);
        let res = self.child.wait();
        state.reaped = true;
        drop(state);
        self.group.cvar.notify_all();
        let status = res?;
        self.status = Some(status);
        self.finish(status)
    }

    fn finish(&self, status: ExitStatus) -> std::io::Result<ExitStatus> {
        if self.timed_out() {
            Err(std::io::Error::new(
                std::io::ErrorKind::TimedOut,
                format!("child exceeded its deadline and was killed ({status})"),
            ))
        } else {
            Ok(status)
        }
    }
}

impl Drop for StreamingChild {
    fn drop(&mut self) {
        self.kill_and_reap();
    }
}

/// How a located repository resource will be used, which decides the trusted search roots.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ResourceUse {
    /// The resource is only read as data (grammars, corpora, specifications).
    ReadOnlyData,
    /// The resource is executed or compiled (crates with `build.rs`, binaries, Lean projects).
    ///
    /// Ancestors of the current working directory are never searched, because any directory a
    /// user `cd`s into could plant a resource that would then run with the user's privileges.
    ExecuteOrCompile,
}

/// Locate a repository resource for `use_kind` without baking `CARGO_MANIFEST_DIR` into
/// production binaries.
///
/// Search order (first existing path wins):
/// 1. The explicit `override_env` environment variable.
/// 2. `KAYO_REPO_ROOT` / `KAYO_HOME` joined with `rel_path`.
/// 3. [`ResourceUse::ReadOnlyData`] only: ancestors of `std::env::current_dir()` joined with
///    `rel_path` or `kayo/<rel_path>`.
/// 4. Ancestors of `std::env::current_exe()` joined with `rel_path` (and, for
///    [`ResourceUse::ReadOnlyData`] only, `kayo/<rel_path>`).
/// 5. Debug builds only: ancestors of this crate's compile-time manifest directory.
#[must_use]
pub fn find_repo_resource_for(
    override_env: Option<&str>,
    rel_path: &str,
    use_kind: ResourceUse,
) -> Option<PathBuf> {
    #[cfg(debug_assertions)]
    let manifest_dir = Some(PathBuf::from(env!("CARGO_MANIFEST_DIR")));
    #[cfg(not(debug_assertions))]
    let manifest_dir = None;
    let roots = ResourceSearchRoots {
        override_path: override_env.and_then(env_config::resource_override),
        env_roots: env_config::repo_roots(),
        cwd: std::env::current_dir().ok(),
        exe_dir: std::env::current_exe()
            .ok()
            .and_then(|exe| exe.parent().map(Path::to_path_buf)),
        manifest_dir,
    };
    roots.find(rel_path, use_kind)
}

/// Candidate roots for [`find_repo_resource_for`], captured from the process environment.
struct ResourceSearchRoots {
    override_path: Option<PathBuf>,
    env_roots: Vec<PathBuf>,
    cwd: Option<PathBuf>,
    exe_dir: Option<PathBuf>,
    manifest_dir: Option<PathBuf>,
}

impl ResourceSearchRoots {
    fn find(&self, rel_path: &str, use_kind: ResourceUse) -> Option<PathBuf> {
        if let Some(p) = &self.override_path
            && p.exists()
        {
            return Some(p.clone());
        }
        if let Some(found) = self
            .env_roots
            .iter()
            .map(|root| root.join(rel_path))
            .find(|cand| cand.exists())
        {
            return Some(found);
        }
        let read_only = use_kind == ResourceUse::ReadOnlyData;
        if read_only
            && let Some(cwd) = &self.cwd
            && let Some(found) = walk_ancestors_for(cwd, rel_path, true)
        {
            return Some(found);
        }
        if let Some(dir) = &self.exe_dir
            && let Some(found) = walk_ancestors_for(dir, rel_path, read_only)
        {
            return Some(found);
        }
        self.manifest_dir
            .as_deref()
            .and_then(|dir| walk_ancestors_for(dir, rel_path, false))
    }
}

/// Locate a repository resource that is only read as data.
///
/// Equivalent to [`find_repo_resource_for`] with [`ResourceUse::ReadOnlyData`]; callers that
/// execute or compile the resource must use [`find_repo_resource_for`] with
/// [`ResourceUse::ExecuteOrCompile`].
#[doc(hidden)]
#[must_use]
pub fn find_repo_resource(override_env: Option<&str>, rel_path: &str) -> Option<PathBuf> {
    find_repo_resource_for(override_env, rel_path, ResourceUse::ReadOnlyData)
}

/// Searches `start` and its ancestors for `rel_path`, and for `kayo/<rel_path>` when `nested`
/// (running from the parent workspace directory that contains `kayo/`). When an ancestor is a
/// linked git worktree (`.git` file pointing to `<primary>/.git/worktrees/<name>`), also checks
/// the primary repository checkout so shared prebuilt artifacts (such as `kore-lean`) resolve
/// without requiring an environment override.
fn walk_ancestors_for(start: &Path, rel_path: &str, nested: bool) -> Option<PathBuf> {
    for ancestor in start.ancestors() {
        let direct = ancestor.join(rel_path);
        if direct.exists() {
            return Some(direct);
        }
        if nested {
            let nested_cand = ancestor.join("kayo").join(rel_path);
            if nested_cand.exists() {
                return Some(nested_cand);
            }
        }
        if let Some(primary) = git_worktree_primary_root(ancestor) {
            let primary_direct = primary.join(rel_path);
            if primary_direct.exists() {
                return Some(primary_direct);
            }
            if nested {
                let primary_nested = primary.join("kayo").join(rel_path);
                if primary_nested.exists() {
                    return Some(primary_nested);
                }
            }
        }
    }
    None
}

/// If `dir/.git` is a git worktree pointer (`gitdir: <primary>/.git/worktrees/<name>`), returns
/// `<primary>`.
fn git_worktree_primary_root(dir: &Path) -> Option<PathBuf> {
    let dot_git = dir.join(".git");
    if !dot_git.is_file() {
        return None;
    }
    let text = std::fs::read_to_string(&dot_git).ok()?;
    let raw = text.lines().next()?.strip_prefix("gitdir:")?.trim();
    if raw.is_empty() {
        return None;
    }
    let gitdir = {
        let p = Path::new(raw);
        if p.is_absolute() {
            p.to_path_buf()
        } else {
            dir.join(p)
        }
    };
    let worktrees_dir = gitdir.parent()?;
    if worktrees_dir.file_name().and_then(|n| n.to_str()) != Some("worktrees") {
        return None;
    }
    let common_git = worktrees_dir.parent()?;
    common_git.parent().map(Path::to_path_buf)
}

/// Outcome of reading a single newline-delimited line with a byte cap.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BoundedLineOutcome {
    /// Clean end-of-stream before any byte was read.
    Eof,
    /// A complete line (or trailing bytes at EOF) fit within `max_bytes`.
    Ok,
    /// The line exceeded `max_bytes`; the remainder through `\n` (or EOF) was drained.
    TooLong,
}

/// Reads a single line from `reader` into `out` (clearing `out` first), capping buffered bytes at
/// `max_bytes` (including any trailing `\r\n`).
///
/// When a line exceeds `max_bytes`, the remainder through `\n` (or EOF) is drained without
/// allocating and [`BoundedLineOutcome::TooLong`] is returned.
///
/// # Errors
/// Returns any underlying I/O error from `reader`.
pub fn read_bounded_line<R: std::io::BufRead + ?Sized>(
    reader: &mut R,
    out: &mut Vec<u8>,
    max_bytes: usize,
) -> std::io::Result<BoundedLineOutcome> {
    out.clear();
    let mut read_any = false;
    loop {
        let buf = reader.fill_buf()?;
        if buf.is_empty() {
            return Ok(if read_any {
                BoundedLineOutcome::Ok
            } else {
                BoundedLineOutcome::Eof
            });
        }
        read_any = true;
        if let Some(pos) = buf.iter().position(|&b| b == b'\n') {
            let take = pos + 1;
            if out.len().saturating_add(take) > max_bytes {
                reader.consume(take);
                out.clear();
                return Ok(BoundedLineOutcome::TooLong);
            }
            out.extend_from_slice(&buf[..take]);
            reader.consume(take);
            return Ok(BoundedLineOutcome::Ok);
        }
        let len = buf.len();
        if out.len().saturating_add(len) > max_bytes {
            reader.consume(len);
            out.clear();
            loop {
                let rem = reader.fill_buf()?;
                if rem.is_empty() {
                    break;
                }
                if let Some(pos) = rem.iter().position(|&b| b == b'\n') {
                    reader.consume(pos + 1);
                    break;
                }
                let rlen = rem.len();
                reader.consume(rlen);
            }
            return Ok(BoundedLineOutcome::TooLong);
        }
        out.extend_from_slice(buf);
        reader.consume(len);
    }
}

/// Reads a single UTF-8 line from `reader` into `out` (clearing `out` first), enforcing
/// `max_bytes`.
///
/// Returns `Ok(0)` on clean EOF, `Ok(n)` with the byte length on success, or
/// [`std::io::ErrorKind::InvalidData`] if the line exceeds `max_bytes` or is not valid UTF-8.
///
/// # Errors
/// Returns an [`std::io::Error`] on I/O failure, line-length limit violation, or invalid UTF-8.
pub fn read_bounded_utf8_line<R: std::io::BufRead + ?Sized>(
    reader: &mut R,
    out: &mut String,
    max_bytes: usize,
) -> std::io::Result<usize> {
    out.clear();
    let mut buf = Vec::new();
    match read_bounded_line(reader, &mut buf, max_bytes)? {
        BoundedLineOutcome::Eof => Ok(0),
        BoundedLineOutcome::TooLong => Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            format!("line exceeds maximum {max_bytes} bytes"),
        )),
        BoundedLineOutcome::Ok => {
            let text = String::from_utf8(buf).map_err(|e| {
                std::io::Error::new(std::io::ErrorKind::InvalidData, format!("invalid UTF-8: {e}"))
            })?;
            let n = text.len();
            *out = text;
            Ok(n)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::{BufRead as _, BufReader, ErrorKind};

    #[cfg(target_os = "linux")]
    fn process_gone(pid: u32) -> bool {
        match std::fs::read_to_string(format!("/proc/{pid}/stat")) {
            Err(_) => true,
            Ok(stat) => {
                stat.rsplit_once(')')
                    .and_then(|(_, rest)| rest.split_whitespace().next())
                    == Some("Z")
            }
        }
    }

    #[cfg(target_os = "linux")]
    fn assert_gone_within(pid: u32, limit: Duration) {
        let start = Instant::now();
        while !process_gone(pid) {
            assert!(
                start.elapsed() < limit,
                "process {pid} survived its process group"
            );
            std::thread::sleep(Duration::from_millis(10));
        }
    }

    fn read_pid_line(child: &mut StreamingChild) -> (u32, BufReader<ChildStdout>) {
        let stdout = child.take_stdout().expect("stdout pipe");
        let mut reader = BufReader::new(stdout);
        let mut line = String::new();
        reader.read_line(&mut line).expect("read pid line");
        let pid = line.trim().parse().expect("pid line parses");
        (pid, reader)
    }

    fn mkdirs(path: &Path) -> PathBuf {
        std::fs::create_dir_all(path).expect("create dirs");
        path.to_path_buf()
    }

    #[test]
    fn execute_or_compile_never_searches_cwd_ancestors() {
        let dir = tempfile::tempdir().expect("tempdir");
        let rel = "crates/kayo-native-rt";
        let planted = mkdirs(&dir.path().join("work").join(rel));
        let cwd = mkdirs(&dir.path().join("work").join("sub"));
        let install = dir.path().join("install");
        let roots = ResourceSearchRoots {
            override_path: None,
            env_roots: Vec::new(),
            cwd: Some(cwd),
            exe_dir: Some(mkdirs(&install.join("bin"))),
            manifest_dir: None,
        };
        assert_eq!(roots.find(rel, ResourceUse::ReadOnlyData), Some(planted));
        assert_eq!(roots.find(rel, ResourceUse::ExecuteOrCompile), None);

        let nested = mkdirs(&install.join("kayo").join(rel));
        assert_eq!(roots.find(rel, ResourceUse::ExecuteOrCompile), None);
        let shipped = mkdirs(&install.join(rel));
        assert_eq!(roots.find(rel, ResourceUse::ExecuteOrCompile), Some(shipped));
        assert_ne!(Some(nested), roots.find(rel, ResourceUse::ExecuteOrCompile));
    }

    #[test]
    fn explicit_roots_take_precedence_for_every_use() {
        let dir = tempfile::tempdir().expect("tempdir");
        let rel = "semantics/x";
        let env_root = dir.path().join("env");
        let from_env = mkdirs(&env_root.join(rel));
        let from_manifest = mkdirs(&dir.path().join("manifest").join(rel));
        let override_path = mkdirs(&dir.path().join("override"));
        let mut roots = ResourceSearchRoots {
            override_path: Some(override_path.clone()),
            env_roots: vec![dir.path().join("missing-root"), env_root],
            cwd: None,
            exe_dir: None,
            manifest_dir: Some(dir.path().join("manifest").join("crates").join("kayo-process")),
        };
        for use_kind in [ResourceUse::ReadOnlyData, ResourceUse::ExecuteOrCompile] {
            assert_eq!(roots.find(rel, use_kind), Some(override_path.clone()));
        }
        roots.override_path = Some(dir.path().join("override-missing"));
        assert_eq!(roots.find(rel, ResourceUse::ExecuteOrCompile), Some(from_env));
        roots.env_roots.clear();
        assert_eq!(
            roots.find(rel, ResourceUse::ExecuteOrCompile),
            Some(from_manifest)
        );
        roots.manifest_dir = None;
        assert_eq!(roots.find(rel, ResourceUse::ExecuteOrCompile), None);
    }

    #[test]
    fn legacy_lookup_is_read_only_data() {
        assert_eq!(
            find_repo_resource(None, "Cargo.toml"),
            find_repo_resource_for(None, "Cargo.toml", ResourceUse::ReadOnlyData)
        );
    }

    #[test]
    fn runs_command_and_captures_output() {
        let out = run(&ProcessSpec::new("sh").args(["-c", "printf hello; printf err >&2"]))
            .expect("sh succeeds");
        assert!(out.success());
        assert_eq!(out.stdout_lossy(), "hello");
        assert_eq!(out.stderr_lossy(), "err");
    }

    #[test]
    fn enforces_deadline_and_kills_process_group() {
        let err = run(
            &ProcessSpec::new("sh")
                .args(["-c", "sleep 30 & wait"])
                .timeout(Duration::from_millis(150)),
        )
        .expect_err("sleeping process must time out");
        assert!(err.is_timed_out(), "expected TimedOut, got {err:?}");
    }

    #[test]
    fn missing_binary_maps_to_not_found() {
        let err = run(&ProcessSpec::new("__nonexistent_kayo_tool_xyz__"))
            .expect_err("missing binary must fail");
        assert!(err.is_not_found(), "expected NotFound, got {err:?}");
    }

    #[test]
    fn run_drains_stderr_larger_than_pipe_buffer() {
        let out = run(
            &ProcessSpec::new("sh")
                .args(["-c", "head -c 200000 /dev/zero >&2; echo ok"])
                .timeout(Duration::from_secs(20)),
        )
        .expect("large stderr must not deadlock");
        assert!(out.success());
        assert_eq!(out.stdout_lossy(), "ok\n");
        assert_eq!(out.stderr.len(), 200_000);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn run_deadline_kills_grandchildren() {
        let err = run(
            &ProcessSpec::new("sh")
                .args(["-c", "sleep 30 & echo $!; wait"])
                .timeout(Duration::from_millis(300)),
        )
        .expect_err("must time out");
        let stdout = match err {
            ProcessError::TimedOut { stdout, .. } => stdout,
            other => panic!("expected TimedOut, got {other:?}"),
        };
        let pid: u32 = stdout.trim().parse().expect("grandchild pid");
        assert_gone_within(pid, Duration::from_secs(2));
    }

    #[cfg(target_os = "linux")]
    fn kill_escapee(stdout: &str) {
        let pid = stdout
            .lines()
            .next()
            .and_then(|line| line.trim().parse::<i32>().ok())
            .and_then(rustix::process::Pid::from_raw)
            .expect("escapee pid line");
        let _ = rustix::process::kill_process(pid, rustix::process::Signal::KILL);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn run_timeout_returns_promptly_when_setsid_escapee_holds_stdout() {
        let start = Instant::now();
        let err = run(
            &ProcessSpec::new("sh")
                .args(["-c", "setsid sleep 30 & echo $!; sleep 30"])
                .timeout(Duration::from_millis(300)),
        )
        .expect_err("must time out");
        let elapsed = start.elapsed();
        let stdout = match err {
            ProcessError::TimedOut { stdout, .. } => stdout,
            other => panic!("expected TimedOut, got {other:?}"),
        };
        kill_escapee(&stdout);
        assert!(
            elapsed < PIPE_EOF_GRACE + Duration::from_secs(3),
            "run blocked {elapsed:?} on a pipe held by a setsid escapee"
        );
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn run_exit_returns_promptly_when_backgrounded_escapee_holds_stdout() {
        let start = Instant::now();
        let out = run(
            &ProcessSpec::new("sh")
                .args(["-c", "setsid sleep 30 & echo $!; exit 0"])
                .timeout(Duration::from_secs(20)),
        )
        .expect("leader exits normally");
        let elapsed = start.elapsed();
        kill_escapee(&out.stdout_lossy());
        assert!(out.success());
        assert!(
            elapsed < PIPE_EOF_GRACE + Duration::from_secs(3),
            "run blocked {elapsed:?} on a pipe held by a setsid escapee"
        );
    }

    #[test]
    fn run_capture_bound_kills_group_and_reports_stream() {
        let start = Instant::now();
        let err = run(
            &ProcessSpec::new("sh")
                .args(["-c", "while :; do head -c 65536 /dev/zero; done"])
                .max_capture_bytes(4096)
                .timeout(Duration::from_secs(20)),
        )
        .expect_err("capture bound must trip");
        assert!(
            matches!(
                err,
                ProcessError::OutputLimitExceeded {
                    stream: "stdout",
                    limit: 4096,
                    ..
                }
            ),
            "expected OutputLimitExceeded, got {err:?}"
        );
        assert!(start.elapsed() < Duration::from_secs(10));
    }

    #[test]
    fn run_capture_bound_applies_to_completed_runs() {
        let err = run(
            &ProcessSpec::new("sh")
                .args(["-c", "head -c 10000 /dev/zero >&2"])
                .max_capture_bytes(100),
        )
        .expect_err("stderr past the bound must be reported");
        assert!(matches!(
            err,
            ProcessError::OutputLimitExceeded {
                stream: "stderr",
                ..
            }
        ));
    }

    #[test]
    fn streaming_stderr_flood_does_not_deadlock() {
        let mut child = StreamingChild::spawn(
            &ProcessSpec::new("sh")
                .args(["-c", "head -c 300000 /dev/zero >&2; echo ok"])
                .timeout(Duration::from_secs(20)),
        )
        .expect("spawn sh");
        assert!(child.take_stderr().is_none());
        let stdout = child.take_stdout().expect("stdout pipe");
        let mut line = String::new();
        BufReader::new(stdout)
            .read_line(&mut line)
            .expect("read stdout");
        assert_eq!(line, "ok\n", "stderr flood (> 128 KiB) must not block stdout");
        assert!(child.wait().expect("wait").success());
    }

    #[test]
    fn streaming_stderr_tail_is_bounded() {
        let mut child = StreamingChild::spawn(
            &ProcessSpec::new("sh")
                .args(["-c", "head -c 1048576 /dev/zero >&2; printf TAILMARK >&2"])
                .stderr_mode(StderrMode::DrainTail { max_bytes: 1024 })
                .timeout(Duration::from_secs(20)),
        )
        .expect("spawn sh");
        assert!(child.wait().expect("wait").success());
        let start = Instant::now();
        let mut tail = child.stderr_tail();
        while !tail.ends_with("TAILMARK") && start.elapsed() < Duration::from_secs(5) {
            std::thread::sleep(Duration::from_millis(10));
            tail = child.stderr_tail();
        }
        assert!(tail.len() <= 1024, "tail holds {} bytes", tail.len());
        assert!(tail.ends_with("TAILMARK"), "tail must keep the last bytes");
    }

    #[test]
    fn streaming_null_stderr_exposes_no_pipe() {
        let mut child = StreamingChild::spawn(
            &ProcessSpec::new("sh")
                .args(["-c", "printf err >&2"])
                .stderr_mode(StderrMode::Null),
        )
        .expect("spawn sh");
        assert!(child.take_stderr().is_none());
        assert!(child.wait().expect("wait").success());
        assert!(child.stderr_tail().is_empty());
    }

    #[test]
    fn streaming_piped_stderr_is_handed_out() {
        let mut child = StreamingChild::spawn(
            &ProcessSpec::new("sh")
                .args(["-c", "printf err >&2"])
                .stderr_mode(StderrMode::Piped),
        )
        .expect("spawn sh");
        let mut stderr = child.take_stderr().expect("piped stderr");
        let mut text = String::new();
        stderr.read_to_string(&mut text).expect("read stderr");
        assert_eq!(text, "err");
        assert!(child.wait().expect("wait").success());
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn streaming_deadline_kills_grandchildren() {
        let start = Instant::now();
        let mut child = StreamingChild::spawn(
            &ProcessSpec::new("sh")
                .args(["-c", "sleep 30 & echo $!; wait"])
                .timeout(Duration::from_millis(300)),
        )
        .expect("spawn sh");
        let (pid, mut reader) = read_pid_line(&mut child);
        let mut rest = String::new();
        reader
            .read_to_string(&mut rest)
            .expect("stdout reaches EOF once the group is killed");
        let err = child.wait().expect_err("deadline must surface");
        assert_eq!(err.kind(), ErrorKind::TimedOut);
        assert!(child.timed_out());
        assert!(start.elapsed() < Duration::from_secs(10));
        assert_gone_within(pid, Duration::from_secs(2));
        let err = child.try_wait().expect_err("timed-out status is sticky");
        assert_eq!(err.kind(), ErrorKind::TimedOut);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn streaming_drop_kills_grandchildren() {
        let mut child = StreamingChild::spawn(
            &ProcessSpec::new("sh").args(["-c", "sleep 30 & echo $!; wait"]),
        )
        .expect("spawn sh");
        let (pid, _reader) = read_pid_line(&mut child);
        drop(child);
        assert_gone_within(pid, Duration::from_secs(1));
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn streaming_normal_exit_still_kills_group() {
        let mut child = StreamingChild::spawn(
            &ProcessSpec::new("sh").args(["-c", "sleep 30 >/dev/null 2>&1 & echo $!; exit 0"]),
        )
        .expect("spawn sh");
        let (pid, _reader) = read_pid_line(&mut child);
        assert!(child.wait().expect("wait").success());
        assert_gone_within(pid, Duration::from_secs(1));
        drop(child);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn streaming_try_wait_kills_group_after_leader_exit() {
        let mut child = StreamingChild::spawn(
            &ProcessSpec::new("sh").args(["-c", "sleep 30 >/dev/null 2>&1 & echo $!; exit 0"]),
        )
        .expect("spawn sh");
        let (pid, _reader) = read_pid_line(&mut child);
        let start = Instant::now();
        let status = loop {
            if let Some(status) = child.try_wait().expect("try_wait") {
                break status;
            }
            assert!(start.elapsed() < Duration::from_secs(5), "leader never exited");
            std::thread::sleep(Duration::from_millis(5));
        };
        assert!(status.success());
        assert_gone_within(pid, Duration::from_secs(1));
    }

    #[test]
    fn walk_ancestors_resolves_primary_checkout_via_git_worktree_file() {
        let base = std::env::temp_dir().join(format!(
            "kayo-proc-wt-test-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&base);
        let primary = base.join("primary");
        let worktree = base.join("wt");
        let worktree_git = primary.join(".git").join("worktrees").join("wt");
        let resource = primary.join("kore-in-lean").join("bin").join("kore-lean");
        std::fs::create_dir_all(&worktree_git).expect("create worktrees dir");
        std::fs::create_dir_all(resource.parent().expect("parent")).expect("create resource dir");
        std::fs::write(&resource, b"bin").expect("write resource");
        std::fs::create_dir_all(worktree.join("sub")).expect("create worktree sub");
        std::fs::write(
            worktree.join(".git"),
            format!("gitdir: {}\n", worktree_git.display()),
        )
        .expect("write .git file");

        let found = walk_ancestors_for(
            &worktree.join("sub"),
            "kore-in-lean/bin/kore-lean",
            false,
        );
        assert_eq!(found.as_deref(), Some(resource.as_path()));
        let _ = std::fs::remove_dir_all(&base);
    }

    #[test]
    fn read_bounded_line_caps_oversized_lines_and_resyncs() {
        let input = b"short\n0123456789abcdef\nafter\n";
        let mut cursor = std::io::Cursor::new(&input[..]);
        let mut buf = Vec::new();

        assert_eq!(
            read_bounded_line(&mut cursor, &mut buf, 8).expect("first line"),
            BoundedLineOutcome::Ok
        );
        assert_eq!(buf, b"short\n");

        assert_eq!(
            read_bounded_line(&mut cursor, &mut buf, 8).expect("oversized line"),
            BoundedLineOutcome::TooLong
        );
        assert!(buf.is_empty());

        assert_eq!(
            read_bounded_line(&mut cursor, &mut buf, 8).expect("line after oversized"),
            BoundedLineOutcome::Ok
        );
        assert_eq!(buf, b"after\n");

        assert_eq!(
            read_bounded_line(&mut cursor, &mut buf, 8).expect("eof"),
            BoundedLineOutcome::Eof
        );
    }

    #[test]
    fn read_bounded_utf8_line_rejects_oversized_and_invalid_utf8() {
        let mut cursor = std::io::Cursor::new(&b"ok\ntoolongline\n"[..]);
        let mut line = String::new();
        assert_eq!(read_bounded_utf8_line(&mut cursor, &mut line, 4).expect("ok"), 3);
        assert_eq!(line, "ok\n");
        let err = read_bounded_utf8_line(&mut cursor, &mut line, 4).expect_err("too long");
        assert_eq!(err.kind(), ErrorKind::InvalidData);
        assert!(err.to_string().contains("exceeds maximum 4 bytes"));

        let mut bad = std::io::Cursor::new(&[0xff, b'\n'][..]);
        let err = read_bounded_utf8_line(&mut bad, &mut line, 16).expect_err("bad utf8");
        assert_eq!(err.kind(), ErrorKind::InvalidData);
    }
}
