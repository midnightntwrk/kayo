#![forbid(unsafe_code)]
//! Shared subprocess runner enforcing process-group isolation, kill-on-drop, explicit deadlines,
//! drained stdout/stderr pipes, concurrency bounding, and structured tool errors.
//!
//! All production subprocess invocations across Kayo crates route through this crate so no
//! orphaned child processes or unbounded pipe deadlocks can leak out of a tool invocation.

use std::ffi::{OsStr, OsString};
use std::io::{Read as _, Write as _};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStderr, ChildStdin, ChildStdout, ExitStatus, Stdio};
use std::sync::{Condvar, Mutex, OnceLock};
use std::time::{Duration, Instant};

use thiserror::Error;

/// Default wall-clock deadline applied when a caller does not specify an explicit timeout.
pub const DEFAULT_TIMEOUT: Duration = Duration::from_secs(120);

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

/// Declarative specification for a subprocess execution.
#[derive(Debug, Clone)]
pub struct ProcessSpec {
    program: OsString,
    args: Vec<OsString>,
    current_dir: Option<PathBuf>,
    envs: Vec<(OsString, OsString)>,
    env_removes: Vec<OsString>,
    stdin_bytes: Option<Vec<u8>>,
    timeout: Duration,
    use_semaphore: bool,
}

impl ProcessSpec {
    /// Create a new subprocess specification for `program` with [`DEFAULT_TIMEOUT`].
    #[must_use]
    pub fn new(program: impl AsRef<OsStr>) -> Self {
        Self {
            program: program.as_ref().to_os_string(),
            args: Vec::new(),
            current_dir: None,
            envs: Vec::new(),
            env_removes: Vec::new(),
            stdin_bytes: None,
            timeout: DEFAULT_TIMEOUT,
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

    /// Override the wall-clock deadline for [`run`].
    #[must_use]
    pub const fn timeout(mut self, timeout: Duration) -> Self {
        self.timeout = timeout;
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

struct Semaphore {
    state: Mutex<usize>,
    cvar: Condvar,
    max: usize,
}

impl Semaphore {
    fn global() -> &'static Self {
        static SEM: OnceLock<Semaphore> = OnceLock::new();
        SEM.get_or_init(|| {
            let max = std::env::var("KAYO_MAX_SUBPROCESSES")
                .ok()
                .and_then(|s| s.parse::<usize>().ok())
                .filter(|&n| n > 0)
                .unwrap_or_else(|| {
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
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        while *guard >= self.max {
            guard = self
                .cvar
                .wait(guard)
                .unwrap_or_else(std::sync::PoisonError::into_inner);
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
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        *guard = guard.saturating_sub(1);
        drop(guard);
        self.sem.cvar.notify_one();
    }
}

/// Best-effort termination of an entire Unix process group (`-pgid`) in 100% safe Rust
/// via direct `killpg` syscalls (zero subprocess spawning).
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
        return Ok(false);
    };
    let Some(leader_id) = rustix::process::Pid::from_raw(raw) else {
        return Ok(false);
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
        kill_process_group(self.pgid);
        if let Some(mut child) = self.child.take() {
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
        if self.child.is_some() {
            self.kill_and_reap();
        }
    }
}

/// Run a subprocess to completion with process-group isolation, drained stdout/stderr pipes,
/// concurrency bounding, kill-on-drop safety, and an explicit wall-clock deadline.
///
/// # Errors
/// Returns [`ProcessError`] if the binary is missing, fails to spawn, times out, or fails I/O.
#[expect(
    clippy::too_many_lines,
    reason = "self-contained process lifecycle: spawn, pipe drain, WNOWAIT PGID pin, reap, timeout"
)]
pub fn run(spec: &ProcessSpec) -> Result<ProcessOutput, ProcessError> {
    let _permit = spec.use_semaphore.then(|| Semaphore::global().acquire());
    let program = spec.program_display();
    let mut cmd = spec.build_command();
    cmd.stdin(if spec.stdin_bytes.is_some() {
        Stdio::piped()
    } else {
        Stdio::null()
    })
    .stdout(Stdio::piped())
    .stderr(Stdio::piped());

    let child = cmd.spawn().map_err(|err| {
        if err.kind() == std::io::ErrorKind::NotFound {
            ProcessError::NotFound {
                program: program.clone(),
                detail: err.to_string(),
            }
        } else {
            ProcessError::SpawnFailed {
                program: program.clone(),
                detail: err.to_string(),
            }
        }
    })?;
    let mut guard = ProcessGroupGuard::new(child);

    let child_stdin = guard.child_mut().and_then(|c| c.stdin.take());
    let child_stdout = guard.child_mut().and_then(|c| c.stdout.take());
    let child_stderr = guard.child_mut().and_then(|c| c.stderr.take());

    let stdin_thread = spec.stdin_bytes.clone().map(|bytes| {
        std::thread::spawn(move || {
            if let Some(mut stdin) = child_stdin {
                let _ = stdin.write_all(&bytes);
                let _ = stdin.flush();
            }
        })
    });
    let out_thread = std::thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(mut out) = child_stdout {
            let _ = out.read_to_end(&mut buf);
        }
        buf
    });
    let err_thread = std::thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(mut err) = child_stderr {
            let _ = err.read_to_end(&mut buf);
        }
        buf
    });

    let deadline = Instant::now() + spec.timeout;
    let mut status_out: Option<ExitStatus> = None;
    while guard.child_mut().is_some() {
        #[cfg(unix)]
        let exited = match leader_exited_nowait(guard.pgid) {
            Ok(done) => done,
            Err(err) => {
                guard.kill_and_reap();
                if let Some(t) = stdin_thread {
                    let _ = t.join();
                }
                let _ = out_thread.join();
                let _ = err_thread.join();
                return Err(ProcessError::Io {
                    program,
                    detail: err.to_string(),
                });
            }
        };
        #[cfg(unix)]
        if exited {
            // Leader is still an unreaped zombie pinning `guard.pgid`; terminate any
            // lingering grandchildren in the group before reaping the leader.
            kill_process_group(guard.pgid);
            let wait_res = guard.child_mut().map(Child::wait).transpose();
            guard.disarm();
            match wait_res {
                Ok(Some(st)) => {
                    status_out = Some(st);
                    break;
                }
                Ok(None) => break,
                Err(err) => {
                    if let Some(t) = stdin_thread {
                        let _ = t.join();
                    }
                    let _ = out_thread.join();
                    let _ = err_thread.join();
                    return Err(ProcessError::Io {
                        program,
                        detail: err.to_string(),
                    });
                }
            }
        }
        #[cfg(not(unix))]
        if let Some(c) = guard.child_mut() {
            match c.try_wait() {
                Ok(Some(st)) => {
                    status_out = Some(st);
                    guard.disarm();
                    break;
                }
                Ok(None) => {}
                Err(err) => {
                    guard.kill_and_reap();
                    if let Some(t) = stdin_thread {
                        let _ = t.join();
                    }
                    let _ = out_thread.join();
                    let _ = err_thread.join();
                    return Err(ProcessError::Io {
                        program,
                        detail: err.to_string(),
                    });
                }
            }
        }
        if Instant::now() >= deadline {
            guard.kill_and_reap();
            break;
        }
        std::thread::sleep(Duration::from_millis(10));
    }

    if let Some(t) = stdin_thread {
        let _ = t.join();
    }
    let stdout = out_thread.join().unwrap_or_default();
    let stderr = err_thread.join().unwrap_or_default();

    let Some(status) = status_out else {
        return Err(ProcessError::TimedOut {
            program,
            timeout: spec.timeout,
            stdout: String::from_utf8_lossy(&stdout).into_owned(),
            stderr: String::from_utf8_lossy(&stderr).into_owned(),
        });
    };

    Ok(ProcessOutput {
        status,
        stdout,
        stderr,
    })
}

/// Interactive long-lived subprocess with piped stdin/stdout/stderr, process-group isolation,
/// and kill-group-on-drop safety.
pub struct StreamingChild {
    child: Child,
    pgid: u32,
    reaped: bool,
    _permit: Option<SemaphorePermit>,
}

impl std::fmt::Debug for StreamingChild {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("StreamingChild")
            .field("pgid", &self.pgid)
            .field("reaped", &self.reaped)
            .finish_non_exhaustive()
    }
}

impl StreamingChild {
    /// Spawn an interactive child with piped stdin, stdout, and stderr in its own process group.
    ///
    /// # Errors
    /// Returns [`ProcessError`] if the binary is missing or fails to spawn.
    pub fn spawn(spec: &ProcessSpec) -> Result<Self, ProcessError> {
        let permit = spec.use_semaphore.then(|| Semaphore::global().acquire());
        let program = spec.program_display();
        let mut cmd = spec.build_command();
        cmd.stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        let child = cmd.spawn().map_err(|err| {
            if err.kind() == std::io::ErrorKind::NotFound {
                ProcessError::NotFound {
                    program,
                    detail: err.to_string(),
                }
            } else {
                ProcessError::SpawnFailed {
                    program,
                    detail: err.to_string(),
                }
            }
        })?;
        let pgid = child.id();
        Ok(Self {
            child,
            pgid,
            reaped: false,
            _permit: permit,
        })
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

    /// Take ownership of the child's stderr pipe.
    pub fn take_stderr(&mut self) -> Option<ChildStderr> {
        self.child.stderr.take()
    }

    /// Poll whether the child has exited without blocking.
    ///
    /// # Errors
    /// Returns an I/O error if querying child status fails.
    pub fn try_wait(&mut self) -> std::io::Result<Option<ExitStatus>> {
        let res = self.child.try_wait()?;
        if res.is_some() {
            self.reaped = true;
        }
        Ok(res)
    }

    /// Wait for the child to exit.
    ///
    /// # Errors
    /// Returns an I/O error if waiting fails.
    pub fn wait(&mut self) -> std::io::Result<ExitStatus> {
        let status = self.child.wait()?;
        self.reaped = true;
        Ok(status)
    }

    /// Terminate the entire process group and reap the child process.
    pub fn kill_and_reap(&mut self) {
        if !self.reaped {
            kill_process_group(self.pgid);
            let _ = self.child.kill();
            let _ = self.child.wait();
            self.reaped = true;
        }
    }
}

impl Drop for StreamingChild {
    fn drop(&mut self) {
        self.kill_and_reap();
    }
}

/// Locate a repository-relative resource without baking `CARGO_MANIFEST_DIR` into production
/// binaries.
///
/// Search order:
/// 1. Explicit `override_env` environment variable (when set and pointing to an existing path).
/// 2. `KAYO_REPO_ROOT` / `KAYO_HOME` joined with `rel_path`.
/// 3. Walking ancestors of `std::env::current_dir()` joined with `rel_path`.
/// 4. Walking ancestors of `std::env::current_exe()` joined with `rel_path`.
#[must_use]
pub fn find_repo_resource(override_env: Option<&str>, rel_path: &str) -> Option<PathBuf> {
    if let Some(var) = override_env
        && let Ok(raw) = std::env::var(var)
    {
        let p = PathBuf::from(raw);
        if p.exists() {
            return Some(p);
        }
    }
    for root_var in ["KAYO_REPO_ROOT", "KAYO_HOME"] {
        if let Ok(root) = std::env::var(root_var) {
            let cand = PathBuf::from(root).join(rel_path);
            if cand.exists() {
                return Some(cand);
            }
        }
    }
    if let Ok(cwd) = std::env::current_dir()
        && let Some(found) = walk_ancestors_for(&cwd, rel_path)
    {
        return Some(found);
    }
    if let Ok(exe) = std::env::current_exe()
        && let Some(dir) = exe.parent()
        && let Some(found) = walk_ancestors_for(dir, rel_path)
    {
        return Some(found);
    }
    None
}

fn walk_ancestors_for(start: &Path, rel_path: &str) -> Option<PathBuf> {
    for ancestor in start.ancestors() {
        let direct = ancestor.join(rel_path);
        if direct.exists() {
            return Some(direct);
        }
        // Also support running from the parent workspace directory (`matching-logic/` containing `kayo/`).
        let nested = ancestor.join("kayo").join(rel_path);
        if nested.exists() {
            return Some(nested);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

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
}
