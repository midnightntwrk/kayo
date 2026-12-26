//! Persistent worker processes. Each worker evaluates one case at a time, so a crash or timeout
//! belongs to exactly one case.
//!
//! The host sends `[id, call]` and the worker answers `{"id", "body"}`. While a case runs, the
//! worker may send `{"id", "hook": [hook, op, arg...]}` and waits for `["ok", value]` or
//! `["err"]`.

use super::super::compare::{CanonicalOutcome, RefusalPhase};
use super::super::val::EvalFlow;
use super::hooks::{Hooks, Reply as HookReply};
use kayo_process::{BoundedLineOutcome, ProcessSpec, StreamingChild, read_bounded_line};
use serde::de::DeserializeOwned;
use serde_json::{Value, json};
use std::io::{BufReader, Write as _};
use std::path::Path;
use std::process::ChildStdin;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc::{Receiver, RecvTimeoutError, sync_channel};
use std::sync::{Mutex, PoisonError};
use std::time::{Duration, Instant};

/// Wall-clock bound of one case. The call fuel, depth and step limits stop ordinary cases long
/// before it. Host time spent on hook calls does not count; the hook fuel limit bounds it.
const CASE_TIMEOUT: Duration = Duration::from_secs(30);
const MAX_WORKERS: usize = 8;
const MAX_WORKER_LINE_BYTES: usize = 64 * 1024 * 1024;
const WORKER_LINE_CHANNEL_BOUND: usize = 64;
pub(super) const HOOK_UNBOUND: &str = "hook-unbound";

/// Result of one case as answered by a worker.
pub(super) trait Reply: DeserializeOwned + Send {
    /// The result of a case that ended without an answer.
    fn failed(message: String) -> Self;
    /// Replaces a `hook-unbound` refusal by what the host hook call actually did.
    fn settle_hooks(&mut self, hooks: Hooks<'_>, called: bool, failure: Option<EvalFlow>);
}

impl Reply for CanonicalOutcome {
    fn failed(message: String) -> Self {
        Self::Error { message }
    }

    fn settle_hooks(&mut self, hooks: Hooks<'_>, called: bool, failure: Option<EvalFlow>) {
        settle_canonical_hooks(self, hooks, called, failure);
    }
}

#[derive(serde::Deserialize)]
#[serde(bound = "T: DeserializeOwned")]
struct Frame<T> {
    id: Option<u64>,
    body: Option<T>,
    hook: Option<Vec<String>>,
}

enum Failure {
    /// The worker was already gone, so the case never started.
    NotStarted,
    /// The case ended the worker or left it unusable.
    Case(String),
}

pub(super) struct Worker {
    child: StreamingChild,
    stdin: ChildStdin,
    lines: Receiver<Result<String, String>>,
    next_id: u64,
}

impl Worker {
    fn spawn(path: &Path) -> Result<Self, String> {
        Self::start(ProcessSpec::new(path))
    }

    fn start(spec: ProcessSpec) -> Result<Self, String> {
        // An idle worker must not hold a global subprocess permit; `MAX_WORKERS` bounds the pool.
        let spec = spec.without_concurrency_limit();
        let mut child = StreamingChild::spawn(&spec).map_err(|e| e.to_string())?;
        let stdin = child.take_stdin().ok_or("native worker has no stdin")?;
        let stdout = child.take_stdout().ok_or("native worker has no stdout")?;
        let (send, lines) = sync_channel(WORKER_LINE_CHANNEL_BOUND);
        std::thread::Builder::new()
            .name(format!("kayo-native-{}", child.id()))
            .spawn(move || {
                let mut reader = BufReader::new(stdout);
                let mut buf = Vec::new();
                loop {
                    match read_bounded_line(&mut reader, &mut buf, MAX_WORKER_LINE_BYTES) {
                        Ok(BoundedLineOutcome::Ok) if buf.ends_with(b"\n") => {
                            let msg = String::from_utf8(std::mem::take(&mut buf))
                                .map_err(|e| format!("native worker non-UTF-8 output: {e}"));
                            if send.send(msg).is_err() {
                                break;
                            }
                        }
                        Ok(BoundedLineOutcome::TooLong) => {
                            let _ = send.send(Err(format!(
                                "native worker output line exceeded {MAX_WORKER_LINE_BYTES} bytes"
                            )));
                            break;
                        }
                        _ => break,
                    }
                }
            })
            .map_err(|e| e.to_string())?;
        Ok(Self {
            child,
            stdin,
            lines,
            next_id: 0,
        })
    }

    #[cfg(test)]
    pub(super) fn id(&self) -> u32 {
        self.child.id()
    }

    fn send(&mut self, frame: &Value) -> std::io::Result<()> {
        let mut line = serde_json::to_vec(frame)?;
        line.push(b'\n');
        self.stdin.write_all(&line)
    }

    fn crashed(&mut self) -> Failure {
        let status = self
            .child
            .wait()
            .map_or_else(|e| e.to_string(), |status| status.to_string());
        let stderr = self.child.stderr_tail();
        Failure::Case(format!(
            "native worker crashed ({status}): {}",
            stderr.trim()
        ))
    }

    /// Evaluates one case. After a [`Failure`] the worker must be dropped, which kills it.
    fn evaluate<T: Reply>(
        &mut self,
        call: &Value,
        hooks: Option<Hooks<'_>>,
        timeout: Duration,
    ) -> Result<T, Failure> {
        let answer = |request: &[String]| hooks.map_or(HookReply::Unbound, |h| h.answer(request));
        let (mut body, called_hook, hook_failure) = self.exchange::<T>(call, answer, timeout)?;
        if let Some(hooks) = hooks {
            body.settle_hooks(hooks, called_hook, hook_failure);
        }
        Ok(body)
    }

    /// Sends one case and answers its hook calls with `answer`. Returns the body, whether the
    /// case called a hook, and the last hook failure.
    ///
    /// `timeout` bounds the time spent waiting for the worker, without the time in `answer`.
    fn exchange<T: Reply>(
        &mut self,
        call: &Value,
        answer: impl Fn(&[String]) -> HookReply,
        timeout: Duration,
    ) -> Result<(T, bool, Option<EvalFlow>), Failure> {
        let id = self.next_id;
        self.next_id += 1;
        self.send(&json!([id.to_string(), call]))
            .map_err(|_| Failure::NotStarted)?;
        let start = Instant::now();
        let mut in_hooks = Duration::ZERO;
        let mut called_hook = false;
        let mut hook_failure = None;
        loop {
            let line = match self
                .lines
                .recv_timeout((timeout + in_hooks).saturating_sub(start.elapsed()))
            {
                Ok(Ok(line)) => line,
                Ok(Err(msg)) => return Err(Failure::Case(msg)),
                Err(RecvTimeoutError::Timeout) => {
                    return Err(Failure::Case(format!(
                        "native worker timed out after {timeout:?}"
                    )));
                }
                Err(RecvTimeoutError::Disconnected) => return Err(self.crashed()),
            };
            let frame: Frame<T> = serde_json::from_str(&line)
                .map_err(|e| Failure::Case(format!("native worker output: {e}")))?;
            if frame.id != Some(id) {
                return Err(Failure::Case(format!(
                    "native worker answered case {:?} instead of {id}",
                    frame.id
                )));
            }
            match (frame.body, frame.hook) {
                (Some(body), None) => return Ok((body, called_hook, hook_failure)),
                (None, Some(request)) => {
                    called_hook = true;
                    let asked = Instant::now();
                    let answered = answer(&request);
                    in_hooks += asked.elapsed();
                    let reply = match answered {
                        HookReply::Value(value) => json!(["ok", value]),
                        HookReply::Unbound => json!(["err"]),
                        HookReply::Failed(flow) => {
                            hook_failure = Some(flow);
                            json!(["err"])
                        }
                    };
                    if self.send(&reply).is_err() {
                        return Err(self.crashed());
                    }
                }
                _ => {
                    return Err(Failure::Case(
                        "native worker sent neither a body nor a hook call".to_owned(),
                    ));
                }
            }
        }
    }
}

/// Replaces the worker's `hook-unbound` refusal by what the hook call actually did.
pub(super) fn settle_canonical_hooks(
    outcome: &mut CanonicalOutcome,
    hooks: Hooks<'_>,
    called: bool,
    failure: Option<EvalFlow>,
) {
    if !matches!(outcome, CanonicalOutcome::Refused { code, .. } if code == HOOK_UNBOUND) {
        return;
    }
    match failure {
        Some(EvalFlow::Refused(code)) => {
            *outcome = CanonicalOutcome::Refused {
                code,
                phase: RefusalPhase::Runtime,
            };
        }
        Some(EvalFlow::Incomplete(reason)) => *outcome = CanonicalOutcome::Incomplete { reason },
        Some(_) => {
            *outcome = CanonicalOutcome::Error {
                message: "hook call returned control flow instead of a value".to_owned(),
            };
        }
        None if !called && !hooks.runtimes.is_empty() => {
            *outcome = CanonicalOutcome::Error {
                message: "hook operation has a type native code cannot send to the host".to_owned(),
            };
        }
        None => {}
    }
}

/// Workers of one compiled runner, kept alive between batches.
pub(super) struct Pool {
    timeout: Duration,
    idle: Mutex<Vec<Worker>>,
}

impl Default for Pool {
    fn default() -> Self {
        Self::with_timeout(CASE_TIMEOUT)
    }
}

impl Pool {
    pub(super) const fn with_timeout(timeout: Duration) -> Self {
        Self {
            timeout,
            idle: Mutex::new(Vec::new()),
        }
    }

    #[cfg(test)]
    pub(super) fn idle_ids(&self) -> Vec<u32> {
        let idle = self.idle.lock().unwrap_or_else(PoisonError::into_inner);
        idle.iter().map(Worker::id).collect()
    }

    fn take(&self) -> Option<Worker> {
        self.idle
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .pop()
    }

    /// Evaluates `calls` on the runner at `path`, returning one result per call in order.
    ///
    /// # Errors
    /// Returns a diagnostic only when a worker cannot be started. A failing case is reported in
    /// its own result.
    pub(super) fn run<T: Reply>(
        &self,
        path: &Path,
        calls: &[Value],
        hooks: Option<Hooks<'_>>,
    ) -> Result<Vec<T>, String> {
        let workers = std::thread::available_parallelism()
            .map_or(1, usize::from)
            .min(MAX_WORKERS)
            .min(calls.len());
        let next = AtomicUsize::new(0);
        let drain = || {
            let mut done = Vec::new();
            let mut worker = self.take();
            loop {
                let index = next.fetch_add(1, Ordering::Relaxed);
                let Some(call) = calls.get(index) else {
                    break;
                };
                let result = self
                    .evaluate(&mut worker, path, call, hooks)
                    .inspect_err(|_| next.store(calls.len(), Ordering::Relaxed))?;
                done.push((index, result));
            }
            if let Some(worker) = worker {
                self.idle
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner)
                    .push(worker);
            }
            Ok::<_, String>(done)
        };
        let mut rows = std::thread::scope(|scope| {
            let handles: Vec<_> = (0..workers).map(|_| scope.spawn(drain)).collect();
            let mut rows = Vec::with_capacity(calls.len());
            for handle in handles {
                let done = handle
                    .join()
                    .map_err(|_| "native host thread panicked".to_owned())??;
                rows.extend(done);
            }
            Ok::<_, String>(rows)
        })?;
        rows.sort_unstable_by_key(|(index, _)| *index);
        Ok(rows.into_iter().map(|(_, row)| row).collect())
    }

    fn evaluate<T: Reply>(
        &self,
        slot: &mut Option<Worker>,
        path: &Path,
        call: &Value,
        hooks: Option<Hooks<'_>>,
    ) -> Result<T, String> {
        loop {
            let reused = slot.is_some();
            let mut worker = match slot.take() {
                Some(worker) => worker,
                None => Worker::spawn(path)?,
            };
            match worker.evaluate(call, hooks, self.timeout) {
                Ok(result) => {
                    *slot = Some(worker);
                    return Ok(result);
                }
                Err(Failure::NotStarted) if reused => {}
                Err(Failure::NotStarted) => {
                    return Ok(T::failed("native worker exited before the case".to_owned()));
                }
                Err(Failure::Case(message)) => return Ok(T::failed(message)),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TIMEOUT: Duration = Duration::from_secs(2);

    fn worker(script: &str) -> Worker {
        Worker::start(ProcessSpec::new("sh").args(["-c", script])).expect("sh")
    }

    fn message(result: Result<(CanonicalOutcome, bool, Option<EvalFlow>), Failure>) -> String {
        match result {
            Err(Failure::Case(message)) => message,
            Err(Failure::NotStarted) => "not started".to_owned(),
            Ok((outcome, ..)) => format!("{outcome:?}"),
        }
    }

    #[test]
    fn host_hook_time_is_not_charged_to_the_worker() {
        let body = json!({"id": 0, "body": CanonicalOutcome::Finished { value: "int(1)".into() }});
        let mut worker = worker(&format!(
            r#"read -r call; echo '{{"id":0,"hook":["H","op"]}}'; read -r reply; echo '{body}'"#
        ));
        let slow = |_: &[String]| {
            std::thread::sleep(TIMEOUT + Duration::from_millis(500));
            HookReply::Value("1".to_owned())
        };
        let result = worker.exchange(&json!([]), slow, TIMEOUT);
        assert!(
            matches!(&result, Ok((CanonicalOutcome::Finished { value }, true, None)) if value == "int(1)"),
            "{}",
            message(result)
        );
    }

    #[test]
    fn worker_time_after_a_hook_is_still_bounded() {
        let mut worker = worker(
            r#"read -r call; echo '{"id":0,"hook":["H","op"]}'; read -r reply; exec sleep 60"#,
        );
        let result = worker.exchange(&json!([]), |_| HookReply::Unbound, TIMEOUT);
        let message = message(result);
        assert!(message.contains("timed out"), "{message}");
    }
}
