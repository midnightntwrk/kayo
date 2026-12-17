//! Uniform `kayo-adapter/1` JSONL framing protocol and safe process-group lifecycle guard.

use std::collections::BTreeMap;
use std::io::{BufRead, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, ExitStatus};

use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};

use crate::model::{CaseId, CheckError, ProjectedValue, ProjectionKind};

/// Wire protocol version identifier for uniform one-shot and persistent JSONL adapters.
pub const PROTOCOL_VERSION: &str = "kayo-adapter/1";

/// Common trait implemented by `kayo-adapter/1` JSONL request and response frames.
pub trait AdapterFrame: Serialize + DeserializeOwned {
    /// Returns the wire protocol version string carried by this frame.
    fn protocol_version(&self) -> &str;
}

/// Single JSONL request frame sent to an adapter over stdin.
///
/// One-shot adapters read one request line, emit one response line, and exit;
/// persistent serve adapters process an unbounded sequence of lines.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AdapterRequest {
    /// Wire protocol version; must equal [`PROTOCOL_VERSION`].
    pub protocol: String,
    /// Monotonic request correlation identifier.
    pub id: u64,
    /// Case identifier being evaluated.
    pub case: CaseId,
    /// Input payload (for example canonical KORE text or source program).
    pub input: String,
    /// Optional projection requested from the adapter.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub projection: Option<ProjectionKind>,
    /// Optional deterministic step budget.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_steps: Option<u64>,
    /// Optional deterministic poll budget.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_polls: Option<u64>,
    /// Extensible metadata avoiding breaking protocol version bumps.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub metadata: BTreeMap<String, String>,
}

impl AdapterRequest {
    /// Constructs a new `kayo-adapter/1` request frame.
    #[must_use]
    pub fn new(id: u64, case: CaseId, input: impl Into<String>) -> Self {
        Self {
            protocol: PROTOCOL_VERSION.to_owned(),
            id,
            case,
            input: input.into(),
            projection: None,
            max_steps: None,
            max_polls: None,
            metadata: BTreeMap::new(),
        }
    }
}

impl AdapterFrame for AdapterRequest {
    fn protocol_version(&self) -> &str {
        &self.protocol
    }
}

/// Execution status reported in an [`AdapterResponse`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AdapterStatus {
    /// Adapter completed evaluation normally.
    Ok,
    /// Adapter stopped before completion (for example budget exhaustion).
    Incomplete,
    /// Adapter failed with an execution or protocol error.
    Error,
}

/// Single JSONL response frame emitted by an adapter over stdout.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AdapterResponse {
    /// Wire protocol version; must equal [`PROTOCOL_VERSION`].
    pub protocol: String,
    /// Request correlation identifier matching [`AdapterRequest::id`].
    pub id: u64,
    /// Outcome status of the evaluation.
    pub status: AdapterStatus,
    /// Optional projected value returned by the adapter.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub value: Option<ProjectedValue>,
    /// Optional hex-encoded 64-character `BLAKE3` digest of the raw canonical output.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub output_digest: Option<String>,
    /// Rewrite steps recorded by the adapter.
    #[serde(default)]
    pub steps: u64,
    /// Polls recorded by the adapter.
    #[serde(default)]
    pub polls: u64,
    /// Optional diagnostic message when status is `Incomplete` or `Error`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub message: Option<String>,
    /// Extensible metadata avoiding breaking protocol version bumps.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub metadata: BTreeMap<String, String>,
}

impl AdapterResponse {
    /// Constructs a successful `kayo-adapter/1` response frame.
    #[must_use]
    pub fn ok(id: u64, value: ProjectedValue, steps: u64, polls: u64) -> Self {
        Self {
            protocol: PROTOCOL_VERSION.to_owned(),
            id,
            status: AdapterStatus::Ok,
            value: Some(value),
            output_digest: None,
            steps,
            polls,
            message: None,
            metadata: BTreeMap::new(),
        }
    }

    /// Constructs an incomplete `kayo-adapter/1` response frame.
    #[must_use]
    pub fn incomplete(id: u64, reason: impl Into<String>) -> Self {
        Self {
            protocol: PROTOCOL_VERSION.to_owned(),
            id,
            status: AdapterStatus::Incomplete,
            value: None,
            output_digest: None,
            steps: 0,
            polls: 0,
            message: Some(reason.into()),
            metadata: BTreeMap::new(),
        }
    }

    /// Constructs an error `kayo-adapter/1` response frame.
    #[must_use]
    pub fn error(id: u64, message: impl Into<String>) -> Self {
        Self {
            protocol: PROTOCOL_VERSION.to_owned(),
            id,
            status: AdapterStatus::Error,
            value: None,
            output_digest: None,
            steps: 0,
            polls: 0,
            message: Some(message.into()),
            metadata: BTreeMap::new(),
        }
    }
}

impl AdapterFrame for AdapterResponse {
    fn protocol_version(&self) -> &str {
        &self.protocol
    }
}

/// Encodes a `kayo-adapter/1` frame into a single JSONL line (without trailing newline),
/// validating protocol version and rejecting embedded newlines.
///
/// # Errors
/// Returns [`CheckError::Protocol`] if the protocol version does not match [`PROTOCOL_VERSION`],
/// JSON serialization fails, or the encoded frame contains an unescaped newline.
pub fn encode_line<T: AdapterFrame>(frame: &T) -> Result<String, CheckError> {
    if frame.protocol_version() != PROTOCOL_VERSION {
        return Err(CheckError::Protocol(format!(
            "unsupported adapter protocol version `{}` (expected `{PROTOCOL_VERSION}`)",
            frame.protocol_version()
        )));
    }
    let encoded = serde_json::to_string(frame)
        .map_err(|err| CheckError::Protocol(format!("adapter JSONL encode failed: {err}")))?;
    if encoded.contains('\n') || encoded.contains('\r') {
        return Err(CheckError::Protocol(
            "encoded adapter JSONL frame contains an embedded newline".to_owned(),
        ));
    }
    Ok(encoded)
}

/// Decodes a single `kayo-adapter/1` JSONL line, rejecting embedded newlines and
/// unsupported protocol versions.
///
/// A single trailing `\n` or `\r\n` terminator is tolerated (as produced by `BufRead::read_line`).
///
/// # Errors
/// Returns [`CheckError::Protocol`] if the line is empty, contains embedded newlines,
/// is malformed JSON, or carries a protocol version other than [`PROTOCOL_VERSION`].
pub fn decode_line<T: AdapterFrame>(line: &str) -> Result<T, CheckError> {
    let trimmed = line
        .strip_suffix('\n')
        .map_or(line, |without_lf| without_lf.strip_suffix('\r').unwrap_or(without_lf));
    if trimmed.contains('\n') || trimmed.contains('\r') {
        return Err(CheckError::Protocol(
            "adapter JSONL frame contains embedded newline".to_owned(),
        ));
    }
    if trimmed.trim().is_empty() {
        return Err(CheckError::Protocol("empty adapter JSONL frame".to_owned()));
    }
    let decoded: T = serde_json::from_str(trimmed)
        .map_err(|err| CheckError::Protocol(format!("adapter JSONL decode failed: {err}")))?;
    if decoded.protocol_version() != PROTOCOL_VERSION {
        return Err(CheckError::Protocol(format!(
            "unsupported adapter protocol version `{}` (expected `{PROTOCOL_VERSION}`)",
            decoded.protocol_version()
        )));
    }
    Ok(decoded)
}

/// Encodes and writes one `kayo-adapter/1` frame terminated by `\n`, then flushes `writer`.
///
/// # Errors
/// Returns an error if framing validation fails or writing to `writer` fails.
pub fn write_frame<W: Write, T: AdapterFrame>(
    writer: &mut W,
    frame: &T,
) -> Result<(), CheckError> {
    let line = encode_line(frame)?;
    writer.write_all(line.as_bytes())?;
    writer.write_all(b"\n")?;
    writer.flush()?;
    Ok(())
}

/// Reads and decodes the next `kayo-adapter/1` JSONL frame from `reader`,
/// returning `Ok(None)` cleanly at EOF.
///
/// # Errors
/// Returns an error if reading from `reader` fails or the frame violates `kayo-adapter/1`.
pub fn read_frame<R: BufRead, T: AdapterFrame>(reader: &mut R) -> Result<Option<T>, CheckError> {
    let mut line = String::new();
    let bytes_read = reader.read_line(&mut line)?;
    if bytes_read == 0 {
        return Ok(None);
    }
    decode_line(&line).map(Some)
}

/// Safe RAII guard owning an adapter child process.
///
/// On Unix, the child is spawned into its own process group (`process_group(0)`), and dropping
/// the guard terminates the entire process group and reaps the child without `unsafe` code.
#[derive(Debug)]
pub struct ChildProcessGuard {
    child: Child,
    reaped: bool,
}

impl ChildProcessGuard {
    /// Spawns `command` in its own process group (on Unix) and returns a lifecycle guard.
    ///
    /// # Errors
    /// Returns [`CheckError::Io`] if spawning the child process fails.
    pub fn spawn(command: &mut Command) -> Result<Self, CheckError> {
        #[cfg(unix)]
        {
            use std::os::unix::process::CommandExt as _;
            command.process_group(0);
        }
        let child = command.spawn()?;
        Ok(Self {
            child,
            reaped: false,
        })
    }

    /// Returns the OS process identifier of the child process.
    #[must_use]
    pub fn id(&self) -> u32 {
        self.child.id()
    }

    /// Returns a mutable reference to the underlying [`Child`].
    pub const fn child_mut(&mut self) -> &mut Child {
        &mut self.child
    }

    /// Takes the child's piped standard input handle, if present.
    pub fn take_stdin(&mut self) -> Option<ChildStdin> {
        self.child.stdin.take()
    }

    /// Takes the child's piped standard output handle, if present.
    pub fn take_stdout(&mut self) -> Option<ChildStdout> {
        self.child.stdout.take()
    }

    /// Waits for the child process to exit normally and marks it reaped.
    ///
    /// # Errors
    /// Returns [`CheckError::Io`] if waiting on the child process fails.
    pub fn wait(&mut self) -> Result<ExitStatus, CheckError> {
        let status = self.child.wait()?;
        self.reaped = true;
        Ok(status)
    }

    /// Terminates the child's process group (on Unix) and the child itself, then reaps it.
    pub fn kill_and_wait(&mut self) {
        if self.reaped {
            return;
        }
        #[cfg(unix)]
        {
            use std::process::Stdio;
            let pid = self.child.id();
            let _ = Command::new("kill")
                .args(["-s", "KILL", "--", &format!("-{pid}")])
                .stdin(Stdio::null())
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .status();
        }
        let _ = self.child.kill();
        let _ = self.child.wait();
        self.reaped = true;
    }
}

impl Drop for ChildProcessGuard {
    fn drop(&mut self) {
        self.kill_and_wait();
    }
}

#[cfg(test)]
mod tests {
    use std::io::Cursor;

    use super::{
        AdapterRequest, AdapterResponse, AdapterStatus, PROTOCOL_VERSION, decode_line, encode_line,
        read_frame, write_frame,
    };
    use crate::model::{CaseId, CheckError, ProjectedValue, ProjectionKind};

    #[test]
    fn jsonl_request_and_response_roundtrip() {
        let mut req = AdapterRequest::new(1, CaseId("c001".to_owned()), "Int(42)\nwith-newline");
        req.projection = Some(ProjectionKind::Cell {
            name: "k".to_owned(),
        });
        req.metadata.insert("leg".to_owned(), "llvm".to_owned());

        let encoded_req = encode_line(&req).expect("encode request");
        assert!(!encoded_req.contains('\n'));
        let decoded_req: AdapterRequest = decode_line(&encoded_req).expect("decode request");
        assert_eq!(decoded_req, req);

        let resp = AdapterResponse::ok(1, ProjectedValue::Text("42".to_owned()), 5, 11);
        let encoded_resp = encode_line(&resp).expect("encode response");
        let decoded_resp: AdapterResponse =
            decode_line(&format!("{encoded_resp}\n")).expect("decode response with LF");
        assert_eq!(decoded_resp, resp);
        assert_eq!(decoded_resp.status, AdapterStatus::Ok);
    }

    #[test]
    fn rejects_protocol_version_mismatch_and_embedded_newlines() {
        let mut bad_req = AdapterRequest::new(2, CaseId("c002".to_owned()), "x");
        bad_req.protocol = "kayo-adapter/99".to_owned();

        let encode_err = encode_line(&bad_req).expect_err("wrong version must fail encode");
        assert!(matches!(encode_err, CheckError::Protocol(_)));

        let raw_wrong_version =
            r#"{"protocol":"kayo-adapter/0","id":2,"case":"c002","input":"x"}"#;
        let decode_err = decode_line::<AdapterRequest>(raw_wrong_version)
            .expect_err("wrong version must fail decode");
        assert!(matches!(decode_err, CheckError::Protocol(_)));

        let valid = encode_line(&AdapterRequest::new(3, CaseId("c003".to_owned()), "y"))
            .expect("encode valid");
        let embedded = format!("{valid}\n{valid}");
        let newline_err = decode_line::<AdapterRequest>(&embedded)
            .expect_err("embedded newline must be rejected");
        assert!(matches!(newline_err, CheckError::Protocol(_)));
    }

    #[test]
    fn persistent_serve_stream_reads_n_frames_until_eof() {
        let mut wire = Vec::new();
        let r1 = AdapterResponse::ok(1, ProjectedValue::Bucket("done".to_owned()), 1, 2);
        let r2 = AdapterResponse::incomplete(2, "poll budget exceeded");
        let r3 = AdapterResponse::error(3, "parse error");

        write_frame(&mut wire, &r1).expect("write r1");
        write_frame(&mut wire, &r2).expect("write r2");
        write_frame(&mut wire, &r3).expect("write r3");

        let mut cursor = Cursor::new(wire);
        assert_eq!(
            read_frame::<_, AdapterResponse>(&mut cursor).expect("read r1"),
            Some(r1)
        );
        assert_eq!(
            read_frame::<_, AdapterResponse>(&mut cursor).expect("read r2"),
            Some(r2)
        );
        assert_eq!(
            read_frame::<_, AdapterResponse>(&mut cursor).expect("read r3"),
            Some(r3)
        );
        assert_eq!(
            read_frame::<_, AdapterResponse>(&mut cursor).expect("read eof"),
            None
        );
        assert_eq!(PROTOCOL_VERSION, "kayo-adapter/1");
    }

    #[cfg(unix)]
    #[test]
    fn child_process_guard_spawns_and_cleans_up_on_drop() {
        use std::process::{Command, Stdio};

        use super::ChildProcessGuard;

        let mut cmd = Command::new("sh");
        cmd.args(["-c", "sleep 30"])
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null());
        let guard = ChildProcessGuard::spawn(&mut cmd).expect("spawn sleeper");
        assert!(guard.id() > 0);
        drop(guard);
    }
}
