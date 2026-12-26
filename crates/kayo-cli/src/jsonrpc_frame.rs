#![forbid(unsafe_code)]
//! Bounded Content-Length (and MCP dual NDJSON/Content-Length) JSON-RPC wire framing shared by
//! `kayo lsp`, `kayo mcp`, and `kayo dap`.

use std::io::{self, BufRead};

use kayo_process::{BoundedLineOutcome, read_bounded_line};
use serde_json::Value;

use crate::CliError;

/// Maximum number of header lines accepted before the empty header-terminator line.
pub const MAX_HEADER_LINES: usize = 64;

/// Maximum byte length of a single JSON-RPC framing header line (8 KiB).
pub const MAX_HEADER_LINE_BYTES: usize = 8 * 1024;

/// Result of attempting to read one JSON-RPC message frame.
pub enum FrameReadOutcome {
    /// Clean end-of-stream before any header or body bytes of a new frame.
    Eof,
    /// Decoded JSON message body.
    Message(Value),
    /// End-of-stream arrived mid-body after a valid `Content-Length` header.
    TruncatedBody,
    /// Well-framed body (or NDJSON line) that failed JSON parsing.
    ParseError(String),
    /// Header line or `Content-Length` exceeded its configured byte limit.
    Oversized(String),
    /// Malformed or excessive framing headers (for example too many headers or missing length).
    InvalidFrame(String),
}

enum HeaderLine {
    ContentLength(usize),
    Oversized(usize),
    Other,
    Invalid,
}

fn parse_header_line(line: &str, max_frame_bytes: usize) -> HeaderLine {
    let Some((name, val)) = line.split_once(':') else {
        return HeaderLine::Invalid;
    };
    if name.trim().eq_ignore_ascii_case("content-length") {
        match val.trim().parse::<usize>() {
            Ok(len) if len <= max_frame_bytes => HeaderLine::ContentLength(len),
            Ok(len) => HeaderLine::Oversized(len),
            Err(_) => HeaderLine::Invalid,
        }
    } else {
        HeaderLine::Other
    }
}

fn read_body<R: BufRead>(reader: &mut R, len: usize) -> Result<FrameReadOutcome, CliError> {
    let mut buf = vec![0u8; len];
    if let Err(err) = reader.read_exact(&mut buf) {
        if err.kind() == io::ErrorKind::UnexpectedEof {
            return Ok(FrameReadOutcome::TruncatedBody);
        }
        return Err(CliError::Io(err));
    }
    Ok(match serde_json::from_slice::<Value>(&buf) {
        Ok(val) => FrameReadOutcome::Message(val),
        Err(err) => FrameReadOutcome::ParseError(err.to_string()),
    })
}

/// Reads a single `Content-Length`-framed JSON-RPC message (LSP / DAP).
pub fn read_content_length_frame<R: BufRead>(
    reader: &mut R,
    protocol: &str,
    max_frame_bytes: usize,
) -> Result<FrameReadOutcome, CliError> {
    let mut content_length: Option<usize> = None;
    let mut header_bytes = Vec::new();
    let mut header_count: usize = 0;

    loop {
        match read_bounded_line(reader, &mut header_bytes, MAX_HEADER_LINE_BYTES)? {
            BoundedLineOutcome::Eof => {
                return Ok(if header_count > 0 {
                    FrameReadOutcome::InvalidFrame(format!("truncated {protocol} headers"))
                } else {
                    FrameReadOutcome::Eof
                });
            }
            BoundedLineOutcome::TooLong => {
                return Ok(FrameReadOutcome::Oversized(format!(
                    "{protocol} header line exceeds maximum {MAX_HEADER_LINE_BYTES} bytes"
                )));
            }
            BoundedLineOutcome::Ok => {}
        }
        let Ok(header) = std::str::from_utf8(&header_bytes) else {
            return Ok(FrameReadOutcome::InvalidFrame(format!(
                "non-UTF-8 {protocol} header"
            )));
        };
        let trimmed = header.trim_end_matches(['\r', '\n']);
        if trimmed.trim().is_empty() {
            break;
        }
        header_count += 1;
        if header_count > MAX_HEADER_LINES {
            return Ok(FrameReadOutcome::InvalidFrame(format!(
                "{protocol} header count exceeds maximum {MAX_HEADER_LINES}"
            )));
        }
        if let Some((name, rest)) = trimmed.split_once(':')
            && name.trim().eq_ignore_ascii_case("content-length")
        {
            match rest.trim().parse::<usize>() {
                Ok(len) if len <= max_frame_bytes => content_length = Some(len),
                Ok(len) => {
                    return Ok(FrameReadOutcome::Oversized(format!(
                        "Content-Length {len} exceeds maximum {max_frame_bytes} bytes"
                    )));
                }
                Err(_) => {
                    return Ok(FrameReadOutcome::InvalidFrame(
                        "invalid Content-Length header".to_owned(),
                    ));
                }
            }
        }
    }

    let Some(len) = content_length else {
        return Ok(if header_count > 0 {
            FrameReadOutcome::InvalidFrame("missing Content-Length header".to_owned())
        } else {
            FrameReadOutcome::Eof
        });
    };
    read_body(reader, len)
}

/// Reads a single MCP JSON-RPC message encoded either as newline-delimited JSON or with
/// `Content-Length` headers.
pub fn read_mcp_frame<R: BufRead>(
    reader: &mut R,
    max_frame_bytes: usize,
) -> Result<FrameReadOutcome, CliError> {
    let mut line_bytes = Vec::new();
    let (line, first_len) = loop {
        match read_bounded_line(reader, &mut line_bytes, max_frame_bytes)? {
            BoundedLineOutcome::Eof => return Ok(FrameReadOutcome::Eof),
            BoundedLineOutcome::TooLong => {
                return Ok(FrameReadOutcome::Oversized(format!(
                    "MCP line exceeds maximum {max_frame_bytes} bytes"
                )));
            }
            BoundedLineOutcome::Ok => {}
        }
        let Ok(s) = std::str::from_utf8(&line_bytes) else {
            return Ok(FrameReadOutcome::ParseError(
                "non-UTF-8 MCP input".to_owned(),
            ));
        };
        if !s.trim().is_empty() {
            break (s.trim().to_owned(), line_bytes.len());
        }
    };

    if line.starts_with('{') || line.starts_with('[') {
        return Ok(match serde_json::from_str::<Value>(&line) {
            Ok(val) => FrameReadOutcome::Message(val),
            Err(err) => FrameReadOutcome::ParseError(err.to_string()),
        });
    }

    if first_len > MAX_HEADER_LINE_BYTES {
        return Ok(FrameReadOutcome::Oversized(format!(
            "MCP header line exceeds maximum {MAX_HEADER_LINE_BYTES} bytes"
        )));
    }

    let mut header_count: usize = 1;
    let mut content_length = match parse_header_line(&line, max_frame_bytes) {
        HeaderLine::ContentLength(len) => Some(len),
        HeaderLine::Oversized(len) => {
            return Ok(FrameReadOutcome::Oversized(format!(
                "Content-Length {len} exceeds maximum {max_frame_bytes} bytes"
            )));
        }
        HeaderLine::Other => None,
        HeaderLine::Invalid => {
            return Ok(FrameReadOutcome::ParseError(
                "expected JSON object or Content-Length header".to_owned(),
            ));
        }
    };

    loop {
        match read_bounded_line(reader, &mut line_bytes, MAX_HEADER_LINE_BYTES)? {
            BoundedLineOutcome::Eof => return Ok(FrameReadOutcome::Eof),
            BoundedLineOutcome::TooLong => {
                return Ok(FrameReadOutcome::Oversized(format!(
                    "MCP header line exceeds maximum {MAX_HEADER_LINE_BYTES} bytes"
                )));
            }
            BoundedLineOutcome::Ok => {}
        }
        let Ok(s) = std::str::from_utf8(&line_bytes) else {
            return Ok(FrameReadOutcome::ParseError(
                "non-UTF-8 MCP header".to_owned(),
            ));
        };
        let hdr = s.trim();
        if hdr.is_empty() {
            break;
        }
        header_count += 1;
        if header_count > MAX_HEADER_LINES {
            return Ok(FrameReadOutcome::InvalidFrame(format!(
                "MCP header count exceeds maximum {MAX_HEADER_LINES}"
            )));
        }
        match parse_header_line(hdr, max_frame_bytes) {
            HeaderLine::ContentLength(len) => content_length = Some(len),
            HeaderLine::Oversized(len) => {
                return Ok(FrameReadOutcome::Oversized(format!(
                    "Content-Length {len} exceeds maximum {max_frame_bytes} bytes"
                )));
            }
            HeaderLine::Other => {}
            HeaderLine::Invalid => {
                return Ok(FrameReadOutcome::ParseError(
                    "malformed MCP header line".to_owned(),
                ));
            }
        }
    }

    let Some(len) = content_length else {
        return Ok(FrameReadOutcome::ParseError(
            "missing Content-Length header".to_owned(),
        ));
    };
    read_body(reader, len)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    #[test]
    fn content_length_frame_rejects_excessive_header_count() {
        let mut raw = String::new();
        for i in 0..=MAX_HEADER_LINES {
            raw.push_str(&format!("X-Pad-{i}: a\r\n"));
        }
        raw.push_str("Content-Length: 2\r\n\r\n{}");
        let mut cursor = Cursor::new(raw.as_bytes());
        match read_content_length_frame(&mut cursor, "LSP", 1024).expect("read") {
            FrameReadOutcome::InvalidFrame(msg) => {
                assert!(msg.contains("header count exceeds"), "{msg}");
            }
            _ => panic!("expected InvalidFrame for excessive header count"),
        }
    }

    #[test]
    fn content_length_frame_rejects_oversized_header_line() {
        let mut raw = b"X-Pad: ".to_vec();
        raw.extend(std::iter::repeat_n(b'a', MAX_HEADER_LINE_BYTES + 16));
        raw.extend_from_slice(b"\r\n\r\n");
        let mut cursor = Cursor::new(raw);
        match read_content_length_frame(&mut cursor, "LSP", 64 * 1024 * 1024).expect("read") {
            FrameReadOutcome::Oversized(msg) => {
                assert!(msg.contains("header line exceeds"), "{msg}");
            }
            _ => panic!("expected Oversized for oversized header line"),
        }
    }

    #[test]
    fn mcp_frame_rejects_excessive_header_count_and_oversized_header_line() {
        let mut raw = String::new();
        for i in 0..=MAX_HEADER_LINES {
            raw.push_str(&format!("X-Pad-{i}: a\r\n"));
        }
        raw.push_str("Content-Length: 2\r\n\r\n{}");
        let mut cursor = Cursor::new(raw.as_bytes());
        match read_mcp_frame(&mut cursor, 64 * 1024 * 1024).expect("read") {
            FrameReadOutcome::InvalidFrame(msg) => {
                assert!(msg.contains("header count exceeds"), "{msg}");
            }
            _ => panic!("expected InvalidFrame for excessive MCP header count"),
        }

        let mut oversized = b"X-Pad: ".to_vec();
        oversized.extend(std::iter::repeat_n(b'b', MAX_HEADER_LINE_BYTES + 16));
        oversized.extend_from_slice(b"\r\n\r\n");
        let mut cursor = Cursor::new(oversized);
        match read_mcp_frame(&mut cursor, 64 * 1024 * 1024).expect("read") {
            FrameReadOutcome::Oversized(msg) => {
                assert!(msg.contains("header line exceeds"), "{msg}");
            }
            _ => panic!("expected Oversized for oversized MCP header line"),
        }
    }

    #[test]
    fn content_length_and_mcp_frames_decode_valid_messages() {
        let payload = br#"{"jsonrpc":"2.0","id":1}"#;
        let framed = format!("Content-Length: {}\r\n\r\n{}", payload.len(), std::str::from_utf8(payload).unwrap());
        let mut c1 = Cursor::new(framed.as_bytes());
        match read_content_length_frame(&mut c1, "DAP", 1024).expect("read") {
            FrameReadOutcome::Message(v) => assert_eq!(v["id"], 1),
            _ => panic!("expected Message"),
        }
        let mut c2 = Cursor::new(framed.as_bytes());
        match read_mcp_frame(&mut c2, 1024).expect("read") {
            FrameReadOutcome::Message(v) => assert_eq!(v["id"], 1),
            _ => panic!("expected Message"),
        }
        let mut c3 = Cursor::new(&b"{\"jsonrpc\":\"2.0\",\"id\":2}\n"[..]);
        match read_mcp_frame(&mut c3, 1024).expect("read") {
            FrameReadOutcome::Message(v) => assert_eq!(v["id"], 2),
            _ => panic!("expected NDJSON Message"),
        }
    }
}
