//! Bounded zstd decoding.

use std::fmt;
use std::io::{self, Read as _};

/// Maximum zstd window log accepted by [`decode_bounded`] (128 MiB of decoder memory).
pub const ZSTD_WINDOW_LOG_MAX: u32 = 27;

/// The decoded output of [`decode_bounded`] would exceed its byte cap.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DecodeTooLarge {
    /// Configured output cap in bytes.
    pub max_bytes: usize,
}

impl fmt::Display for DecodeTooLarge {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "zstd output exceeds the {}-byte cap", self.max_bytes)
    }
}

impl std::error::Error for DecodeTooLarge {}

/// Decodes one or more concatenated zstd frames with the decoder window limited to
/// [`ZSTD_WINDOW_LOG_MAX`] and the output limited to `max_bytes`.
///
/// Decoding stops as soon as the output would exceed `max_bytes`, so a decompression bomb never
/// allocates more than `max_bytes + 1` output bytes.
///
/// # Errors
/// Returns [`io::ErrorKind::InvalidData`] carrying [`DecodeTooLarge`] (see
/// [`decode_too_large`]) when the output exceeds `max_bytes`, or the decoder's error on corrupt
/// input or a frame whose window exceeds the limit.
pub fn decode_bounded(compressed: &[u8], max_bytes: usize) -> io::Result<Vec<u8>> {
    let mut decoder = zstd::stream::read::Decoder::with_buffer(compressed)?;
    decoder.window_log_max(ZSTD_WINDOW_LOG_MAX)?;
    let read_limit = u64::try_from(max_bytes)
        .unwrap_or(u64::MAX)
        .saturating_add(1);
    let mut out = Vec::new();
    decoder.take(read_limit).read_to_end(&mut out)?;
    if out.len() > max_bytes {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            DecodeTooLarge { max_bytes },
        ));
    }
    Ok(out)
}

/// Returns the [`DecodeTooLarge`] carried by an error of [`decode_bounded`], if any.
#[must_use]
pub fn decode_too_large(err: &io::Error) -> Option<&DecodeTooLarge> {
    err.get_ref()?.downcast_ref::<DecodeTooLarge>()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn roundtrips_within_the_cap() {
        let payload = b"kayo".repeat(1000);
        let compressed = zstd::encode_all(payload.as_slice(), 1).expect("encode");
        assert_eq!(
            decode_bounded(&compressed, payload.len()).expect("exact cap"),
            payload
        );
        assert_eq!(
            decode_bounded(&compressed, usize::MAX).expect("unbounded cap"),
            payload
        );
    }

    #[test]
    fn rejects_output_past_the_cap() {
        let bomb = vec![0_u8; 1 << 20];
        let compressed = zstd::encode_all(bomb.as_slice(), 3).expect("encode");
        assert!(compressed.len() < 4096, "highly compressible input");
        let err = decode_bounded(&compressed, (1 << 20) - 1).expect_err("one byte over");
        assert_eq!(err.kind(), io::ErrorKind::InvalidData);
        assert_eq!(
            decode_too_large(&err),
            Some(&DecodeTooLarge {
                max_bytes: (1 << 20) - 1
            })
        );
    }

    #[test]
    fn rejects_corrupt_input() {
        let err = decode_bounded(b"definitely not zstd", 1024).expect_err("corrupt");
        assert!(decode_too_large(&err).is_none());
    }

    /// A frame with no content size, the given window log, and one raw last block `b"A"`.
    fn raw_frame(window_log: u8) -> Vec<u8> {
        let exponent = window_log - 10;
        let mut frame = vec![0x28, 0xB5, 0x2F, 0xFD, 0x00, exponent << 3];
        frame.extend_from_slice(&[0x09, 0x00, 0x00, b'A']);
        frame
    }

    #[test]
    fn rejects_frames_whose_window_exceeds_the_limit() {
        assert_eq!(decode_bounded(&raw_frame(10), 16).expect("small window"), b"A");
        let limit = u8::try_from(ZSTD_WINDOW_LOG_MAX).expect("small");
        assert!(decode_bounded(&raw_frame(limit + 1), 16).is_err());
    }
}
