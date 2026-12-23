# kayo-varint

Standalone, reusable Kayo wire-format specification for canonical unsigned LEB128 (`U64`) varints.

Other specs can `import kayo-varint` (the same cross-package pattern as `kayo-lang -> kayo-regex`) instead of re-implementing binary framing inline.

## Contract

- **Canonical encoding (`varint_encode_u64`):** minimal 1..=10 bytes, 7-bit little-endian groups with high continuation bit `0x80` on non-final bytes.
- **Strict EverParse-style refusal (`varint_decode_prefix`, `varint_decode_exact`):**
  - Overlong encodings (`0x80 0x00`, `0x85 0x00`, 10-byte trailing `0x00`) -> `Err("non-canonical")`
  - Trailing bytes after exact decode (`0x05 0x00`) -> `Err("trailing-bytes")`
  - Empty or unterminated continuation stream -> `Err("truncated")`
  - > 10 bytes or 10th byte `> 0x01` -> `Err("overflow")`
