//! Tiered pure-hook tape recording, streaming BLAKE3 tape digests, and Ackermann congruence
//! checking.
//!
//! A pure hook is a function of its arguments, so two calls with equal `(fn_id, args_hash)` must
//! return equal `ret_hash` (Ackermann's functional-consistency axiom).
//! A [`HookTapeRecorder`] records one [`TapeEntry`] per pure hook call under a [`TapeMode`] tier:
//!
//! | Mode | Driver | Retained entries | Stream digest | Online congruence check |
//! |---|---|---|---|---|
//! | [`TapeMode::Untaped`] | `kayo run` | none | no | no |
//! | [`TapeMode::RingStream`] | `kayo test` | last `capacity` | yes | no |
//! | [`TapeMode::DedupTable`] | `kayo refine` | first entry per `(fn_id, args_hash)` | yes | yes |
//! | [`TapeMode::FullCassette`] | `kayo sign-off` | all, in call order | yes | no |
//!
//! Every taped mode folds the same [`TapeEntry::to_le_bytes`] stream into one BLAKE3 hasher, so
//! the [`HookTapeRecorder::stream_digest`] of a call sequence is identical across taped modes.

use std::collections::hash_map::Entry;
use std::collections::{HashMap, VecDeque};
use std::fmt;
use std::sync::{Mutex, OnceLock, PoisonError};

use serde::{Deserialize, Serialize};
use thiserror::Error;

use crate::guest::{ComponentVal, canonicalize_nan32, canonicalize_nan64};
use crate::{HookError, HookPurity};

/// BLAKE3 derive-key context of the streaming tape digest (`ArtifactKind` 20, format 1).
pub const TAPE_STREAM_CONTEXT: &str = "kayo/v2/HookTape/1";
/// BLAKE3 derive-key context of [`hash_args`].
pub const TAPE_ARGS_CONTEXT: &str = "kayo/v2/HookTape/1/args";
/// BLAKE3 derive-key context of [`hash_ret`].
pub const TAPE_RET_CONTEXT: &str = "kayo/v2/HookTape/1/ret";
/// BLAKE3 derive-key context of [`hash_component_args`].
pub const TAPE_COMPONENT_ARGS_CONTEXT: &str = "kayo/v2/HookTape/1/component-args";
/// BLAKE3 derive-key context of [`hash_component_ret`].
pub const TAPE_COMPONENT_RET_CONTEXT: &str = "kayo/v2/HookTape/1/component-ret";
/// Default ring buffer capacity of [`TapeMode::RingStream`] under `kayo test`.
pub const DEFAULT_RING_CAPACITY: usize = 65_536;
/// Magic prefix of the deterministic tape encoding.
pub const TAPE_MAGIC: [u8; 8] = *b"KAYOTAPE";
/// Format version of the deterministic tape encoding.
pub const TAPE_FORMAT_VERSION: u16 = 1;
/// Byte length of the deterministic tape header preceding the entries.
pub const TAPE_HEADER_LEN: usize = 8 + 2 + 1 + 8 + 8 + 32 + 8;

/// Recording tier of a [`HookTapeRecorder`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum TapeMode {
    /// Records nothing (`kayo run`).
    #[default]
    Untaped,
    /// Streams every entry into the BLAKE3 digest and retains the last `capacity` entries
    /// (`kayo test`).
    RingStream {
        /// Maximum number of retained entries.
        capacity: usize,
    },
    /// Streams every entry into the BLAKE3 digest and retains the first entry of each
    /// `(fn_id, args_hash)` key, rejecting any later entry with a different `ret_hash`
    /// (`kayo refine`).
    DedupTable,
    /// Streams every entry into the BLAKE3 digest and retains all entries in call order
    /// (`kayo sign-off`).
    FullCassette,
}

impl TapeMode {
    /// [`TapeMode::RingStream`] with [`DEFAULT_RING_CAPACITY`].
    pub const RING_STREAM_DEFAULT: Self = Self::RingStream {
        capacity: DEFAULT_RING_CAPACITY,
    };

    /// Returns whether this mode records anything.
    #[must_use]
    pub const fn is_taped(self) -> bool {
        !matches!(self, Self::Untaped)
    }

    /// Returns the stable encoding tag of this mode.
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Untaped => 0,
            Self::RingStream { .. } => 1,
            Self::DedupTable => 2,
            Self::FullCassette => 3,
        }
    }
}

/// Encoded byte length of one [`TapeEntry`].
pub const TAPE_ENTRY_LEN: usize = 4 + 32 + 32 + 8;

/// One recorded pure hook call.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct TapeEntry {
    /// Hook function identifier within its runtime.
    pub fn_id: u32,
    /// [`hash_args`] of the canonical argument encoding.
    pub args_hash: [u8; 32],
    /// [`hash_ret`] of the canonical result encoding.
    pub ret_hash: [u8; 32],
    /// Fuel consumed by the call.
    pub fuel_used: u64,
}

impl TapeEntry {
    /// Returns the deterministic little-endian encoding `fn_id || args_hash || ret_hash || fuel_used`.
    #[must_use]
    pub fn to_le_bytes(&self) -> [u8; TAPE_ENTRY_LEN] {
        let mut out = [0_u8; TAPE_ENTRY_LEN];
        out[..4].copy_from_slice(&self.fn_id.to_le_bytes());
        out[4..36].copy_from_slice(&self.args_hash);
        out[36..68].copy_from_slice(&self.ret_hash);
        out[68..].copy_from_slice(&self.fuel_used.to_le_bytes());
        out
    }

    /// Decodes the encoding produced by [`TapeEntry::to_le_bytes`].
    #[must_use]
    pub fn from_le_bytes(bytes: &[u8; TAPE_ENTRY_LEN]) -> Self {
        let mut fn_id = [0; 4];
        let mut args_hash = [0; 32];
        let mut ret_hash = [0; 32];
        let mut fuel_used = [0; 8];
        fn_id.copy_from_slice(&bytes[..4]);
        args_hash.copy_from_slice(&bytes[4..36]);
        ret_hash.copy_from_slice(&bytes[36..68]);
        fuel_used.copy_from_slice(&bytes[68..]);
        Self {
            fn_id: u32::from_le_bytes(fn_id),
            args_hash,
            ret_hash,
            fuel_used: u64::from_le_bytes(fuel_used),
        }
    }

    const fn key(&self) -> (u32, [u8; 32]) {
        (self.fn_id, self.args_hash)
    }
}

fn split_array<const N: usize>(bytes: &[u8]) -> Result<([u8; N], &[u8]), TapeDecodeError> {
    bytes
        .split_first_chunk::<N>()
        .map(|(head, rest)| (*head, rest))
        .ok_or(TapeDecodeError::Malformed("truncated header"))
}

fn context_hasher(cell: &'static OnceLock<blake3::Hasher>, context: &str) -> blake3::Hasher {
    cell.get_or_init(|| blake3::Hasher::new_derive_key(context))
        .clone()
}

fn stream_hasher() -> blake3::Hasher {
    static CELL: OnceLock<blake3::Hasher> = OnceLock::new();
    context_hasher(&CELL, TAPE_STREAM_CONTEXT)
}

/// Returns the domain-separated BLAKE3 hash of a canonical hook argument encoding.
#[must_use]
pub fn hash_args(canonical_args: &[u8]) -> [u8; 32] {
    static CELL: OnceLock<blake3::Hasher> = OnceLock::new();
    *context_hasher(&CELL, TAPE_ARGS_CONTEXT)
        .update(canonical_args)
        .finalize()
        .as_bytes()
}

/// Returns the domain-separated BLAKE3 hash of a canonical hook result encoding.
#[must_use]
pub fn hash_ret(canonical_ret: &[u8]) -> [u8; 32] {
    static CELL: OnceLock<blake3::Hasher> = OnceLock::new();
    *context_hasher(&CELL, TAPE_RET_CONTEXT)
        .update(canonical_ret)
        .finalize()
        .as_bytes()
}

/// Appends the canonical tape encoding of `value` to `out`.
///
/// The encoding is a tag byte followed by little-endian scalars or `u64`-length-prefixed
/// sequences; `f32`/`f64` NaNs are canonicalized so congruent calls share one key.
pub fn encode_component_val(value: &ComponentVal, out: &mut Vec<u8>) {
    fn seq(out: &mut Vec<u8>, len: usize) {
        out.extend_from_slice(&(len as u64).to_le_bytes());
    }
    fn text(out: &mut Vec<u8>, s: &str) {
        seq(out, s.len());
        out.extend_from_slice(s.as_bytes());
    }
    match value {
        ComponentVal::Unit => out.push(0),
        ComponentVal::Bool(b) => out.extend_from_slice(&[1, u8::from(*b)]),
        ComponentVal::U8(v) => out.extend_from_slice(&[2, *v]),
        ComponentVal::U16(v) => {
            out.push(3);
            out.extend_from_slice(&v.to_le_bytes());
        }
        ComponentVal::U32(v) => {
            out.push(4);
            out.extend_from_slice(&v.to_le_bytes());
        }
        ComponentVal::U64(v) => {
            out.push(5);
            out.extend_from_slice(&v.to_le_bytes());
        }
        ComponentVal::S64(v) => {
            out.push(6);
            out.extend_from_slice(&v.to_le_bytes());
        }
        ComponentVal::U256(limbs) => {
            out.push(7);
            for limb in limbs {
                out.extend_from_slice(&limb.to_le_bytes());
            }
        }
        ComponentVal::String(s) => {
            out.push(8);
            text(out, s);
        }
        ComponentVal::Bytes(bytes) => {
            out.push(9);
            seq(out, bytes.len());
            out.extend_from_slice(bytes);
        }
        ComponentVal::List(items) | ComponentVal::Tuple(items) => {
            out.push(if matches!(value, ComponentVal::List(_)) {
                10
            } else {
                13
            });
            seq(out, items.len());
            for item in items {
                encode_component_val(item, out);
            }
        }
        ComponentVal::Option(None) => out.extend_from_slice(&[11, 0]),
        ComponentVal::Option(Some(inner)) => {
            out.extend_from_slice(&[11, 1]);
            encode_component_val(inner, out);
        }
        ComponentVal::Result(result) => {
            let (flag, inner) = match result {
                Ok(inner) => (0, inner),
                Err(inner) => (1, inner),
            };
            out.extend_from_slice(&[12, flag]);
            encode_component_val(inner, out);
        }
        ComponentVal::Record(fields) => {
            out.push(14);
            seq(out, fields.len());
            for (name, field) in fields {
                text(out, name);
                encode_component_val(field, out);
            }
        }
        ComponentVal::Variant(case, payload) => {
            out.push(15);
            text(out, case);
            match payload {
                None => out.push(0),
                Some(inner) => {
                    out.push(1);
                    encode_component_val(inner, out);
                }
            }
        }
        ComponentVal::Enum(case) => {
            out.push(16);
            text(out, case);
        }
        ComponentVal::F32(bits) => {
            out.push(17);
            out.extend_from_slice(&canonicalize_nan32(*bits).to_le_bytes());
        }
        ComponentVal::F64(bits) => {
            out.push(18);
            out.extend_from_slice(&canonicalize_nan64(*bits).to_le_bytes());
        }
    }
}

/// Returns the hash of the canonical encoding of a component argument list, domain-separated
/// from the Core ABI [`hash_args`].
///
/// The hash covers `args` as given. Callers taping a call must first convert the arguments to
/// the export's WIT parameter types, as `WasmComponentDispatcher::invoke_typed` does, so that
/// equal guest inputs share one hash.
#[must_use]
pub fn hash_component_args(args: &[ComponentVal]) -> [u8; 32] {
    static CELL: OnceLock<blake3::Hasher> = OnceLock::new();
    let mut buf = Vec::new();
    buf.extend_from_slice(&(args.len() as u64).to_le_bytes());
    for arg in args {
        encode_component_val(arg, &mut buf);
    }
    *context_hasher(&CELL, TAPE_COMPONENT_ARGS_CONTEXT)
        .update(&buf)
        .finalize()
        .as_bytes()
}

/// Returns the hash of the canonical encoding of a component result, domain-separated from the
/// Core ABI [`hash_ret`].
#[must_use]
pub fn hash_component_ret(ret: &ComponentVal) -> [u8; 32] {
    static CELL: OnceLock<blake3::Hasher> = OnceLock::new();
    let mut buf = Vec::new();
    encode_component_val(ret, &mut buf);
    *context_hasher(&CELL, TAPE_COMPONENT_RET_CONTEXT)
        .update(&buf)
        .finalize()
        .as_bytes()
}

/// Two pure hook calls with equal `(fn_id, args_hash)` returned different results.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct AckermannViolation {
    /// Hook function identifier.
    pub fn_id: u32,
    /// Shared argument hash.
    pub args_hash: [u8; 32],
    /// Result hash of the first call.
    pub first_ret_hash: [u8; 32],
    /// Result hash of the conflicting call.
    pub conflicting_ret_hash: [u8; 32],
    /// Call index of the first call.
    pub first_index: usize,
    /// Call index of the conflicting call.
    pub conflicting_index: usize,
}

impl fmt::Display for AckermannViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "hook fn {} is not congruent: call {} returned {} but call {} returned {} for arguments {}",
            self.fn_id,
            self.conflicting_index,
            hex(&self.conflicting_ret_hash),
            self.first_index,
            hex(&self.first_ret_hash),
            hex(&self.args_hash),
        )
    }
}

impl std::error::Error for AckermannViolation {}

fn hex(bytes: &[u8; 32]) -> String {
    use std::fmt::Write as _;
    bytes.iter().fold(String::with_capacity(64), |mut out, b| {
        let _ = write!(out, "{b:02x}");
        out
    })
}

/// Checks the Ackermann congruence of a recorded tape slice; indices are slice positions.
///
/// # Errors
///
/// Returns the first [`AckermannViolation`] in slice order.
pub fn verify_ackermann_congruence(entries: &[TapeEntry]) -> Result<(), AckermannViolation> {
    let mut seen: HashMap<(u32, [u8; 32]), ([u8; 32], usize)> =
        HashMap::with_capacity(entries.len());
    for (index, entry) in entries.iter().enumerate() {
        match seen.entry(entry.key()) {
            Entry::Vacant(slot) => {
                slot.insert((entry.ret_hash, index));
            }
            Entry::Occupied(slot) => {
                let &(first_ret_hash, first_index) = slot.get();
                if first_ret_hash != entry.ret_hash {
                    return Err(AckermannViolation {
                        fn_id: entry.fn_id,
                        args_hash: entry.args_hash,
                        first_ret_hash,
                        conflicting_ret_hash: entry.ret_hash,
                        first_index,
                        conflicting_index: index,
                    });
                }
            }
        }
    }
    Ok(())
}

#[derive(Clone, Debug)]
enum TapeStore {
    Untaped,
    Ring {
        capacity: usize,
        buffer: VecDeque<TapeEntry>,
    },
    Dedup {
        index: HashMap<(u32, [u8; 32]), (usize, usize)>,
        unique: Vec<TapeEntry>,
    },
    Full(Vec<TapeEntry>),
}

/// Tiered recorder of pure hook calls; see the [module documentation](self).
#[derive(Clone, Debug)]
pub struct HookTapeRecorder {
    mode: TapeMode,
    store: TapeStore,
    hasher: blake3::Hasher,
    total_calls: u64,
}

impl Default for HookTapeRecorder {
    fn default() -> Self {
        Self::new(TapeMode::Untaped)
    }
}

impl HookTapeRecorder {
    /// Creates an empty recorder for `mode`.
    #[must_use]
    pub fn new(mode: TapeMode) -> Self {
        let store = match mode {
            TapeMode::Untaped => TapeStore::Untaped,
            TapeMode::RingStream { capacity } => TapeStore::Ring {
                capacity,
                buffer: VecDeque::new(),
            },
            TapeMode::DedupTable => TapeStore::Dedup {
                index: HashMap::new(),
                unique: Vec::new(),
            },
            TapeMode::FullCassette => TapeStore::Full(Vec::new()),
        };
        Self {
            mode,
            store,
            hasher: stream_hasher(),
            total_calls: 0,
        }
    }

    /// Returns the recording mode.
    #[must_use]
    pub const fn mode(&self) -> TapeMode {
        self.mode
    }

    /// Records one pure hook call.
    ///
    /// [`TapeMode::Untaped`] ignores the entry. A rejected entry leaves the recorder unchanged.
    ///
    /// # Errors
    ///
    /// In [`TapeMode::DedupTable`], returns an [`AckermannViolation`] when an earlier call with
    /// the same `(fn_id, args_hash)` returned a different `ret_hash`.
    pub fn record(&mut self, entry: TapeEntry) -> Result<(), AckermannViolation> {
        let call_index = usize::try_from(self.total_calls).unwrap_or(usize::MAX);
        match &mut self.store {
            TapeStore::Untaped => return Ok(()),
            TapeStore::Ring { capacity, buffer } => {
                if *capacity > 0 {
                    if buffer.len() >= *capacity {
                        buffer.pop_front();
                    }
                    buffer.push_back(entry);
                }
            }
            TapeStore::Dedup { index, unique } => match index.entry(entry.key()) {
                Entry::Vacant(slot) => {
                    slot.insert((unique.len(), call_index));
                    unique.push(entry);
                }
                Entry::Occupied(slot) => {
                    let &(position, first_index) = slot.get();
                    let first_ret_hash = unique.get(position).map_or([0; 32], |e| e.ret_hash);
                    if first_ret_hash != entry.ret_hash {
                        return Err(AckermannViolation {
                            fn_id: entry.fn_id,
                            args_hash: entry.args_hash,
                            first_ret_hash,
                            conflicting_ret_hash: entry.ret_hash,
                            first_index,
                            conflicting_index: call_index,
                        });
                    }
                }
            },
            TapeStore::Full(entries) => entries.push(entry),
        }
        self.hasher.update(&entry.to_le_bytes());
        self.total_calls += 1;
        Ok(())
    }

    /// Returns the number of recorded calls (always `0` when [`TapeMode::Untaped`]).
    #[must_use]
    pub const fn total_calls(&self) -> u64 {
        self.total_calls
    }

    /// Returns the streaming BLAKE3 digest of every recorded entry in call order.
    #[must_use]
    pub fn stream_digest(&self) -> [u8; 32] {
        *self.hasher.finalize().as_bytes()
    }

    /// Returns the retained entries: the ring contents oldest first, the first entry per key in
    /// first-call order, or the full cassette in call order.
    #[must_use]
    pub fn entries(&self) -> Vec<TapeEntry> {
        self.retained().copied().collect()
    }

    fn retained(&self) -> RetainedIter<'_> {
        match &self.store {
            TapeStore::Untaped => RetainedIter::Slice([].iter()),
            TapeStore::Ring { buffer, .. } => RetainedIter::Ring(buffer.iter()),
            TapeStore::Dedup { unique, .. } => RetainedIter::Slice(unique.iter()),
            TapeStore::Full(entries) => RetainedIter::Slice(entries.iter()),
        }
    }

    fn retained_len(&self) -> usize {
        match &self.store {
            TapeStore::Untaped => 0,
            TapeStore::Ring { buffer, .. } => buffer.len(),
            TapeStore::Dedup { unique, .. } => unique.len(),
            TapeStore::Full(entries) => entries.len(),
        }
    }

    /// Returns the deterministic binary encoding of this recorder (see
    /// [`TapeSnapshot::encode_deterministic`]).
    #[must_use]
    pub fn encode_deterministic(&self) -> Vec<u8> {
        encode_tape(
            self.mode,
            self.total_calls,
            &self.stream_digest(),
            self.retained_len(),
            self.retained(),
        )
    }

    /// Returns an owned snapshot of this recorder.
    #[must_use]
    pub fn snapshot(&self) -> TapeSnapshot {
        TapeSnapshot {
            mode: self.mode,
            total_calls: self.total_calls,
            stream_digest: self.stream_digest(),
            entries: self.entries(),
        }
    }

    /// Returns a snapshot of this recorder and resets it to an empty recorder of the same mode.
    #[must_use]
    pub fn take_snapshot(&mut self) -> TapeSnapshot {
        let snapshot = TapeSnapshot {
            mode: self.mode,
            total_calls: self.total_calls,
            stream_digest: self.stream_digest(),
            entries: Vec::new(),
        };
        let previous = std::mem::replace(self, Self::new(self.mode));
        let entries = match previous.store {
            TapeStore::Untaped => Vec::new(),
            TapeStore::Ring { buffer, .. } => buffer.into(),
            TapeStore::Dedup { unique, .. } => unique,
            TapeStore::Full(entries) => entries,
        };
        TapeSnapshot {
            entries,
            ..snapshot
        }
    }
}

enum RetainedIter<'a> {
    Slice(std::slice::Iter<'a, TapeEntry>),
    Ring(std::collections::vec_deque::Iter<'a, TapeEntry>),
}

impl<'a> Iterator for RetainedIter<'a> {
    type Item = &'a TapeEntry;

    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::Slice(iter) => iter.next(),
            Self::Ring(iter) => iter.next(),
        }
    }
}

fn encode_tape<'a>(
    mode: TapeMode,
    total_calls: u64,
    stream_digest: &[u8; 32],
    entry_count: usize,
    entries: impl Iterator<Item = &'a TapeEntry>,
) -> Vec<u8> {
    let mut out = Vec::with_capacity(TAPE_HEADER_LEN + entry_count * TAPE_ENTRY_LEN);
    out.extend_from_slice(&TAPE_MAGIC);
    out.extend_from_slice(&TAPE_FORMAT_VERSION.to_le_bytes());
    out.push(mode.tag());
    let capacity = match mode {
        TapeMode::RingStream { capacity } => capacity as u64,
        _ => 0,
    };
    out.extend_from_slice(&capacity.to_le_bytes());
    out.extend_from_slice(&total_calls.to_le_bytes());
    out.extend_from_slice(stream_digest);
    out.extend_from_slice(&(entry_count as u64).to_le_bytes());
    for entry in entries {
        out.extend_from_slice(&entry.to_le_bytes());
    }
    out
}

/// Error decoding a deterministic tape encoding.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum TapeDecodeError {
    /// The encoding is truncated, has trailing bytes, or has a bad magic, version, or mode tag.
    #[error("malformed hook tape encoding: {0}")]
    Malformed(&'static str),
    /// The retained entries contradict the header.
    #[error("inconsistent hook tape: {0}")]
    Inconsistent(&'static str),
    /// Entries covering every recorded call do not reproduce the stream digest.
    #[error("hook tape stream digest mismatch")]
    DigestMismatch,
    /// The retained entries violate Ackermann congruence.
    #[error(transparent)]
    Ackermann(#[from] AckermannViolation),
}

#[derive(Deserialize)]
struct TapeSnapshotWire {
    mode: TapeMode,
    total_calls: u64,
    stream_digest: [u8; 32],
    entries: Vec<TapeEntry>,
}

impl TryFrom<TapeSnapshotWire> for TapeSnapshot {
    type Error = TapeDecodeError;

    fn try_from(wire: TapeSnapshotWire) -> Result<Self, Self::Error> {
        let snapshot = Self {
            mode: wire.mode,
            total_calls: wire.total_calls,
            stream_digest: wire.stream_digest,
            entries: wire.entries,
        };
        snapshot.validate()?;
        Ok(snapshot)
    }
}

/// Owned, serializable state of a [`HookTapeRecorder`].
///
/// Deserialization applies [`TapeSnapshot::validate`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "TapeSnapshotWire")]
pub struct TapeSnapshot {
    /// Recording mode.
    pub mode: TapeMode,
    /// Number of recorded calls.
    pub total_calls: u64,
    /// Streaming BLAKE3 digest of every recorded entry.
    pub stream_digest: [u8; 32],
    /// Retained entries (see [`HookTapeRecorder::entries`]).
    pub entries: Vec<TapeEntry>,
}

impl TapeSnapshot {
    /// Returns the deterministic little-endian encoding, ready for compression and CAS storage:
    /// `magic[8] || version:u16 || mode_tag:u8 || ring_capacity:u64 || total_calls:u64 ||
    /// stream_digest[32] || entry_count:u64 || entries[entry_count; 76]`.
    #[must_use]
    pub fn encode_deterministic(&self) -> Vec<u8> {
        encode_tape(
            self.mode,
            self.total_calls,
            &self.stream_digest,
            self.entries.len(),
            self.entries.iter(),
        )
    }

    /// Decodes and validates [`TapeSnapshot::encode_deterministic`] output.
    ///
    /// # Errors
    ///
    /// Returns [`TapeDecodeError`] when the encoding is malformed, its entries contradict the
    /// header, entries covering every call do not reproduce the stream digest, or the entries
    /// violate Ackermann congruence.
    pub fn decode_deterministic(bytes: &[u8]) -> Result<Self, TapeDecodeError> {
        let (magic, rest) = split_array::<8>(bytes)?;
        let (version, rest) = split_array::<2>(rest)?;
        let ([tag], rest) = split_array::<1>(rest)?;
        let (capacity, rest) = split_array::<8>(rest)?;
        let (total_calls, rest) = split_array::<8>(rest)?;
        let (stream_digest, rest) = split_array::<32>(rest)?;
        let (entry_count, body) = split_array::<8>(rest)?;
        if magic != TAPE_MAGIC {
            return Err(TapeDecodeError::Malformed("bad magic"));
        }
        if u16::from_le_bytes(version) != TAPE_FORMAT_VERSION {
            return Err(TapeDecodeError::Malformed("unsupported version"));
        }
        let capacity = u64::from_le_bytes(capacity);
        let mode = match tag {
            0 => TapeMode::Untaped,
            1 => TapeMode::RingStream {
                capacity: usize::try_from(capacity)
                    .map_err(|_| TapeDecodeError::Malformed("ring capacity overflows usize"))?,
            },
            2 => TapeMode::DedupTable,
            3 => TapeMode::FullCassette,
            _ => return Err(TapeDecodeError::Malformed("unknown mode tag")),
        };
        if tag != 1 && capacity != 0 {
            return Err(TapeDecodeError::Malformed(
                "non-zero capacity outside ring mode",
            ));
        }
        let total_calls = u64::from_le_bytes(total_calls);
        let entry_count = u64::from_le_bytes(entry_count);
        if (body.len() as u64) != entry_count.saturating_mul(TAPE_ENTRY_LEN as u64) {
            return Err(TapeDecodeError::Malformed("entry section length mismatch"));
        }
        let (chunks, _) = body.as_chunks::<TAPE_ENTRY_LEN>();
        let entries: Vec<TapeEntry> = chunks.iter().map(TapeEntry::from_le_bytes).collect();
        let snapshot = Self {
            mode,
            total_calls,
            stream_digest,
            entries,
        };
        snapshot.validate()?;
        Ok(snapshot)
    }

    /// Checks the structural invariants of the snapshot for its mode, the Ackermann congruence
    /// of its retained entries, and, when they cover every call, its stream digest.
    ///
    /// The digest of a ring or dedup snapshot that dropped entries cannot be recomputed and is
    /// not checked.
    ///
    /// # Errors
    ///
    /// Returns [`TapeDecodeError`] describing the first violated invariant.
    pub fn validate(&self) -> Result<(), TapeDecodeError> {
        let retained = self.entries.len() as u64;
        if retained > self.total_calls {
            return Err(TapeDecodeError::Inconsistent("more entries than calls"));
        }
        match self.mode {
            TapeMode::Untaped => {
                if self.total_calls != 0 || self.stream_digest != empty_stream_digest() {
                    return Err(TapeDecodeError::Inconsistent(
                        "untaped snapshot recorded calls",
                    ));
                }
            }
            TapeMode::RingStream { capacity } => {
                if retained != self.total_calls.min(capacity as u64) {
                    return Err(TapeDecodeError::Inconsistent("ring length mismatch"));
                }
            }
            TapeMode::DedupTable => {
                let mut keys = std::collections::HashSet::with_capacity(self.entries.len());
                if !self.entries.iter().all(|entry| keys.insert(entry.key())) {
                    return Err(TapeDecodeError::Inconsistent("duplicate dedup key"));
                }
                if self.total_calls > 0 && self.entries.is_empty() {
                    return Err(TapeDecodeError::Inconsistent("empty dedup table"));
                }
            }
            TapeMode::FullCassette => {
                if retained != self.total_calls {
                    return Err(TapeDecodeError::Inconsistent("cassette length mismatch"));
                }
            }
        }
        if retained == self.total_calls && self.recompute_stream_digest() != self.stream_digest {
            return Err(TapeDecodeError::DigestMismatch);
        }
        verify_ackermann_congruence(&self.entries)?;
        Ok(())
    }

    /// Recomputes the streaming BLAKE3 digest over the retained entries.
    #[must_use]
    pub fn recompute_stream_digest(&self) -> [u8; 32] {
        let mut hasher = stream_hasher();
        for entry in &self.entries {
            hasher.update(&entry.to_le_bytes());
        }
        *hasher.finalize().as_bytes()
    }
}

/// Returns the stream digest of a recorder that has recorded no calls.
#[must_use]
pub fn empty_stream_digest() -> [u8; 32] {
    *stream_hasher().finalize().as_bytes()
}

/// Thread-safe [`HookTapeRecorder`] slot owned by a hook dispatcher.
///
/// [`TapeMode::Untaped`] holds no recorder, so [`SharedHookTape::is_recording`] is a single
/// branch and callers skip hashing entirely.
#[derive(Debug, Default)]
pub struct SharedHookTape {
    recorder: Option<Box<Mutex<HookTapeRecorder>>>,
}

impl SharedHookTape {
    /// Creates a slot recording under `mode`.
    #[must_use]
    pub fn new(mode: TapeMode) -> Self {
        Self {
            recorder: mode
                .is_taped()
                .then(|| Box::new(Mutex::new(HookTapeRecorder::new(mode)))),
        }
    }

    /// Returns whether calls are being recorded.
    #[must_use]
    pub const fn is_recording(&self) -> bool {
        self.recorder.is_some()
    }

    fn with_recorder<T>(&self, f: impl FnOnce(&mut HookTapeRecorder) -> T) -> Option<T> {
        self.recorder
            .as_ref()
            .map(|cell| f(&mut cell.lock().unwrap_or_else(PoisonError::into_inner)))
    }

    /// Returns the recording mode.
    #[must_use]
    pub fn mode(&self) -> TapeMode {
        self.with_recorder(|r| r.mode()).unwrap_or_default()
    }

    /// Records one hook call when `purity` is [`HookPurity::Pure`]; impure calls are not taped.
    ///
    /// # Errors
    ///
    /// Returns [`HookError::AckermannViolation`] when [`HookTapeRecorder::record`] rejects the entry.
    pub fn record(&self, purity: HookPurity, entry: TapeEntry) -> Result<(), HookError> {
        if purity != HookPurity::Pure {
            return Ok(());
        }
        self.with_recorder(|r| r.record(entry))
            .unwrap_or(Ok(()))
            .map_err(|violation| HookError::AckermannViolation(Box::new(violation)))
    }

    /// Returns the stream digest, or `None` when untaped.
    #[must_use]
    pub fn digest(&self) -> Option<[u8; 32]> {
        self.with_recorder(|r| r.stream_digest())
    }

    /// Returns a snapshot, or `None` when untaped.
    #[must_use]
    pub fn snapshot(&self) -> Option<TapeSnapshot> {
        self.with_recorder(|r| r.snapshot())
    }

    /// Returns a snapshot and resets the recorder, or `None` when untaped.
    #[must_use]
    pub fn take_snapshot(&self) -> Option<TapeSnapshot> {
        self.with_recorder(HookTapeRecorder::take_snapshot)
    }
}

#[cfg(test)]
mod tests {
    use std::time::{Duration, Instant};

    use super::{
        AckermannViolation, HookTapeRecorder, SharedHookTape, TAPE_ENTRY_LEN, TapeDecodeError,
        TapeEntry, TapeMode, TapeSnapshot, empty_stream_digest, hash_args, hash_component_args,
        hash_ret, verify_ackermann_congruence,
    };
    use crate::guest::ComponentVal;
    use crate::{HookError, HookPurity};

    fn square_entry(fn_id: u32, x: u64) -> TapeEntry {
        TapeEntry {
            fn_id,
            args_hash: hash_args(&x.to_le_bytes()),
            ret_hash: hash_ret(&x.wrapping_mul(x).to_le_bytes()),
            fuel_used: 10 + x % 7,
        }
    }

    fn workload(len: u64, distinct: u64) -> Vec<TapeEntry> {
        (0..len)
            .map(|i| square_entry(u32::try_from(i % 3).expect("small"), i % distinct))
            .collect()
    }

    fn record_all(mode: TapeMode, entries: &[TapeEntry]) -> HookTapeRecorder {
        let mut recorder = HookTapeRecorder::new(mode);
        for entry in entries {
            recorder.record(*entry).expect("congruent workload");
        }
        recorder
    }

    #[test]
    fn entry_encoding_round_trips_little_endian() {
        let entry = TapeEntry {
            fn_id: 0x0102_0304,
            args_hash: [0xAA; 32],
            ret_hash: [0xBB; 32],
            fuel_used: 0x0A0B_0C0D_0E0F_1011,
        };
        let bytes = entry.to_le_bytes();
        assert_eq!(bytes.len(), TAPE_ENTRY_LEN);
        assert_eq!(&bytes[..4], &[0x04, 0x03, 0x02, 0x01]);
        assert_eq!(&bytes[68..], &0x0A0B_0C0D_0E0F_1011_u64.to_le_bytes());
        assert_eq!(TapeEntry::from_le_bytes(&bytes), entry);
    }

    #[test]
    fn args_and_ret_hashes_are_domain_separated() {
        assert_ne!(hash_args(b"x"), hash_ret(b"x"));
        assert_eq!(hash_args(b"x"), hash_args(b"x"));
        assert_ne!(hash_args(b"x"), *blake3::hash(b"x").as_bytes());
        assert_eq!(
            hash_component_args(&[ComponentVal::F32(0x7fc0_0001)]),
            hash_component_args(&[ComponentVal::F32(0xffc0_0000)]),
        );
        let mut core = 1_u64.to_le_bytes().to_vec();
        super::encode_component_val(&ComponentVal::Bool(true), &mut core);
        assert_ne!(hash_component_args(&[ComponentVal::Bool(true)]), hash_args(&core));
        assert_ne!(super::hash_component_ret(&ComponentVal::Bool(true)), hash_ret(&core[8..]));
        assert_ne!(
            hash_component_args(&[ComponentVal::List(vec![])]),
            hash_component_args(&[ComponentVal::Tuple(vec![])]),
        );
    }

    #[test]
    fn untaped_mode_is_a_no_op() {
        let mut recorder = HookTapeRecorder::new(TapeMode::Untaped);
        for entry in workload(100, 10) {
            recorder.record(entry).expect("untaped never rejects");
        }
        recorder
            .record(TapeEntry {
                ret_hash: [0xFF; 32],
                ..square_entry(0, 0)
            })
            .expect("untaped never checks congruence");
        assert_eq!(recorder.total_calls(), 0);
        assert!(recorder.entries().is_empty());
        assert_eq!(recorder.stream_digest(), empty_stream_digest());
        let shared = SharedHookTape::new(TapeMode::Untaped);
        assert!(!shared.is_recording());
        assert_eq!(shared.digest(), None);
        assert_eq!(shared.take_snapshot(), None);
    }

    #[test]
    fn taped_modes_share_one_stream_digest() {
        let entries = workload(1_000, 50);
        let ring = record_all(TapeMode::RingStream { capacity: 64 }, &entries);
        let dedup = record_all(TapeMode::DedupTable, &entries);
        let full = record_all(TapeMode::FullCassette, &entries);

        let mut expected = blake3::Hasher::new_derive_key(super::TAPE_STREAM_CONTEXT);
        for entry in &entries {
            expected.update(&entry.to_le_bytes());
        }
        let expected = *expected.finalize().as_bytes();
        for recorder in [&ring, &dedup, &full] {
            assert_eq!(recorder.total_calls(), 1_000);
            assert_eq!(recorder.stream_digest(), expected);
        }
        assert_ne!(expected, empty_stream_digest());

        assert_eq!(ring.entries(), entries[1_000 - 64..].to_vec());
        assert_eq!(full.entries(), entries);
        let unique = dedup.entries();
        assert_eq!(unique.len(), 150);
        assert_eq!(unique[..3], entries[..3]);
        assert_eq!(full.snapshot().recompute_stream_digest(), expected);

        let reordered: Vec<TapeEntry> = entries.iter().rev().copied().collect();
        assert_ne!(
            record_all(TapeMode::FullCassette, &reordered).stream_digest(),
            expected,
            "stream digest is order-sensitive"
        );
    }

    #[test]
    fn ring_capacity_zero_streams_without_retaining() {
        let recorder = record_all(TapeMode::RingStream { capacity: 0 }, &workload(10, 10));
        assert_eq!(recorder.total_calls(), 10);
        assert!(recorder.entries().is_empty());
        assert_eq!(
            TapeMode::RING_STREAM_DEFAULT,
            TapeMode::RingStream { capacity: 65_536 }
        );
    }

    #[test]
    fn deterministic_encoding_round_trips_every_mode() {
        let entries = workload(500, 40);
        for mode in [
            TapeMode::Untaped,
            TapeMode::RingStream { capacity: 100 },
            TapeMode::DedupTable,
            TapeMode::FullCassette,
        ] {
            let recorder = record_all(mode, &entries);
            let encoded = recorder.encode_deterministic();
            let snapshot = recorder.snapshot();
            assert_eq!(encoded, snapshot.encode_deterministic());
            assert_eq!(encoded, record_all(mode, &entries).encode_deterministic());
            let decoded = TapeSnapshot::decode_deterministic(&encoded).expect("valid tape");
            assert_eq!(decoded, snapshot);
        }
    }

    #[test]
    fn decoding_rejects_tampered_cassettes() {
        let recorder = record_all(TapeMode::FullCassette, &workload(20, 5));
        let encoded = recorder.encode_deterministic();
        assert!(matches!(
            TapeSnapshot::decode_deterministic(&encoded[..encoded.len() - 1]),
            Err(TapeDecodeError::Malformed(_))
        ));
        let mut tampered = encoded.clone();
        let last = tampered.len() - 1;
        tampered[last] ^= 1;
        assert_eq!(
            TapeSnapshot::decode_deterministic(&tampered),
            Err(TapeDecodeError::DigestMismatch)
        );
        let mut bad_magic = encoded;
        bad_magic[0] = b'X';
        assert_eq!(
            TapeSnapshot::decode_deterministic(&bad_magic),
            Err(TapeDecodeError::Malformed("bad magic"))
        );
    }

    #[test]
    fn covering_ring_and_dedup_snapshots_are_rechecked() {
        let entries = workload(20, 20);
        let modes = [TapeMode::RingStream { capacity: 64 }, TapeMode::DedupTable];
        for mode in modes {
            let honest = record_all(mode, &entries).snapshot();
            assert_eq!(honest.entries.len(), 20);
            let mut entry_forged = honest.clone();
            entry_forged.entries[3].ret_hash = [7; 32];
            let mut digest_forged = honest.clone();
            digest_forged.stream_digest[0] ^= 1;
            for forged in [entry_forged, digest_forged] {
                assert_eq!(
                    TapeSnapshot::decode_deterministic(&forged.encode_deterministic()),
                    Err(TapeDecodeError::DigestMismatch),
                    "{mode:?}"
                );
            }
            let mut empty = HookTapeRecorder::new(mode).snapshot();
            assert_eq!(empty.validate(), Ok(()));
            empty.stream_digest = [1; 32];
            assert_eq!(empty.validate(), Err(TapeDecodeError::DigestMismatch));
        }

        let mut incongruent = entries[..2].to_vec();
        incongruent.push(TapeEntry {
            ret_hash: [9; 32],
            ..entries[0]
        });
        for capacity in [3, 64] {
            let ring = record_all(TapeMode::RingStream { capacity }, &incongruent);
            assert!(matches!(
                TapeSnapshot::decode_deterministic(&ring.encode_deterministic()),
                Err(TapeDecodeError::Ackermann(_))
            ));
        }
    }

    #[test]
    fn truncated_headers_are_malformed_at_every_length() {
        let encoded = record_all(TapeMode::FullCassette, &workload(1, 1)).encode_deterministic();
        for len in 0..encoded.len() {
            assert!(
                matches!(
                    TapeSnapshot::decode_deterministic(&encoded[..len]),
                    Err(TapeDecodeError::Malformed(_))
                ),
                "length {len}"
            );
        }
    }

    #[test]
    fn serde_deserialization_validates_snapshots() {
        let honest = record_all(TapeMode::DedupTable, &workload(20, 20)).snapshot();
        let json = serde_json::to_string(&honest).expect("encode");
        assert_eq!(
            serde_json::from_str::<TapeSnapshot>(&json).expect("decode"),
            honest
        );
        let mut digest_forged = honest.clone();
        digest_forged.stream_digest[0] ^= 1;
        let mut count_forged = honest;
        count_forged.total_calls = 1;
        for (forged, message) in [
            (digest_forged, "digest mismatch"),
            (count_forged, "more entries than calls"),
        ] {
            let json = serde_json::to_string(&forged).expect("encode");
            let err = serde_json::from_str::<TapeSnapshot>(&json).expect_err("forged");
            assert!(err.to_string().contains(message), "{err}");
        }
    }

    #[test]
    fn take_snapshot_drains_and_keeps_mode() {
        let entries = workload(30, 30);
        let mut recorder = record_all(TapeMode::FullCassette, &entries);
        let digest = recorder.stream_digest();
        let snapshot = recorder.take_snapshot();
        assert_eq!(snapshot.entries, entries);
        assert_eq!(snapshot.stream_digest, digest);
        assert_eq!(snapshot.total_calls, 30);
        assert_eq!(recorder.mode(), TapeMode::FullCassette);
        assert_eq!(recorder.total_calls(), 0);
        assert_eq!(recorder.stream_digest(), empty_stream_digest());
    }

    #[test]
    fn hundred_thousand_entry_tape_is_congruent_and_fast() {
        const CALLS: u64 = 100_000;
        let entries = workload(CALLS, 4_096);

        let started = Instant::now();
        let recorder = record_all(TapeMode::FullCassette, &entries);
        let record_elapsed = started.elapsed();
        assert_eq!(recorder.total_calls(), CALLS);

        let tape = recorder.entries();
        let started = Instant::now();
        verify_ackermann_congruence(&tape).expect("0 violations");
        let verify_elapsed = started.elapsed();

        let started = Instant::now();
        let dedup = record_all(TapeMode::DedupTable, &entries);
        let dedup_elapsed = started.elapsed();
        assert_eq!(dedup.entries().len(), 3 * 4_096);
        assert_eq!(dedup.stream_digest(), recorder.stream_digest());

        eprintln!(
            "100K tape: record {record_elapsed:?}, offline verify {verify_elapsed:?}, dedup {dedup_elapsed:?}"
        );
        let budget = Duration::from_secs(2);
        assert!(record_elapsed < budget, "record took {record_elapsed:?}");
        assert!(verify_elapsed < budget, "verify took {verify_elapsed:?}");
        assert!(dedup_elapsed < budget, "dedup took {dedup_elapsed:?}");
    }

    #[test]
    fn injected_nondeterminism_is_caught_online_and_offline() {
        let mut entries = workload(10_000, 100);
        let original = entries[7_777];
        let first_index = entries
            .iter()
            .position(|e| e.key() == original.key())
            .expect("key recurs");
        assert!(first_index < 7_777);
        entries[7_777].ret_hash = hash_ret(b"nondeterministic");

        let expected = AckermannViolation {
            fn_id: original.fn_id,
            args_hash: original.args_hash,
            first_ret_hash: original.ret_hash,
            conflicting_ret_hash: entries[7_777].ret_hash,
            first_index,
            conflicting_index: 7_777,
        };

        assert_eq!(verify_ackermann_congruence(&entries), Err(expected));

        let mut online = HookTapeRecorder::new(TapeMode::DedupTable);
        let mut caught = None;
        for (index, entry) in entries.iter().enumerate() {
            if let Err(violation) = online.record(*entry) {
                caught = Some((index, violation));
                break;
            }
        }
        assert_eq!(caught, Some((7_777, expected)));
        assert_eq!(
            online.total_calls(),
            7_777,
            "rejected entry is not recorded"
        );
        assert!(expected.to_string().contains("not congruent"));

        let full = record_all(TapeMode::FullCassette, &entries);
        assert_eq!(
            TapeSnapshot::decode_deterministic(&full.encode_deterministic()),
            Err(TapeDecodeError::Ackermann(expected))
        );

        let shared = SharedHookTape::new(TapeMode::DedupTable);
        shared
            .record(HookPurity::Pure, original)
            .expect("first call");
        shared
            .record(HookPurity::Impure, entries[7_777])
            .expect("impure calls are not taped");
        assert!(matches!(
            shared.record(HookPurity::Pure, entries[7_777]),
            Err(HookError::AckermannViolation(v)) if v.conflicting_index == 1 && v.first_index == 0
        ));
        assert_eq!(shared.snapshot().map(|s| s.total_calls), Some(1));
    }
}
