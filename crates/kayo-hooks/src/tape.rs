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
//!
//! [`TapeMode::FullCassette`] also retains every call as a [`TapeCall`] in a [`HookCassette`]:
//! module digest, op, argument values, and [`CallOutcome`].
//! A [`CallOutcome::Exhausted`] or [`CallOutcome::HostError`] depends on host state, so it is
//! retained in the cassette but has no [`TapeEntry`] and is exempt from the congruence check.
//!
//! # `KAYOTAPE` v2
//!
//! All integers are little-endian; `text` is a `u64` byte length followed by UTF-8.
//!
//! ```text
//! tape    = "KAYOTAPE" version:u16 count:u64 frame[count]
//! frame   = index:u64 len:u64 call[len] digest[32]
//! call    = module_digest[32] op args:u64 value[args] outcome fuel_used:u64
//! op      = 0 entry:u32 | 1 fn_id:u32 (0 | 1 interface:text) name:text
//! outcome = 0 value | 1 text | 2 text | 3 text      (Ok, Trap, Exhausted, HostError)
//! repro   = "KAYOCALL" version:u16 frame
//! ```
//!
//! `value` is [`encode_component_val`], and `digest` covers `index` and `call`.

use std::collections::hash_map::Entry;
use std::collections::{HashMap, VecDeque};
use std::fmt;
use std::sync::{Mutex, OnceLock, PoisonError};

use serde::{Deserialize, Serialize};
use thiserror::Error;

use crate::guest::{ComponentVal, EntryIndex, canonicalize_nan32, canonicalize_nan64};
use crate::{HookError, HookPurity};

/// BLAKE3 derive-key context of the streaming tape digest (`ArtifactKind` 20, format 2).
pub const TAPE_STREAM_CONTEXT: &str = "kayo/v2/HookTape/2";
/// BLAKE3 derive-key context of [`hash_args`].
pub const TAPE_ARGS_CONTEXT: &str = "kayo/v2/HookTape/1/args";
/// BLAKE3 derive-key context of [`hash_ret`].
pub const TAPE_RET_CONTEXT: &str = "kayo/v2/HookTape/1/ret";
/// BLAKE3 derive-key context of [`hash_component_args`].
pub const TAPE_COMPONENT_ARGS_CONTEXT: &str = "kayo/v2/HookTape/1/component-args";
/// BLAKE3 derive-key context of [`hash_component_ret`].
pub const TAPE_COMPONENT_RET_CONTEXT: &str = "kayo/v2/HookTape/1/component-ret";
/// BLAKE3 derive-key context of the [`TapeEntry::ret_hash`] of a [`CallOutcome::Trap`].
pub const TAPE_TRAP_CONTEXT: &str = "kayo/v2/HookTape/1/trap";
/// BLAKE3 derive-key context of the frame digest of `KAYOTAPE` v2.
pub const TAPE_FRAME_CONTEXT: &str = "kayo/v2/HookTape/2/frame";
/// Default ring buffer capacity of [`TapeMode::RingStream`] under `kayo test`.
pub const DEFAULT_RING_CAPACITY: usize = 65_536;
/// Magic prefix of an encoded [`HookCassette`].
pub const TAPE_MAGIC: [u8; 8] = *b"KAYOTAPE";
/// Magic prefix of an encoded [`HookCallRepro`].
pub const CALL_REPRO_MAGIC: [u8; 8] = *b"KAYOCALL";
/// Format version of the [`HookCassette`] and [`HookCallRepro`] encodings.
pub const TAPE_FORMAT_VERSION: u16 = 2;
/// Maximum nesting depth of a decoded [`ComponentVal`].
pub const MAX_VALUE_DEPTH: usize = 64;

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
}

/// Encoded byte length of one [`TapeEntry`].
pub const TAPE_ENTRY_LEN: usize = 4 + 32 + 32;

/// Hash record of one pure hook call with a deterministic outcome.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct TapeEntry {
    /// Hook function identifier within its runtime.
    pub fn_id: u32,
    /// [`hash_args`] of the canonical argument encoding.
    pub args_hash: [u8; 32],
    /// [`hash_ret`] of the canonical result encoding.
    pub ret_hash: [u8; 32],
    /// Fuel consumed by the call (observational metadata; excluded from [`Self::to_le_bytes`] and
    /// the streaming tape digest).
    pub fuel_used: u64,
}

impl TapeEntry {
    /// Returns the deterministic little-endian encoding `fn_id || args_hash || ret_hash`.
    #[must_use]
    pub fn to_le_bytes(&self) -> [u8; TAPE_ENTRY_LEN] {
        let mut out = [0_u8; TAPE_ENTRY_LEN];
        out[..4].copy_from_slice(&self.fn_id.to_le_bytes());
        out[4..36].copy_from_slice(&self.args_hash);
        out[36..68].copy_from_slice(&self.ret_hash);
        out
    }

    const fn key(&self) -> (u32, [u8; 32]) {
        (self.fn_id, self.args_hash)
    }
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
    check_congruence(entries.iter().enumerate().map(|(index, entry)| (index, [0; 32], *entry)))
}

fn check_congruence(
    entries: impl Iterator<Item = (usize, [u8; 32], TapeEntry)>,
) -> Result<(), AckermannViolation> {
    let mut seen = HashMap::with_capacity(entries.size_hint().0);
    for (index, module_digest, entry) in entries {
        match seen.entry((module_digest, entry.key())) {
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
        match &self.store {
            TapeStore::Untaped => Vec::new(),
            TapeStore::Ring { buffer, .. } => buffer.iter().copied().collect(),
            TapeStore::Dedup { unique, .. } => unique.clone(),
            TapeStore::Full(entries) => entries.clone(),
        }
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

/// Error validating a [`TapeSnapshot`] or decoding a [`HookCassette`] or [`HookCallRepro`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum TapeDecodeError {
    /// The encoding is truncated, has trailing bytes, or has a bad magic, version, or tag.
    #[error("malformed hook tape encoding: {0}")]
    Malformed(&'static str),
    /// The retained entries contradict the header.
    #[error("inconsistent hook tape: {0}")]
    Inconsistent(&'static str),
    /// Entries covering every recorded call do not reproduce the stream digest.
    #[error("hook tape stream digest mismatch")]
    DigestMismatch,
    /// A frame has the wrong index or does not reproduce its digest.
    #[error(transparent)]
    Mismatch(#[from] Box<TapeMismatch>),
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
    /// Number of recorded calls with a deterministic outcome.
    pub total_calls: u64,
    /// Streaming BLAKE3 digest of every recorded entry.
    pub stream_digest: [u8; 32],
    /// Retained entries (see [`HookTapeRecorder::entries`]).
    pub entries: Vec<TapeEntry>,
}

impl TapeSnapshot {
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

/// Hook operation named by a [`TapeCall`].
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum HookOp {
    /// Entry of a Core ABI v1 module, called with one [`ComponentVal::Bytes`] request payload.
    CoreEntry(EntryIndex),
    /// Exported WIT function of a component.
    Export {
        /// Position of the export in the component.
        fn_id: u32,
        /// Exporting interface, or `None` for a top-level export.
        interface: Option<String>,
        /// Function name.
        name: String,
    },
}

impl HookOp {
    /// Returns the [`TapeEntry::fn_id`] of this op.
    #[must_use]
    pub const fn fn_id(&self) -> u32 {
        match self {
            Self::CoreEntry(entry) => entry.0,
            Self::Export { fn_id, .. } => *fn_id,
        }
    }

    fn encode(&self, out: &mut Vec<u8>) {
        match self {
            Self::CoreEntry(entry) => {
                out.push(0);
                out.extend_from_slice(&entry.0.to_le_bytes());
            }
            Self::Export {
                fn_id,
                interface,
                name,
            } => {
                out.push(1);
                out.extend_from_slice(&fn_id.to_le_bytes());
                match interface {
                    None => out.push(0),
                    Some(interface) => {
                        out.push(1);
                        encode_text(interface, out);
                    }
                }
                encode_text(name, out);
            }
        }
    }
}

impl fmt::Display for HookOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CoreEntry(entry) => write!(f, "entry {}", entry.0),
            Self::Export {
                interface: Some(interface),
                name,
                ..
            } => write!(f, "{interface}#{name}"),
            Self::Export { name, .. } => f.write_str(name),
        }
    }
}

/// Outcome of one hook call.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CallOutcome {
    /// The guest returned a value.
    Ok(ComponentVal),
    /// The guest trapped or reported an error ([`HookError::GuestTrap`]).
    Trap(String),
    /// Fuel, memory, or pool capacity ran out ([`HookError::GuestResourceExhausted`]).
    Exhausted(String),
    /// The host failed around the call ([`HookError::Host`]).
    HostError(String),
}

impl CallOutcome {
    /// Returns whether equal arguments must reproduce this outcome.
    #[must_use]
    pub const fn is_deterministic(&self) -> bool {
        matches!(self, Self::Ok(_) | Self::Trap(_))
    }

    /// Returns the call result this outcome records.
    ///
    /// # Errors
    ///
    /// Returns the [`HookError`] of a [`Self::Trap`], [`Self::Exhausted`], or [`Self::HostError`].
    pub fn into_result(self) -> Result<ComponentVal, HookError> {
        match self {
            Self::Ok(value) => Ok(value),
            Self::Trap(detail) => Err(HookError::GuestTrap(detail)),
            Self::Exhausted(detail) => Err(HookError::GuestResourceExhausted(detail)),
            Self::HostError(detail) => Err(HookError::Host(detail)),
        }
    }

    fn encode(&self, out: &mut Vec<u8>) {
        let (tag, detail) = match self {
            Self::Ok(value) => {
                out.push(0);
                return encode_component_val(value, out);
            }
            Self::Trap(detail) => (1, detail),
            Self::Exhausted(detail) => (2, detail),
            Self::HostError(detail) => (3, detail),
        };
        out.push(tag);
        encode_text(detail, out);
    }
}

impl From<Result<ComponentVal, HookError>> for CallOutcome {
    fn from(result: Result<ComponentVal, HookError>) -> Self {
        match result {
            Ok(value) => Self::Ok(value),
            Err(HookError::GuestTrap(detail)) => Self::Trap(detail),
            Err(HookError::GuestResourceExhausted(detail)) => Self::Exhausted(detail),
            Err(HookError::Host(detail)) => Self::HostError(detail),
            Err(other) => Self::HostError(other.to_string()),
        }
    }
}

/// One recorded hook call with its full argument and outcome values.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct TapeCall {
    /// [`crate::guest_module_identity`] of the called module.
    pub module_digest: [u8; 32],
    /// Called op.
    pub op: HookOp,
    /// Arguments the guest received.
    pub args: Vec<ComponentVal>,
    /// Outcome of the call.
    pub outcome: CallOutcome,
    /// Fuel consumed by the call; Wasmtime can report less than was spent before a trap.
    pub fuel_used: u64,
}

impl TapeCall {
    /// Returns the hash record of this call, or `None` when its outcome is not deterministic.
    #[must_use]
    pub fn entry(&self) -> Option<TapeEntry> {
        let is_core = matches!(self.op, HookOp::CoreEntry(_));
        let ret_hash = match &self.outcome {
            CallOutcome::Ok(ComponentVal::Bytes(payload)) if is_core => hash_ret(payload),
            CallOutcome::Ok(value) => hash_component_ret(value),
            CallOutcome::Trap(detail) => hash_trap(detail),
            CallOutcome::Exhausted(_) | CallOutcome::HostError(_) => return None,
        };
        let args_hash = match self.args.as_slice() {
            [ComponentVal::Bytes(payload)] if is_core => hash_args(payload),
            args => hash_component_args(args),
        };
        Some(TapeEntry {
            fn_id: self.op.fn_id(),
            args_hash,
            ret_hash,
            fuel_used: self.fuel_used,
        })
    }

    fn encode(&self) -> Vec<u8> {
        let mut out = self.module_digest.to_vec();
        self.op.encode(&mut out);
        out.extend_from_slice(&(self.args.len() as u64).to_le_bytes());
        for arg in &self.args {
            encode_component_val(arg, &mut out);
        }
        self.outcome.encode(&mut out);
        out.extend_from_slice(&self.fuel_used.to_le_bytes());
        out
    }

    fn decode(bytes: &[u8]) -> Result<Self, TapeDecodeError> {
        let mut reader = Reader { rest: bytes };
        let call = Self {
            module_digest: reader.array()?,
            op: reader.op()?,
            args: reader.values(0)?,
            outcome: reader.outcome()?,
            fuel_used: reader.u64()?,
        };
        reader.finish()?;
        Ok(call)
    }
}

fn hash_trap(detail: &str) -> [u8; 32] {
    static CELL: OnceLock<blake3::Hasher> = OnceLock::new();
    *context_hasher(&CELL, TAPE_TRAP_CONTEXT)
        .update(detail.as_bytes())
        .finalize()
        .as_bytes()
}

fn frame_digest(index: u64, call: &[u8]) -> [u8; 32] {
    static CELL: OnceLock<blake3::Hasher> = OnceLock::new();
    *context_hasher(&CELL, TAPE_FRAME_CONTEXT)
        .update(&index.to_le_bytes())
        .update(call)
        .finalize()
        .as_bytes()
}

fn encode_text(text: &str, out: &mut Vec<u8>) {
    out.extend_from_slice(&(text.len() as u64).to_le_bytes());
    out.extend_from_slice(text.as_bytes());
}

fn encode_frame(index: usize, call: &TapeCall, out: &mut Vec<u8>) {
    let index = index as u64;
    let body = call.encode();
    out.extend_from_slice(&index.to_le_bytes());
    out.extend_from_slice(&(body.len() as u64).to_le_bytes());
    out.extend_from_slice(&body);
    out.extend_from_slice(&frame_digest(index, &body));
}

struct Reader<'a> {
    rest: &'a [u8],
}

impl<'a> Reader<'a> {
    fn open(bytes: &'a [u8], magic: [u8; 8]) -> Result<Self, TapeDecodeError> {
        let mut reader = Self { rest: bytes };
        if reader.array()? != magic {
            return Err(TapeDecodeError::Malformed("bad magic"));
        }
        if u16::from_le_bytes(reader.array()?) != TAPE_FORMAT_VERSION {
            return Err(TapeDecodeError::Malformed("unsupported version"));
        }
        Ok(reader)
    }

    const fn finish(&self) -> Result<(), TapeDecodeError> {
        if self.rest.is_empty() {
            Ok(())
        } else {
            Err(TapeDecodeError::Malformed("trailing bytes"))
        }
    }

    fn array<const N: usize>(&mut self) -> Result<[u8; N], TapeDecodeError> {
        let (head, rest) = self
            .rest
            .split_first_chunk::<N>()
            .ok_or(TapeDecodeError::Malformed("truncated"))?;
        self.rest = rest;
        Ok(*head)
    }

    fn u8(&mut self) -> Result<u8, TapeDecodeError> {
        self.array::<1>().map(|[byte]| byte)
    }

    fn flag(&mut self) -> Result<bool, TapeDecodeError> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(TapeDecodeError::Malformed("flag is not 0 or 1")),
        }
    }

    fn u32(&mut self) -> Result<u32, TapeDecodeError> {
        self.array().map(u32::from_le_bytes)
    }

    fn u64(&mut self) -> Result<u64, TapeDecodeError> {
        self.array().map(u64::from_le_bytes)
    }

    /// Reads the length of a sequence whose items each take at least one byte.
    fn len(&mut self) -> Result<usize, TapeDecodeError> {
        usize::try_from(self.u64()?)
            .ok()
            .filter(|len| *len <= self.rest.len())
            .ok_or(TapeDecodeError::Malformed("truncated"))
    }

    fn bytes(&mut self) -> Result<&'a [u8], TapeDecodeError> {
        let len = self.len()?;
        let (head, rest) = self.rest.split_at(len);
        self.rest = rest;
        Ok(head)
    }

    fn text(&mut self) -> Result<String, TapeDecodeError> {
        std::str::from_utf8(self.bytes()?)
            .map(str::to_owned)
            .map_err(|_| TapeDecodeError::Malformed("text is not UTF-8"))
    }

    fn op(&mut self) -> Result<HookOp, TapeDecodeError> {
        match self.u8()? {
            0 => Ok(HookOp::CoreEntry(EntryIndex(self.u32()?))),
            1 => Ok(HookOp::Export {
                fn_id: self.u32()?,
                interface: if self.flag()? { Some(self.text()?) } else { None },
                name: self.text()?,
            }),
            _ => Err(TapeDecodeError::Malformed("unknown op tag")),
        }
    }

    fn outcome(&mut self) -> Result<CallOutcome, TapeDecodeError> {
        match self.u8()? {
            0 => self.value(0).map(CallOutcome::Ok),
            1 => self.text().map(CallOutcome::Trap),
            2 => self.text().map(CallOutcome::Exhausted),
            3 => self.text().map(CallOutcome::HostError),
            _ => Err(TapeDecodeError::Malformed("unknown outcome tag")),
        }
    }

    fn values(&mut self, depth: usize) -> Result<Vec<ComponentVal>, TapeDecodeError> {
        (0..self.len()?).map(|_| self.value(depth)).collect()
    }

    fn boxed(&mut self, depth: usize) -> Result<Box<ComponentVal>, TapeDecodeError> {
        self.value(depth).map(Box::new)
    }

    fn value(&mut self, depth: usize) -> Result<ComponentVal, TapeDecodeError> {
        if depth > MAX_VALUE_DEPTH {
            return Err(TapeDecodeError::Malformed("value nested too deeply"));
        }
        let inner = depth + 1;
        match self.u8()? {
            10 => self.values(inner).map(ComponentVal::List),
            11 => self.optional(inner).map(ComponentVal::Option),
            12 => Ok(ComponentVal::Result(if self.flag()? {
                Err(self.boxed(inner)?)
            } else {
                Ok(self.boxed(inner)?)
            })),
            13 => self.values(inner).map(ComponentVal::Tuple),
            14 => (0..self.len()?)
                .map(|_| Ok((self.text()?, self.value(inner)?)))
                .collect::<Result<_, _>>()
                .map(ComponentVal::Record),
            15 => Ok(ComponentVal::Variant(self.text()?, self.optional(inner)?)),
            tag => self.scalar(tag),
        }
    }

    fn optional(&mut self, depth: usize) -> Result<Option<Box<ComponentVal>>, TapeDecodeError> {
        if self.flag()? {
            self.boxed(depth).map(Some)
        } else {
            Ok(None)
        }
    }

    fn scalar(&mut self, tag: u8) -> Result<ComponentVal, TapeDecodeError> {
        Ok(match tag {
            0 => ComponentVal::Unit,
            1 => ComponentVal::Bool(self.flag()?),
            2 => ComponentVal::U8(self.u8()?),
            3 => ComponentVal::U16(u16::from_le_bytes(self.array()?)),
            4 => ComponentVal::U32(self.u32()?),
            5 => ComponentVal::U64(self.u64()?),
            6 => ComponentVal::S64(i64::from_le_bytes(self.array()?)),
            7 => ComponentVal::U256([self.u64()?, self.u64()?, self.u64()?, self.u64()?]),
            8 => ComponentVal::String(self.text()?),
            9 => ComponentVal::Bytes(self.bytes()?.to_vec()),
            16 => ComponentVal::Enum(self.text()?),
            17 => {
                let bits = self.u32()?;
                if bits != canonicalize_nan32(bits) {
                    return Err(TapeDecodeError::Malformed("non-canonical NaN"));
                }
                ComponentVal::F32(bits)
            }
            18 => {
                let bits = self.u64()?;
                if bits != canonicalize_nan64(bits) {
                    return Err(TapeDecodeError::Malformed("non-canonical NaN"));
                }
                ComponentVal::F64(bits)
            }
            _ => return Err(TapeDecodeError::Malformed("unknown value tag")),
        })
    }

    /// Reads one frame, which must have index `position` when one is given.
    fn frame(&mut self, position: Option<usize>) -> Result<(usize, TapeCall), TapeDecodeError> {
        let found = self.u64()?;
        let index = usize::try_from(found)
            .map_err(|_| TapeDecodeError::Malformed("frame index overflows usize"))?;
        if let Some(position) = position
            && position != index
        {
            return Err(TapeMismatch::boxed(
                position,
                TapeValue::Index(position),
                TapeValue::Index(index),
            )
            .into());
        }
        let body = self.bytes()?;
        let expected: [u8; 32] = self.array()?;
        let actual = frame_digest(found, body);
        if expected != actual {
            return Err(TapeMismatch::boxed(
                index,
                TapeValue::FrameDigest(expected),
                TapeValue::FrameDigest(actual),
            )
            .into());
        }
        Ok((index, TapeCall::decode(body)?))
    }
}

/// One side of a [`TapeMismatch`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TapeValue {
    /// Frame index.
    Index(usize),
    /// Frame digest.
    FrameDigest([u8; 32]),
    /// Module digest.
    ModuleDigest([u8; 32]),
    /// Called op.
    Op(HookOp),
    /// Call arguments.
    Args(Vec<ComponentVal>),
    /// Call outcome.
    Outcome(CallOutcome),
    /// No call at this index.
    EndOfTape,
}

impl fmt::Display for TapeValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Index(index) => write!(f, "frame index {index}"),
            Self::FrameDigest(digest) => write!(f, "frame digest {}", hex(digest)),
            Self::ModuleDigest(digest) => write!(f, "module digest {}", hex(digest)),
            Self::Op(op) => write!(f, "op `{op}`"),
            Self::Args(args) => write!(f, "arguments {args:?}"),
            Self::Outcome(outcome) => write!(f, "outcome {outcome:?}"),
            Self::EndOfTape => f.write_str("end of tape"),
        }
    }
}

/// First difference between a recorded tape and its frames or its replay.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
#[error("hook tape mismatch at call {index}: expected {expected}, got {actual}")]
pub struct TapeMismatch {
    /// Call index on the tape.
    pub index: usize,
    /// Value on the tape.
    pub expected: TapeValue,
    /// Value found instead.
    pub actual: TapeValue,
}

impl TapeMismatch {
    fn boxed(index: usize, expected: TapeValue, actual: TapeValue) -> Box<Self> {
        Box::new(Self {
            index,
            expected,
            actual,
        })
    }
}

/// Every hook call of a run in call order.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HookCassette {
    /// Recorded calls.
    pub calls: Vec<TapeCall>,
}

impl HookCassette {
    /// Returns the `KAYOTAPE` v2 encoding.
    #[must_use]
    pub fn encode(&self) -> Vec<u8> {
        let mut out = TAPE_MAGIC.to_vec();
        out.extend_from_slice(&TAPE_FORMAT_VERSION.to_le_bytes());
        out.extend_from_slice(&(self.calls.len() as u64).to_le_bytes());
        for (index, call) in self.calls.iter().enumerate() {
            encode_frame(index, call, &mut out);
        }
        out
    }

    /// Decodes [`Self::encode`] output and checks its congruence.
    ///
    /// # Errors
    ///
    /// Returns [`TapeDecodeError::Mismatch`] naming the first frame with a wrong index or digest,
    /// [`TapeDecodeError::Malformed`] for any other bad encoding, or
    /// [`TapeDecodeError::Ackermann`] when [`Self::verify_congruence`] fails.
    pub fn decode(bytes: &[u8]) -> Result<Self, TapeDecodeError> {
        let mut reader = Reader::open(bytes, TAPE_MAGIC)?;
        let calls = (0..reader.len()?)
            .map(|position| reader.frame(Some(position)).map(|(_, call)| call))
            .collect::<Result<_, _>>()?;
        reader.finish()?;
        let cassette = Self { calls };
        cassette.verify_congruence()?;
        Ok(cassette)
    }

    /// Checks that equal calls with an [`CallOutcome::Ok`] or [`CallOutcome::Trap`] outcome have
    /// equal outcomes; indices of the violation are call indices.
    ///
    /// # Errors
    ///
    /// Returns the first [`AckermannViolation`] in call order.
    pub fn verify_congruence(&self) -> Result<(), AckermannViolation> {
        check_congruence(self.calls.iter().enumerate().filter_map(|(index, call)| {
            call.entry().map(|entry| (index, call.module_digest, entry))
        }))
    }

    /// Returns a standalone repro of every call whose outcome is not [`CallOutcome::Ok`].
    pub fn failures(&self) -> impl Iterator<Item = HookCallRepro> + '_ {
        self.calls
            .iter()
            .enumerate()
            .filter(|(_, call)| !matches!(call.outcome, CallOutcome::Ok(_)))
            .map(|(index, call)| HookCallRepro {
                index,
                call: call.clone(),
            })
    }
}

/// One hook call that replays without the rest of its tape.
///
/// Every call runs in a fresh store, so the call alone determines a deterministic outcome.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HookCallRepro {
    /// Index of the call on the tape it was taken from.
    pub index: usize,
    /// Recorded call.
    pub call: TapeCall,
}

impl HookCallRepro {
    /// Returns the `KAYOCALL` encoding.
    #[must_use]
    pub fn encode(&self) -> Vec<u8> {
        let mut out = CALL_REPRO_MAGIC.to_vec();
        out.extend_from_slice(&TAPE_FORMAT_VERSION.to_le_bytes());
        encode_frame(self.index, &self.call, &mut out);
        out
    }

    /// Decodes [`Self::encode`] output.
    ///
    /// # Errors
    ///
    /// Returns [`TapeDecodeError::Mismatch`] on a wrong frame digest, or
    /// [`TapeDecodeError::Malformed`] for any other bad encoding.
    pub fn decode(bytes: &[u8]) -> Result<Self, TapeDecodeError> {
        let mut reader = Reader::open(bytes, CALL_REPRO_MAGIC)?;
        let (index, call) = reader.frame(None)?;
        reader.finish()?;
        Ok(Self { index, call })
    }

    /// Compares a rerun of this call in module `module_digest` with the recording.
    ///
    /// # Errors
    ///
    /// Returns the [`TapeMismatch`] of the module digest or outcome.
    pub fn check(
        &self,
        module_digest: [u8; 32],
        rerun: impl FnOnce(&TapeCall) -> CallOutcome,
    ) -> Result<(), Box<TapeMismatch>> {
        if module_digest != self.call.module_digest {
            return Err(TapeMismatch::boxed(
                self.index,
                TapeValue::ModuleDigest(self.call.module_digest),
                TapeValue::ModuleDigest(module_digest),
            ));
        }
        let outcome = rerun(&self.call);
        if outcome != self.call.outcome {
            return Err(TapeMismatch::boxed(
                self.index,
                TapeValue::Outcome(self.call.outcome.clone()),
                TapeValue::Outcome(outcome),
            ));
        }
        Ok(())
    }
}

#[derive(Debug)]
struct TapeReplay {
    cassette: HookCassette,
    next: usize,
    mismatch: Option<Box<TapeMismatch>>,
}

impl TapeReplay {
    fn next_outcome(
        &mut self,
        module_digest: [u8; 32],
        op: &HookOp,
        args: &[ComponentVal],
    ) -> Result<CallOutcome, Box<TapeMismatch>> {
        if let Some(mismatch) = &self.mismatch {
            return Err(mismatch.clone());
        }
        let index = self.next;
        let sides = match self.cassette.calls.get(index) {
            None => (TapeValue::EndOfTape, TapeValue::Op(op.clone())),
            Some(call) if call.module_digest != module_digest => (
                TapeValue::ModuleDigest(call.module_digest),
                TapeValue::ModuleDigest(module_digest),
            ),
            Some(call) if call.op != *op => {
                (TapeValue::Op(call.op.clone()), TapeValue::Op(op.clone()))
            }
            Some(call) if call.args != args => (
                TapeValue::Args(call.args.clone()),
                TapeValue::Args(args.to_vec()),
            ),
            Some(call) => {
                self.next += 1;
                return Ok(call.outcome.clone());
            }
        };
        let mismatch = TapeMismatch::boxed(index, sides.0, sides.1);
        self.mismatch = Some(mismatch.clone());
        Err(mismatch)
    }

    fn finish(&self) -> Result<(), Box<TapeMismatch>> {
        if let Some(mismatch) = &self.mismatch {
            return Err(mismatch.clone());
        }
        match self.cassette.calls.get(self.next) {
            None => Ok(()),
            Some(call) => Err(TapeMismatch::boxed(
                self.next,
                TapeValue::Op(call.op.clone()),
                TapeValue::EndOfTape,
            )),
        }
    }
}

/// Returns the stream digest of a recorder that has recorded no calls.
#[must_use]
pub fn empty_stream_digest() -> [u8; 32] {
    *stream_hasher().finalize().as_bytes()
}

#[derive(Debug)]
struct Recording {
    recorder: HookTapeRecorder,
    cassette: Option<HookCassette>,
}

#[derive(Debug, Default)]
enum TapeSlot {
    #[default]
    Untaped,
    Recording(Box<Mutex<Recording>>),
    Replaying(Box<Mutex<TapeReplay>>),
}

/// Thread-safe tape slot owned by a hook dispatcher: untaped, recording, or replaying.
///
/// Calls are recorded and replayed in call order, so a replayed run must make its calls in the
/// recorded order.
#[derive(Debug, Default)]
pub struct SharedHookTape {
    slot: TapeSlot,
}

impl SharedHookTape {
    /// Creates a slot recording under `mode`.
    #[must_use]
    pub fn new(mode: TapeMode) -> Self {
        Self {
            slot: if mode.is_taped() {
                TapeSlot::Recording(Box::new(Mutex::new(Recording {
                    recorder: HookTapeRecorder::new(mode),
                    cassette: (mode == TapeMode::FullCassette).then(HookCassette::default),
                })))
            } else {
                TapeSlot::Untaped
            },
        }
    }

    /// Creates a slot that answers calls from `cassette` instead of running the guest.
    #[must_use]
    pub fn replaying(cassette: HookCassette) -> Self {
        Self::replaying_at(cassette, 0)
    }

    /// Creates a slot that answers calls from `cassette` starting at call index `cursor`
    /// (clamped to `cassette.calls.len()`).
    #[must_use]
    pub fn replaying_at(cassette: HookCassette, cursor: usize) -> Self {
        let next = cursor.min(cassette.calls.len());
        Self {
            slot: TapeSlot::Replaying(Box::new(Mutex::new(TapeReplay {
                cassette,
                next,
                mismatch: None,
            }))),
        }
    }

    /// Returns the current cassette call cursor: the next call index when replaying, the number of
    /// recorded cassette calls when recording in [`TapeMode::FullCassette`], or `None` otherwise.
    #[must_use]
    pub fn cursor(&self) -> Option<usize> {
        match &self.slot {
            TapeSlot::Untaped => None,
            TapeSlot::Recording(cell) => cell
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .cassette
                .as_ref()
                .map(|c| c.calls.len()),
            TapeSlot::Replaying(cell) => {
                Some(cell.lock().unwrap_or_else(PoisonError::into_inner).next)
            }
        }
    }

    /// Repositions the replay cursor to `cursor` and clears any recorded replay mismatch.
    ///
    /// # Errors
    ///
    /// Returns an error if this slot is not in replay mode or if `cursor` exceeds the cassette
    /// length.
    pub fn seek_replay(&self, cursor: usize) -> Result<(), String> {
        self.with_replay(|replay| {
            if cursor > replay.cassette.calls.len() {
                return Err(format!(
                    "cannot seek hook tape to cursor {cursor}: cassette has {} calls",
                    replay.cassette.calls.len()
                ));
            }
            replay.next = cursor;
            replay.mismatch = None;
            Ok(())
        })
        .unwrap_or_else(|| Err("cannot seek hook tape: slot is not in replay mode".to_owned()))
    }

    /// Returns whether calls are being recorded.
    #[must_use]
    pub const fn is_recording(&self) -> bool {
        matches!(self.slot, TapeSlot::Recording(_))
    }

    /// Returns whether calls are answered from a cassette.
    #[must_use]
    pub const fn is_replaying(&self) -> bool {
        matches!(self.slot, TapeSlot::Replaying(_))
    }

    fn with_recording<T>(&self, f: impl FnOnce(&mut Recording) -> T) -> Option<T> {
        match &self.slot {
            TapeSlot::Recording(cell) => {
                Some(f(&mut cell.lock().unwrap_or_else(PoisonError::into_inner)))
            }
            TapeSlot::Untaped | TapeSlot::Replaying(_) => None,
        }
    }

    fn with_replay<T>(&self, f: impl FnOnce(&mut TapeReplay) -> T) -> Option<T> {
        match &self.slot {
            TapeSlot::Replaying(cell) => {
                Some(f(&mut cell.lock().unwrap_or_else(PoisonError::into_inner)))
            }
            TapeSlot::Untaped | TapeSlot::Recording(_) => None,
        }
    }

    /// Returns the recording mode ([`TapeMode::Untaped`] while replaying).
    #[must_use]
    pub fn mode(&self) -> TapeMode {
        self.with_recording(|r| r.recorder.mode())
            .unwrap_or_default()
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
        self.with_recording(|r| r.recorder.record(entry))
            .unwrap_or(Ok(()))
            .map_err(|violation| HookError::AckermannViolation(Box::new(violation)))
    }

    /// Records one pure hook call with its full values.
    ///
    /// [`TapeMode::FullCassette`] retains the call. Every taped mode records its
    /// [`TapeCall::entry`], which only [`CallOutcome::Ok`] and [`CallOutcome::Trap`] have.
    ///
    /// # Errors
    ///
    /// Returns [`HookError::AckermannViolation`] when [`HookTapeRecorder::record`] rejects the entry.
    pub fn record_call(&self, call: TapeCall) -> Result<(), HookError> {
        let entry = call.entry();
        self.with_recording(|r| {
            if let Some(cassette) = &mut r.cassette {
                cassette.calls.push(call);
            }
            entry.map_or(Ok(()), |entry| r.recorder.record(entry))
        })
        .unwrap_or(Ok(()))
        .map_err(|violation| HookError::AckermannViolation(Box::new(violation)))
    }

    /// Returns the recorded outcome of the next call, or `None` when not replaying.
    ///
    /// The first mismatch is final: every later call returns it again.
    ///
    /// # Errors
    ///
    /// Returns [`HookError::Host`] with the [`TapeMismatch`] text when the call differs from the
    /// next recorded call; [`Self::replay_mismatch`] returns the structured value.
    #[must_use]
    pub fn replay_next(
        &self,
        module_digest: [u8; 32],
        op: &HookOp,
        args: &[ComponentVal],
    ) -> Option<Result<CallOutcome, HookError>> {
        self.with_replay(|r| r.next_outcome(module_digest, op, args))
            .map(|next| next.map_err(|mismatch| HookError::Host(mismatch.to_string())))
    }

    /// Returns the mismatch that stopped the replay.
    #[must_use]
    pub fn replay_mismatch(&self) -> Option<Box<TapeMismatch>> {
        self.with_replay(|r| r.mismatch.clone()).flatten()
    }

    /// Checks that a replay matched every recorded call; a slot that is not replaying passes.
    ///
    /// # Errors
    ///
    /// Returns the mismatch that stopped the replay, or the first recorded call that was not made.
    pub fn finish_replay(&self) -> Result<(), Box<TapeMismatch>> {
        self.with_replay(|r| r.finish()).unwrap_or(Ok(()))
    }

    /// Returns a copy of the cassette, or `None` when the mode is not [`TapeMode::FullCassette`].
    #[must_use]
    pub fn cassette(&self) -> Option<HookCassette> {
        self.with_recording(|r| r.cassette.clone()).flatten()
    }

    /// Returns the stream digest, or `None` when not recording.
    #[must_use]
    pub fn digest(&self) -> Option<[u8; 32]> {
        self.with_recording(|r| r.recorder.stream_digest())
    }

    /// Returns a snapshot, or `None` when not recording.
    #[must_use]
    pub fn snapshot(&self) -> Option<TapeSnapshot> {
        self.with_recording(|r| r.recorder.snapshot())
    }

    /// Returns a snapshot and resets the recorder and the cassette, or `None` when not recording.
    #[must_use]
    pub fn take_snapshot(&self) -> Option<TapeSnapshot> {
        self.with_recording(|r| {
            if let Some(cassette) = &mut r.cassette {
                cassette.calls.clear();
            }
            r.recorder.take_snapshot()
        })
    }
}

#[cfg(test)]
mod tests {
    use std::time::{Duration, Instant};

    use super::{
        AckermannViolation, CallOutcome, HookCallRepro, HookCassette, HookOp, HookTapeRecorder,
        SharedHookTape, TAPE_ENTRY_LEN, TapeCall, TapeDecodeError, TapeEntry, TapeMode,
        TapeSnapshot, TapeValue, empty_stream_digest, hash_args, hash_component_args, hash_ret,
        verify_ackermann_congruence,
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
    fn entry_encoding_is_little_endian() {
        let entry = TapeEntry {
            fn_id: 0x0102_0304,
            args_hash: [0xAA; 32],
            ret_hash: [0xBB; 32],
            fuel_used: 0x0A0B_0C0D_0E0F_1011,
        };
        let bytes = entry.to_le_bytes();
        assert_eq!(TAPE_ENTRY_LEN, 68);
        assert_eq!(bytes.len(), TAPE_ENTRY_LEN);
        assert_eq!(&bytes[..4], &[0x04, 0x03, 0x02, 0x01]);
        assert_eq!(&bytes[4..36], &[0xAA; 32]);
        assert_eq!(&bytes[36..68], &[0xBB; 32]);
    }

    #[test]
    fn fuel_used_is_excluded_from_stream_digest_and_replay() {
        assert_eq!(super::TAPE_STREAM_CONTEXT, "kayo/v2/HookTape/2");
        let base_entries = workload(64, 16);
        let varied_fuel_entries: Vec<TapeEntry> = base_entries
            .iter()
            .enumerate()
            .map(|(i, e)| TapeEntry {
                fuel_used: e.fuel_used.wrapping_add(1_000_000 + i as u64 * 97),
                ..*e
            })
            .collect();

        for (a, b) in base_entries.iter().zip(&varied_fuel_entries) {
            assert_ne!(a.fuel_used, b.fuel_used);
            assert_eq!(a.to_le_bytes(), b.to_le_bytes());
        }

        for mode in [
            TapeMode::RingStream { capacity: 16 },
            TapeMode::DedupTable,
            TapeMode::FullCassette,
        ] {
            let rec_a = record_all(mode, &base_entries);
            let rec_b = record_all(mode, &varied_fuel_entries);
            assert_eq!(rec_a.stream_digest(), rec_b.stream_digest(), "{mode:?}");
            assert_eq!(rec_b.snapshot().validate(), Ok(()));
        }

        let cassette = mixed_cassette();
        let mut varied_cassette = cassette.clone();
        for (i, c) in varied_cassette.calls.iter_mut().enumerate() {
            c.fuel_used = c.fuel_used.wrapping_add(42_000 + i as u64);
        }
        let decoded = HookCassette::decode(&varied_cassette.encode()).expect("valid cassette");
        assert_eq!(decoded, varied_cassette);

        let replay = SharedHookTape::replaying(decoded);
        for orig in &cassette.calls {
            assert_eq!(
                replay.replay_next(orig.module_digest, &orig.op, &orig.args),
                Some(Ok(orig.outcome.clone()))
            );
        }
        assert_eq!(replay.finish_replay(), Ok(()));
    }

    #[test]
    fn shared_hook_tape_cursor_replaying_at_and_seek_replay() {
        let untaped = SharedHookTape::new(TapeMode::Untaped);
        assert_eq!(untaped.cursor(), None);
        assert!(untaped.seek_replay(0).is_err());

        let ring = SharedHookTape::new(TapeMode::RingStream { capacity: 8 });
        assert_eq!(ring.cursor(), None);
        assert!(ring.seek_replay(0).is_err());

        let cassette = mixed_cassette();
        let full = SharedHookTape::new(TapeMode::FullCassette);
        assert_eq!(full.cursor(), Some(0));
        for (i, c) in cassette.calls.iter().enumerate() {
            full.record_call(c.clone()).expect("record");
            assert_eq!(full.cursor(), Some(i + 1));
        }
        assert!(full.seek_replay(0).is_err());
        let _ = full.take_snapshot();
        assert_eq!(full.cursor(), Some(0));

        let mid = SharedHookTape::replaying_at(cassette.clone(), 2);
        assert_eq!(mid.cursor(), Some(2));
        for (offset, expected) in cassette.calls[2..].iter().enumerate() {
            assert_eq!(
                mid.replay_next(expected.module_digest, &expected.op, &expected.args),
                Some(Ok(expected.outcome.clone()))
            );
            assert_eq!(mid.cursor(), Some(2 + offset + 1));
        }
        assert_eq!(mid.finish_replay(), Ok(()));

        // Out-of-bounds cursor in replaying_at clamps to cassette length.
        let clamped = SharedHookTape::replaying_at(cassette.clone(), 999);
        assert_eq!(clamped.cursor(), Some(cassette.calls.len()));
        assert_eq!(clamped.finish_replay(), Ok(()));

        // Out-of-bounds seek_replay fails without mutating cursor.
        assert!(mid.seek_replay(cassette.calls.len() + 1).is_err());
        assert_eq!(mid.cursor(), Some(cassette.calls.len()));

        // Seeking backward repositions replay and clears a prior mismatch.
        let _ = mid.replay_next([0xD1; 32], &export("div"), &[ComponentVal::U32(99)]);
        assert!(mid.replay_mismatch().is_some());
        mid.seek_replay(1).expect("seek to call 1");
        assert_eq!(mid.cursor(), Some(1));
        assert_eq!(mid.replay_mismatch(), None);
        let second = &cassette.calls[1];
        assert_eq!(
            mid.replay_next(second.module_digest, &second.op, &second.args),
            Some(Ok(second.outcome.clone()))
        );
        assert_eq!(mid.cursor(), Some(2));

        // Seeking to cassette.calls.len() positions cleanly at end-of-tape.
        mid.seek_replay(cassette.calls.len()).expect("seek to end");
        assert_eq!(mid.cursor(), Some(cassette.calls.len()));
        assert_eq!(mid.finish_replay(), Ok(()));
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
                    forged.validate(),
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
                ring.snapshot().validate(),
                Err(TapeDecodeError::Ackermann(_))
            ));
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
            full.snapshot().validate(),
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

    fn export(name: &str) -> HookOp {
        HookOp::Export {
            fn_id: 3,
            interface: Some("kayo:test/math@0.1.0".to_owned()),
            name: name.to_owned(),
        }
    }

    fn call(arg: u32, outcome: CallOutcome) -> TapeCall {
        TapeCall {
            module_digest: [0xD1; 32],
            op: export("div"),
            args: vec![ComponentVal::U32(arg)],
            outcome,
            fuel_used: u64::from(arg) + 1,
        }
    }

    fn every_value() -> ComponentVal {
        let some = |v| Some(Box::new(v));
        ComponentVal::List(vec![
            ComponentVal::Unit,
            ComponentVal::Bool(true),
            ComponentVal::U8(1),
            ComponentVal::U16(2),
            ComponentVal::U32(3),
            ComponentVal::U64(4),
            ComponentVal::S64(-5),
            ComponentVal::U256([1, 2, 3, 4]),
            ComponentVal::String("é".to_owned()),
            ComponentVal::Bytes(vec![0, 255]),
            ComponentVal::Option(None),
            ComponentVal::Option(some(ComponentVal::U8(6))),
            ComponentVal::Result(Ok(Box::new(ComponentVal::Unit))),
            ComponentVal::Result(Err(Box::new(ComponentVal::U8(7)))),
            ComponentVal::Tuple(vec![ComponentVal::U8(8), ComponentVal::Bool(false)]),
            ComponentVal::Record(vec![("a".to_owned(), ComponentVal::U8(9))]),
            ComponentVal::Variant("v".to_owned(), None),
            ComponentVal::Variant("w".to_owned(), some(ComponentVal::U8(10))),
            ComponentVal::Enum("e".to_owned()),
            ComponentVal::F32(1.5_f32.to_bits()),
            ComponentVal::F64(crate::CANONICAL_NAN64_BITS),
        ])
    }

    fn mixed_cassette() -> HookCassette {
        HookCassette {
            calls: vec![
                call(1, CallOutcome::Ok(every_value())),
                call(2, CallOutcome::Trap("unreachable".to_owned())),
                call(3, CallOutcome::Exhausted("fuel".to_owned())),
                call(4, CallOutcome::HostError("link".to_owned())),
                TapeCall {
                    module_digest: [0xD2; 32],
                    op: HookOp::CoreEntry(crate::EntryIndex(9)),
                    args: vec![ComponentVal::Bytes(vec![1, 2])],
                    outcome: CallOutcome::Ok(ComponentVal::Bytes(vec![3])),
                    fuel_used: 0,
                },
            ],
        }
    }

    const HEADER_LEN: usize = 8 + 2 + 8;

    #[test]
    fn cassette_encoding_round_trips_every_outcome_and_module_digest() {
        let cassette = mixed_cassette();
        let encoded = cassette.encode();
        assert_eq!(&encoded[..10], b"KAYOTAPE\x02\x00");
        assert_eq!(HookCassette::decode(&encoded), Ok(cassette));
        let empty = HookCassette::default();
        assert_eq!(HookCassette::decode(&empty.encode()), Ok(empty));
    }

    #[test]
    fn cassette_decoder_rejects_v1_truncation_and_trailing_bytes() {
        let encoded = mixed_cassette().encode();
        for len in 0..encoded.len() {
            assert!(
                matches!(
                    HookCassette::decode(&encoded[..len]),
                    Err(TapeDecodeError::Malformed(_))
                ),
                "length {len}"
            );
        }
        let mut trailing = encoded.clone();
        trailing.push(0);
        assert_eq!(
            HookCassette::decode(&trailing),
            Err(TapeDecodeError::Malformed("trailing bytes"))
        );
        let mut v1 = encoded.clone();
        v1[8] = 1;
        assert_eq!(
            HookCassette::decode(&v1),
            Err(TapeDecodeError::Malformed("unsupported version"))
        );
        let mut bad_magic = encoded;
        bad_magic[0] = b'X';
        assert_eq!(
            HookCassette::decode(&bad_magic),
            Err(TapeDecodeError::Malformed("bad magic"))
        );
    }

    #[test]
    fn deeply_nested_values_are_rejected_without_recursing_further() {
        let mut value = ComponentVal::Unit;
        for _ in 0..=super::MAX_VALUE_DEPTH {
            value = ComponentVal::Option(Some(Box::new(value)));
        }
        let cassette = HookCassette {
            calls: vec![call(1, CallOutcome::Ok(value))],
        };
        assert_eq!(
            HookCassette::decode(&cassette.encode()),
            Err(TapeDecodeError::Malformed("value nested too deeply"))
        );
    }

    #[test]
    fn cassette_decoder_names_the_mismatched_frame() {
        let cassette = mixed_cassette();
        let frame_len = |index: usize| {
            let mut out = Vec::new();
            super::encode_frame(index, &cassette.calls[index], &mut out);
            out.len()
        };
        let encoded = cassette.encode();
        let second = HEADER_LEN + frame_len(0);
        let third = second + frame_len(1);

        let mut corrupted = encoded.clone();
        corrupted[third - 33] ^= 1;
        let Err(TapeDecodeError::Mismatch(mismatch)) = HookCassette::decode(&corrupted) else {
            panic!("a changed byte of call 1 must be a mismatch");
        };
        assert_eq!(mismatch.index, 1);
        assert!(matches!(
            (&mismatch.expected, &mismatch.actual),
            (TapeValue::FrameDigest(a), TapeValue::FrameDigest(b)) if a != b
        ));

        let mut dropped = encoded[..second].to_vec();
        dropped.extend_from_slice(&encoded[third..]);
        dropped[10] = 4;
        let Err(TapeDecodeError::Mismatch(mismatch)) = HookCassette::decode(&dropped) else {
            panic!("a dropped frame must be a mismatch");
        };
        assert_eq!(mismatch.index, 1);
        assert_eq!(mismatch.expected, TapeValue::Index(1));
        assert_eq!(mismatch.actual, TapeValue::Index(2));
    }

    #[test]
    fn congruence_covers_ok_and_trap_but_not_exhausted_or_host_error() {
        let ok = |v| CallOutcome::Ok(ComponentVal::U32(v));
        let trap = |s: &str| CallOutcome::Trap(s.to_owned());
        let exhausted = CallOutcome::Exhausted("pool".to_owned());
        let host = CallOutcome::HostError("io".to_owned());

        let tolerated = [exhausted.clone(), ok(1), host.clone(), exhausted, ok(1)];
        for (first, second) in [(ok(1), ok(2)), (ok(1), trap("a")), (trap("a"), trap("b"))] {
            let online = SharedHookTape::new(TapeMode::DedupTable);
            for outcome in &tolerated {
                online.record_call(call(8, outcome.clone())).expect("faults are exempt");
            }
            online.record_call(call(7, first.clone())).expect("first call");
            assert!(matches!(
                online.record_call(call(7, second.clone())),
                Err(HookError::AckermannViolation(_))
            ));

            let cassette = HookCassette {
                calls: vec![
                    call(7, first),
                    call(7, host.clone()),
                    call(7, second.clone()),
                ],
            };
            let Err(TapeDecodeError::Ackermann(violation)) =
                HookCassette::decode(&cassette.encode())
            else {
                panic!("incongruent cassette must be rejected");
            };
            assert_eq!((violation.first_index, violation.conflicting_index), (0, 2));

            let mut other_module = cassette;
            other_module.calls[2].module_digest = [0; 32];
            assert_eq!(other_module.verify_congruence(), Ok(()));
        }
    }

    #[test]
    fn only_a_full_cassette_retains_faults() {
        for mode in [TapeMode::RING_STREAM_DEFAULT, TapeMode::DedupTable, TapeMode::FullCassette] {
            let tape = SharedHookTape::new(mode);
            for call in mixed_cassette().calls {
                tape.record_call(call).expect("congruent");
            }
            assert_eq!(tape.snapshot().map(|s| s.total_calls), Some(3), "{mode:?}");
            let expected = (mode == TapeMode::FullCassette).then(mixed_cassette);
            assert_eq!(tape.cassette(), expected, "{mode:?}");
            let _ = tape.take_snapshot();
            assert!(tape.cassette().is_none_or(|c| c.calls.is_empty()));
        }
    }

    #[test]
    fn replay_returns_recorded_outcomes_in_order() {
        let cassette = mixed_cassette();
        let tape = SharedHookTape::replaying(cassette.clone());
        assert!(tape.is_replaying() && !tape.is_recording());
        for call in &cassette.calls {
            assert_eq!(
                tape.replay_next(call.module_digest, &call.op, &call.args),
                Some(Ok(call.outcome.clone()))
            );
        }
        assert_eq!(tape.finish_replay(), Ok(()));
        let untaped = SharedHookTape::default();
        assert_eq!(untaped.replay_next([0; 32], &export("div"), &[]), None);
        assert_eq!(untaped.finish_replay(), Ok(()));
    }

    #[test]
    fn replay_mismatch_names_index_expected_and_actual() {
        let cassette = mixed_cassette();
        let args = |v| vec![ComponentVal::U32(v)];
        let digest = [0xD1; 32];
        let cases = [
            (
                (digest, export("div"), args(9)),
                (TapeValue::Args(args(2)), TapeValue::Args(args(9))),
            ),
            (
                (digest, export("mul"), args(2)),
                (TapeValue::Op(export("div")), TapeValue::Op(export("mul"))),
            ),
            (
                ([7; 32], export("div"), args(2)),
                (TapeValue::ModuleDigest(digest), TapeValue::ModuleDigest([7; 32])),
            ),
        ];
        for ((module, op, actual_args), (expected, actual)) in cases {
            let tape = SharedHookTape::replaying(cassette.clone());
            assert!(matches!(tape.replay_next(digest, &export("div"), &args(1)), Some(Ok(_))));
            assert_eq!(tape.replay_mismatch(), None);
            let error = tape.replay_next(module, &op, &actual_args);
            let mismatch = tape.replay_mismatch().expect("mismatch");
            assert_eq!(mismatch.index, 1);
            assert_eq!(mismatch.expected, expected);
            assert_eq!(mismatch.actual, actual);
            assert_eq!(error, Some(Err(HookError::Host(mismatch.to_string()))));
            assert!(mismatch.to_string().contains("at call 1: expected"));
            assert!(matches!(tape.replay_next(digest, &export("div"), &args(2)), Some(Err(_))));
            assert_eq!(tape.finish_replay(), Err(mismatch));
        }
    }

    #[test]
    fn replay_rejects_missing_and_extra_calls() {
        let cassette = HookCassette {
            calls: vec![call(1, CallOutcome::Ok(ComponentVal::Unit))],
        };
        let tape = SharedHookTape::replaying(cassette);
        let missing = tape.finish_replay().expect_err("call 0 was not made");
        assert_eq!(missing.index, 0);
        assert_eq!(missing.actual, TapeValue::EndOfTape);
        let next = || tape.replay_next([0xD1; 32], &export("div"), &[ComponentVal::U32(1)]);
        assert!(matches!(next(), Some(Ok(_))));
        assert!(matches!(next(), Some(Err(_))));
        let extra = tape.finish_replay().expect_err("call 1 is not on the tape");
        assert_eq!(extra.index, 1);
        assert_eq!(extra.expected, TapeValue::EndOfTape);
    }

    #[test]
    fn call_repro_round_trips_and_checks_a_rerun() {
        let repros: Vec<HookCallRepro> = mixed_cassette().failures().collect();
        assert_eq!(repros.iter().map(|r| r.index).collect::<Vec<_>>(), [1, 2, 3]);
        for repro in &repros {
            let encoded = repro.encode();
            assert_eq!(HookCallRepro::decode(&encoded).as_ref(), Ok(repro));
            let mut corrupted = encoded;
            let last = corrupted.len() - 1;
            corrupted[last] ^= 1;
            assert!(matches!(
                HookCallRepro::decode(&corrupted),
                Err(TapeDecodeError::Mismatch(m)) if m.index == repro.index
            ));
        }
        let repro = &repros[0];
        assert_eq!(repro.check([0xD1; 32], |c| c.outcome.clone()), Ok(()));
        let fixed = CallOutcome::Ok(ComponentVal::Unit);
        let changed = repro.check([0xD1; 32], |_| fixed.clone()).expect_err("outcome differs");
        assert_eq!(changed.index, 1);
        assert_eq!(changed.actual, TapeValue::Outcome(fixed));
        let other = repro.check([0; 32], |c| c.outcome.clone()).expect_err("module differs");
        assert_eq!(other.actual, TapeValue::ModuleDigest([0; 32]));
    }
}
