#![forbid(unsafe_code)]
//! Tier-2 `KAYOTRC` v2 binary time-travel trace format, bounded `WireVal` / `WireSavedSession`
//! codec, 2-level `DimId` mutation index, streaming writer, fuel/step hybrid checkpoint LRU cache,
//! streaming replay verifier, ADR-015 ITF exporter, and CAS tag-25 pinning helpers.

use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::fs::File;
use std::io::{Read as _, Seek as _, SeekFrom};
use std::path::Path;
use std::sync::Arc;

use kayo_budget::NormativeLimits;
use kayo_cas_core::fs::decode_bounded;
#[cfg(not(target_arch = "wasm32"))]
use kayo_cas_core::store::{CasStore, parse_digest_hex};
#[cfg(not(target_arch = "wasm32"))]
use kayo_cas_core::{ArtifactKind, CAS_BLOB_SCHEMA_VERSION, ContentDigest};
use kayo_hooks::tape::HookCassette;
use kayo_hooks::{SharedHookTape, WasmHookRuntime};
use kayo_native_rt::{KayoF32, KayoF64, KayoInt};
use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};
use serde_json::{Map, Value, json};
use smallvec::SmallVec;
use thiserror::Error;

use super::core_eval::{
    EvalOutcome, MachineSession, MachineTraceRecorder, PreparedProgram, SavedSession, SessionStep,
    StepTraceEntry, TraceEnd,
};
use super::core_ir::{CoreProgram, IntWidth};
use super::itf_export::{CrashIncarnationInput, itf_value};
#[cfg(not(target_arch = "wasm32"))]
use super::itf_replay::ReplaySpecSnapshot;
use super::itf_replay::{
    REPLAY_SCHEMA_V1, REPLAY_SCHEMA_V2, ReplayAction, ReplayCrashEpoch, ReplayError, ReplayItfMeta,
    build_replay_hooks, collect_def_digests, diff_def_digests, encode_replay_meta,
    machine_exec_digest, prepare_core_for_init_state, resolve_machine,
};
use super::project::{HookReplayError, WasmHooks, check_hook_replay};
use super::slicing::{LockstepEntry, SpecStateSnapshot};
use super::u256::KayoU256;
use super::val::{CtorStructVal, CtorVal, StepVal, StructVal, Val};

/// File magic prefix of a `KAYOTRC` trace archive.
pub const KAYOTRC_MAGIC: [u8; 8] = *b"KAYOTRC\0";

/// Trailing footer magic marker of a `KAYOTRC` trace archive.
pub const KAYOTRC_FOOTER_MAGIC: [u8; 8] = *b"KTRCEOF\0";

/// Current `KAYOTRC` binary format version.
pub const KAYOTRC_FORMAT_VERSION: u16 = 2;

/// Number of trace steps / actions packed into each zstd-L3 chunk.
pub const KAYOTRC_CHUNK_SIZE: usize = 4_096;

/// Number of steps per Level-1 dirty-segment bit in [`DimIndex`].
pub const KAYOTRC_SEGMENT_STEPS: u32 = 512;

/// Hybrid checkpoint cadence: step threshold (`K = 512`).
pub const CHECKPOINT_STEP_INTERVAL: u64 = 512;

/// Hybrid checkpoint cadence: call-fuel threshold (`25_000`).
pub const CHECKPOINT_FUEL_INTERVAL: u64 = 25_000;

/// Maximum nesting depth permitted in [`WireVal`] encoding and decoding.
pub const MAX_WIRE_VAL_DEPTH: usize = 1_024;

/// Maximum decimal byte length accepted for a serialized unbounded [`KayoInt`].
pub const MAX_BIGINT_DECIMAL_BYTES: usize = 1_048_576;

/// Maximum number of memoized constant slots accepted in [`WireSavedSession`].
pub const MAX_SAVED_CONSTS: usize = 65_536;

/// Maximum `KAYOTRC` file size in bytes (256 MiB).
pub const MAX_FILE_BYTES: usize = 256 * 1024 * 1024;

/// Maximum uncompressed byte size of one `KAYOTRC` action/step chunk (32 MiB).
pub const MAX_CHUNK_UNCOMPRESSED: usize = 32 * 1024 * 1024;

/// Maximum uncompressed byte size of one `KAYOTRC` checkpoint blob (64 MiB).
pub const MAX_CHECKPOINT_UNCOMPRESSED: usize = 64 * 1024 * 1024;

/// Maximum number of chunks allowed in one `KAYOTRC` archive.
pub const MAX_CHUNKS: usize = 65_536;

/// Maximum number of actions or steps allowed in one `KAYOTRC` archive.
pub const MAX_ACTIONS: usize = 16_000_000;

/// Maximum number of indexed dimensions allowed in one `KAYOTRC` archive.
pub const MAX_DIMS: usize = 65_536;

/// Maximum serialized header byte length (16 MiB).
pub const MAX_HEADER_BYTES: usize = 16 * 1024 * 1024;

/// Maximum byte length of a single inline hook cassette embedded in [`KayotrcHeader`].
pub const MAX_INLINE_CASSETTE_BYTES: usize = 2 * 1024 * 1024;

/// Maximum combined byte length of all inline hook cassettes embedded in [`KayotrcHeader`].
pub const MAX_INLINE_CASSETTES_TOTAL_BYTES: usize = 8 * 1024 * 1024;

/// Maximum uncompressed byte length of [`KayotrcExtensions`] JSON payload (16 MiB).
pub const MAX_EXTENSIONS_UNCOMPRESSED: usize = 16 * 1024 * 1024;

/// Maximum uncompressed trailing index byte length (32 MiB).
pub const MAX_INDEX_BYTES: usize = 32 * 1024 * 1024;

const HEADER_PREFIX_LEN: usize = 8 + 2 + 4;
const FOOTER_LEN: usize = 8 + 4 + 4 + 32 + 8;

/// Errors produced when encoding, decoding, seeking, or pinning `KAYOTRC` v2 traces.
#[derive(Debug, Error)]
pub enum KayotrcError {
    /// I/O failure reading or writing a trace file.
    #[error("kayotrc I/O error: {0}")]
    Io(#[from] std::io::Error),
    /// The binary container or wire value violated format or structural invariants.
    #[error("malformed kayotrc data: {0}")]
    Malformed(String),
    /// A normative size, count, depth, or decompression limit was exceeded.
    #[error("kayotrc limit exceeded: {0}")]
    LimitExceeded(String),
    /// Whole-file or per-chunk BLAKE3 integrity verification failed.
    #[error("kayotrc integrity mismatch: {0}")]
    IntegrityMismatch(String),
    /// Serialization or deserialization failure.
    #[error("kayotrc codec error: {0}")]
    Codec(String),
    /// Session checkpoint save/restore or hook cursor error.
    #[error("kayotrc session error: {0}")]
    Session(String),
    /// Content-addressed store failure.
    #[error("kayotrc CAS error: {0}")]
    Cas(String),
}

// ============================================================================
// Bounded WireVal / WireSavedSession codec
// ============================================================================

/// Wire-serializable fixed integer width for [`Val::Int`] (`U8 | U16 | U32 | U64 | I64`).
///
/// Unbounded `Int` and `U256` use [`WireVal::Z`] and [`WireVal::U256`] exclusively.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum WireIntWidth {
    /// Unsigned 8-bit (`0..=255`).
    U8,
    /// Unsigned 16-bit (`0..=65535`).
    U16,
    /// Unsigned 32-bit.
    U32,
    /// Unsigned 64-bit.
    U64,
    /// Signed 64-bit.
    I64,
}

impl TryFrom<IntWidth> for WireIntWidth {
    type Error = KayotrcError;

    fn try_from(w: IntWidth) -> Result<Self, Self::Error> {
        match w {
            IntWidth::U8 => Ok(Self::U8),
            IntWidth::U16 => Ok(Self::U16),
            IntWidth::U32 => Ok(Self::U32),
            IntWidth::U64 => Ok(Self::U64),
            IntWidth::I64 => Ok(Self::I64),
            IntWidth::U256 | IntWidth::Int => Err(KayotrcError::Malformed(format!(
                "invalid fixed integer width {w:?} inside Val::Int"
            ))),
        }
    }
}

impl From<WireIntWidth> for IntWidth {
    fn from(w: WireIntWidth) -> Self {
        match w {
            WireIntWidth::U8 => Self::U8,
            WireIntWidth::U16 => Self::U16,
            WireIntWidth::U32 => Self::U32,
            WireIntWidth::U64 => Self::U64,
            WireIntWidth::I64 => Self::I64,
        }
    }
}

fn validate_fixed_int_bounds(width: WireIntWidth, n: i128) -> Result<IntWidth, KayotrcError> {
    let ok = match width {
        WireIntWidth::U8 => u8::try_from(n).is_ok(),
        WireIntWidth::U16 => u16::try_from(n).is_ok(),
        WireIntWidth::U32 => u32::try_from(n).is_ok(),
        WireIntWidth::U64 => u64::try_from(n).is_ok(),
        WireIntWidth::I64 => i64::try_from(n).is_ok(),
    };
    if !ok {
        return Err(KayotrcError::Malformed(format!(
            "integer value {n} out of range for width {width:?}"
        )));
    }
    Ok(width.into())
}

/// Wire encoding of an arbitrary-precision [`KayoInt`].
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum WireBigInt {
    /// Inline signed 128-bit value (zero heap allocation).
    Small(i128),
    /// Exact canonical signed base-10 decimal string for values outside `i128`.
    Decimal(String),
}

impl WireBigInt {
    fn from_kayo_int(n: &KayoInt) -> Self {
        match n {
            KayoInt::Small(v) => Self::Small(*v),
            KayoInt::Big(_) => Self::Decimal(n.to_string()),
        }
    }

    fn into_kayo_int(self) -> Result<KayoInt, KayotrcError> {
        match self {
            Self::Small(v) => Ok(KayoInt::from_i128(v)),
            Self::Decimal(text) => {
                if text.len() > MAX_BIGINT_DECIMAL_BYTES {
                    return Err(KayotrcError::LimitExceeded(format!(
                        "bigint decimal length {} exceeds cap {MAX_BIGINT_DECIMAL_BYTES}",
                        text.len()
                    )));
                }
                KayoInt::from_signed_decimal(&text).ok_or_else(|| {
                    KayotrcError::Malformed(format!("invalid bigint decimal `{text}`"))
                })
            }
        }
    }
}

/// Bounded serde/postcard wire representation of [`Val`].
///
/// Enforces [`MAX_WIRE_VAL_DEPTH`] during both conversion and [`Deserialize`], canonical IEEE-754
/// bit patterns for `F32`/`F64`, and strict integer width range validation on decode.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub enum WireVal {
    /// `()`
    Unit,
    /// `Bool`
    Bool(bool),
    /// Unbounded `Int`
    Z(WireBigInt),
    /// Fixed-width integer
    Int(WireIntWidth, i128),
    /// Exact unsigned 256-bit integer (4 little-endian limbs)
    U256([u64; 4]),
    /// Canonical IEEE-754 binary32 bit pattern
    F32(u32),
    /// Canonical IEEE-754 binary64 bit pattern
    F64(u64),
    /// Byte vector
    Bytes(Vec<u8>),
    /// UTF-8 string
    Str(String),
    /// `Option::Some(v)`
    Some(Box<Self>),
    /// `Option::None`
    None,
    /// `Result::Ok(v)`
    Ok(Box<Self>),
    /// `Result::Err(e)`
    Err(Box<Self>),
    /// `(a, b)`
    Tuple(Box<Self>, Box<Self>),
    /// `List<T>`
    List(Vec<Self>),
    /// `Map<K, V>` encoded as ordered key-value pairs
    Map(Vec<(Self, Self)>),
    /// `Set<T>` encoded as ordered elements
    Set(Vec<Self>),
    /// `struct S { ... }`
    Struct {
        /// Struct name.
        name: String,
        /// Ordered field map.
        fields: BTreeMap<String, Self>,
    },
    /// `Enum::Variant(args...)`
    Ctor {
        /// Enum or machine name.
        enum_name: String,
        /// Variant name.
        variant: String,
        /// Positional payload arguments.
        args: Vec<Self>,
    },
    /// `Enum::Variant { fields... }`
    CtorStruct {
        /// Enum or machine name.
        enum_name: String,
        /// Variant name.
        variant: String,
        /// Named fields.
        fields: BTreeMap<String, Self>,
    },
    /// Trace step `{ machine, tapes, state, event }`
    Step {
        /// Machine name.
        machine: String,
        /// Tape values.
        tapes: BTreeMap<String, Self>,
        /// Machine typestate (`Unit` if stateless).
        state: Box<Self>,
        /// Optional emitted event.
        event: Box<Self>,
    },
}

thread_local! {
    static WIRE_VAL_DECODE_DEPTH: Cell<usize> = const { Cell::new(0) };
    static WIRE_VAL_DEPTH_EXCEEDED: Cell<bool> = const { Cell::new(false) };
    static EXTENSIONS_LIMIT_EXCEEDED: Cell<bool> = const { Cell::new(false) };
}

fn decode_postcard_bounded<T: serde::de::DeserializeOwned>(
    raw: &[u8],
) -> Result<T, KayotrcError> {
    WIRE_VAL_DEPTH_EXCEEDED.with(|flag| flag.set(false));
    EXTENSIONS_LIMIT_EXCEEDED.with(|flag| flag.set(false));
    let res = kayo_par::with_worker_stack(|| postcard::from_bytes(raw));
    match res {
        Ok(val) => Ok(val),
        Err(e) => {
            if WIRE_VAL_DEPTH_EXCEEDED.with(|flag| flag.replace(false)) {
                Err(KayotrcError::LimitExceeded(format!(
                    "WireVal nesting depth exceeds MAX_WIRE_VAL_DEPTH ({MAX_WIRE_VAL_DEPTH})"
                )))
            } else if EXTENSIONS_LIMIT_EXCEEDED.with(|flag| flag.replace(false)) {
                Err(KayotrcError::LimitExceeded(format!(
                    "KayotrcExtensions uncompressed payload exceeds MAX_EXTENSIONS_UNCOMPRESSED ({MAX_EXTENSIONS_UNCOMPRESSED})"
                )))
            } else {
                Err(KayotrcError::Codec(e.to_string()))
            }
        }
    }
}

struct WireValDepthGuard;

impl WireValDepthGuard {
    fn enter<E: serde::de::Error>() -> Result<Self, E> {
        let prev = WIRE_VAL_DECODE_DEPTH.with(|d| {
            let cur = d.get();
            d.set(cur + 1);
            cur
        });
        if prev > MAX_WIRE_VAL_DEPTH {
            WIRE_VAL_DECODE_DEPTH.with(|d| d.set(d.get().saturating_sub(1)));
            WIRE_VAL_DEPTH_EXCEEDED.with(|flag| flag.set(true));
            return Err(E::custom(format!(
                "WireVal nesting depth exceeds MAX_WIRE_VAL_DEPTH ({MAX_WIRE_VAL_DEPTH})"
            )));
        }
        Ok(Self)
    }
}

impl Drop for WireValDepthGuard {
    fn drop(&mut self) {
        WIRE_VAL_DECODE_DEPTH.with(|d| d.set(d.get().saturating_sub(1)));
    }
}

#[derive(Deserialize)]
#[serde(rename = "WireVal")]
enum WireValDe {
    Unit,
    Bool(bool),
    Z(WireBigInt),
    Int(WireIntWidth, i128),
    U256([u64; 4]),
    F32(u32),
    F64(u64),
    Bytes(Vec<u8>),
    Str(String),
    Some(Box<WireVal>),
    None,
    Ok(Box<WireVal>),
    Err(Box<WireVal>),
    Tuple(Box<WireVal>, Box<WireVal>),
    List(Vec<WireVal>),
    Map(Vec<(WireVal, WireVal)>),
    Set(Vec<WireVal>),
    Struct {
        name: String,
        fields: BTreeMap<String, WireVal>,
    },
    Ctor {
        enum_name: String,
        variant: String,
        args: Vec<WireVal>,
    },
    CtorStruct {
        enum_name: String,
        variant: String,
        fields: BTreeMap<String, WireVal>,
    },
    Step {
        machine: String,
        tapes: BTreeMap<String, WireVal>,
        state: Box<WireVal>,
        event: Box<WireVal>,
    },
}

impl<'de> Deserialize<'de> for WireVal {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let _guard = WireValDepthGuard::enter::<D::Error>()?;
        let inner = kayo_par::with_stack(|| WireValDe::deserialize(deserializer))?;
        Ok(match inner {
            WireValDe::Unit => Self::Unit,
            WireValDe::Bool(b) => Self::Bool(b),
            WireValDe::Z(z) => Self::Z(z),
            WireValDe::Int(w, n) => Self::Int(w, n),
            WireValDe::U256(u) => Self::U256(u),
            WireValDe::F32(f) => Self::F32(f),
            WireValDe::F64(f) => Self::F64(f),
            WireValDe::Bytes(b) => Self::Bytes(b),
            WireValDe::Str(s) => Self::Str(s),
            WireValDe::Some(v) => Self::Some(v),
            WireValDe::None => Self::None,
            WireValDe::Ok(v) => Self::Ok(v),
            WireValDe::Err(e) => Self::Err(e),
            WireValDe::Tuple(a, b) => Self::Tuple(a, b),
            WireValDe::List(xs) => Self::List(xs),
            WireValDe::Map(m) => Self::Map(m),
            WireValDe::Set(s) => Self::Set(s),
            WireValDe::Struct { name, fields } => Self::Struct { name, fields },
            WireValDe::Ctor {
                enum_name,
                variant,
                args,
            } => Self::Ctor {
                enum_name,
                variant,
                args,
            },
            WireValDe::CtorStruct {
                enum_name,
                variant,
                fields,
            } => Self::CtorStruct {
                enum_name,
                variant,
                fields,
            },
            WireValDe::Step {
                machine,
                tapes,
                state,
                event,
            } => Self::Step {
                machine,
                tapes,
                state,
                event,
            },
        })
    }
}

impl WireVal {
    /// Converts a runtime [`Val`] into a bounded [`WireVal`].
    ///
    /// # Errors
    ///
    /// Returns [`KayotrcError::LimitExceeded`] if `val` exceeds [`MAX_WIRE_VAL_DEPTH`], or
    /// [`KayotrcError::Malformed`] if a fixed-width integer is out of range.
    pub fn from_val(val: &Val) -> Result<Self, KayotrcError> {
        kayo_par::with_worker_stack(|| Self::from_val_depth(val, 0))
    }

    fn from_val_depth(val: &Val, depth: usize) -> Result<Self, KayotrcError> {
        if depth > MAX_WIRE_VAL_DEPTH {
            return Err(KayotrcError::LimitExceeded(format!(
                "Val nesting depth exceeds {MAX_WIRE_VAL_DEPTH}"
            )));
        }
        let next = depth + 1;
        Ok(match val {
            Val::Unit => Self::Unit,
            Val::Bool(b) => Self::Bool(*b),
            Val::Z(n) => Self::Z(WireBigInt::from_kayo_int(n)),
            Val::Int(w, n) => {
                let wire_w = WireIntWidth::try_from(*w)?;
                let _ = validate_fixed_int_bounds(wire_w, *n)?;
                Self::Int(wire_w, *n)
            }
            Val::U256(u) => Self::U256(u.0),
            Val::F32(f) => Self::F32(f.to_bits()),
            Val::F64(f) => Self::F64(f.to_bits()),
            Val::Bytes(bs) => Self::Bytes((**bs).clone()),
            Val::Str(s) => Self::Str((**s).clone()),
            Val::Some(v) => Self::Some(Box::new(Self::from_val_depth(v, next)?)),
            Val::None => Self::None,
            Val::Ok(v) => Self::Ok(Box::new(Self::from_val_depth(v, next)?)),
            Val::Err(e) => Self::Err(Box::new(Self::from_val_depth(e, next)?)),
            Val::Tuple(a, b) => Self::Tuple(
                Box::new(Self::from_val_depth(a, next)?),
                Box::new(Self::from_val_depth(b, next)?),
            ),
            Val::List(xs) => {
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(Self::from_val_depth(x, next)?);
                }
                Self::List(out)
            }
            Val::Map(m) => {
                let mut out = Vec::with_capacity(m.len());
                for (k, v) in m.iter() {
                    out.push((
                        Self::from_val_depth(k, next)?,
                        Self::from_val_depth(v, next)?,
                    ));
                }
                Self::Map(out)
            }
            Val::Set(s) => {
                let mut out = Vec::with_capacity(s.len());
                for x in s.iter() {
                    out.push(Self::from_val_depth(x, next)?);
                }
                Self::Set(out)
            }
            Val::Struct(s) => {
                let mut fields = BTreeMap::new();
                for (k, v) in &s.fields {
                    fields.insert(k.clone(), Self::from_val_depth(v, next)?);
                }
                Self::Struct {
                    name: s.name.clone(),
                    fields,
                }
            }
            Val::Ctor(c) => {
                let mut args = Vec::with_capacity(c.args.len());
                for a in &c.args {
                    args.push(Self::from_val_depth(a, next)?);
                }
                Self::Ctor {
                    enum_name: c.enum_name.clone(),
                    variant: c.variant.clone(),
                    args,
                }
            }
            Val::CtorStruct(c) => {
                let mut fields = BTreeMap::new();
                for (k, v) in &c.fields {
                    fields.insert(k.clone(), Self::from_val_depth(v, next)?);
                }
                Self::CtorStruct {
                    enum_name: c.enum_name.clone(),
                    variant: c.variant.clone(),
                    fields,
                }
            }
            Val::Step(s) => {
                let mut tapes = BTreeMap::new();
                for (k, v) in &s.tapes {
                    tapes.insert(k.clone(), Self::from_val_depth(v, next)?);
                }
                Self::Step {
                    machine: s.machine.clone(),
                    tapes,
                    state: Box::new(Self::from_val_depth(&s.state, next)?),
                    event: Box::new(Self::from_val_depth(&s.event, next)?),
                }
            }
        })
    }

    /// Converts this [`WireVal`] back into a validated runtime [`Val`].
    ///
    /// # Errors
    ///
    /// Returns [`KayotrcError::LimitExceeded`] if nesting exceeds [`MAX_WIRE_VAL_DEPTH`], or
    /// [`KayotrcError::Malformed`] if integer widths/bigints are invalid.
    pub fn into_val(self) -> Result<Val, KayotrcError> {
        kayo_par::with_worker_stack(|| self.into_val_depth(0))
    }

    fn into_val_depth(self, depth: usize) -> Result<Val, KayotrcError> {
        if depth > MAX_WIRE_VAL_DEPTH {
            return Err(KayotrcError::LimitExceeded(format!(
                "WireVal nesting depth exceeds {MAX_WIRE_VAL_DEPTH}"
            )));
        }
        let next = depth + 1;
        Ok(match self {
            Self::Unit => Val::Unit,
            Self::Bool(b) => Val::Bool(b),
            Self::Z(n) => Val::Z(n.into_kayo_int()?),
            Self::Int(w, n) => Val::Int(validate_fixed_int_bounds(w, n)?, n),
            Self::U256(limbs) => Val::U256(KayoU256(limbs)),
            Self::F32(bits) => Val::F32(KayoF32::from_bits(bits)),
            Self::F64(bits) => Val::F64(KayoF64::from_bits(bits)),
            Self::Bytes(bs) => Val::Bytes(Arc::new(bs)),
            Self::Str(s) => Val::Str(Arc::new(s)),
            Self::Some(v) => Val::Some(Box::new(v.into_val_depth(next)?)),
            Self::None => Val::None,
            Self::Ok(v) => Val::Ok(Box::new(v.into_val_depth(next)?)),
            Self::Err(e) => Val::Err(Box::new(e.into_val_depth(next)?)),
            Self::Tuple(a, b) => Val::Tuple(
                Box::new(a.into_val_depth(next)?),
                Box::new(b.into_val_depth(next)?),
            ),
            Self::List(xs) => {
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    out.push(x.into_val_depth(next)?);
                }
                Val::List(out.into())
            }
            Self::Map(entries) => {
                let mut out = BTreeMap::new();
                for (k, v) in entries {
                    out.insert(k.into_val_depth(next)?, v.into_val_depth(next)?);
                }
                Val::Map(Arc::new(out))
            }
            Self::Set(items) => {
                let mut out = BTreeSet::new();
                for x in items {
                    out.insert(x.into_val_depth(next)?);
                }
                Val::Set(Arc::new(out))
            }
            Self::Struct { name, fields } => {
                let mut out = BTreeMap::new();
                for (k, v) in fields {
                    out.insert(k, v.into_val_depth(next)?);
                }
                Val::Struct(Arc::new(StructVal { name, fields: out }))
            }
            Self::Ctor {
                enum_name,
                variant,
                args,
            } => {
                let mut out = Vec::with_capacity(args.len());
                for a in args {
                    out.push(a.into_val_depth(next)?);
                }
                Val::Ctor(Arc::new(CtorVal {
                    enum_name,
                    variant,
                    args: out,
                }))
            }
            Self::CtorStruct {
                enum_name,
                variant,
                fields,
            } => {
                let mut out = BTreeMap::new();
                for (k, v) in fields {
                    out.insert(k, v.into_val_depth(next)?);
                }
                Val::CtorStruct(Arc::new(CtorStructVal {
                    enum_name,
                    variant,
                    fields: out,
                }))
            }
            Self::Step {
                machine,
                tapes,
                state,
                event,
            } => {
                let mut out_tapes = BTreeMap::new();
                for (k, v) in tapes {
                    out_tapes.insert(k, v.into_val_depth(next)?);
                }
                Val::Step(Arc::new(StepVal {
                    machine,
                    tapes: out_tapes,
                    state: state.into_val_depth(next)?,
                    event: event.into_val_depth(next)?,
                }))
            }
        })
    }
}

/// Wire representation of [`EvalOutcome`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum WireEvalOutcome {
    /// Finished with a value.
    Finished(WireVal),
    /// Refused with canonical refusal reason.
    Refused(String),
    /// Resource limit exhausted.
    Incomplete {
        /// Canonical reason string.
        reason: String,
    },
    /// Soundness fault detected.
    SoundnessFault {
        /// Fault detail.
        reason: String,
    },
}

impl WireEvalOutcome {
    fn from_outcome(outcome: &EvalOutcome) -> Result<Self, KayotrcError> {
        Ok(match outcome {
            EvalOutcome::Finished(v) => Self::Finished(WireVal::from_val(v)?),
            EvalOutcome::Refused(r) => Self::Refused(r.clone()),
            EvalOutcome::Incomplete { reason } => Self::Incomplete {
                reason: reason.clone(),
            },
            EvalOutcome::SoundnessFault { reason } => Self::SoundnessFault {
                reason: reason.clone(),
            },
        })
    }

    fn into_outcome(self) -> Result<EvalOutcome, KayotrcError> {
        Ok(match self {
            Self::Finished(v) => EvalOutcome::Finished(v.into_val()?),
            Self::Refused(r) => EvalOutcome::Refused(r),
            Self::Incomplete { reason } => EvalOutcome::Incomplete { reason },
            Self::SoundnessFault { reason } => EvalOutcome::SoundnessFault { reason },
        })
    }
}

/// Terminal [`SessionStep`] allowed inside [`WireSavedSession`].
///
/// Structurally excludes [`SessionStep::Stepped`], enforcing the saved-session invariant by
/// construction.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum WireSessionEnd {
    /// No automatic rule or `handle` arm is enabled.
    Quiescent,
    /// Run stopped with a terminal outcome.
    Stopped(WireEvalOutcome),
}

impl WireSessionEnd {
    fn from_session_step(step: &SessionStep) -> Result<Self, KayotrcError> {
        match step {
            SessionStep::Stepped(_) => Err(KayotrcError::Malformed(
                "SavedSession::end cannot be SessionStep::Stepped".to_owned(),
            )),
            SessionStep::Quiescent => Ok(Self::Quiescent),
            SessionStep::Stopped(outcome) => Ok(Self::Stopped(WireEvalOutcome::from_outcome(
                outcome,
            )?)),
        }
    }

    fn into_session_step(self) -> Result<SessionStep, KayotrcError> {
        Ok(match self {
            Self::Quiescent => SessionStep::Quiescent,
            Self::Stopped(outcome) => SessionStep::Stopped(outcome.into_outcome()?),
        })
    }
}

/// Bounded serde/postcard wire representation of [`SavedSession`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WireSavedSession {
    /// Saved tape values.
    pub tapes: BTreeMap<String, WireVal>,
    /// Saved machine typestate value.
    pub state: WireVal,
    /// Total transitions taken since initialization.
    pub step_count: u64,
    /// Transitions taken in the current run to quiescence.
    pub run_steps: u64,
    /// Remaining call fuel.
    pub call_fuel: u64,
    /// Memoized top-level constant slots.
    pub consts: Vec<Option<WireVal>>,
    /// Optional terminal session state (`Stepped` is structurally forbidden).
    pub end: Option<WireSessionEnd>,
    /// Per-hook cassette replay cursors keyed by hook namespace.
    pub hook_cursors: BTreeMap<String, u64>,
}

impl WireSavedSession {
    /// Converts a [`SavedSession`] into its bounded wire form.
    ///
    /// # Errors
    ///
    /// Rejects [`SessionStep::Stepped`] in `end`, oversized `consts`, or values exceeding
    /// [`MAX_WIRE_VAL_DEPTH`].
    pub fn from_saved_session(saved: &SavedSession) -> Result<Self, KayotrcError> {
        if saved.consts().len() > MAX_SAVED_CONSTS {
            return Err(KayotrcError::LimitExceeded(format!(
                "SavedSession consts length {} exceeds cap {MAX_SAVED_CONSTS}",
                saved.consts().len()
            )));
        }
        let mut tapes = BTreeMap::new();
        for (k, v) in saved.tapes() {
            tapes.insert(k.clone(), WireVal::from_val(v)?);
        }
        let state = WireVal::from_val(saved.state())?;
        let mut consts = Vec::with_capacity(saved.consts().len());
        for slot in saved.consts() {
            consts.push(slot.as_ref().map(WireVal::from_val).transpose()?);
        }
        let end = saved
            .end()
            .map(WireSessionEnd::from_session_step)
            .transpose()?;
        let mut hook_cursors = BTreeMap::new();
        for (hook, &cursor) in saved.hook_cursors() {
            let cur_u64 = u64::try_from(cursor).map_err(|_| {
                KayotrcError::LimitExceeded(format!("hook cursor for `{hook}` overflows u64"))
            })?;
            hook_cursors.insert(hook.clone(), cur_u64);
        }
        Ok(Self {
            tapes,
            state,
            step_count: saved.step_count(),
            run_steps: saved.run_steps(),
            call_fuel: saved.call_fuel(),
            consts,
            end,
            hook_cursors,
        })
    }

    /// Converts this wire session back into a [`SavedSession`], validating `consts` length
    /// against `expected_consts_len` when provided.
    ///
    /// # Errors
    ///
    /// Returns [`KayotrcError`] if `consts` length exceeds [`MAX_SAVED_CONSTS`] or does not match
    /// `expected_consts_len`, if any [`WireVal`] fails validation, or if a hook cursor overflows
    /// `usize`.
    pub fn into_saved_session(
        self,
        expected_consts_len: Option<usize>,
    ) -> Result<SavedSession, KayotrcError> {
        if self.consts.len() > MAX_SAVED_CONSTS {
            return Err(KayotrcError::LimitExceeded(format!(
                "WireSavedSession consts length {} exceeds cap {MAX_SAVED_CONSTS}",
                self.consts.len()
            )));
        }
        if let Some(expected) = expected_consts_len
            && self.consts.len() != expected
        {
            return Err(KayotrcError::Malformed(format!(
                "WireSavedSession consts length mismatch: expected {expected}, got {}",
                self.consts.len()
            )));
        }
        let mut tapes = BTreeMap::new();
        for (k, v) in self.tapes {
            tapes.insert(k, v.into_val()?);
        }
        let state = self.state.into_val()?;
        let mut consts = Vec::with_capacity(self.consts.len());
        for slot in self.consts {
            consts.push(slot.map(WireVal::into_val).transpose()?);
        }
        let end = self.end.map(WireSessionEnd::into_session_step).transpose()?;
        let mut hook_cursors = BTreeMap::new();
        for (hook, cur) in self.hook_cursors {
            let idx = usize::try_from(cur).map_err(|_| {
                KayotrcError::LimitExceeded(format!("hook cursor {cur} for `{hook}` overflows usize"))
            })?;
            hook_cursors.insert(hook, idx);
        }
        Ok(SavedSession::from_parts(
            tapes,
            state,
            self.step_count,
            self.run_steps,
            self.call_fuel,
            consts,
            end,
            hook_cursors,
        ))
    }

    /// Encodes this wire session as a zstd-L3 compressed postcard blob.
    ///
    /// # Errors
    ///
    /// Returns [`KayotrcError`] on serialization failure, cap overflow, or compression error.
    pub fn encode_zstd(&self) -> Result<Vec<u8>, KayotrcError> {
        let raw = postcard::to_allocvec(self).map_err(|e| KayotrcError::Codec(e.to_string()))?;
        if raw.len() > MAX_CHECKPOINT_UNCOMPRESSED {
            return Err(KayotrcError::LimitExceeded(format!(
                "checkpoint uncompressed size {} exceeds {MAX_CHECKPOINT_UNCOMPRESSED}",
                raw.len()
            )));
        }
        zstd::encode_all(raw.as_slice(), 3).map_err(KayotrcError::Io)
    }

    /// Decodes a zstd-compressed [`WireSavedSession`] strictly via [`decode_bounded`].
    ///
    /// # Errors
    ///
    /// Returns [`KayotrcError`] if decompression exceeds [`MAX_CHECKPOINT_UNCOMPRESSED`] or
    /// postcard decoding fails.
    pub fn decode_zstd_bounded(compressed: &[u8]) -> Result<Self, KayotrcError> {
        let raw = decode_bounded(compressed, MAX_CHECKPOINT_UNCOMPRESSED)
            .map_err(|e| KayotrcError::LimitExceeded(format!("checkpoint decode failed: {e}")))?;
        decode_postcard_bounded(&raw)
    }
}

// ============================================================================
// Wire trace metadata, actions, and steps
// ============================================================================

/// Wire encoding of [`NormativeLimits`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct WireNormativeLimits {
    /// Maximum automatic steps per resume.
    pub machine_steps: u64,
    /// Maximum non-tail call depth.
    pub call_depth: u64,
    /// Maximum call fuel.
    pub call_fuel: u64,
}

impl From<NormativeLimits> for WireNormativeLimits {
    fn from(l: NormativeLimits) -> Self {
        Self {
            machine_steps: l.machine_steps,
            call_depth: u64::try_from(l.call_depth).unwrap_or(u64::MAX),
            call_fuel: l.call_fuel,
        }
    }
}

impl TryFrom<WireNormativeLimits> for NormativeLimits {
    type Error = KayotrcError;

    fn try_from(w: WireNormativeLimits) -> Result<Self, Self::Error> {
        let call_depth = usize::try_from(w.call_depth).map_err(|_| {
            KayotrcError::LimitExceeded(format!("call_depth {} overflows usize", w.call_depth))
        })?;
        Ok(Self {
            machine_steps: w.machine_steps,
            call_depth,
            call_fuel: w.call_fuel,
        })
    }
}

/// Wire encoding of [`TraceEnd`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum WireTraceEnd {
    /// Every action completed cleanly.
    Ok,
    /// Refused with canonical reason.
    Refused(String),
    /// Host wall-clock timeout.
    Timeout,
    /// Resource limit exhausted.
    Incomplete(String),
    /// Soundness fault encountered.
    SoundnessFault(String),
}

impl From<&TraceEnd> for WireTraceEnd {
    fn from(end: &TraceEnd) -> Self {
        match end {
            TraceEnd::Ok => Self::Ok,
            TraceEnd::Refused(r) => Self::Refused(r.clone()),
            TraceEnd::Timeout => Self::Timeout,
            TraceEnd::Incomplete(r) => Self::Incomplete(r.clone()),
            TraceEnd::SoundnessFault(r) => Self::SoundnessFault(r.clone()),
        }
    }
}

impl From<&WireTraceEnd> for TraceEnd {
    fn from(end: &WireTraceEnd) -> Self {
        match end {
            WireTraceEnd::Ok => Self::Ok,
            WireTraceEnd::Refused(r) => Self::Refused(r.clone()),
            WireTraceEnd::Timeout => Self::Timeout,
            WireTraceEnd::Incomplete(r) => Self::Incomplete(r.clone()),
            WireTraceEnd::SoundnessFault(r) => Self::SoundnessFault(r.clone()),
        }
    }
}

/// Wire encoding of [`ReplayAction`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum WireReplayAction {
    /// Fires input rule `rule` with `args`.
    Invoke {
        /// Rule name.
        rule: String,
        /// Typed arguments.
        args: Vec<WireVal>,
    },
    /// Runs automatic rules to quiescence.
    Resume,
    /// Runs at most `max_steps` automatic rules.
    ResumeSteps {
        /// Maximum automatic steps.
        max_steps: u64,
    },
}

impl WireReplayAction {
    /// Converts a [`ReplayAction`] into wire form.
    ///
    /// # Errors
    ///
    /// Returns [`KayotrcError`] if any argument exceeds [`MAX_WIRE_VAL_DEPTH`].
    pub fn from_action(action: &ReplayAction) -> Result<Self, KayotrcError> {
        Ok(match action {
            ReplayAction::Invoke { rule, args } => Self::Invoke {
                rule: rule.clone(),
                args: args
                    .iter()
                    .map(WireVal::from_val)
                    .collect::<Result<Vec<_>, _>>()?,
            },
            ReplayAction::Resume => Self::Resume,
            ReplayAction::ResumeSteps { max_steps } => Self::ResumeSteps {
                max_steps: *max_steps,
            },
        })
    }

    /// Converts this wire action back into a [`ReplayAction`].
    ///
    /// # Errors
    ///
    /// Returns [`KayotrcError`] if any argument fails validation.
    pub fn into_action(self) -> Result<ReplayAction, KayotrcError> {
        Ok(match self {
            Self::Invoke { rule, args } => ReplayAction::Invoke {
                rule,
                args: args
                    .into_iter()
                    .map(WireVal::into_val)
                    .collect::<Result<Vec<_>, _>>()?,
            },
            Self::Resume => ReplayAction::Resume,
            Self::ResumeSteps { max_steps } => ReplayAction::ResumeSteps { max_steps },
        })
    }
}

/// Recorded crash/boot incarnation epoch inside a `KAYOTRC` header.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct KayotrcIncarnation {
    /// Zero-based incarnation epoch (`0` = initial boot).
    pub incarnation: u64,
    /// First global step index in this incarnation (inclusive).
    pub start_step: u64,
    /// Last global step index in this incarnation (inclusive).
    pub end_step: u64,
    /// Hardware faults `(tape_name, fault_val)` injected at reboot.
    pub crash_faults: Vec<(String, WireVal)>,
}

/// Recorded step stored inside a `KAYOTRC` chunk.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WireStepEntry {
    /// Global zero-based step index.
    pub step_index: u64,
    /// Incarnation epoch (`0` for non-crash traces).
    pub incarnation: u64,
    /// Fired rule name (or `"kayo::init"` / `"kayo::crash"`).
    pub rule_name: String,
    /// Rule arguments (empty for automatic rules).
    pub inputs: Vec<WireVal>,
    /// Tape values after this step.
    pub tapes: BTreeMap<String, WireVal>,
    /// Typestate value after this step (`WireVal::Unit` for stateless machines).
    pub state: WireVal,
    /// Events emitted during this step.
    pub events: Vec<WireVal>,
    /// Compact list of `DimId`s that mutated at this step relative to `step_index - 1`.
    pub changed_dims: SmallVec<[u32; 8]>,
}

/// Uncompressed payload of one `KAYOTRC` 4,096-entry chunk.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct KayotrcChunk {
    /// Replay actions belonging to this chunk.
    pub actions: Vec<WireReplayAction>,
    /// Recorded trace steps belonging to this chunk.
    pub steps: Vec<WireStepEntry>,
}

/// Directory entry for one zstd-L3 compressed chunk in a `KAYOTRC` archive.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ChunkEntry {
    /// First global step index covered by this chunk.
    pub start_step: u64,
    /// Number of steps/actions stored in this chunk.
    pub action_count: u32,
    /// Byte offset of the compressed chunk payload from the start of the `.ktrc` file.
    pub offset: u64,
    /// Byte length of the compressed zstd-L3 payload.
    pub compressed_len: u32,
    /// Expected byte length after decompression.
    pub uncompressed_len: u32,
    /// BLAKE3 digest of the uncompressed postcard payload.
    pub blake3: [u8; 32],
}

/// Directory entry for one embedded zstd-L3 [`WireSavedSession`] checkpoint.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CheckpointEntry {
    /// Global trace step index captured by this checkpoint.
    pub step: u64,
    /// Action index corresponding to this checkpoint.
    pub action_index: u64,
    /// Number of steps already consumed within `action_index` (non-zero for mid-`Resume` /
    /// mid-`ResumeSteps` checkpoints).
    pub action_steps_consumed: u64,
    /// Cumulative call fuel consumed up to this checkpoint.
    pub fuel_consumed: u64,
    /// Byte offset of the compressed checkpoint payload from the start of the `.ktrc` file.
    pub offset: u64,
    /// Byte length of the compressed zstd-L3 payload.
    pub compressed_len: u32,
    /// Expected byte length after decompression.
    pub uncompressed_len: u32,
    /// BLAKE3 digest of the uncompressed postcard payload.
    pub blake3: [u8; 32],
}

// ============================================================================
// 2-level DimId mutation index
// ============================================================================

/// Interned identifier for a trace dimension (tape name or `kayo::state`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct DimId(pub u32);

/// Level-2 storage for steps where a single [`DimId`] mutated.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum DimChangeList {
    /// Sorted list of modified step indices, chosen when `< 25%` of steps mutated this dim.
    Sparse(Vec<u32>),
    /// Packed 1-bit-per-step bitset, chosen when `>= 25%` of steps mutated this dim.
    DenseBitset(Vec<u64>),
}

/// Per-dimension 2-level index combining Level-1 segment dirty bitset and Level-2 step index.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DimIndexEntry {
    /// Level-1 bitset: bit `seg` is set iff this dimension mutated at any step in
    /// `[seg * segment_size, (seg + 1) * segment_size)`.
    pub dirty_segments: Vec<u64>,
    /// Level-2 exact step positions.
    pub changes: DimChangeList,
}

/// 2-level dimension mutation index enabling O(log n) `last_change` / `next_change` lookups.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DimIndex {
    /// Steps per Level-1 dirty segment (typically [`KAYOTRC_SEGMENT_STEPS`] = 512).
    pub segment_size: u32,
    /// Total number of steps in the indexed trace.
    pub total_steps: u64,
    /// Entries indexed by `DimId.0`.
    pub entries: Vec<DimIndexEntry>,
}

impl DimIndex {
    /// Builds a 2-level [`DimIndex`] from sorted per-dimension mutation step lists.
    ///
    /// Dimensions mutating in fewer than 25% of steps are stored as [`DimChangeList::Sparse`];
    /// higher-frequency dimensions switch automatically to [`DimChangeList::DenseBitset`].
    ///
    /// # Errors
    ///
    /// Returns [`KayotrcError::LimitExceeded`] if `per_dim_steps.len() > MAX_DIMS` or
    /// `total_steps > MAX_ACTIONS as u64`.
    pub fn build(
        total_steps: u64,
        segment_size: u32,
        per_dim_steps: &[Vec<u32>],
    ) -> Result<Self, KayotrcError> {
        if per_dim_steps.len() > MAX_DIMS {
            return Err(KayotrcError::LimitExceeded(format!(
                "dim count {} exceeds {MAX_DIMS}",
                per_dim_steps.len()
            )));
        }
        if total_steps > MAX_ACTIONS as u64 {
            return Err(KayotrcError::LimitExceeded(format!(
                "total_steps {total_steps} exceeds {MAX_ACTIONS}"
            )));
        }
        let seg_size = segment_size.max(1);
        let seg_count = usize::try_from(total_steps.div_ceil(u64::from(seg_size)))
            .map_err(|_| KayotrcError::LimitExceeded("segment count overflow".to_owned()))?;
        let seg_words = seg_count.div_ceil(64);
        let step_words = usize::try_from(total_steps.div_ceil(64))
            .map_err(|_| KayotrcError::LimitExceeded("step bitset overflow".to_owned()))?;

        let mut entries = Vec::with_capacity(per_dim_steps.len());
        for steps in per_dim_steps {
            let mut dirty_segments = vec![0_u64; seg_words];
            for &step in steps {
                let seg = (step / seg_size) as usize;
                let word = seg / 64;
                if let Some(slot) = dirty_segments.get_mut(word) {
                    *slot |= 1_u64 << (seg % 64);
                }
            }
            let use_sparse = (steps.len() as u64).saturating_mul(4) < total_steps;
            let changes = if use_sparse {
                DimChangeList::Sparse(steps.clone())
            } else {
                let mut bits = vec![0_u64; step_words];
                for &step in steps {
                    let idx = step as usize;
                    if let Some(slot) = bits.get_mut(idx / 64) {
                        *slot |= 1_u64 << (idx % 64);
                    }
                }
                DimChangeList::DenseBitset(bits)
            };
            entries.push(DimIndexEntry {
                dirty_segments,
                changes,
            });
        }

        Ok(Self {
            segment_size: seg_size,
            total_steps,
            entries,
        })
    }

    /// Returns `true` if `dim` mutated anywhere within segment `seg_idx`.
    #[must_use]
    pub fn is_segment_dirty(&self, dim: DimId, seg_idx: usize) -> bool {
        let Some(entry) = self.entries.get(dim.0 as usize) else {
            return false;
        };
        entry
            .dirty_segments
            .get(seg_idx / 64)
            .is_some_and(|w| (*w & (1_u64 << (seg_idx % 64))) != 0)
    }

    /// Returns the greatest step `<= step` at which `dim` mutated, or `None` if `dim` never
    /// mutated at or before `step`.
    ///
    /// Runs in O(log n) via `partition_point` for sparse dimensions and skips clean segments via
    /// Level-1 `dirty_segments` for dense dimensions.
    #[must_use]
    pub fn last_change(&self, dim: DimId, step: u64) -> Option<u64> {
        let entry = self.entries.get(dim.0 as usize)?;
        if self.total_steps == 0 {
            return None;
        }
        let clamped = step.min(self.total_steps - 1);
        match &entry.changes {
            DimChangeList::Sparse(steps) => {
                let pos = steps.partition_point(|&s| u64::from(s) <= clamped);
                pos.checked_sub(1).and_then(|i| steps.get(i).copied()).map(u64::from)
            }
            DimChangeList::DenseBitset(words) => {
                let seg_size = u64::from(self.segment_size.max(1));
                let mut seg = clamped / seg_size;
                loop {
                    if self.is_segment_dirty(dim, usize::try_from(seg).ok()?) {
                        let seg_lo = seg * seg_size;
                        let seg_hi = ((seg + 1) * seg_size - 1).min(clamped);
                        if let Some(found) = last_set_bit_in_range(words, seg_lo, seg_hi) {
                            return Some(found);
                        }
                    }
                    if seg == 0 {
                        return None;
                    }
                    seg -= 1;
                }
            }
        }
    }

    /// Returns the greatest step strictly `< step` at which `dim` mutated.
    #[must_use]
    pub fn prev_change(&self, dim: DimId, step: u64) -> Option<u64> {
        step.checked_sub(1).and_then(|s| self.last_change(dim, s))
    }

    /// Returns the smallest step strictly `> step` at which `dim` mutated.
    #[must_use]
    pub fn next_change(&self, dim: DimId, step: u64) -> Option<u64> {
        let entry = self.entries.get(dim.0 as usize)?;
        let target = step.checked_add(1)?;
        if target >= self.total_steps {
            return None;
        }
        match &entry.changes {
            DimChangeList::Sparse(steps) => {
                let pos = steps.partition_point(|&s| u64::from(s) < target);
                steps.get(pos).copied().map(u64::from)
            }
            DimChangeList::DenseBitset(words) => {
                let seg_size = u64::from(self.segment_size.max(1));
                let max_seg = (self.total_steps - 1) / seg_size;
                let mut seg = target / seg_size;
                while seg <= max_seg {
                    if self.is_segment_dirty(dim, usize::try_from(seg).ok()?) {
                        let seg_lo = (seg * seg_size).max(target);
                        let seg_hi = ((seg + 1) * seg_size - 1).min(self.total_steps - 1);
                        if let Some(found) = first_set_bit_in_range(words, seg_lo, seg_hi) {
                            return Some(found);
                        }
                    }
                    seg += 1;
                }
                None
            }
        }
    }
}

fn last_set_bit_in_range(words: &[u64], lo: u64, hi: u64) -> Option<u64> {
    if lo > hi {
        return None;
    }
    let lo_word = usize::try_from(lo / 64).ok()?;
    let hi_word = usize::try_from(hi / 64).ok()?;
    for w_idx in (lo_word..=hi_word).rev() {
        let mut word = *words.get(w_idx)?;
        if w_idx == hi_word {
            let hi_bit = (hi % 64) as u32;
            let mask = if hi_bit == 63 {
                u64::MAX
            } else {
                (1_u64 << (hi_bit + 1)) - 1
            };
            word &= mask;
        }
        if w_idx == lo_word {
            let lo_bit = (lo % 64) as u32;
            word &= u64::MAX << lo_bit;
        }
        if word != 0 {
            let bit = word.ilog2();
            return Some((w_idx as u64) * 64 + u64::from(bit));
        }
    }
    None
}

fn first_set_bit_in_range(words: &[u64], lo: u64, hi: u64) -> Option<u64> {
    if lo > hi {
        return None;
    }
    let lo_word = usize::try_from(lo / 64).ok()?;
    let hi_word = usize::try_from(hi / 64).ok()?;
    for w_idx in lo_word..=hi_word {
        let mut word = *words.get(w_idx)?;
        if w_idx == lo_word {
            let lo_bit = (lo % 64) as u32;
            word &= u64::MAX << lo_bit;
        }
        if w_idx == hi_word {
            let hi_bit = (hi % 64) as u32;
            let mask = if hi_bit == 63 {
                u64::MAX
            } else {
                (1_u64 << (hi_bit + 1)) - 1
            };
            word &= mask;
        }
        if word != 0 {
            let bit = word.trailing_zeros();
            return Some((w_idx as u64) * 64 + u64::from(bit));
        }
    }
    None
}

// ============================================================================
// KAYOTRC v2 extensions, header, trailing index, streaming writer, and reader
// ============================================================================

/// Wire-serializable multi-incarnation crash counterexample metadata stored inside
/// [`KayotrcExtensions`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WireCrashMeta {
    /// Entry file of the specification.
    pub entry: String,
    /// World-1 semantic digest of the specification.
    pub spec_world1_digest: String,
    /// Name of the refinement under test.
    pub refinement: String,
    /// Number of crashes in the counterexample.
    pub depth: u64,
    /// Classification of the failure.
    pub diagnosis: String,
    /// Observed disagreement between the implementation and the specification.
    pub observed_mismatch: String,
}

/// Wire-serializable refinement divergence & lockstep post-mortem metadata stored inside
/// [`KayotrcExtensions`].
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct WireRefinementMeta {
    /// Refinement name.
    pub name: String,
    /// Verdict string (e.g. `"Diverged"`).
    pub verdict: String,
    /// Step index in the concrete implementation trace where divergence occurred.
    pub step: u64,
    /// Observed field, tape, event, or return summary that disagreed.
    pub mismatched_field: String,
    /// Optional exact automatic step counts parallel to `actions` (`Some(n)` for `Resume`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub resume_steps: Vec<Option<u64>>,
    /// Optional specification machine name.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub spec_machine: Option<String>,
    /// Optional refinement `map` function name.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub map_fn: Option<String>,
    /// Step-by-step Impl <-> Spec frontier alignment entries.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub lockstep: Vec<LockstepEntry>,
    /// Surviving spec frontier states from the last matching step before divergence.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub last_good_spec_states: Vec<SpecStateSnapshot>,
    /// Per-candidate explanation JSON records for dead spec candidates.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub dead_spec_candidates_json: Vec<Value>,
}

/// Optional bounded zstd-L3 compressed metadata extensions stored in a `KAYOTRC` v2 header.
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct KayotrcExtensions {
    /// Multi-incarnation crash counterexample metadata (mirrors `#meta.kayo.crash`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub crash: Option<WireCrashMeta>,
    /// Refinement divergence & lockstep post-mortem metadata (mirrors `#meta.kayo.refinement`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub refinement: Option<WireRefinementMeta>,
}

mod extensions_zstd_codec {
    use super::{
        EXTENSIONS_LIMIT_EXCEEDED, KayotrcExtensions, MAX_EXTENSIONS_UNCOMPRESSED, decode_bounded,
    };
    use serde::{Deserialize as _, Deserializer, Serialize as _, Serializer};

    #[expect(
        clippy::ref_option,
        reason = "serde(with) serialize signature requires &Option<T>"
    )]
    pub fn serialize<S: Serializer>(
        ext: &Option<KayotrcExtensions>,
        serializer: S,
    ) -> Result<S::Ok, S::Error> {
        let compressed = match ext {
            None => None,
            Some(inner) => {
                let raw = serde_json::to_vec(inner).map_err(serde::ser::Error::custom)?;
                if raw.len() > MAX_EXTENSIONS_UNCOMPRESSED {
                    return Err(serde::ser::Error::custom(format!(
                        "KayotrcExtensions uncompressed size {} exceeds MAX_EXTENSIONS_UNCOMPRESSED ({MAX_EXTENSIONS_UNCOMPRESSED})",
                        raw.len()
                    )));
                }
                let z = zstd::encode_all(raw.as_slice(), 3).map_err(serde::ser::Error::custom)?;
                Some(z)
            }
        };
        compressed.serialize(serializer)
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(
        deserializer: D,
    ) -> Result<Option<KayotrcExtensions>, D::Error> {
        let compressed: Option<Vec<u8>> = Option::deserialize(deserializer)?;
        let Some(bytes) = compressed else {
            return Ok(None);
        };
        let raw = decode_bounded(&bytes, MAX_EXTENSIONS_UNCOMPRESSED).map_err(|e| {
            EXTENSIONS_LIMIT_EXCEEDED.with(|flag| flag.set(true));
            serde::de::Error::custom(format!("extensions zstd decode failed: {e}"))
        })?;
        let parsed: KayotrcExtensions =
            serde_json::from_slice(&raw).map_err(serde::de::Error::custom)?;
        Ok(Some(parsed))
    }
}

fn validate_inline_cassettes(
    cassettes: &BTreeMap<String, Vec<u8>>,
) -> Result<(), KayotrcError> {
    let mut total = 0_usize;
    for (hook, bytes) in cassettes {
        if bytes.len() > MAX_INLINE_CASSETTE_BYTES {
            return Err(KayotrcError::LimitExceeded(format!(
                "inline hook cassette `{hook}` size {} exceeds MAX_INLINE_CASSETTE_BYTES ({MAX_INLINE_CASSETTE_BYTES})",
                bytes.len()
            )));
        }
        total = total.saturating_add(bytes.len());
        if total > MAX_INLINE_CASSETTES_TOTAL_BYTES {
            return Err(KayotrcError::LimitExceeded(format!(
                "total inline hook cassettes size {total} exceeds MAX_INLINE_CASSETTES_TOTAL_BYTES ({MAX_INLINE_CASSETTES_TOTAL_BYTES})"
            )));
        }
    }
    Ok(())
}

/// Header metadata written at the start of a `KAYOTRC` v2 file.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct KayotrcHeader {
    /// Target machine name.
    pub machine: String,
    /// Executable-only machine digest or World-1 spec digest.
    pub spec_digest: String,
    /// Replay schema string (e.g. [`REPLAY_SCHEMA_V1`] or [`REPLAY_SCHEMA_V2`]).
    pub schema: String,
    /// Optional content digest of the source workspace that produced the trace.
    pub source_digest: Option<String>,
    /// Optional per-declaration digests (`"<ns>::<name>"` -> BLAKE3 hex) for offline
    /// O(|decls|) stale-digest diffs.
    pub def_digests: BTreeMap<String, String>,
    /// Optional CAS digest of the [`super::itf_replay::ReplaySpecSnapshot`] (`ElaboratedCore`).
    pub spec_snapshot_digest: Option<String>,
    /// Optional CAS digests of recorded Wasm hook tapes (`ArtifactKind::HookTape`), keyed by hook.
    pub hook_tape_digests: BTreeMap<String, String>,
    /// Bounded inline encoded [`HookCassette`] bytes keyed by hook name so standalone `.ktrc`
    /// archives remain 100% portable without the original CAS directory.
    pub inline_hook_cassettes: BTreeMap<String, Vec<u8>>,
    /// Dimension table mapping `DimId(i)` -> dimension name (e.g. `"x"`, `"kayo::state"`).
    pub dim_table: Vec<String>,
    /// Initial tape values.
    pub init_tapes: BTreeMap<String, WireVal>,
    /// Optional initial typestate variant name.
    pub init_state: Option<String>,
    /// Normative limits used during recording.
    pub limits: WireNormativeLimits,
    /// Total number of recorded steps in the trace.
    pub total_steps: u64,
    /// Total number of recorded replay actions in the trace.
    pub total_actions: u64,
    /// Trace termination reason.
    pub end: WireTraceEnd,
    /// Incarnation epochs (non-empty for multi-incarnation crash traces).
    pub incarnations: Vec<KayotrcIncarnation>,
    /// Optional bounded zstd-compressed crash/refinement extensions.
    #[serde(with = "extensions_zstd_codec")]
    pub extensions: Option<KayotrcExtensions>,
}

/// Trailing directory and 2-level `DimId` index stored at the end of a `KAYOTRC` v2 file.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct KayotrcIndex {
    /// Ordered 4,096-entry chunk directory.
    pub chunks: Vec<ChunkEntry>,
    /// Ordered periodic checkpoint directory.
    pub checkpoints: Vec<CheckpointEntry>,
    /// 2-level `DimId` mutation index.
    pub dim_index: DimIndex,
}

/// Input specification for writing a `KAYOTRC` v2 archive.
#[derive(Debug, Clone)]
pub struct KayotrcWriteInput {
    /// Target machine name.
    pub machine: String,
    /// Executable-only machine digest or World-1 spec digest.
    pub spec_digest: String,
    /// Replay schema string (`REPLAY_SCHEMA_V1` / `REPLAY_SCHEMA_V2`).
    pub schema: String,
    /// Optional source workspace content digest.
    pub source_digest: Option<String>,
    /// Optional per-declaration digests for offline O(|decls|) stale-digest diffs.
    pub def_digests: BTreeMap<String, String>,
    /// Optional CAS digest of the `ReplaySpecSnapshot`.
    pub spec_snapshot_digest: Option<String>,
    /// Optional CAS digests of recorded hook tapes.
    pub hook_tape_digests: BTreeMap<String, String>,
    /// Optional inline encoded [`HookCassette`] bytes keyed by hook name.
    pub inline_hook_cassettes: BTreeMap<String, Vec<u8>>,
    /// Initial tape values.
    pub init_tapes: BTreeMap<String, Val>,
    /// Optional initial typestate variant name.
    pub init_state: Option<String>,
    /// Normative execution limits.
    pub limits: NormativeLimits,
    /// Replay actions driving the trace.
    pub actions: Vec<ReplayAction>,
    /// Recorded trace steps (one per state, starting at step 0).
    pub steps: Vec<StepTraceEntry>,
    /// Optional per-step incarnation IDs (defaults to all `0` when empty).
    pub step_incarnations: Vec<u64>,
    /// Optional crash incarnation metadata.
    pub incarnations: Vec<KayotrcIncarnation>,
    /// Trace termination reason.
    pub end: TraceEnd,
    /// Optional periodic session checkpoints `(step, action_index, fuel_consumed, saved_session)`.
    pub checkpoints: Vec<(u64, u64, u64, SavedSession)>,
    /// Optional bounded zstd-compressed crash/refinement extensions.
    pub extensions: Option<KayotrcExtensions>,
}

impl KayotrcWriteInput {
    /// Constructs a [`KayotrcWriteInput`] directly from a [`MachineTraceRecorder`] and
    /// [`ReplayItfMeta`], automatically encoding any recorded `hooks_cassette` into
    /// `inline_hook_cassettes` and copying `source_digest` and `def_digests`.
    #[must_use]
    pub fn from_recorder_and_meta(
        trace: &MachineTraceRecorder,
        meta: &ReplayItfMeta,
    ) -> Self {
        let schema = if meta
            .actions
            .iter()
            .any(|a| matches!(a, ReplayAction::ResumeSteps { .. }))
        {
            REPLAY_SCHEMA_V2.to_owned()
        } else {
            REPLAY_SCHEMA_V1.to_owned()
        };
        let inline_hook_cassettes = meta
            .hooks_cassette
            .iter()
            .map(|(hook, cassette)| (hook.clone(), cassette.encode()))
            .collect();
        Self {
            machine: meta.machine.clone(),
            spec_digest: meta.machine_digest.clone(),
            schema,
            source_digest: meta.source_digest.clone(),
            def_digests: meta.def_digests.clone(),
            spec_snapshot_digest: meta.spec_snapshot_digest.clone(),
            hook_tape_digests: BTreeMap::new(),
            inline_hook_cassettes,
            init_tapes: meta.init_tapes.clone(),
            init_state: meta.init_state.clone(),
            limits: meta.limits,
            actions: meta.actions.clone(),
            steps: trace.steps().to_vec(),
            step_incarnations: Vec::new(),
            incarnations: Vec::new(),
            end: trace.end().clone(),
            checkpoints: Vec::new(),
            extensions: None,
        }
    }

    /// Constructs a multi-incarnation crash [`KayotrcWriteInput`] with `kayo::crash` boundary
    /// steps, per-step incarnation IDs, [`KayotrcIncarnation`] epochs, [`WireCrashMeta`], and
    /// optional [`ReplayItfMeta`].
    ///
    /// # Errors
    ///
    /// Returns [`KayotrcError`] if any crash fault value cannot be encoded as a [`WireVal`].
    #[expect(clippy::too_many_lines, reason = "multi-incarnation crash trace assembly")]
    pub fn from_crash_incarnations(
        machine: impl Into<String>,
        incarnations: &[CrashIncarnationInput<'_>],
        crash_meta: WireCrashMeta,
        replay_meta: Option<&ReplayItfMeta>,
    ) -> Result<Self, KayotrcError> {
        let mut steps: Vec<StepTraceEntry> = Vec::new();
        let mut step_incarnations: Vec<u64> = Vec::new();
        let mut header_incarnations: Vec<KayotrcIncarnation> = Vec::with_capacity(incarnations.len());

        for inc in incarnations {
            let inc_id = inc.incarnation as u64;
            let start_step = steps.len() as u64;
            let raw_steps = inc.trace.steps();

            let mut wire_faults = Vec::with_capacity(inc.crash_faults.len());
            for (tape, fault) in inc.crash_faults {
                wire_faults.push((tape.clone(), WireVal::from_val(fault)?));
            }

            if inc.incarnation > 0 {
                let fault_inputs: Vec<Val> = inc
                    .crash_faults
                    .iter()
                    .map(|(tape, fault)| {
                        Val::Struct(Arc::new(StructVal {
                            name: "CrashFault".to_owned(),
                            fields: BTreeMap::from([
                                ("tape".to_owned(), Val::Str(Arc::new(tape.clone()))),
                                ("fault".to_owned(), fault.clone()),
                            ]),
                        }))
                    })
                    .collect();
                let boundary_state = raw_steps
                    .first()
                    .map_or(Val::Unit, |s| s.state_after.clone());
                steps.push(StepTraceEntry {
                    step_index: steps.len(),
                    rule_name: "kayo::crash".to_owned(),
                    inputs: fault_inputs,
                    state_after: boundary_state,
                    emitted_events: Vec::new(),
                });
                step_incarnations.push(inc_id);

                let rest = match raw_steps {
                    [first, tail @ ..] if first.rule_name == "kayo::init" => tail,
                    all => all,
                };
                for st in rest {
                    let mut entry = st.clone();
                    entry.step_index = steps.len();
                    steps.push(entry);
                    step_incarnations.push(inc_id);
                }
            } else {
                for st in raw_steps {
                    let mut entry = st.clone();
                    entry.step_index = steps.len();
                    steps.push(entry);
                    step_incarnations.push(inc_id);
                }
            }

            if steps.len() as u64 > start_step {
                let end_step = (steps.len() as u64) - 1;
                header_incarnations.push(KayotrcIncarnation {
                    incarnation: inc_id,
                    start_step,
                    end_step,
                    crash_faults: wire_faults,
                });
            }
        }

        let end = incarnations
            .last()
            .map_or(TraceEnd::Ok, |inc| inc.trace.end().clone());
        let fallback_init_tapes = steps
            .first()
            .and_then(|s| match &s.state_after {
                Val::Step(sv) => Some(sv.tapes.clone()),
                _ => None,
            })
            .unwrap_or_default();

        let (
            machine_name,
            spec_digest,
            schema,
            source_digest,
            def_digests,
            spec_snapshot_digest,
            inline_hook_cassettes,
            init_tapes,
            init_state,
            limits,
            actions,
        ) = if let Some(meta) = replay_meta {
            let schema = if meta
                .actions
                .iter()
                .any(|a| matches!(a, ReplayAction::ResumeSteps { .. }))
            {
                REPLAY_SCHEMA_V2.to_owned()
            } else {
                REPLAY_SCHEMA_V1.to_owned()
            };
            let inline = meta
                .hooks_cassette
                .iter()
                .map(|(hook, cassette)| (hook.clone(), cassette.encode()))
                .collect();
            (
                meta.machine.clone(),
                meta.machine_digest.clone(),
                schema,
                meta.source_digest.clone(),
                meta.def_digests.clone(),
                meta.spec_snapshot_digest.clone(),
                inline,
                meta.init_tapes.clone(),
                meta.init_state.clone(),
                meta.limits,
                meta.actions.clone(),
            )
        } else {
            (
                machine.into(),
                crash_meta.spec_world1_digest.clone(),
                String::new(),
                None,
                BTreeMap::new(),
                None,
                BTreeMap::new(),
                fallback_init_tapes,
                None,
                NormativeLimits::DEFAULT,
                Vec::new(),
            )
        };

        Ok(Self {
            machine: machine_name,
            spec_digest,
            schema,
            source_digest,
            def_digests,
            spec_snapshot_digest,
            hook_tape_digests: BTreeMap::new(),
            inline_hook_cassettes,
            init_tapes,
            init_state,
            limits,
            actions,
            steps,
            step_incarnations,
            incarnations: header_incarnations,
            end,
            checkpoints: Vec::new(),
            extensions: Some(KayotrcExtensions {
                crash: Some(crash_meta),
                refinement: None,
            }),
        })
    }
}

/// Configuration for streaming [`KayotrcWriter`].
#[derive(Debug, Clone)]
pub struct KayotrcWriterConfig {
    /// Target machine name.
    pub machine: String,
    /// Executable-only machine digest or World-1 spec digest.
    pub spec_digest: String,
    /// Replay schema string (`REPLAY_SCHEMA_V1` / `REPLAY_SCHEMA_V2`).
    pub schema: String,
    /// Optional source workspace digest.
    pub source_digest: Option<String>,
    /// Optional per-declaration digests for offline stale-digest diffs.
    pub def_digests: BTreeMap<String, String>,
    /// Optional CAS digest of the `ReplaySpecSnapshot`.
    pub spec_snapshot_digest: Option<String>,
    /// Optional CAS digests of recorded hook tapes.
    pub hook_tape_digests: BTreeMap<String, String>,
    /// Optional inline encoded [`HookCassette`] bytes keyed by hook name.
    pub inline_hook_cassettes: BTreeMap<String, Vec<u8>>,
    /// Initial tape values.
    pub init_tapes: BTreeMap<String, Val>,
    /// Optional initial typestate variant name.
    pub init_state: Option<String>,
    /// Normative execution limits.
    pub limits: NormativeLimits,
    /// Optional crash incarnation metadata.
    pub incarnations: Vec<KayotrcIncarnation>,
    /// Trace termination reason (can be updated via [`KayotrcWriter::set_end`]).
    pub end: TraceEnd,
    /// Optional bounded zstd-compressed crash/refinement extensions.
    pub extensions: Option<KayotrcExtensions>,
    /// Automatic checkpoint step cadence for [`KayotrcWriter::push_step_with_session`]
    /// (defaults to [`CHECKPOINT_STEP_INTERVAL`] = 512; `0` disables automatic checkpoints).
    pub checkpoint_interval: u64,
}

impl KayotrcWriterConfig {
    /// Builds a [`KayotrcWriterConfig`] from a [`ReplayItfMeta`].
    #[must_use]
    pub fn from_replay_meta(meta: &ReplayItfMeta) -> Self {
        let schema = if meta
            .actions
            .iter()
            .any(|a| matches!(a, ReplayAction::ResumeSteps { .. }))
        {
            REPLAY_SCHEMA_V2.to_owned()
        } else {
            REPLAY_SCHEMA_V1.to_owned()
        };
        let inline_hook_cassettes = meta
            .hooks_cassette
            .iter()
            .map(|(hook, cassette)| (hook.clone(), cassette.encode()))
            .collect();
        Self {
            machine: meta.machine.clone(),
            spec_digest: meta.machine_digest.clone(),
            schema,
            source_digest: meta.source_digest.clone(),
            def_digests: meta.def_digests.clone(),
            spec_snapshot_digest: meta.spec_snapshot_digest.clone(),
            hook_tape_digests: BTreeMap::new(),
            inline_hook_cassettes,
            init_tapes: meta.init_tapes.clone(),
            init_state: meta.init_state.clone(),
            limits: meta.limits,
            incarnations: Vec::new(),
            end: TraceEnd::Ok,
            extensions: None,
            checkpoint_interval: CHECKPOINT_STEP_INTERVAL,
        }
    }
}

fn borrow_step_tapes_and_state(state_after: &Val) -> (Option<&BTreeMap<String, Val>>, &Val) {
    match state_after {
        Val::Step(step) => (Some(&step.tapes), &step.state),
        other => (None, other),
    }
}

/// Incremental streaming `KAYOTRC` v2 writer that flushes 4,096-step zstd-L3 chunks as steps
/// arrive, maintains the 2-level `DimId` index online, and supports periodic automatic
/// [`WireSavedSession`] checkpoints every [`CHECKPOINT_STEP_INTERVAL`] (512) steps.
#[derive(Debug)]
pub struct KayotrcWriter {
    machine: String,
    spec_digest: String,
    schema: String,
    source_digest: Option<String>,
    def_digests: BTreeMap<String, String>,
    spec_snapshot_digest: Option<String>,
    hook_tape_digests: BTreeMap<String, String>,
    inline_hook_cassettes: BTreeMap<String, Vec<u8>>,
    init_tapes: BTreeMap<String, WireVal>,
    init_state: Option<String>,
    limits: NormativeLimits,
    incarnations: Vec<KayotrcIncarnation>,
    end: TraceEnd,
    extensions: Option<KayotrcExtensions>,
    checkpoint_interval: u64,
    last_auto_checkpoint_step: Option<u64>,
    dim_table: Vec<String>,
    dim_lookup: FxHashMap<String, u32>,
    per_dim_changes: Vec<Vec<u32>>,
    prev_tapes: Option<BTreeMap<String, WireVal>>,
    prev_state: Option<WireVal>,
    total_steps: u64,
    total_actions: u64,
    pending_steps: Vec<WireStepEntry>,
    pending_actions: Vec<WireReplayAction>,
    body_buf: Vec<u8>,
    chunk_entries: Vec<ChunkEntry>,
    checkpoint_entries: Vec<CheckpointEntry>,
}

impl KayotrcWriter {
    /// Creates a new streaming [`KayotrcWriter`] from `config`.
    ///
    /// # Errors
    ///
    /// Returns [`KayotrcError`] if `inline_hook_cassettes` exceed normative bounds, initial tapes
    /// exceed [`MAX_DIMS`], or any initial tape value fails [`WireVal`] encoding.
    pub fn new(config: KayotrcWriterConfig) -> Result<Self, KayotrcError> {
        validate_inline_cassettes(&config.inline_hook_cassettes)?;
        let mut wire_init_tapes = BTreeMap::new();
        let mut dim_table = Vec::with_capacity(config.init_tapes.len());
        let mut dim_lookup = FxHashMap::default();
        let mut per_dim_changes = Vec::with_capacity(config.init_tapes.len());

        for (k, v) in &config.init_tapes {
            if dim_table.len() >= MAX_DIMS {
                return Err(KayotrcError::LimitExceeded(format!(
                    "dim count exceeds MAX_DIMS ({MAX_DIMS})"
                )));
            }
            let dim_id = u32::try_from(dim_table.len())
                .map_err(|_| KayotrcError::LimitExceeded("dim_id overflow".to_owned()))?;
            dim_table.push(k.clone());
            dim_lookup.insert(k.clone(), dim_id);
            per_dim_changes.push(Vec::new());
            wire_init_tapes.insert(k.clone(), WireVal::from_val(v)?);
        }

        Ok(Self {
            machine: config.machine,
            spec_digest: config.spec_digest,
            schema: config.schema,
            source_digest: config.source_digest,
            def_digests: config.def_digests,
            spec_snapshot_digest: config.spec_snapshot_digest,
            hook_tape_digests: config.hook_tape_digests,
            inline_hook_cassettes: config.inline_hook_cassettes,
            init_tapes: wire_init_tapes,
            init_state: config.init_state,
            limits: config.limits,
            incarnations: config.incarnations,
            end: config.end,
            extensions: config.extensions,
            checkpoint_interval: config.checkpoint_interval,
            last_auto_checkpoint_step: None,
            dim_table,
            dim_lookup,
            per_dim_changes,
            prev_tapes: None,
            prev_state: None,
            total_steps: 0,
            total_actions: 0,
            pending_steps: Vec::with_capacity(KAYOTRC_CHUNK_SIZE.min(256)),
            pending_actions: Vec::new(),
            body_buf: Vec::new(),
            chunk_entries: Vec::new(),
            checkpoint_entries: Vec::new(),
        })
    }

    fn intern_dim(&mut self, name: &str) -> Result<u32, KayotrcError> {
        if let Some(&id) = self.dim_lookup.get(name) {
            return Ok(id);
        }
        if self.dim_table.len() >= MAX_DIMS {
            return Err(KayotrcError::LimitExceeded(format!(
                "dim count exceeds MAX_DIMS ({MAX_DIMS})"
            )));
        }
        let id = u32::try_from(self.dim_table.len())
            .map_err(|_| KayotrcError::LimitExceeded("dim_id overflow".to_owned()))?;
        let owned = name.to_owned();
        self.dim_table.push(owned.clone());
        self.dim_lookup.insert(owned, id);
        self.per_dim_changes.push(Vec::new());
        Ok(id)
    }

    /// Appends one recorded trace step, computing `changed_dims` online and flushing a zstd-L3
    /// chunk whenever 4,096 steps accumulate.
    ///
    /// # Errors
    ///
    /// Returns [`KayotrcError`] if step/dimension/chunk limits are exceeded or encoding fails.
    pub fn push_step(&mut self, step: &StepTraceEntry, incarnation: u64) -> Result<(), KayotrcError> {
        if self.total_steps >= MAX_ACTIONS as u64 {
            return Err(KayotrcError::LimitExceeded(format!(
                "steps exceed MAX_ACTIONS ({MAX_ACTIONS})"
            )));
        }
        let step_idx = self.total_steps;
        let step_u32 = u32::try_from(step_idx)
            .map_err(|_| KayotrcError::LimitExceeded("step index overflows u32".to_owned()))?;

        let (tapes_opt, state_ref) = borrow_step_tapes_and_state(&step.state_after);
        let mut wire_tapes = BTreeMap::new();
        if let Some(tapes) = tapes_opt {
            for (k, v) in tapes {
                let _ = self.intern_dim(k)?;
                wire_tapes.insert(k.clone(), WireVal::from_val(v)?);
            }
        }
        let wire_state = WireVal::from_val(state_ref)?;
        if wire_state != WireVal::Unit {
            let _ = self.intern_dim("kayo::state")?;
        }

        let mut changed_dims: SmallVec<[u32; 8]> = SmallVec::new();
        if let (Some(prev_tapes), Some(prev_state)) = (&self.prev_tapes, &self.prev_state) {
            for (dim_idx, name) in self.dim_table.iter().enumerate() {
                let mutated = if name == "kayo::state" {
                    wire_state != *prev_state
                } else {
                    wire_tapes.get(name) != prev_tapes.get(name)
                };
                if mutated {
                    let dim_id = u32::try_from(dim_idx)
                        .map_err(|_| KayotrcError::LimitExceeded("dim_id overflow".to_owned()))?;
                    changed_dims.push(dim_id);
                    if let Some(bucket) = self.per_dim_changes.get_mut(dim_idx) {
                        bucket.push(step_u32);
                    }
                }
            }
        }

        let wire_inputs = step
            .inputs
            .iter()
            .map(WireVal::from_val)
            .collect::<Result<Vec<_>, _>>()?;
        let wire_events = step
            .emitted_events
            .iter()
            .map(WireVal::from_val)
            .collect::<Result<Vec<_>, _>>()?;

        self.prev_tapes = Some(wire_tapes.clone());
        self.prev_state = Some(wire_state.clone());

        self.pending_steps.push(WireStepEntry {
            step_index: step_idx,
            incarnation,
            rule_name: step.rule_name.clone(),
            inputs: wire_inputs,
            tapes: wire_tapes,
            state: wire_state,
            events: wire_events,
            changed_dims,
        });
        self.total_steps += 1;

        if self.pending_steps.len() >= KAYOTRC_CHUNK_SIZE {
            self.flush_chunk()?;
        }
        Ok(())
    }

    /// Appends one recorded trace step and automatically emits a compressed [`WireSavedSession`]
    /// checkpoint whenever the configured `checkpoint_interval` (default
    /// [`CHECKPOINT_STEP_INTERVAL`] = 512) triggers.
    ///
    /// `action_steps_consumed` records how many automatic steps have already been taken inside
    /// `action_index` (`0` after `Invoke` or at step 0; `1..=max_steps` inside `Resume` /
    /// `ResumeSteps`).
    ///
    /// # Errors
    ///
    /// Returns [`KayotrcError`] if step or checkpoint encoding fails.
    pub fn push_step_with_session(
        &mut self,
        step: &StepTraceEntry,
        incarnation: u64,
        action_index: u64,
        action_steps_consumed: u64,
        session: &MachineSession<'_>,
        hooks: &WasmHooks,
    ) -> Result<(), KayotrcError> {
        let step_idx = self.total_steps;
        self.push_step(step, incarnation)?;
        if self.checkpoint_interval > 0 {
            let should_cp = match self.last_auto_checkpoint_step {
                None => true,
                Some(last) => step_idx.saturating_sub(last) >= self.checkpoint_interval,
            };
            if should_cp {
                let fuel_consumed = self
                    .limits
                    .call_fuel
                    .saturating_sub(session.remaining_call_fuel());
                let saved = save_session_with_hooks(session, hooks);
                self.push_checkpoint(
                    step_idx,
                    action_index,
                    action_steps_consumed,
                    fuel_consumed,
                    &saved,
                )?;
                self.last_auto_checkpoint_step = Some(step_idx);
            }
        }
        Ok(())
    }

    /// Appends one replay action to the archive.
    ///
    /// # Errors
    ///
    /// Returns [`KayotrcError`] if `MAX_ACTIONS` is exceeded or argument encoding fails.
    pub fn push_action(&mut self, action: &ReplayAction) -> Result<(), KayotrcError> {
        if self.total_actions >= MAX_ACTIONS as u64 {
            return Err(KayotrcError::LimitExceeded(format!(
                "actions exceed MAX_ACTIONS ({MAX_ACTIONS})"
            )));
        }
        self.pending_actions
            .push(WireReplayAction::from_action(action)?);
        self.total_actions += 1;
        Ok(())
    }

    /// Compresses and appends a [`SavedSession`] checkpoint to the archive body.
    ///
    /// # Errors
    ///
    /// Returns [`KayotrcError`] if checkpoint limits are exceeded or encoding fails.
    pub fn push_checkpoint(
        &mut self,
        step: u64,
        action_index: u64,
        action_steps_consumed: u64,
        fuel_consumed: u64,
        saved: &SavedSession,
    ) -> Result<(), KayotrcError> {
        if self.checkpoint_entries.len() >= MAX_CHUNKS {
            return Err(KayotrcError::LimitExceeded(format!(
                "checkpoint count exceeds MAX_CHUNKS ({MAX_CHUNKS})"
            )));
        }
        let wire = WireSavedSession::from_saved_session(saved)?;
        let raw = postcard::to_allocvec(&wire).map_err(|e| KayotrcError::Codec(e.to_string()))?;
        if raw.len() > MAX_CHECKPOINT_UNCOMPRESSED {
            return Err(KayotrcError::LimitExceeded(format!(
                "checkpoint at step {step} uncompressed size {} exceeds MAX_CHECKPOINT_UNCOMPRESSED",
                raw.len()
            )));
        }
        let digest = *blake3::hash(&raw).as_bytes();
        let compressed = zstd::encode_all(raw.as_slice(), 3).map_err(KayotrcError::Io)?;
        let rel_offset = self.body_buf.len() as u64;
        let compressed_len = u32::try_from(compressed.len()).map_err(|_| {
            KayotrcError::LimitExceeded("checkpoint compressed_len overflow".to_owned())
        })?;
        let uncompressed_len = u32::try_from(raw.len()).map_err(|_| {
            KayotrcError::LimitExceeded("checkpoint uncompressed_len overflow".to_owned())
        })?;
        self.body_buf.extend_from_slice(&compressed);
        self.checkpoint_entries.push(CheckpointEntry {
            step,
            action_index,
            action_steps_consumed,
            fuel_consumed,
            offset: rel_offset,
            compressed_len,
            uncompressed_len,
            blake3: digest,
        });
        Ok(())
    }

    /// Updates the terminal [`TraceEnd`] recorded in the header.
    pub fn set_end(&mut self, end: TraceEnd) {
        self.end = end;
    }

    /// Updates the [`KayotrcIncarnation`] list recorded in the header.
    pub fn set_incarnations(&mut self, incarnations: Vec<KayotrcIncarnation>) {
        self.incarnations = incarnations;
    }

    /// Updates the optional [`KayotrcExtensions`] recorded in the header.
    pub fn set_extensions(&mut self, extensions: Option<KayotrcExtensions>) {
        self.extensions = extensions;
    }

    fn flush_chunk(&mut self) -> Result<(), KayotrcError> {
        if self.pending_steps.is_empty() && self.pending_actions.is_empty() {
            return Ok(());
        }
        if self.chunk_entries.len() >= MAX_CHUNKS {
            return Err(KayotrcError::LimitExceeded(format!(
                "chunk count exceeds MAX_CHUNKS ({MAX_CHUNKS})"
            )));
        }
        let chunk_idx = self.chunk_entries.len();
        let steps_slice = std::mem::take(&mut self.pending_steps);
        let take_actions = self.pending_actions.len().min(KAYOTRC_CHUNK_SIZE);
        let actions_slice: Vec<WireReplayAction> =
            self.pending_actions.drain(..take_actions).collect();
        let chunk_count = steps_slice.len().max(actions_slice.len());
        let start_step = (chunk_idx * KAYOTRC_CHUNK_SIZE) as u64;
        let chunk = KayotrcChunk {
            actions: actions_slice,
            steps: steps_slice,
        };
        let raw = postcard::to_allocvec(&chunk).map_err(|e| KayotrcError::Codec(e.to_string()))?;
        if raw.len() > MAX_CHUNK_UNCOMPRESSED {
            return Err(KayotrcError::LimitExceeded(format!(
                "chunk {chunk_idx} uncompressed size {} exceeds MAX_CHUNK_UNCOMPRESSED ({MAX_CHUNK_UNCOMPRESSED})",
                raw.len()
            )));
        }
        let digest = *blake3::hash(&raw).as_bytes();
        let compressed = zstd::encode_all(raw.as_slice(), 3).map_err(KayotrcError::Io)?;
        let rel_offset = self.body_buf.len() as u64;
        let compressed_len = u32::try_from(compressed.len())
            .map_err(|_| KayotrcError::LimitExceeded("chunk compressed_len overflow".to_owned()))?;
        let uncompressed_len = u32::try_from(raw.len()).map_err(|_| {
            KayotrcError::LimitExceeded("chunk uncompressed_len overflow".to_owned())
        })?;
        let action_count = u32::try_from(chunk_count)
            .map_err(|_| KayotrcError::LimitExceeded("chunk action_count overflow".to_owned()))?;
        self.body_buf.extend_from_slice(&compressed);
        self.chunk_entries.push(ChunkEntry {
            start_step,
            action_count,
            offset: rel_offset,
            compressed_len,
            uncompressed_len,
            blake3: digest,
        });
        Ok(())
    }

    /// Finalizes all pending chunks, index, and total BLAKE3 into a complete `KAYOTRC` v2 byte
    /// buffer.
    ///
    /// # Errors
    ///
    /// Returns [`KayotrcError`] if normative bounds are exceeded or serialization/compression fails.
    pub fn finish_bytes(mut self) -> Result<Vec<u8>, KayotrcError> {
        while !self.pending_steps.is_empty() || !self.pending_actions.is_empty() {
            self.flush_chunk()?;
        }

        let header = KayotrcHeader {
            machine: self.machine,
            spec_digest: self.spec_digest,
            schema: self.schema,
            source_digest: self.source_digest,
            def_digests: self.def_digests,
            spec_snapshot_digest: self.spec_snapshot_digest,
            hook_tape_digests: self.hook_tape_digests,
            inline_hook_cassettes: self.inline_hook_cassettes,
            dim_table: self.dim_table,
            init_tapes: self.init_tapes,
            init_state: self.init_state,
            limits: self.limits.into(),
            total_steps: self.total_steps,
            total_actions: self.total_actions,
            end: WireTraceEnd::from(&self.end),
            incarnations: self.incarnations,
            extensions: self.extensions,
        };
        let header_bytes =
            postcard::to_allocvec(&header).map_err(|e| KayotrcError::Codec(e.to_string()))?;
        if header_bytes.len() > MAX_HEADER_BYTES {
            return Err(KayotrcError::LimitExceeded(format!(
                "header size {} exceeds MAX_HEADER_BYTES ({MAX_HEADER_BYTES})",
                header_bytes.len()
            )));
        }
        let header_len_u32 = u32::try_from(header_bytes.len())
            .map_err(|_| KayotrcError::LimitExceeded("header length overflows u32".to_owned()))?;

        let body_start = (HEADER_PREFIX_LEN + header_bytes.len()) as u64;
        for chunk in &mut self.chunk_entries {
            chunk.offset = chunk
                .offset
                .checked_add(body_start)
                .ok_or_else(|| KayotrcError::LimitExceeded("chunk offset overflow".to_owned()))?;
        }
        self.checkpoint_entries
            .sort_by_key(|cp| (cp.step, cp.action_index, cp.action_steps_consumed));
        for cp in &mut self.checkpoint_entries {
            cp.offset = cp.offset.checked_add(body_start).ok_or_else(|| {
                KayotrcError::LimitExceeded("checkpoint offset overflow".to_owned())
            })?;
        }

        let dim_index = DimIndex::build(
            self.total_steps,
            KAYOTRC_SEGMENT_STEPS,
            &self.per_dim_changes,
        )?;
        let index = KayotrcIndex {
            chunks: self.chunk_entries,
            checkpoints: self.checkpoint_entries,
            dim_index,
        };
        let index_raw =
            postcard::to_allocvec(&index).map_err(|e| KayotrcError::Codec(e.to_string()))?;
        if index_raw.len() > MAX_INDEX_BYTES {
            return Err(KayotrcError::LimitExceeded(format!(
                "index uncompressed size {} exceeds MAX_INDEX_BYTES ({MAX_INDEX_BYTES})",
                index_raw.len()
            )));
        }
        let index_compressed =
            zstd::encode_all(index_raw.as_slice(), 3).map_err(KayotrcError::Io)?;
        let index_offset = body_start
            .checked_add(self.body_buf.len() as u64)
            .ok_or_else(|| KayotrcError::LimitExceeded("index offset overflow".to_owned()))?;
        let index_compressed_len = u32::try_from(index_compressed.len())
            .map_err(|_| KayotrcError::LimitExceeded("index compressed_len overflow".to_owned()))?;
        let index_uncompressed_len = u32::try_from(index_raw.len()).map_err(|_| {
            KayotrcError::LimitExceeded("index uncompressed_len overflow".to_owned())
        })?;

        let total_len = HEADER_PREFIX_LEN
            + header_bytes.len()
            + self.body_buf.len()
            + index_compressed.len()
            + FOOTER_LEN;
        if total_len > MAX_FILE_BYTES {
            return Err(KayotrcError::LimitExceeded(format!(
                "encoded kayotrc file {total_len} bytes exceeds MAX_FILE_BYTES ({MAX_FILE_BYTES})"
            )));
        }

        let mut out = Vec::with_capacity(total_len);
        out.extend_from_slice(&KAYOTRC_MAGIC);
        out.extend_from_slice(&KAYOTRC_FORMAT_VERSION.to_le_bytes());
        out.extend_from_slice(&header_len_u32.to_le_bytes());
        out.extend_from_slice(&header_bytes);
        out.extend_from_slice(&self.body_buf);
        out.extend_from_slice(&index_compressed);
        out.extend_from_slice(&index_offset.to_le_bytes());
        out.extend_from_slice(&index_compressed_len.to_le_bytes());
        out.extend_from_slice(&index_uncompressed_len.to_le_bytes());
        let total_blake3 = *blake3::hash(&out).as_bytes();
        out.extend_from_slice(&total_blake3);
        out.extend_from_slice(&KAYOTRC_FOOTER_MAGIC);

        Ok(out)
    }

    /// Finalizes and writes the `KAYOTRC` v2 archive directly to `path`.
    ///
    /// # Errors
    ///
    /// Returns [`KayotrcError`] on encoding or filesystem failure.
    pub fn finish_file(self, path: &Path) -> Result<(), KayotrcError> {
        let bytes = self.finish_bytes()?;
        std::fs::write(path, bytes)?;
        Ok(())
    }
}

/// Encodes `input` into a complete, self-verifying `KAYOTRC` v2 byte buffer using incremental
/// chunk streaming via [`KayotrcWriter`].
///
/// # Errors
///
/// Returns [`KayotrcError`] if normative bounds are exceeded or serialization/compression fails.
pub fn write_kayotrc_bytes(input: &KayotrcWriteInput) -> Result<Vec<u8>, KayotrcError> {
    if input.steps.len() > MAX_ACTIONS || input.actions.len() > MAX_ACTIONS {
        return Err(KayotrcError::LimitExceeded(format!(
            "steps ({}) or actions ({}) exceed MAX_ACTIONS ({MAX_ACTIONS})",
            input.steps.len(),
            input.actions.len()
        )));
    }

    let mut writer = KayotrcWriter::new(KayotrcWriterConfig {
        machine: input.machine.clone(),
        spec_digest: input.spec_digest.clone(),
        schema: input.schema.clone(),
        source_digest: input.source_digest.clone(),
        def_digests: input.def_digests.clone(),
        spec_snapshot_digest: input.spec_snapshot_digest.clone(),
        hook_tape_digests: input.hook_tape_digests.clone(),
        inline_hook_cassettes: input.inline_hook_cassettes.clone(),
        init_tapes: input.init_tapes.clone(),
        init_state: input.init_state.clone(),
        limits: input.limits,
        incarnations: input.incarnations.clone(),
        end: input.end.clone(),
        extensions: input.extensions.clone(),
        checkpoint_interval: 0,
    })?;

    for action in &input.actions {
        writer.push_action(action)?;
    }
    for (idx, step) in input.steps.iter().enumerate() {
        let incarnation = input.step_incarnations.get(idx).copied().unwrap_or(0);
        writer.push_step(step, incarnation)?;
    }
    for (step, action_index, fuel_consumed, saved) in &input.checkpoints {
        writer.push_checkpoint(*step, *action_index, saved.run_steps(), *fuel_consumed, saved)?;
    }
    writer.finish_bytes()
}

/// Writes a `KAYOTRC` v2 archive directly to `path`.
///
/// # Errors
///
/// Returns [`KayotrcError`] on encoding or filesystem failure.
pub fn write_kayotrc_file(path: &Path, input: &KayotrcWriteInput) -> Result<(), KayotrcError> {
    let bytes = write_kayotrc_bytes(input)?;
    std::fs::write(path, bytes)?;
    Ok(())
}

/// Backing storage for [`KayotrcReader`].
#[derive(Debug)]
enum KayotrcBacking {
    Memory(Vec<u8>),
    File(File),
}

impl KayotrcBacking {
    fn read_slice(&mut self, offset: u64, len: usize) -> Result<Vec<u8>, KayotrcError> {
        match self {
            Self::Memory(buf) => {
                let start = usize::try_from(offset)
                    .map_err(|_| KayotrcError::Malformed("offset overflow".to_owned()))?;
                let end = start
                    .checked_add(len)
                    .ok_or_else(|| KayotrcError::Malformed("slice end overflow".to_owned()))?;
                buf.get(start..end)
                    .map(<[u8]>::to_vec)
                    .ok_or_else(|| KayotrcError::Malformed("slice out of bounds".to_owned()))
            }
            Self::File(file) => {
                file.seek(SeekFrom::Start(offset))?;
                let mut buf = vec![0_u8; len];
                file.read_exact(&mut buf)?;
                Ok(buf)
            }
        }
    }
}

/// Random-access verified reader for `KAYOTRC` v1 trace archives.
///
/// Verifies magic, version, normative limits, and total-file BLAKE3 on open; decompresses chunks
/// and checkpoints on demand strictly through [`decode_bounded`].
#[derive(Debug)]
pub struct KayotrcReader {
    backing: KayotrcBacking,
    file_len: u64,
    header: KayotrcHeader,
    index: KayotrcIndex,
    dim_lookup: FxHashMap<String, DimId>,
    total_blake3: [u8; 32],
    last_chunk: Option<(usize, KayotrcChunk)>,
}

impl KayotrcReader {
    /// Opens and verifies a `KAYOTRC` v1 archive from disk.
    ///
    /// # Errors
    ///
    /// Returns [`KayotrcError`] on I/O failure, file size > [`MAX_FILE_BYTES`], bad magic/version,
    /// integrity mismatch, or corrupt header/index.
    pub fn open(path: &Path) -> Result<Self, KayotrcError> {
        let mut file = File::open(path)?;
        let file_len = file.metadata()?.len();
        if file_len > MAX_FILE_BYTES as u64 {
            return Err(KayotrcError::LimitExceeded(format!(
                "kayotrc file size {file_len} exceeds MAX_FILE_BYTES ({MAX_FILE_BYTES})"
            )));
        }
        if file_len < (HEADER_PREFIX_LEN + FOOTER_LEN) as u64 {
            return Err(KayotrcError::Malformed(
                "file too small to contain kayotrc header and footer".to_owned(),
            ));
        }

        // Stream-verify total BLAKE3 up to the total_blake3 field in footer.
        let hash_prefix_len = file_len - 40;
        file.seek(SeekFrom::Start(0))?;
        let mut hasher = blake3::Hasher::new();
        let mut remaining = hash_prefix_len;
        let mut scratch = vec![0_u8; 16_384];
        while remaining > 0 {
            let to_read = usize::try_from(remaining.min(scratch.len() as u64)).unwrap_or(0);
            file.read_exact(&mut scratch[..to_read])?;
            hasher.update(&scratch[..to_read]);
            remaining -= to_read as u64;
        }
        let computed_blake3 = *hasher.finalize().as_bytes();
        Self::from_backing(KayotrcBacking::File(file), file_len, computed_blake3)
    }

    /// Opens and verifies a `KAYOTRC` v1 archive from an in-memory byte vector.
    ///
    /// # Errors
    ///
    /// Same as [`Self::open`].
    pub fn from_bytes(bytes: Vec<u8>) -> Result<Self, KayotrcError> {
        if bytes.len() > MAX_FILE_BYTES {
            return Err(KayotrcError::LimitExceeded(format!(
                "kayotrc buffer size {} exceeds MAX_FILE_BYTES ({MAX_FILE_BYTES})",
                bytes.len()
            )));
        }
        if bytes.len() < HEADER_PREFIX_LEN + FOOTER_LEN {
            return Err(KayotrcError::Malformed(
                "buffer too small to contain kayotrc header and footer".to_owned(),
            ));
        }
        let file_len = bytes.len() as u64;
        let hash_prefix_len = bytes.len() - 40;
        let computed_blake3 = *blake3::hash(&bytes[..hash_prefix_len]).as_bytes();
        Self::from_backing(KayotrcBacking::Memory(bytes), file_len, computed_blake3)
    }

    #[expect(clippy::too_many_lines, reason = "sequential header, footer, and index verification")]
    fn from_backing(
        mut backing: KayotrcBacking,
        file_len: u64,
        computed_blake3: [u8; 32],
    ) -> Result<Self, KayotrcError> {
        // Verify footer.
        let footer_offset = file_len - FOOTER_LEN as u64;
        let footer = backing.read_slice(footer_offset, FOOTER_LEN)?;
        if footer[48..56] != KAYOTRC_FOOTER_MAGIC {
            return Err(KayotrcError::Malformed("bad kayotrc footer magic".to_owned()));
        }
        let mut expected_blake3 = [0_u8; 32];
        expected_blake3.copy_from_slice(&footer[16..48]);
        if expected_blake3 != computed_blake3 {
            return Err(KayotrcError::IntegrityMismatch(
                "total file BLAKE3 digest mismatch".to_owned(),
            ));
        }
        let index_offset = u64::from_le_bytes(
            footer[0..8]
                .try_into()
                .map_err(|_| KayotrcError::Malformed("footer index_offset".to_owned()))?,
        );
        let index_compressed_len = u32::from_le_bytes(
            footer[8..12]
                .try_into()
                .map_err(|_| KayotrcError::Malformed("footer index_compressed_len".to_owned()))?,
        );
        let index_uncompressed_len = u32::from_le_bytes(
            footer[12..16]
                .try_into()
                .map_err(|_| KayotrcError::Malformed("footer index_uncompressed_len".to_owned()))?,
        );
        if index_uncompressed_len as usize > MAX_INDEX_BYTES {
            return Err(KayotrcError::LimitExceeded(format!(
                "index uncompressed_len {index_uncompressed_len} exceeds MAX_INDEX_BYTES ({MAX_INDEX_BYTES})"
            )));
        }

        // Verify header prefix.
        let prefix = backing.read_slice(0, HEADER_PREFIX_LEN)?;
        if prefix[0..8] != KAYOTRC_MAGIC {
            return Err(KayotrcError::Malformed("bad kayotrc magic".to_owned()));
        }
        let version = u16::from_le_bytes([prefix[8], prefix[9]]);
        if version != KAYOTRC_FORMAT_VERSION {
            return Err(KayotrcError::Malformed(format!(
                "unsupported kayotrc format version {version} (expected {KAYOTRC_FORMAT_VERSION})"
            )));
        }
        let header_len = u32::from_le_bytes([prefix[10], prefix[11], prefix[12], prefix[13]]);
        if header_len as usize > MAX_HEADER_BYTES {
            return Err(KayotrcError::LimitExceeded(format!(
                "header_len {header_len} exceeds MAX_HEADER_BYTES ({MAX_HEADER_BYTES})"
            )));
        }
        let body_start = (HEADER_PREFIX_LEN as u64)
            .checked_add(u64::from(header_len))
            .ok_or_else(|| KayotrcError::Malformed("header end overflow".to_owned()))?;
        if body_start > footer_offset {
            return Err(KayotrcError::Malformed("header overlaps footer".to_owned()));
        }
        let header_bytes = backing.read_slice(HEADER_PREFIX_LEN as u64, header_len as usize)?;
        let header: KayotrcHeader = decode_postcard_bounded(&header_bytes)?;
        validate_inline_cassettes(&header.inline_hook_cassettes)?;

        if header.dim_table.len() > MAX_DIMS {
            return Err(KayotrcError::LimitExceeded(format!(
                "dim_table length {} exceeds MAX_DIMS ({MAX_DIMS})",
                header.dim_table.len()
            )));
        }
        if header.total_steps > MAX_ACTIONS as u64 || header.total_actions > MAX_ACTIONS as u64 {
            return Err(KayotrcError::LimitExceeded(format!(
                "total_steps ({}) or total_actions ({}) exceeds MAX_ACTIONS ({MAX_ACTIONS})",
                header.total_steps, header.total_actions
            )));
        }

        // Validate and bounded-decode trailing index.
        let index_end = index_offset
            .checked_add(u64::from(index_compressed_len))
            .ok_or_else(|| KayotrcError::Malformed("index end overflow".to_owned()))?;
        if index_offset < body_start || index_end != footer_offset {
            return Err(KayotrcError::Malformed(
                "index region does not align with body and footer".to_owned(),
            ));
        }
        let index_compressed = backing.read_slice(index_offset, index_compressed_len as usize)?;
        let index_cap = (index_uncompressed_len as usize).min(MAX_INDEX_BYTES);
        let index_raw = decode_bounded(&index_compressed, index_cap)
            .map_err(|e| KayotrcError::LimitExceeded(format!("index decode failed: {e}")))?;
        if index_raw.len() != index_uncompressed_len as usize {
            return Err(KayotrcError::IntegrityMismatch(format!(
                "index uncompressed length mismatch: expected {index_uncompressed_len}, got {}",
                index_raw.len()
            )));
        }
        let index: KayotrcIndex =
            postcard::from_bytes(&index_raw).map_err(|e| KayotrcError::Codec(e.to_string()))?;

        if index.chunks.len() > MAX_CHUNKS {
            return Err(KayotrcError::LimitExceeded(format!(
                "chunk count {} exceeds MAX_CHUNKS ({MAX_CHUNKS})",
                index.chunks.len()
            )));
        }
        if index.checkpoints.len() > MAX_CHUNKS {
            return Err(KayotrcError::LimitExceeded(format!(
                "checkpoint count {} exceeds MAX_CHUNKS ({MAX_CHUNKS})",
                index.checkpoints.len()
            )));
        }
        if !index.checkpoints.windows(2).all(|w| w[0].step <= w[1].step) {
            return Err(KayotrcError::Malformed(
                "checkpoint directory steps must be monotonically non-decreasing".to_owned(),
            ));
        }
        if index.dim_index.entries.len() != header.dim_table.len() {
            return Err(KayotrcError::Malformed(format!(
                "dim_index entry count {} does not match dim_table length {}",
                index.dim_index.entries.len(),
                header.dim_table.len()
            )));
        }
        if index.dim_index.total_steps != header.total_steps {
            return Err(KayotrcError::Malformed(format!(
                "dim_index total_steps {} does not match header total_steps {}",
                index.dim_index.total_steps, header.total_steps
            )));
        }
        for (dim_idx, dim_entry) in index.dim_index.entries.iter().enumerate() {
            if let DimChangeList::Sparse(steps) = &dim_entry.changes {
                if !steps.windows(2).all(|w| w[0] <= w[1]) {
                    return Err(KayotrcError::Malformed(format!(
                        "dim_index sparse step list for dim {dim_idx} is not sorted"
                    )));
                }
                if let Some(&last) = steps.last()
                    && u64::from(last) >= header.total_steps
                {
                    return Err(KayotrcError::Malformed(format!(
                        "dim_index sparse step {last} for dim {dim_idx} out of range (total_steps={})",
                        header.total_steps
                    )));
                }
            }
        }
        for (i, chunk) in index.chunks.iter().enumerate() {
            if chunk.uncompressed_len as usize > MAX_CHUNK_UNCOMPRESSED {
                return Err(KayotrcError::LimitExceeded(format!(
                    "chunk {i} uncompressed_len {} exceeds MAX_CHUNK_UNCOMPRESSED",
                    chunk.uncompressed_len
                )));
            }
            let c_end = chunk
                .offset
                .checked_add(u64::from(chunk.compressed_len))
                .ok_or_else(|| KayotrcError::Malformed("chunk end overflow".to_owned()))?;
            if chunk.offset < body_start || c_end > index_offset {
                return Err(KayotrcError::Malformed(format!(
                    "chunk {i} bounds [{}, {c_end}) outside body [{body_start}, {index_offset})",
                    chunk.offset
                )));
            }
        }
        for (i, cp) in index.checkpoints.iter().enumerate() {
            if cp.uncompressed_len as usize > MAX_CHECKPOINT_UNCOMPRESSED {
                return Err(KayotrcError::LimitExceeded(format!(
                    "checkpoint {i} uncompressed_len {} exceeds MAX_CHECKPOINT_UNCOMPRESSED",
                    cp.uncompressed_len
                )));
            }
            let c_end = cp
                .offset
                .checked_add(u64::from(cp.compressed_len))
                .ok_or_else(|| KayotrcError::Malformed("checkpoint end overflow".to_owned()))?;
            if cp.offset < body_start || c_end > index_offset {
                return Err(KayotrcError::Malformed(format!(
                    "checkpoint {i} bounds [{}, {c_end}) outside body [{body_start}, {index_offset})",
                    cp.offset
                )));
            }
        }

        let mut dim_lookup = FxHashMap::default();
        for (i, name) in header.dim_table.iter().enumerate() {
            dim_lookup.insert(name.clone(), DimId(u32::try_from(i).unwrap_or(u32::MAX)));
        }

        Ok(Self {
            backing,
            file_len,
            header,
            index,
            dim_lookup,
            total_blake3: expected_blake3,
            last_chunk: None,
        })
    }

    /// Returns the parsed archive header.
    #[must_use]
    pub const fn header(&self) -> &KayotrcHeader {
        &self.header
    }

    /// Returns the archive index (chunks, checkpoints, and 2-level `DimIndex`).
    #[must_use]
    pub const fn index(&self) -> &KayotrcIndex {
        &self.index
    }

    /// Returns the verified whole-file BLAKE3 digest.
    #[must_use]
    pub const fn total_blake3(&self) -> [u8; 32] {
        self.total_blake3
    }

    /// Returns the archive size in bytes.
    #[must_use]
    pub const fn file_len(&self) -> u64 {
        self.file_len
    }

    /// Resolves a dimension name (e.g. `"x"` or `"kayo::state"`) to its [`DimId`].
    #[must_use]
    pub fn dim_id(&self, name: &str) -> Option<DimId> {
        self.dim_lookup.get(name).copied()
    }

    fn load_chunk_uncached(&mut self, chunk_idx: usize) -> Result<KayotrcChunk, KayotrcError> {
        let entry = self
            .index
            .chunks
            .get(chunk_idx)
            .ok_or_else(|| {
                KayotrcError::Malformed(format!("chunk index {chunk_idx} out of range"))
            })?
            .clone();
        let compressed = self
            .backing
            .read_slice(entry.offset, entry.compressed_len as usize)?;
        let cap = (entry.uncompressed_len as usize).min(MAX_CHUNK_UNCOMPRESSED);
        let raw = decode_bounded(&compressed, cap).map_err(|e| {
            KayotrcError::LimitExceeded(format!("chunk {chunk_idx} decode failed: {e}"))
        })?;
        if raw.len() != entry.uncompressed_len as usize {
            return Err(KayotrcError::IntegrityMismatch(format!(
                "chunk {chunk_idx} uncompressed length mismatch: expected {}, got {}",
                entry.uncompressed_len,
                raw.len()
            )));
        }
        let digest = *blake3::hash(&raw).as_bytes();
        if digest != entry.blake3 {
            return Err(KayotrcError::IntegrityMismatch(format!(
                "chunk {chunk_idx} BLAKE3 mismatch"
            )));
        }
        decode_postcard_bounded(&raw)
    }

    fn read_chunk_ref(&mut self, chunk_idx: usize) -> Result<&KayotrcChunk, KayotrcError> {
        let cache_hit = matches!(&self.last_chunk, Some((idx, _)) if *idx == chunk_idx);
        if !cache_hit {
            let chunk = self.load_chunk_uncached(chunk_idx)?;
            self.last_chunk = Some((chunk_idx, chunk));
        }
        self.last_chunk
            .as_ref()
            .map(|(_, chunk)| chunk)
            .ok_or_else(|| KayotrcError::Malformed("chunk cache unexpectedly empty".to_owned()))
    }

    /// Reads, verifies, and bounded-decodes chunk `chunk_idx`.
    ///
    /// # Errors
    ///
    /// Returns [`KayotrcError`] if `chunk_idx` is out of bounds, decompression exceeds
    /// [`MAX_CHUNK_UNCOMPRESSED`], or the chunk BLAKE3 digest does not match.
    pub fn read_chunk(&mut self, chunk_idx: usize) -> Result<KayotrcChunk, KayotrcError> {
        self.read_chunk_ref(chunk_idx).cloned()
    }

    /// Borrows the recorded [`WireStepEntry`] at global `step` directly from the cached 4,096-step
    /// chunk without cloning the enclosing chunk.
    ///
    /// # Errors
    ///
    /// Returns [`KayotrcError`] if `step >= total_steps` or chunk decoding fails.
    pub fn read_step_ref(&mut self, step: u64) -> Result<&WireStepEntry, KayotrcError> {
        if step >= self.header.total_steps {
            return Err(KayotrcError::Malformed(format!(
                "step {step} out of range (total_steps={})",
                self.header.total_steps
            )));
        }
        let chunk_idx = usize::try_from(step / KAYOTRC_CHUNK_SIZE as u64)
            .map_err(|_| KayotrcError::Malformed("chunk_idx overflow".to_owned()))?;
        let local_idx = usize::try_from(step % KAYOTRC_CHUNK_SIZE as u64)
            .map_err(|_| KayotrcError::Malformed("local_idx overflow".to_owned()))?;
        let chunk = self.read_chunk_ref(chunk_idx)?;
        chunk.steps.get(local_idx).ok_or_else(|| {
            KayotrcError::Malformed(format!(
                "chunk {chunk_idx} missing local step {local_idx} for global step {step}"
            ))
        })
    }

    /// Reads the recorded [`WireStepEntry`] at global `step` in O(1) chunk lookup.
    ///
    /// # Errors
    ///
    /// Returns [`KayotrcError`] if `step >= total_steps` or chunk decoding fails.
    pub fn read_step(&mut self, step: u64) -> Result<WireStepEntry, KayotrcError> {
        self.read_step_ref(step).cloned()
    }

    /// Reads all [`ReplayAction`]s stored across all chunks in order.
    ///
    /// # Errors
    ///
    /// Returns [`KayotrcError`] if any chunk fails verification or value decoding.
    pub fn read_all_actions(&mut self) -> Result<Vec<ReplayAction>, KayotrcError> {
        let mut actions = Vec::new();
        for c in 0..self.index.chunks.len() {
            let chunk_actions_len = self.read_chunk_ref(c)?.actions.len();
            if actions.len().saturating_add(chunk_actions_len) > MAX_ACTIONS {
                return Err(KayotrcError::LimitExceeded(format!(
                    "decoded action count exceeds MAX_ACTIONS ({MAX_ACTIONS})"
                )));
            }
            let chunk = self.read_chunk_ref(c)?;
            for wire_action in &chunk.actions {
                actions.push(wire_action.clone().into_action()?);
            }
        }
        if actions.len() as u64 != self.header.total_actions {
            return Err(KayotrcError::IntegrityMismatch(format!(
                "decoded {} actions, header declared {}",
                actions.len(),
                self.header.total_actions
            )));
        }
        Ok(actions)
    }

    /// Reads and verifies embedded checkpoint `checkpoint_idx` into a [`SavedSession`].
    ///
    /// # Errors
    ///
    /// Returns [`KayotrcError`] if `checkpoint_idx` is out of range, decompression exceeds
    /// [`MAX_CHECKPOINT_UNCOMPRESSED`], BLAKE3 fails, or session validation fails.
    pub fn read_checkpoint(
        &mut self,
        checkpoint_idx: usize,
        expected_consts_len: Option<usize>,
    ) -> Result<(CheckpointEntry, SavedSession), KayotrcError> {
        let entry = self
            .index
            .checkpoints
            .get(checkpoint_idx)
            .ok_or_else(|| {
                KayotrcError::Malformed(format!("checkpoint index {checkpoint_idx} out of range"))
            })?
            .clone();
        let compressed = self
            .backing
            .read_slice(entry.offset, entry.compressed_len as usize)?;
        let cap = (entry.uncompressed_len as usize).min(MAX_CHECKPOINT_UNCOMPRESSED);
        let raw = decode_bounded(&compressed, cap).map_err(|e| {
            KayotrcError::LimitExceeded(format!("checkpoint {checkpoint_idx} decode failed: {e}"))
        })?;
        if raw.len() != entry.uncompressed_len as usize {
            return Err(KayotrcError::IntegrityMismatch(format!(
                "checkpoint {checkpoint_idx} uncompressed length mismatch"
            )));
        }
        let digest = *blake3::hash(&raw).as_bytes();
        if digest != entry.blake3 {
            return Err(KayotrcError::IntegrityMismatch(format!(
                "checkpoint {checkpoint_idx} BLAKE3 mismatch"
            )));
        }
        let wire: WireSavedSession = decode_postcard_bounded(&raw)?;
        let saved = wire.into_saved_session(expected_consts_len)?;
        Ok((entry, saved))
    }

    /// Returns the index of the embedded checkpoint with greatest `step <= target_step`.
    #[must_use]
    pub fn nearest_checkpoint_index(&self, target_step: u64) -> Option<usize> {
        let pos = self
            .index
            .checkpoints
            .partition_point(|cp| cp.step <= target_step);
        pos.checked_sub(1)
    }
}

// ============================================================================
// Hybrid fuel/step SavedSession bounded LRU CheckpointCache & hook restoration
// ============================================================================

#[derive(Debug, Clone)]
struct CachedCheckpoint {
    session: SavedSession,
    action_index: usize,
    action_steps_consumed: u64,
    last_used: u64,
}

/// Bounded LRU cache of [`SavedSession`] checkpoints using the fuel/step hybrid cadence
/// (`K = 512` steps OR `25_000` call fuel).
#[derive(Debug, Clone)]
pub struct CheckpointCache {
    max_entries: usize,
    step_interval: u64,
    fuel_interval: u64,
    clock: u64,
    entries: BTreeMap<u64, CachedCheckpoint>,
}

impl Default for CheckpointCache {
    fn default() -> Self {
        Self::new(64)
    }
}

impl CheckpointCache {
    /// Creates a bounded [`CheckpointCache`] with the normative `512`-step / `25_000`-fuel
    /// hybrid cadence and at most `max_entries` cached checkpoints.
    #[must_use]
    pub fn new(max_entries: usize) -> Self {
        Self::with_cadence(
            max_entries.max(1),
            CHECKPOINT_STEP_INTERVAL,
            CHECKPOINT_FUEL_INTERVAL,
        )
    }

    /// Creates a [`CheckpointCache`] with explicit capacity and hybrid step/fuel cadence.
    #[must_use]
    pub fn with_cadence(max_entries: usize, step_interval: u64, fuel_interval: u64) -> Self {
        Self {
            max_entries: max_entries.max(1),
            step_interval: step_interval.max(1),
            fuel_interval: fuel_interval.max(1),
            clock: 0,
            entries: BTreeMap::new(),
        }
    }

    /// Returns `true` when the hybrid cadence requires taking a new checkpoint.
    #[must_use]
    pub const fn should_checkpoint(&self, steps_since_last: u64, fuel_since_last: u64) -> bool {
        steps_since_last >= self.step_interval || fuel_since_last >= self.fuel_interval
    }

    /// Returns the number of cached checkpoints.
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` when no checkpoints are cached.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Returns `true` if a checkpoint for `step` is already present in the cache.
    #[must_use]
    pub fn contains_step(&self, step: u64) -> bool {
        self.entries.contains_key(&step)
    }

    /// Inserts a checkpoint at `step` (associated with `action_index = 0` and
    /// `action_steps_consumed = step`), evicting the least-recently-used entry if at capacity.
    pub fn insert(&mut self, step: u64, session: SavedSession) {
        self.insert_with_action(step, 0, step, session);
    }

    /// Inserts a checkpoint at `step` with its exact replay-action cursor
    /// `(action_index, action_steps_consumed)`, evicting the LRU entry if at capacity.
    pub fn insert_with_action(
        &mut self,
        step: u64,
        action_index: usize,
        action_steps_consumed: u64,
        session: SavedSession,
    ) {
        self.clock = self.clock.saturating_add(1);
        let tick = self.clock;
        if !self.entries.contains_key(&step)
            && self.entries.len() >= self.max_entries
            && let Some((&evict_step, _)) = self
                .entries
                .iter()
                .min_by_key(|&(&s, cp)| (cp.last_used, s))
        {
            self.entries.remove(&evict_step);
        }
        self.entries.insert(
            step,
            CachedCheckpoint {
                session,
                action_index,
                action_steps_consumed,
                last_used: tick,
            },
        );
    }

    /// Returns the cached checkpoint with the greatest `step <= target_step`, marking it recently
    /// used.
    pub fn nearest_le(&mut self, target_step: u64) -> Option<(u64, &SavedSession)> {
        let (step, _, _, session) = self.nearest_le_with_action(target_step)?;
        Some((step, session))
    }

    /// Returns `(step, action_index, action_steps_consumed, &SavedSession)` for the greatest
    /// cached checkpoint `<= target_step`, updating LRU recency.
    pub fn nearest_le_with_action(
        &mut self,
        target_step: u64,
    ) -> Option<(u64, usize, u64, &SavedSession)> {
        let found_step = self
            .entries
            .range(..=target_step)
            .next_back()
            .map(|(&s, _)| s)?;
        self.clock = self.clock.saturating_add(1);
        let tick = self.clock;
        let entry = self.entries.get_mut(&found_step)?;
        entry.last_used = tick;
        Some((
            found_step,
            entry.action_index,
            entry.action_steps_consumed,
            &entry.session,
        ))
    }

    /// Clears all cached checkpoints.
    pub fn clear(&mut self) {
        self.entries.clear();
    }
}

/// Captures current cassette cursors from every taped hook in `hooks` via
/// [`SharedHookTape::cursor`].
#[must_use]
pub fn capture_hook_cursors(hooks: &WasmHooks) -> BTreeMap<String, usize> {
    let mut out = BTreeMap::new();
    for (name, runtime) in hooks {
        if let Some(cursor) = runtime.hook_tape().and_then(SharedHookTape::cursor) {
            out.insert(name.clone(), cursor);
        }
    }
    out
}

/// Saves `session` together with the current [`SharedHookTape::cursor`] of every hook in `hooks`.
#[must_use]
pub fn save_session_with_hooks(session: &MachineSession<'_>, hooks: &WasmHooks) -> SavedSession {
    session.save().with_hook_cursors(capture_hook_cursors(hooks))
}

/// Builds replaying [`WasmHookRuntime`] instances positioned at the saved per-hook `cursors`
/// using [`SharedHookTape::replaying_at`].
///
/// # Errors
///
/// Returns [`KayotrcError::Session`] if a hook named in `cassettes` is missing from `base_hooks`
/// or fails to initialize.
pub fn build_replaying_hooks_at(
    base_hooks: &WasmHooks,
    cassettes: &BTreeMap<String, HookCassette>,
    cursors: &BTreeMap<String, usize>,
) -> Result<WasmHooks, KayotrcError> {
    if cassettes.is_empty() {
        return Ok(base_hooks.clone());
    }
    let mut out = base_hooks.clone();
    for (hook, cassette) in cassettes {
        let base_rt = base_hooks.get(hook).ok_or_else(|| {
            KayotrcError::Session(format!(
                "missing Wasm hook runtime `{hook}` required for cassette cursor restoration"
            ))
        })?;
        let cursor = cursors.get(hook).copied().unwrap_or(0);
        let mut replay_rt =
            WasmHookRuntime::from_wasm_bytes(base_rt.wasm_bytes(), *base_rt.pool_config())
                .map_err(|e| {
                    KayotrcError::Session(format!(
                        "failed to instantiate replay hook runtime `{hook}`: {e}"
                    ))
                })?;
        replay_rt.set_hook_tape(SharedHookTape::replaying_at(cassette.clone(), cursor));
        out.insert(hook.clone(), Arc::new(replay_rt));
    }
    Ok(out)
}

/// Restores a [`MachineSession`] from `saved`, re-positioning any hook cassettes at their saved
/// cursors via [`SharedHookTape::replaying_at`] and [`MachineSession::restore_with_hooks`].
///
/// # Errors
///
/// Returns [`KayotrcError::Session`] on hook runtime failure or invalid saved session.
pub fn restore_session_with_cassettes<'p>(
    prepared: &'p PreparedProgram<'p>,
    machine: &str,
    saved: &SavedSession,
    base_hooks: &WasmHooks,
    cassettes: &BTreeMap<String, HookCassette>,
    limits: NormativeLimits,
) -> Result<(MachineSession<'p>, WasmHooks), KayotrcError> {
    let replaying_hooks = build_replaying_hooks_at(base_hooks, cassettes, saved.hook_cursors())?;
    let session = MachineSession::restore_with_hooks(
        prepared,
        machine,
        saved,
        replaying_hooks.clone(),
        limits,
    )
    .map_err(|outcome| {
        KayotrcError::Session(format!("failed to restore MachineSession: {outcome:?}"))
    })?;
    Ok((session, replaying_hooks))
}

/// Seeks a [`MachineSession`] to `target_step` for a linear sequence of `actions`, using `cache`
/// (and populating new checkpoints whenever the 512-step / 25,000-fuel cadence triggers).
///
/// # Errors
///
/// Returns [`KayotrcError::Session`] if initialization, restoration, or replay fails before
/// reaching `target_step`.
#[expect(
    clippy::too_many_arguments,
    reason = "explicit replay seek parameters"
)]
pub fn seek_session_at<'p>(
    prepared: &'p PreparedProgram<'p>,
    machine: &str,
    init_tapes: &BTreeMap<String, Val>,
    actions: &[ReplayAction],
    base_hooks: &WasmHooks,
    cassettes: &BTreeMap<String, HookCassette>,
    limits: NormativeLimits,
    cache: &mut CheckpointCache,
    target_step: u64,
) -> Result<MachineSession<'p>, KayotrcError> {
    seek_session_with_hooks_at(
        prepared,
        machine,
        init_tapes,
        actions,
        base_hooks,
        cassettes,
        limits,
        cache,
        target_step,
    )
    .map(|(session, _)| session)
}

/// Same as [`seek_session_at`], also returning the active replaying [`WasmHooks`] positioned at
/// `target_step` so callers can inspect [`capture_hook_cursors`].
///
/// # Errors
///
/// Same as [`seek_session_at`].
#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "explicit replay seek state machine across Invoke, Resume, and ResumeSteps"
)]
pub fn seek_session_with_hooks_at<'p>(
    prepared: &'p PreparedProgram<'p>,
    machine: &str,
    init_tapes: &BTreeMap<String, Val>,
    actions: &[ReplayAction],
    base_hooks: &WasmHooks,
    cassettes: &BTreeMap<String, HookCassette>,
    limits: NormativeLimits,
    cache: &mut CheckpointCache,
    target_step: u64,
) -> Result<(MachineSession<'p>, WasmHooks), KayotrcError> {
    let (mut session, active_hooks, start_step, mut action_idx, mut resume_offset) =
        if let Some((cp_step, cp_action_idx, cp_action_steps, saved)) =
            cache.nearest_le_with_action(target_step)
        {
            let saved_owned = saved.clone();
            let (sess, hooks) = restore_session_with_cassettes(
                prepared,
                machine,
                &saved_owned,
                base_hooks,
                cassettes,
                limits,
            )?;
            (sess, hooks, cp_step, cp_action_idx, cp_action_steps)
        } else {
            let zero_cursors = BTreeMap::new();
            let hooks = build_replaying_hooks_at(base_hooks, cassettes, &zero_cursors)?;
            let sess = MachineSession::init_with_hooks(
                prepared,
                machine,
                init_tapes.clone(),
                hooks.clone(),
                limits,
            )
            .map_err(|o| KayotrcError::Session(format!("session init failed: {o:?}")))?;
            cache.insert_with_action(0, 0, 0, save_session_with_hooks(&sess, &hooks));
            (sess, hooks, 0, 0, 0)
        };

    if start_step >= target_step {
        return Ok((session, active_hooks));
    }

    let mut last_cp_step = start_step;
    let mut last_cp_fuel = session.remaining_call_fuel();

    while session.step_count() < target_step {
        let Some(action) = actions.get(action_idx) else {
            break;
        };
        let cur_action_idx = action_idx;
        match action {
            ReplayAction::Invoke { rule, args } => {
                session.fire(rule, args.clone()).map_err(|o| {
                    KayotrcError::Session(format!(
                        "fire `{rule}` failed at step {}: {o:?}",
                        session.step_count()
                    ))
                })?;
                action_idx += 1;
                resume_offset = 0;
                maybe_cache_checkpoint(
                    &session,
                    &active_hooks,
                    cache,
                    action_idx,
                    0,
                    &mut last_cp_step,
                    &mut last_cp_fuel,
                );
            }
            ReplayAction::Resume => {
                let mut taken = resume_offset;
                resume_offset = 0;
                let mut finished_action = false;
                while session.step_count() < target_step {
                    match session.step() {
                        SessionStep::Stepped(_) => {
                            taken += 1;
                            maybe_cache_checkpoint(
                                &session,
                                &active_hooks,
                                cache,
                                cur_action_idx,
                                taken,
                                &mut last_cp_step,
                                &mut last_cp_fuel,
                            );
                        }
                        SessionStep::Quiescent | SessionStep::Stopped(_) => {
                            finished_action = true;
                            break;
                        }
                    }
                }
                if finished_action {
                    action_idx += 1;
                }
            }
            ReplayAction::ResumeSteps { max_steps } => {
                let mut taken = resume_offset;
                resume_offset = 0;
                let mut finished_action = false;
                while taken < *max_steps && session.step_count() < target_step {
                    match session.step() {
                        SessionStep::Stepped(_) => {
                            taken += 1;
                            maybe_cache_checkpoint(
                                &session,
                                &active_hooks,
                                cache,
                                cur_action_idx,
                                taken,
                                &mut last_cp_step,
                                &mut last_cp_fuel,
                            );
                        }
                        SessionStep::Quiescent | SessionStep::Stopped(_) => {
                            finished_action = true;
                            break;
                        }
                    }
                }
                if finished_action || taken >= *max_steps {
                    action_idx += 1;
                }
            }
        }
    }

    Ok((session, active_hooks))
}

fn maybe_cache_checkpoint(
    session: &MachineSession<'_>,
    hooks: &WasmHooks,
    cache: &mut CheckpointCache,
    action_index: usize,
    action_steps_consumed: u64,
    last_cp_step: &mut u64,
    last_cp_fuel: &mut u64,
) {
    let cur_step = session.step_count();
    let cur_fuel = session.remaining_call_fuel();
    let steps_delta = cur_step.saturating_sub(*last_cp_step);
    let fuel_delta = last_cp_fuel.saturating_sub(cur_fuel);
    if cache.should_checkpoint(steps_delta, fuel_delta) {
        cache.insert_with_action(
            cur_step,
            action_index,
            action_steps_consumed,
            save_session_with_hooks(session, hooks),
        );
        *last_cp_step = cur_step;
        *last_cp_fuel = cur_fuel;
    }
}

// ============================================================================
// CAS Tag-25 (ArtifactKind::KayoTrace) pinning helpers
// ============================================================================

/// Durably stores `ktrc_bytes` in `store` under [`ArtifactKind::KayoTrace`] (tag 25, `schema = 1`)
/// with outgoing dependency `refs` (e.g. `ElaboratedCore` snapshot and `HookTape` digests), then
/// pins the entire transitive blob graph under GC root `root_name`.
///
/// Returns `(trace_digest, pinned_blob_count)`.
///
/// # Errors
///
/// Returns [`KayotrcError::LimitExceeded`] if `ktrc_bytes.len() > MAX_FILE_BYTES`, or
/// [`KayotrcError::Cas`] if CAS storage or pinning fails.
#[cfg(not(target_arch = "wasm32"))]
pub fn pin_trace_in_cas(
    store: &CasStore,
    root_name: &str,
    ktrc_bytes: &[u8],
    refs: &[ContentDigest],
) -> Result<(ContentDigest, usize), KayotrcError> {
    if ktrc_bytes.len() > MAX_FILE_BYTES {
        return Err(KayotrcError::LimitExceeded(format!(
            "trace size {} exceeds MAX_FILE_BYTES ({MAX_FILE_BYTES})",
            ktrc_bytes.len()
        )));
    }
    let digest = store
        .put_blob_durable_with_refs(
            ArtifactKind::KayoTrace,
            CAS_BLOB_SCHEMA_VERSION,
            refs,
            ktrc_bytes,
        )
        .map_err(|e| KayotrcError::Cas(e.to_string()))?;
    let pinned = store
        .pin_blob_graph(root_name, digest)
        .map_err(|e| KayotrcError::Cas(e.to_string()))?;
    Ok((digest, pinned))
}

/// Loads and verifies a [`ArtifactKind::KayoTrace`] blob from `store` by `digest`.
///
/// # Errors
///
/// Returns [`KayotrcError::Cas`] on store error or kind mismatch, or
/// [`KayotrcError::LimitExceeded`] if the blob exceeds [`MAX_FILE_BYTES`].
#[cfg(not(target_arch = "wasm32"))]
pub fn load_trace_from_cas(
    store: &CasStore,
    digest: &ContentDigest,
) -> Result<Option<Vec<u8>>, KayotrcError> {
    let Some((kind, payload)) = store
        .get_blob(digest)
        .map_err(|e| KayotrcError::Cas(e.to_string()))?
    else {
        return Ok(None);
    };
    if kind != ArtifactKind::KayoTrace {
        return Err(KayotrcError::Cas(format!(
            "blob {digest} has kind {kind:?}, expected KayoTrace"
        )));
    }
    if payload.len() > MAX_FILE_BYTES {
        return Err(KayotrcError::LimitExceeded(format!(
            "CAS trace {digest} size {} exceeds MAX_FILE_BYTES ({MAX_FILE_BYTES})",
            payload.len()
        )));
    }
    Ok(Some(payload))
}

// ============================================================================
// Single-source-of-truth helpers, streaming replay verification, and ITF export
// ============================================================================

/// Returns `true` if `path` starts with [`KAYOTRC_MAGIC`] (`b"KAYOTRC\0"`) or has a `.ktrc`
/// file extension.
///
/// # Errors
///
/// Returns an [`std::io::Error`] if `path` cannot be opened or read.
pub fn is_ktrc_file(path: &Path) -> std::io::Result<bool> {
    let mut probe = [0_u8; 8];
    let mut file = File::open(path)?;
    let n = file.read(&mut probe)?;
    Ok((n == 8 && probe == KAYOTRC_MAGIC)
        || path.extension().and_then(|e| e.to_str()) == Some("ktrc"))
}

/// Loads recorded Wasm [`HookCassette`]s referenced by `hook_tape_digests` from the CAS store
/// at `cas_dir` (`ArtifactKind::HookTape`).
///
/// # Errors
///
/// Returns [`KayotrcError::Cas`] if `cas_dir` is `None`, CAS loading fails, a digest is invalid
/// or missing, or a blob has the wrong [`ArtifactKind`]; returns [`KayotrcError::Codec`] if a
/// cassette fails decoding.
pub fn load_hook_cassettes_from_cas(
    cas_dir: Option<&Path>,
    hook_tape_digests: &BTreeMap<String, String>,
) -> Result<BTreeMap<String, HookCassette>, KayotrcError> {
    if hook_tape_digests.is_empty() {
        return Ok(BTreeMap::new());
    }
    let Some(cas_path) = cas_dir else {
        return Err(KayotrcError::Cas(
            "ktrc archive references HookTape CAS blobs, but no cas_dir was provided".to_owned(),
        ));
    };
    #[cfg(target_arch = "wasm32")]
    {
        let _ = cas_path;
        Err(KayotrcError::Cas(
            "CAS store is unavailable on wasm32".to_owned(),
        ))
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        let store = CasStore::open(cas_path).map_err(|e| KayotrcError::Cas(e.to_string()))?;
        let mut out = BTreeMap::new();
        for (hook, hex_digest) in hook_tape_digests {
            let digest = parse_digest_hex(hex_digest).map_err(|e| {
                KayotrcError::Cas(format!(
                    "invalid HookTape digest `{hex_digest}` for hook `{hook}`: {e}"
                ))
            })?;
            let Some((kind, payload)) = store
                .get_blob(&digest)
                .map_err(|e| KayotrcError::Cas(e.to_string()))?
            else {
                return Err(KayotrcError::Cas(format!(
                    "missing CAS HookTape blob {digest} for hook `{hook}`"
                )));
            };
            if kind != ArtifactKind::HookTape {
                return Err(KayotrcError::Cas(format!(
                    "CAS blob {digest} for hook `{hook}` has kind {kind:?}, expected HookTape"
                )));
            }
            let cassette = HookCassette::decode(&payload).map_err(|e| {
                KayotrcError::Codec(format!(
                    "failed to decode CAS hook cassette for `{hook}`: {e}"
                ))
            })?;
            out.insert(hook.clone(), cassette);
        }
        Ok(out)
    }
}

/// Loads all hook cassettes for a [`KayotrcHeader`], preferring embedded
/// `header.inline_hook_cassettes` and falling back to [`load_hook_cassettes_from_cas`] for any
/// remaining hooks in `header.hook_tape_digests`.
///
/// # Errors
///
/// Returns [`KayotrcError`] if an inline cassette fails decoding or a CAS fallback fails.
pub fn load_header_hook_cassettes(
    header: &KayotrcHeader,
    cas_dir: Option<&Path>,
) -> Result<BTreeMap<String, HookCassette>, KayotrcError> {
    let mut out = BTreeMap::new();
    for (hook, raw) in &header.inline_hook_cassettes {
        let cassette = HookCassette::decode(raw).map_err(|e| {
            KayotrcError::Codec(format!(
                "failed to decode inline hook cassette for `{hook}`: {e}"
            ))
        })?;
        out.insert(hook.clone(), cassette);
    }
    let remaining: BTreeMap<String, String> = header
        .hook_tape_digests
        .iter()
        .filter(|(hook, _)| !out.contains_key(hook.as_str()))
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    if !remaining.is_empty() {
        let from_cas = load_hook_cassettes_from_cas(cas_dir, &remaining)?;
        out.extend(from_cas);
    }
    Ok(out)
}

pub(crate) fn wire_end_to_json(end: &WireTraceEnd) -> Value {
    match end {
        WireTraceEnd::Ok => json!({ "kind": "ok" }),
        WireTraceEnd::Refused(reason) => json!({ "kind": "refused", "reason": reason }),
        WireTraceEnd::Timeout => json!({ "kind": "timeout" }),
        WireTraceEnd::Incomplete(reason) => json!({ "kind": "incomplete", "reason": reason }),
        WireTraceEnd::SoundnessFault(reason) => {
            json!({ "kind": "soundness-fault", "reason": reason })
        }
    }
}

fn wire_val_matches_val(wire: &WireVal, val: &Val) -> bool {
    match (wire, val) {
        (WireVal::Unit, Val::Unit) | (WireVal::None, Val::None) => true,
        (WireVal::Bool(a), Val::Bool(b)) => a == b,
        (WireVal::Z(WireBigInt::Small(a)), Val::Z(KayoInt::Small(b))) => a == b,
        (WireVal::Int(w, a), Val::Int(vw, b)) => IntWidth::from(*w) == *vw && a == b,
        (WireVal::U256(a), Val::U256(b)) => *a == b.0,
        (WireVal::F32(a), Val::F32(b)) => *a == b.to_bits(),
        (WireVal::F64(a), Val::F64(b)) => *a == b.to_bits(),
        (WireVal::Bytes(a), Val::Bytes(b)) => a.as_slice() == b.as_slice(),
        (WireVal::Str(a), Val::Str(b)) => a.as_str() == b.as_str(),
        (WireVal::Some(a), Val::Some(b))
        | (WireVal::Ok(a), Val::Ok(b))
        | (WireVal::Err(a), Val::Err(b)) => wire_val_matches_val(a, b),
        (WireVal::Tuple(a1, a2), Val::Tuple(b1, b2)) => {
            wire_val_matches_val(a1, b1) && wire_val_matches_val(a2, b2)
        }
        (WireVal::List(a), Val::List(b)) => {
            a.len() == b.len()
                && a.iter()
                    .zip(b.iter())
                    .all(|(x, y)| wire_val_matches_val(x, y))
        }
        _ => wire.clone().into_val().is_ok_and(|decoded| decoded == *val),
    }
}

fn wire_slice_matches_val(wire: &[WireVal], vals: &[Val]) -> bool {
    wire.len() == vals.len()
        && wire
            .iter()
            .zip(vals.iter())
            .all(|(w, v)| wire_val_matches_val(w, v))
}

fn step_val_events(step_val: &Val) -> &[Val] {
    if let Val::Step(sv) = step_val
        && let Val::Some(ev) = &sv.event
    {
        return std::slice::from_ref(ev.as_ref());
    }
    &[]
}

fn wire_tapes_match_val(wire_tapes: &BTreeMap<String, WireVal>, tapes: &BTreeMap<String, Val>) -> bool {
    wire_tapes.len() == tapes.len()
        && wire_tapes
            .iter()
            .zip(tapes.iter())
            .all(|((wk, wv), (vk, vv))| wk == vk && wire_val_matches_val(wv, vv))
}

fn check_replay_cassettes(
    verify_cassettes: bool,
    effective_hooks: &WasmHooks,
) -> Result<(), ReplayError> {
    if !verify_cassettes {
        return Ok(());
    }
    if let Err(err) = check_hook_replay(effective_hooks) {
        return match err {
            HookReplayError::Mismatch { hook, mismatch } => {
                Err(ReplayError::HookReplayMismatch { hook, mismatch })
            }
            HookReplayError::Lang(lang) => Err(ReplayError::Lang(Box::new(lang))),
            HookReplayError::Decode { path, source } => Err(ReplayError::CassetteDecode {
                hook: path.display().to_string(),
                detail: source.to_string(),
            }),
        };
    }
    Ok(())
}

fn reset_session_run_steps<'p>(
    prepared: &'p PreparedProgram<'p>,
    machine: &str,
    session: &MachineSession<'p>,
    effective_hooks: &WasmHooks,
    limits: NormativeLimits,
) -> Result<MachineSession<'p>, ReplayError> {
    let saved = session.save();
    let end = match saved.end() {
        Some(SessionStep::Quiescent) | None => None,
        Some(other) => Some(other.clone()),
    };
    let reset = SavedSession::from_parts(
        saved.tapes().clone(),
        saved.state().clone(),
        saved.step_count(),
        0,
        saved.call_fuel(),
        saved.consts().to_vec(),
        end,
        saved.hook_cursors().clone(),
    );
    MachineSession::restore_with_hooks(prepared, machine, &reset, effective_hooks.clone(), limits)
        .map_err(|outcome| ReplayError::Malformed(format!("session reset failed: {outcome:?}")))
}

struct StreamVerifyCtx<'a> {
    expected_total_steps: u64,
    verify_cassettes: bool,
    effective_hooks: &'a WasmHooks,
}

#[derive(Clone, Copy)]
struct ReplayedStepRef<'a> {
    step_idx: u64,
    rule_name: &'a str,
    inputs: &'a [Val],
    events: &'a [Val],
    tapes: &'a BTreeMap<String, Val>,
    state: &'a Val,
}

fn compare_streamed_step(
    reader: &mut KayotrcReader,
    ctx: &StreamVerifyCtx<'_>,
    replayed: ReplayedStepRef<'_>,
) -> Result<(), ReplayError> {
    let step_idx = replayed.step_idx;
    if step_idx >= ctx.expected_total_steps {
        check_replay_cassettes(ctx.verify_cassettes, ctx.effective_hooks)?;
        return Err(ReplayError::StateCountMismatch {
            recorded: usize::try_from(ctx.expected_total_steps).unwrap_or(usize::MAX),
            replayed: usize::try_from(step_idx.saturating_add(1)).unwrap_or(usize::MAX),
        });
    }
    let rec = reader
        .read_step_ref(step_idx)
        .map_err(|e| ReplayError::Malformed(format!("failed reading .ktrc step {step_idx}: {e}")))?;
    if rec.rule_name == replayed.rule_name
        && wire_slice_matches_val(&rec.inputs, replayed.inputs)
        && wire_slice_matches_val(&rec.events, replayed.events)
        && wire_tapes_match_val(&rec.tapes, replayed.tapes)
        && wire_val_matches_val(&rec.state, replayed.state)
    {
        return Ok(());
    }
    check_replay_cassettes(ctx.verify_cassettes, ctx.effective_hooks)?;
    let mut recorded_obj = Map::new();
    for (k, wv) in &rec.tapes {
        let v = wv
            .clone()
            .into_val()
            .map_err(|e| ReplayError::DecodeValue {
                context: format!("step[{step_idx}].tapes.{k}"),
                detail: e.to_string(),
            })?;
        recorded_obj.insert(k.clone(), itf_value(&v));
    }
    let recorded_state = rec
        .state
        .clone()
        .into_val()
        .map_err(|e| ReplayError::DecodeValue {
            context: format!("step[{step_idx}].state"),
            detail: e.to_string(),
        })?;
    if recorded_state != Val::Unit {
        recorded_obj.insert("kayo::state".to_owned(), itf_value(&recorded_state));
    }
    recorded_obj.insert("kayo::rule".to_owned(), Value::String(rec.rule_name.clone()));
    let mut rec_inputs = Vec::with_capacity(rec.inputs.len());
    for wv in &rec.inputs {
        let v = wv
            .clone()
            .into_val()
            .map_err(|e| ReplayError::DecodeValue {
                context: format!("step[{step_idx}].inputs"),
                detail: e.to_string(),
            })?;
        rec_inputs.push(itf_value(&v));
    }
    recorded_obj.insert("kayo::inputs".to_owned(), Value::Array(rec_inputs));
    let mut rec_events = Vec::with_capacity(rec.events.len());
    for wv in &rec.events {
        let v = wv
            .clone()
            .into_val()
            .map_err(|e| ReplayError::DecodeValue {
                context: format!("step[{step_idx}].events"),
                detail: e.to_string(),
            })?;
        rec_events.push(itf_value(&v));
    }
    recorded_obj.insert("kayo::events".to_owned(), Value::Array(rec_events));

    let mut replayed_obj = Map::new();
    for (k, v) in replayed.tapes {
        replayed_obj.insert(k.clone(), itf_value(v));
    }
    if *replayed.state != Val::Unit {
        replayed_obj.insert("kayo::state".to_owned(), itf_value(replayed.state));
    }
    replayed_obj.insert(
        "kayo::rule".to_owned(),
        Value::String(replayed.rule_name.to_owned()),
    );
    replayed_obj.insert(
        "kayo::inputs".to_owned(),
        Value::Array(replayed.inputs.iter().map(itf_value).collect()),
    );
    replayed_obj.insert(
        "kayo::events".to_owned(),
        Value::Array(replayed.events.iter().map(itf_value).collect()),
    );

    Err(ReplayError::StateMismatch {
        step: usize::try_from(step_idx).unwrap_or(usize::MAX),
        recorded: Box::new(Value::Object(recorded_obj)),
        replayed: Box::new(Value::Object(replayed_obj)),
    })
}

#[expect(
    clippy::too_many_lines,
    reason = "streaming action verification across Invoke, Resume, and ResumeSteps"
)]
fn stream_verify_actions(
    reader: &mut KayotrcReader,
    prepared: &PreparedProgram<'_>,
    machine_name: &str,
    init_tapes: BTreeMap<String, Val>,
    actions: Vec<ReplayAction>,
    limits: NormativeLimits,
    ctx: &StreamVerifyCtx<'_>,
) -> Result<(u64, WireTraceEnd), ReplayError> {
    let mut session = match MachineSession::init_with_hooks(
        prepared,
        machine_name,
        init_tapes,
        ctx.effective_hooks.clone(),
        limits,
    ) {
        Err(outcome) => return Ok((0, WireTraceEnd::from(&TraceEnd::from(outcome)))),
        Ok(sess) => Box::new(sess),
    };

    compare_streamed_step(
        reader,
        ctx,
        ReplayedStepRef {
            step_idx: 0,
            rule_name: "kayo::init",
            inputs: &[],
            events: &[],
            tapes: session.tapes(),
            state: session.state(),
        },
    )?;
    let mut replayed_steps = 1_u64;
    let mut replayed_end = WireTraceEnd::Ok;
    let mut need_reset_run = false;

    'actions: for action in actions {
        match action {
            ReplayAction::Invoke { rule, args } => {
                need_reset_run = false;
                match session.fire(&rule, args.clone()) {
                    Ok(fired) => {
                        let rname = fired
                            .fired_rule_name
                            .as_deref()
                            .unwrap_or(rule.as_str());
                        compare_streamed_step(
                            reader,
                            ctx,
                            ReplayedStepRef {
                                step_idx: replayed_steps,
                                rule_name: rname,
                                inputs: &args,
                                events: &fired.events,
                                tapes: session.tapes(),
                                state: session.state(),
                            },
                        )?;
                        replayed_steps += 1;
                    }
                    Err(outcome) => {
                        replayed_end = WireTraceEnd::from(&TraceEnd::from(outcome));
                        break 'actions;
                    }
                }
            }
            ReplayAction::Resume => {
                if need_reset_run {
                    *session = reset_session_run_steps(
                        prepared,
                        machine_name,
                        &session,
                        ctx.effective_hooks,
                        limits,
                    )?;
                }
                need_reset_run = true;
                loop {
                    match session.step() {
                        SessionStep::Stepped(step_val) => {
                            let rname = session.last_fired_rule_name().unwrap_or("");
                            compare_streamed_step(
                                reader,
                                ctx,
                                ReplayedStepRef {
                                    step_idx: replayed_steps,
                                    rule_name: rname,
                                    inputs: &[],
                                    events: step_val_events(&step_val),
                                    tapes: session.tapes(),
                                    state: session.state(),
                                },
                            )?;
                            replayed_steps += 1;
                        }
                        SessionStep::Quiescent => break,
                        SessionStep::Stopped(outcome) => {
                            replayed_end = WireTraceEnd::from(&TraceEnd::from(outcome));
                            break 'actions;
                        }
                    }
                }
            }
            ReplayAction::ResumeSteps { max_steps } => {
                if need_reset_run {
                    *session = reset_session_run_steps(
                        prepared,
                        machine_name,
                        &session,
                        ctx.effective_hooks,
                        limits,
                    )?;
                }
                need_reset_run = true;
                let mut taken = 0_u64;
                while taken < max_steps {
                    match session.step() {
                        SessionStep::Stepped(step_val) => {
                            taken += 1;
                            let rname = session.last_fired_rule_name().unwrap_or("");
                            compare_streamed_step(
                                reader,
                                ctx,
                                ReplayedStepRef {
                                    step_idx: replayed_steps,
                                    rule_name: rname,
                                    inputs: &[],
                                    events: step_val_events(&step_val),
                                    tapes: session.tapes(),
                                    state: session.state(),
                                },
                            )?;
                            replayed_steps += 1;
                        }
                        SessionStep::Quiescent => break,
                        SessionStep::Stopped(outcome) => {
                            replayed_end = WireTraceEnd::from(&TraceEnd::from(outcome));
                            break 'actions;
                        }
                    }
                }
            }
        }
    }
    Ok((replayed_steps, replayed_end))
}

/// Deterministically replays and verifies a `KAYOTRC` archive step-by-step in O(1) memory using
/// [`MachineSession`], failing fast on the first diverging step.
///
/// Validates schema (`REPLAY_SCHEMA_V1 | REPLAY_SCHEMA_V2`), resolves the machine (exact match
/// then unique `source_name()`), verifies `machine_exec_digest` (attaching an O(|decls|)
/// [`super::itf_replay::DeclDigestDiff`] from `header.def_digests` or CAS snapshot on
/// [`ReplayError::StaleDigest`]), loads hook cassettes from `inline_hook_cassettes` first and
/// CAS second, reseals `init_state` via [`prepare_core_for_init_state`], verifies hook cassette
/// replay via [`check_hook_replay`], and verifies step count, `rule_name`, tapes, typestate, and
/// terminal [`WireTraceEnd`].
///
/// # Errors
///
/// Returns [`ReplayError`] on schema/machine/digest/hook/step/end mismatch or decode failure.
pub fn verify_ktrc_replay(
    reader: &mut KayotrcReader,
    core: &CoreProgram,
    wasm_hooks: &WasmHooks,
    cas_dir: Option<&Path>,
) -> Result<(), ReplayError> {
    let header = Box::new(reader.header().clone());
    if header.schema != REPLAY_SCHEMA_V1 && header.schema != REPLAY_SCHEMA_V2 {
        return Err(ReplayError::UnsupportedSchema {
            found: header.schema,
        });
    }

    let machine = resolve_machine(core, &header.machine).map_err(|_| ReplayError::UnknownMachine {
        machine: header.machine.clone(),
    })?;
    let current_digest = machine_exec_digest(core, &machine.name)?;
    if current_digest != header.spec_digest {
        let mut diff = if header.def_digests.is_empty() {
            None
        } else {
            Some(Box::new(diff_def_digests(
                &header.def_digests,
                &collect_def_digests(core),
            )))
        };
        #[cfg(not(target_arch = "wasm32"))]
        if diff.is_none()
            && let (Some(cas_path), Some(snap_hex)) =
                (cas_dir, header.spec_snapshot_digest.as_deref())
            && let Ok(digest) = parse_digest_hex(snap_hex)
            && let Ok(store) = CasStore::open(cas_path)
            && let Ok(Some(snap)) = ReplaySpecSnapshot::load_from_cas(&store, &digest)
        {
            diff = Some(Box::new(snap.diff_against(core)));
        }
        return Err(ReplayError::StaleDigest {
            machine: machine.name.clone(),
            recorded: header.spec_digest,
            current: current_digest,
            diff,
        });
    }

    let cassettes = load_header_hook_cassettes(&header, cas_dir).map_err(|e| match e {
        KayotrcError::Codec(detail) => ReplayError::CassetteDecode {
            hook: header.machine.clone(),
            detail,
        },
        other => ReplayError::Malformed(other.to_string()),
    })?;
    let (effective_hooks, verify_cassettes) = build_replay_hooks(cassettes, Some(wasm_hooks))?;

    let mut init_tapes = BTreeMap::new();
    for (k, wv) in header.init_tapes {
        let val = wv.into_val().map_err(|e| ReplayError::DecodeValue {
            context: format!("init_tapes.{k}"),
            detail: e.to_string(),
        })?;
        init_tapes.insert(k, val);
    }
    let limits = NormativeLimits::try_from(header.limits)
        .map_err(|e| ReplayError::Malformed(e.to_string()))?;
    let actions = reader
        .read_all_actions()
        .map_err(|e| ReplayError::Malformed(format!("failed reading .ktrc actions: {e}")))?;

    let effective_core =
        prepare_core_for_init_state(core, machine, header.init_state.as_deref())?;
    let prepared = Box::new(PreparedProgram::new(&effective_core));

    let expected_steps = header.total_steps;
    let ctx = StreamVerifyCtx {
        expected_total_steps: expected_steps,
        verify_cassettes,
        effective_hooks: &effective_hooks,
    };
    let (replayed_steps, replayed_end) = stream_verify_actions(
        reader,
        &prepared,
        &machine.name,
        init_tapes,
        actions,
        limits,
        &ctx,
    )?;

    check_replay_cassettes(verify_cassettes, &effective_hooks)?;

    if replayed_steps != expected_steps {
        return Err(ReplayError::StateCountMismatch {
            recorded: usize::try_from(expected_steps).unwrap_or(usize::MAX),
            replayed: usize::try_from(replayed_steps).unwrap_or(usize::MAX),
        });
    }
    if replayed_end != header.end {
        return Err(ReplayError::EndMismatch {
            recorded: Box::new(wire_end_to_json(&header.end)),
            replayed: Box::new(wire_end_to_json(&replayed_end)),
        });
    }
    Ok(())
}

fn build_export_kayo_meta(
    header: &KayotrcHeader,
    reader: &mut KayotrcReader,
) -> Result<Map<String, Value>, KayotrcError> {
    let mut kayo_meta = Map::new();
    kayo_meta.insert("end".to_owned(), wire_end_to_json(&header.end));

    let include_replay = !header.schema.is_empty() && !header.machine.is_empty();
    if include_replay {
        let mut init_tapes = BTreeMap::new();
        for (k, wv) in &header.init_tapes {
            init_tapes.insert(k.clone(), wv.clone().into_val()?);
        }
        let actions = reader.read_all_actions()?;
        let mut hooks_cassette = BTreeMap::new();
        for (hook, raw) in &header.inline_hook_cassettes {
            let cassette = HookCassette::decode(raw).map_err(|e| {
                KayotrcError::Codec(format!(
                    "failed to decode inline hook cassette `{hook}` during ITF export: {e}"
                ))
            })?;
            hooks_cassette.insert(hook.clone(), cassette);
        }
        let mut crash_epochs = Vec::with_capacity(header.incarnations.len());
        for inc in &header.incarnations {
            let mut faults = Vec::with_capacity(inc.crash_faults.len());
            for (tape, wv) in &inc.crash_faults {
                faults.push((tape.clone(), itf_value(&wv.clone().into_val()?)));
            }
            crash_epochs.push(ReplayCrashEpoch {
                incarnation: inc.incarnation,
                start_step: inc.start_step,
                faults,
            });
        }
        let replay_meta = ReplayItfMeta {
            machine: header.machine.clone(),
            machine_digest: header.spec_digest.clone(),
            init_tapes,
            init_state: header.init_state.clone(),
            limits: NormativeLimits::try_from(header.limits)?,
            actions,
            hooks_cassette,
            source_digest: header.source_digest.clone(),
            spec_snapshot_digest: header.spec_snapshot_digest.clone(),
            crash_epochs,
            def_digests: header.def_digests.clone(),
        };
        kayo_meta.insert("replay".to_owned(), encode_replay_meta(&replay_meta));
    }

    if let Some(ext) = &header.extensions {
        if let Some(crash) = &ext.crash {
            kayo_meta.insert(
                "crash".to_owned(),
                json!({
                    "entry": crash.entry,
                    "spec_world1_digest": crash.spec_world1_digest,
                    "refinement": crash.refinement,
                    "depth": crash.depth,
                    "diagnosis": crash.diagnosis,
                    "mismatch": crash.observed_mismatch,
                }),
            );
        }
        if let Some(refinement) = &ext.refinement {
            let mut ref_obj = Map::new();
            ref_obj.insert("name".to_owned(), json!(refinement.name));
            ref_obj.insert("verdict".to_owned(), json!(refinement.verdict));
            ref_obj.insert("step".to_owned(), json!(refinement.step));
            ref_obj.insert(
                "mismatched_field".to_owned(),
                json!(refinement.mismatched_field),
            );
            if !refinement.resume_steps.is_empty() {
                ref_obj.insert("resume_steps".to_owned(), json!(refinement.resume_steps));
            }
            if let Some(spec_m) = &refinement.spec_machine {
                ref_obj.insert("spec_machine".to_owned(), json!(spec_m));
            }
            if let Some(map_fn) = &refinement.map_fn {
                ref_obj.insert("map_fn".to_owned(), json!(map_fn));
            }
            if !refinement.lockstep.is_empty() {
                ref_obj.insert("lockstep".to_owned(), json!(refinement.lockstep));
            }
            if !refinement.last_good_spec_states.is_empty() {
                ref_obj.insert(
                    "last_good_spec_states".to_owned(),
                    json!(refinement.last_good_spec_states),
                );
            }
            if !refinement.dead_spec_candidates_json.is_empty() {
                ref_obj.insert(
                    "dead_spec_candidates".to_owned(),
                    Value::Array(refinement.dead_spec_candidates_json.clone()),
                );
            }
            kayo_meta.insert("refinement".to_owned(), Value::Object(ref_obj));
        }
    }
    Ok(kayo_meta)
}

/// Reconstructs a complete ADR-015 ITF JSON document from a `KAYOTRC` archive for Quint/Apalache
/// interoperability, preserving `#meta.kayo.{end, replay, crash, refinement}`,
/// `kayo::incarnation`, `kayo::crash` fault inputs, and absent dimensions
/// (`{ "#unserializable": "kayo::absent" }`).
///
/// # Errors
///
/// Returns [`KayotrcError`] if reading chunks, decoding values, or decoding inline hook cassettes
/// fails.
#[expect(
    clippy::too_many_lines,
    reason = "two-pass ADR-015 ITF state and variable reconstruction"
)]
pub fn export_ktrc_to_itf_json(reader: &mut KayotrcReader) -> Result<Value, KayotrcError> {
    const ITF_FORMAT_DESCRIPTION: &str = "https://apalache-mc.org/docs/adr/015adr-trace.html";
    const STATE_VAR: &str = "kayo::state";
    const RULE_VAR: &str = "kayo::rule";
    const INPUTS_VAR: &str = "kayo::inputs";
    const EVENTS_VAR: &str = "kayo::events";
    const INCARNATION_VAR: &str = "kayo::incarnation";
    const ABSENT_VAR: &str = "kayo::absent";

    let header = Box::new(reader.header().clone());
    let total_steps = header.total_steps;

    let mut has_events = false;
    let mut has_incarnations = header
        .extensions
        .as_ref()
        .and_then(|e| e.crash.as_ref())
        .is_some()
        || !header.incarnations.is_empty();
    let mut machine_vars: BTreeSet<String> = BTreeSet::new();

    for s in 0..total_steps {
        let entry = reader.read_step_ref(s)?;
        if !entry.events.is_empty() {
            has_events = true;
        }
        if entry.incarnation > 0 || entry.rule_name == "kayo::crash" {
            has_incarnations = true;
        }
        for k in entry.tapes.keys() {
            machine_vars.insert(k.clone());
        }
        if entry.state != WireVal::Unit {
            machine_vars.insert(STATE_VAR.to_owned());
        }
    }

    let mut states = Vec::with_capacity(usize::try_from(total_steps).unwrap_or(0));
    for s in 0..total_steps {
        let entry = reader.read_step_ref(s)?.clone();
        let mut obj = Map::new();
        obj.insert("#meta".to_owned(), json!({ "index": s }));
        for (k, wv) in entry.tapes {
            obj.insert(k, itf_value(&wv.into_val()?));
        }
        if entry.state != WireVal::Unit {
            obj.insert(STATE_VAR.to_owned(), itf_value(&entry.state.into_val()?));
        }
        for var in &machine_vars {
            if !obj.contains_key(var) {
                obj.insert(var.clone(), json!({ "#unserializable": ABSENT_VAR }));
            }
        }
        if has_incarnations {
            obj.insert(
                INCARNATION_VAR.to_owned(),
                json!({ "#bigint": entry.incarnation.to_string() }),
            );
        }
        obj.insert(RULE_VAR.to_owned(), json!(entry.rule_name));

        let inputs: Vec<Value> = if entry.rule_name == "kayo::crash" && entry.inputs.is_empty() {
            if let Some(inc) = header.incarnations.iter().find(|i| i.start_step == s) {
                let mut faults = Vec::with_capacity(inc.crash_faults.len());
                for (tape, wv) in &inc.crash_faults {
                    let val = wv.clone().into_val()?;
                    faults.push(json!({ "tape": tape, "fault": itf_value(&val) }));
                }
                faults
            } else {
                Vec::new()
            }
        } else {
            let mut decoded = Vec::with_capacity(entry.inputs.len());
            for wv in entry.inputs {
                decoded.push(itf_value(&wv.into_val()?));
            }
            decoded
        };
        obj.insert(INPUTS_VAR.to_owned(), Value::Array(inputs));

        if has_events {
            let mut events = Vec::with_capacity(entry.events.len());
            for wv in entry.events {
                events.push(itf_value(&wv.into_val()?));
            }
            obj.insert(EVENTS_VAR.to_owned(), Value::Array(events));
        }
        states.push(Value::Object(obj));
    }

    let mut vars: Vec<String> = machine_vars.into_iter().collect();
    if has_incarnations {
        vars.push(INCARNATION_VAR.to_owned());
    }
    vars.push(RULE_VAR.to_owned());
    vars.push(INPUTS_VAR.to_owned());
    if has_events {
        vars.push(EVENTS_VAR.to_owned());
    }

    let kayo_meta = build_export_kayo_meta(&header, reader)?;
    Ok(json!({
        "#meta": {
            "format": "ITF",
            "format-description": ITF_FORMAT_DESCRIPTION,
            "kayo": Value::Object(kayo_meta),
        },
        "vars": vars,
        "states": states,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::core_eval::TraceAction;
    use crate::lang::elaborate_spec;
    use crate::lang::itf_replay::ReplaySpecSnapshot;
    use kayo_hooks::tape::{CallOutcome, HookOp, TapeCall};

    #[test]
    fn wire_val_roundtrips_all_variants_and_enforces_bounds() {
        let big: KayoInt = "-9999999999999999999999999999999999999999999999"
            .parse()
            .expect("big int");
        let all_vals = vec![
            Val::Unit,
            Val::Bool(true),
            Val::Bool(false),
            Val::Z(KayoInt::from_i128(-42)),
            Val::Z(big),
            Val::Int(IntWidth::U8, 255),
            Val::Int(IntWidth::U16, 65_535),
            Val::Int(IntWidth::U32, u32::MAX.into()),
            Val::Int(IntWidth::U64, u64::MAX.into()),
            Val::Int(IntWidth::I64, i64::MIN.into()),
            Val::U256(KayoU256::MAX),
            Val::F32(KayoF32::from_bits(0x7fc0_0000)),
            Val::F32(KayoF32::from_bits(0x8000_0000)),
            Val::F64(KayoF64::from_bits(0x7ff8_0000_0000_0000)),
            Val::F64(KayoF64::from_bits(0xfff0_0000_0000_0000)),
            Val::Bytes(Arc::new(vec![0, 1, 2, 255])),
            Val::Str(Arc::new("hello 🚀 world".to_owned())),
            Val::Some(Box::new(Val::Bool(true))),
            Val::None,
            Val::Ok(Box::new(Val::Int(IntWidth::U8, 7))),
            Val::Err(Box::new(Val::Str(Arc::new("boom".to_owned())))),
            Val::Tuple(Box::new(Val::Bool(false)), Box::new(Val::Unit)),
            Val::List(vec![Val::Int(IntWidth::U8, 1), Val::Int(IntWidth::U8, 2)].into()),
            Val::Map(Arc::new(BTreeMap::from([
                (Val::Str(Arc::new("a".to_owned())), Val::Int(IntWidth::U8, 10)),
                (Val::Str(Arc::new("b".to_owned())), Val::Int(IntWidth::U8, 20)),
            ]))),
            Val::Set(Arc::new(BTreeSet::from([
                Val::Int(IntWidth::U8, 3),
                Val::Int(IntWidth::U8, 9),
            ]))),
            Val::Struct(Arc::new(StructVal {
                name: "Pt".to_owned(),
                fields: BTreeMap::from([("x".to_owned(), Val::Int(IntWidth::I64, -1))]),
            })),
            Val::Ctor(Arc::new(CtorVal {
                enum_name: "E".to_owned(),
                variant: "A".to_owned(),
                args: vec![Val::Bool(true)],
            })),
            Val::CtorStruct(Arc::new(CtorStructVal {
                enum_name: "E".to_owned(),
                variant: "B".to_owned(),
                fields: BTreeMap::from([("k".to_owned(), Val::Unit)]),
            })),
            Val::Step(Arc::new(StepVal {
                machine: "M".to_owned(),
                tapes: BTreeMap::from([("x".to_owned(), Val::Int(IntWidth::U8, 5))]),
                state: Val::Unit,
                event: Val::None,
            })),
        ];

        for v in all_vals {
            let wire = WireVal::from_val(&v).expect("to wire");
            let bytes = postcard::to_allocvec(&wire).expect("postcard encode");
            let decoded_wire: WireVal = postcard::from_bytes(&bytes).expect("postcard decode");
            let roundtrip = decoded_wire.into_val().expect("to val");
            assert_eq!(roundtrip, v);
        }

        // Out-of-range fixed integer rejected.
        let bad_u8 = WireVal::Int(WireIntWidth::U8, 256);
        assert!(bad_u8.into_val().is_err());

        // Non-fixed widths inside Val::Int must be rejected on encode.
        assert!(WireVal::from_val(&Val::Int(IntWidth::Int, 1)).is_err());
        assert!(WireVal::from_val(&Val::Int(IntWidth::U256, 1)).is_err());

        // Depth == MAX_WIRE_VAL_DEPTH roundtrips cleanly.
        let mut at_limit = Val::Unit;
        for _ in 0..MAX_WIRE_VAL_DEPTH {
            at_limit = Val::Some(Box::new(at_limit));
        }
        let wire_at_limit = WireVal::from_val(&at_limit).expect("at depth limit");
        let enc_limit = kayo_par::with_worker_stack(|| {
            postcard::to_allocvec(&wire_at_limit).expect("encode at limit")
        });
        let dec_limit: WireVal = kayo_par::with_worker_stack(|| {
            postcard::from_bytes(&enc_limit).expect("decode at limit")
        });
        assert_eq!(dec_limit.into_val().expect("to val"), at_limit);

        // Depth > 1024 rejected on encode.
        let mut deep = Val::Unit;
        for _ in 0..=MAX_WIRE_VAL_DEPTH {
            deep = Val::Some(Box::new(deep));
        }
        assert!(matches!(
            WireVal::from_val(&deep),
            Err(KayotrcError::LimitExceeded(_))
        ));
    }

    #[test]
    fn wire_val_deserializer_rejects_10000_deep_postcard_stream_without_overflow() {
        // WireSavedSession layout in postcard:
        //   tapes: map len = 0 (0x00)
        //   state: WireVal::Some (variant index 9 = 0x09) repeated 10_000 times, then Unit (0x00)
        //   step_count: 0, run_steps: 0, call_fuel: 0, consts: len 0, end: None (0), hook_cursors: len 0
        let mut raw = Vec::with_capacity(10_016);
        raw.push(0x00); // tapes len = 0
        raw.resize(1 + 10_000, 0x09); // 10_000 x WireVal::Some
        raw.push(0x00); // WireVal::Unit
        raw.extend_from_slice(&[0x00, 0x00, 0x00, 0x00, 0x00, 0x00]); // remaining zero fields
        let compressed = zstd::encode_all(raw.as_slice(), 3).expect("compress deep payload");

        let err = WireSavedSession::decode_zstd_bounded(&compressed)
            .expect_err("must reject 10_000-deep WireVal without stack overflow");
        assert!(
            matches!(err, KayotrcError::LimitExceeded(ref msg) if msg.contains("MAX_WIRE_VAL_DEPTH")),
            "expected depth LimitExceeded error, got {err:?}"
        );
    }

    fn build_crafted_kayotrc(header: &KayotrcHeader, index: &KayotrcIndex) -> Vec<u8> {
        let header_bytes = postcard::to_allocvec(header).expect("header");
        let index_raw = postcard::to_allocvec(index).expect("index");
        let index_compressed = zstd::encode_all(index_raw.as_slice(), 3).expect("zstd index");
        let mut out = Vec::new();
        out.extend_from_slice(&KAYOTRC_MAGIC);
        out.extend_from_slice(&KAYOTRC_FORMAT_VERSION.to_le_bytes());
        out.extend_from_slice(&u32::try_from(header_bytes.len()).expect("len").to_le_bytes());
        out.extend_from_slice(&header_bytes);
        let index_offset = out.len() as u64;
        out.extend_from_slice(&index_compressed);
        out.extend_from_slice(&index_offset.to_le_bytes());
        out.extend_from_slice(
            &u32::try_from(index_compressed.len())
                .expect("clen")
                .to_le_bytes(),
        );
        out.extend_from_slice(
            &u32::try_from(index_raw.len())
                .expect("ulen")
                .to_le_bytes(),
        );
        let total_blake3 = *blake3::hash(&out).as_bytes();
        out.extend_from_slice(&total_blake3);
        out.extend_from_slice(&KAYOTRC_FOOTER_MAGIC);
        out
    }

    fn minimal_header(dim_table: Vec<String>, total_steps: u64, total_actions: u64) -> KayotrcHeader {
        KayotrcHeader {
            machine: "M".to_owned(),
            spec_digest: "0".repeat(64),
            schema: REPLAY_SCHEMA_V1.to_owned(),
            source_digest: None,
            def_digests: BTreeMap::new(),
            spec_snapshot_digest: None,
            hook_tape_digests: BTreeMap::new(),
            inline_hook_cassettes: BTreeMap::new(),
            dim_table,
            init_tapes: BTreeMap::new(),
            init_state: None,
            limits: NormativeLimits::DEFAULT.into(),
            total_steps,
            total_actions,
            end: WireTraceEnd::Ok,
            incarnations: Vec::new(),
            extensions: None,
        }
    }

    #[test]
    fn rejects_inflated_total_actions_and_malformed_index_invariants() {
        // [HIGH-1] Header claims total_actions = MAX_ACTIONS with 0 chunks: must not OOM and must fail check.
        let inflated_header = minimal_header(vec!["x".to_owned()], 0, MAX_ACTIONS as u64);
        let ok_index = KayotrcIndex {
            chunks: Vec::new(),
            checkpoints: Vec::new(),
            dim_index: DimIndex::build(0, KAYOTRC_SEGMENT_STEPS, &[Vec::new()]).expect("dim idx"),
        };
        let bytes = build_crafted_kayotrc(&inflated_header, &ok_index);
        let mut reader = KayotrcReader::from_bytes(bytes).expect("header valid");
        let err = reader
            .read_all_actions()
            .expect_err("must reject header/chunk action count mismatch");
        assert!(matches!(err, KayotrcError::IntegrityMismatch(_)), "{err:?}");

        // [HIGH-2a] dim_index.entries.len() != header.dim_table.len() rejected on open.
        let hdr = minimal_header(vec!["x".to_owned(), "y".to_owned()], 5, 0);
        let mismatch_dim_index = KayotrcIndex {
            chunks: Vec::new(),
            checkpoints: Vec::new(),
            dim_index: DimIndex::build(5, KAYOTRC_SEGMENT_STEPS, &[vec![1]]).expect("dim idx"),
        };
        assert!(matches!(
            KayotrcReader::from_bytes(build_crafted_kayotrc(&hdr, &mismatch_dim_index)),
            Err(KayotrcError::Malformed(_))
        ));

        // [HIGH-2b] Unsorted sparse dim list rejected on open.
        let hdr1 = minimal_header(vec!["x".to_owned()], 10, 0);
        let unsorted_dim_index = KayotrcIndex {
            chunks: Vec::new(),
            checkpoints: Vec::new(),
            dim_index: DimIndex {
                segment_size: KAYOTRC_SEGMENT_STEPS,
                total_steps: 10,
                entries: vec![DimIndexEntry {
                    dirty_segments: vec![1],
                    changes: DimChangeList::Sparse(vec![5, 2]),
                }],
            },
        };
        assert!(matches!(
            KayotrcReader::from_bytes(build_crafted_kayotrc(&hdr1, &unsorted_dim_index)),
            Err(KayotrcError::Malformed(_))
        ));

        // [HIGH-2c] Unsorted checkpoints rejected on open.
        let body_offset = (HEADER_PREFIX_LEN
            + postcard::to_allocvec(&hdr1).expect("hdr").len()) as u64;
        let unsorted_cp_index = KayotrcIndex {
            chunks: Vec::new(),
            checkpoints: vec![
                CheckpointEntry {
                    step: 5,
                    action_index: 0,
                    action_steps_consumed: 0,
                    fuel_consumed: 0,
                    offset: body_offset,
                    compressed_len: 0,
                    uncompressed_len: 0,
                    blake3: [0; 32],
                },
                CheckpointEntry {
                    step: 2,
                    action_index: 0,
                    action_steps_consumed: 0,
                    fuel_consumed: 0,
                    offset: body_offset,
                    compressed_len: 0,
                    uncompressed_len: 0,
                    blake3: [0; 32],
                },
            ],
            dim_index: DimIndex::build(10, KAYOTRC_SEGMENT_STEPS, &[Vec::new()]).expect("dim idx"),
        };
        assert!(matches!(
            KayotrcReader::from_bytes(build_crafted_kayotrc(&hdr1, &unsorted_cp_index)),
            Err(KayotrcError::Malformed(_))
        ));
    }

    #[test]
    fn wire_saved_session_roundtrip_and_rejects_stepped_end() {
        let saved = SavedSession::from_parts(
            BTreeMap::from([("x".to_owned(), Val::Int(IntWidth::U64, 99))]),
            Val::Unit,
            42,
            3,
            99_000,
            vec![Some(Val::Int(IntWidth::U8, 1)), None],
            Some(SessionStep::Quiescent),
            BTreeMap::from([("Oracle".to_owned(), 7)]),
        );
        let wire = WireSavedSession::from_saved_session(&saved).expect("to wire");
        let zstd = wire.encode_zstd().expect("zstd");
        let decoded = WireSavedSession::decode_zstd_bounded(&zstd).expect("decode");
        assert!(decoded.clone().into_saved_session(Some(3)).is_err());
        let restored = decoded.into_saved_session(Some(2)).expect("restored");
        assert_eq!(restored, saved);

        // Stepped in `end` must be rejected.
        let bad_saved = SavedSession::from_parts(
            BTreeMap::new(),
            Val::Unit,
            1,
            1,
            100,
            Vec::new(),
            Some(SessionStep::Stepped(Val::Unit)),
            BTreeMap::new(),
        );
        assert!(WireSavedSession::from_saved_session(&bad_saved).is_err());
    }

    #[test]
    #[expect(clippy::too_many_lines, reason = "end-to-end 5200-step write/read/seek/index test")]
    fn kayotrc_5000_step_write_read_seek_and_dim_index() {
        let spec = "
            machine BigCounter {
                tapes { n: U64, milestone: U64, }
                rule tick {
                    n: v => v + 1,
                    milestone: m => if (v + 1) % 1000 == 0 { m + 1 } else { m },
                } where { requires v < 5200; }
            }
        ";
        let core = elaborate_spec(spec).expect("spec");
        let prepared = PreparedProgram::new(&core);
        let init_tapes = BTreeMap::from([
            ("n".to_owned(), Val::Int(IntWidth::U64, 0)),
            ("milestone".to_owned(), Val::Int(IntWidth::U64, 0)),
        ]);
        let limits = NormativeLimits {
            machine_steps: 10_000,
            call_depth: 64,
            call_fuel: 100_000,
        };
        let actions = vec![ReplayAction::ResumeSteps { max_steps: 5_200 }];
        let trace_actions: Vec<TraceAction<'_>> =
            actions.iter().map(ReplayAction::to_trace_action).collect();
        let recorder = MachineTraceRecorder::record(
            &core,
            "BigCounter",
            init_tapes.clone(),
            &trace_actions,
            &BTreeMap::new(),
            limits,
        );
        assert_eq!(recorder.steps().len(), 5_201);

        let meta = ReplayItfMeta::from_run(
            &core,
            "BigCounter",
            init_tapes.clone(),
            None,
            limits,
            actions.clone(),
            BTreeMap::new(),
        )
        .expect("meta");
        let mut write_in = KayotrcWriteInput::from_recorder_and_meta(&recorder, &meta);

        // Also capture periodic checkpoints at hybrid 512-step intervals.
        let mut sess = MachineSession::init(&prepared, "BigCounter", init_tapes.clone(), limits)
            .expect("init");
        write_in.checkpoints.push((0, 0, 0, sess.save()));
        for step_num in 1..=5_200_u64 {
            assert!(matches!(sess.step(), SessionStep::Stepped(_)));
            if step_num % CHECKPOINT_STEP_INTERVAL == 0 {
                write_in.checkpoints.push((
                    step_num,
                    0,
                    limits.call_fuel - sess.remaining_call_fuel(),
                    sess.save(),
                ));
            }
        }

        let bytes = write_kayotrc_bytes(&write_in).expect("write kayotrc");
        let mut reader = KayotrcReader::from_bytes(bytes.clone()).expect("open kayotrc");
        assert_eq!(reader.header().total_steps, 5_201);
        assert_eq!(reader.index().chunks.len(), 2); // 4096 + 1105
        assert!(reader.index().checkpoints.len() >= 10);

        // Verify random-access step reads across both chunks.
        let step0 = reader.read_step(0).expect("step 0");
        assert_eq!(step0.tapes["n"], WireVal::Int(WireIntWidth::U64, 0));
        let step4096 = reader.read_step(4_096).expect("step 4096");
        assert_eq!(step4096.tapes["n"], WireVal::Int(WireIntWidth::U64, 4_096));
        let step5200 = reader.read_step(5_200).expect("step 5200");
        assert_eq!(step5200.tapes["n"], WireVal::Int(WireIntWidth::U64, 5_200));
        assert_eq!(step5200.tapes["milestone"], WireVal::Int(WireIntWidth::U64, 5));

        // Verify 2-level DimIndex: `milestone` is sparse (< 25%), `n` is dense (>= 25%).
        let dim_m = reader.dim_id("milestone").expect("milestone dim");
        let dim_n = reader.dim_id("n").expect("n dim");
        assert!(matches!(
            reader.index().dim_index.entries[dim_m.0 as usize].changes,
            DimChangeList::Sparse(_)
        ));
        assert!(matches!(
            reader.index().dim_index.entries[dim_n.0 as usize].changes,
            DimChangeList::DenseBitset(_)
        ));
        assert_eq!(reader.index().dim_index.last_change(dim_m, 999), None);
        assert_eq!(reader.index().dim_index.last_change(dim_m, 1_000), Some(1_000));
        assert_eq!(reader.index().dim_index.last_change(dim_m, 3_500), Some(3_000));
        assert_eq!(reader.index().dim_index.next_change(dim_m, 3_000), Some(4_000));
        assert_eq!(reader.index().dim_index.next_change(dim_m, 5_000), None);
        assert_eq!(reader.index().dim_index.last_change(dim_n, 4_500), Some(4_500));
        assert_eq!(reader.index().dim_index.prev_change(dim_n, 4_500), Some(4_499));
        assert_eq!(reader.index().dim_index.next_change(dim_n, 4_500), Some(4_501));

        // Verify nearest embedded checkpoint restoration & CheckpointCache seek.
        let cp_idx = reader
            .nearest_checkpoint_index(3_200)
            .expect("nearest checkpoint");
        let (cp_entry, cp_saved) = reader
            .read_checkpoint(cp_idx, Some(core.consts.len()))
            .expect("read checkpoint");
        assert_eq!(cp_entry.step, 3_072);
        assert_eq!(cp_saved.step_count(), 3_072);

        let mut cache = CheckpointCache::new(4);
        cache.insert(cp_entry.step, cp_saved);
        let sought = seek_session_at(
            &prepared,
            "BigCounter",
            &init_tapes,
            &actions,
            &BTreeMap::new(),
            &BTreeMap::new(),
            limits,
            &mut cache,
            3_100,
        )
        .expect("seek");
        assert_eq!(sought.step_count(), 3_100);
        assert_eq!(sought.tapes()["n"], Val::Int(IntWidth::U64, 3_100));

        // Verify file roundtrip + corruption detection.
        let tmp = tempfile::tempdir().expect("temp");
        let ktrc_path = tmp.path().join("big.ktrc");
        write_kayotrc_file(&ktrc_path, &write_in).expect("write file");
        let mut file_reader = KayotrcReader::open(&ktrc_path).expect("open file");
        assert_eq!(
            file_reader.read_step(5_000).expect("file step").tapes["milestone"],
            WireVal::Int(WireIntWidth::U64, 5)
        );

        let mut tampered = bytes;
        let mid = tampered.len() / 2;
        tampered[mid] ^= 0xff;
        assert!(matches!(
            KayotrcReader::from_bytes(tampered),
            Err(KayotrcError::IntegrityMismatch(_))
        ));
    }

    #[test]
    fn rejects_zstd_decompression_bomb_and_corrupt_containers() {
        // Construct a highly compressible 70 MiB bomb (> MAX_CHECKPOINT_UNCOMPRESSED = 64 MiB).
        let bomb_raw = vec![0_u8; MAX_CHECKPOINT_UNCOMPRESSED + 4096];
        let bomb_zstd = zstd::encode_all(bomb_raw.as_slice(), 3).expect("compress bomb");
        assert!(bomb_zstd.len() < 64 * 1024, "tiny compressed bomb");
        let err = WireSavedSession::decode_zstd_bounded(&bomb_zstd).expect_err("reject bomb");
        assert!(matches!(err, KayotrcError::LimitExceeded(_)), "{err:?}");

        assert!(KayotrcReader::from_bytes(b"short".to_vec()).is_err());
        assert!(KayotrcReader::from_bytes(vec![0_u8; 128]).is_err());
    }

    #[test]
    fn hook_tape_cursor_and_cas_tag25_pin_roundtrip() {
        // Verify SharedHookTape::replaying_at cursor restoration directly (feature-independent).
        let cassette = HookCassette {
            calls: vec![
                TapeCall {
                    module_digest: [1_u8; 32],
                    op: HookOp::CoreEntry(kayo_hooks::EntryIndex(0)),
                    args: vec![],
                    outcome: CallOutcome::Ok(kayo_hooks::ComponentVal::U64(10)),
                    fuel_used: 5,
                },
                TapeCall {
                    module_digest: [1_u8; 32],
                    op: HookOp::CoreEntry(kayo_hooks::EntryIndex(0)),
                    args: vec![],
                    outcome: CallOutcome::Ok(kayo_hooks::ComponentVal::U64(20)),
                    fuel_used: 5,
                },
            ],
        };
        let tape = SharedHookTape::replaying_at(cassette.clone(), 1);
        assert_eq!(tape.cursor(), Some(1));
        assert_eq!(cassette.calls.len(), 2);

        // Verify CAS tag-25 (ArtifactKind::KayoTrace) pinning with transitive ElaboratedCore ref.
        let spec = "machine S { tapes { x: U8, } rule inc() { x: v => v + 1, } }";
        let core = elaborate_spec(spec).expect("spec");
        let snap = ReplaySpecSnapshot::from_source("s.kayo", spec, &core, "S").expect("snap");
        let cas_dir = tempfile::tempdir().expect("cas dir");
        let store = CasStore::open(cas_dir.path()).expect("open cas");
        let snap_digest = snap.store_in_cas(&store).expect("store snap");

        let actions = vec![ReplayAction::invoke("inc", vec![])];
        let trace_actions: Vec<TraceAction<'_>> =
            actions.iter().map(ReplayAction::to_trace_action).collect();
        let recorder = MachineTraceRecorder::record(
            &core,
            "S",
            BTreeMap::from([("x".to_owned(), Val::Int(IntWidth::U8, 0))]),
            &trace_actions,
            &BTreeMap::new(),
            NormativeLimits::DEFAULT,
        );
        let meta = ReplayItfMeta::from_run(
            &core,
            "S",
            BTreeMap::from([("x".to_owned(), Val::Int(IntWidth::U8, 0))]),
            None,
            NormativeLimits::DEFAULT,
            actions,
            BTreeMap::new(),
        )
        .expect("meta")
        .with_spec_snapshot_digest(snap_digest.to_string());
        let write_in = KayotrcWriteInput::from_recorder_and_meta(&recorder, &meta);
        let ktrc_bytes = write_kayotrc_bytes(&write_in).expect("encode ktrc");

        let (trace_digest, pinned_count) =
            pin_trace_in_cas(&store, "trace-s-001", &ktrc_bytes, &[snap_digest])
                .expect("pin trace in cas");
        assert_eq!(pinned_count, 2); // KayoTrace + referenced ElaboratedCore

        let (kind, _) = store
            .get_blob(&trace_digest)
            .expect("get blob")
            .expect("present");
        assert_eq!(kind, ArtifactKind::KayoTrace);
        assert_eq!(kind.domain_tag(), 25);

        let loaded_bytes = load_trace_from_cas(&store, &trace_digest)
            .expect("load trace")
            .expect("present");
        assert_eq!(loaded_bytes, ktrc_bytes);
        let mut reader = KayotrcReader::from_bytes(loaded_bytes).expect("reopen");
        assert_eq!(
            reader.header().spec_snapshot_digest.as_deref(),
            Some(snap_digest.to_string().as_str())
        );
        assert_eq!(reader.read_step(1).expect("step 1").rule_name, "inc");
    }

    #[cfg(feature = "wasm-hooks")]
    #[test]
    fn checkpoint_cache_restores_live_wasm_hook_cursor() {
        use kayo_hooks::{GuestPoolConfig, TapeMode};

        let spec = "
            effect Sensor {
                fn read(n: Int) -> Int;
                law idempotent: forall n: Int. Sensor::read(n) == Sensor::read(n);
            }
            machine Reader [Sensor] {
                tapes { last: Int, }
                rule sample(k: Int) { last: _ => Sensor::read(k), }
            }
        ";
        let custom = [1_u8, b'v', b'1'];
        let sections: [(u8, &[u8]); 8] = [
            (1, &[2, 0x60, 1, 0x7f, 1, 0x7f, 0x60, 3, 0x7f, 0x7f, 0x7f, 1, 0x7e]),
            (3, &[2, 0, 1]),
            (5, &[1, 0, 1]),
            (6, &[1, 0x7f, 1, 0x41, 0x80, 0x08, 0x0b]),
            (
                7,
                b"\x03\x06memory\x02\x00\x0akayo_alloc\x00\x00\x0ekayo_hook_call\x00\x01",
            ),
            (
                10,
                &[
                    2, 15, 1, 1, 0x7f, 0x23, 0, 0x22, 1, 0x20, 0, 0x6a, 0x24, 0, 0x20, 1, 0x0b,
                    31, 0, 0x20, 0, 0x41, 1, 0x46, 0x04, 0x40, 0x00, 0x0b, 0x20, 0, 0x41, 2,
                    0x46, 0x04, 0x40, 0x03, 0x40, 0x0c, 0, 0x0b, 0x0b, 0x42, 0x89, 0x80, 0x80,
                    0x80, 0x80, 0x08, 0x0b,
                ],
            ),
            (11, &[1, 0, 0x41, 0xc0, 0, 0x0b, 9, 1, 1, 1, 2, 0, 0, 0, b'4', b'2']),
            (0, &custom),
        ];
        let mut wasm = b"\0asm\x01\0\0\0".to_vec();
        for (id, body) in sections {
            wasm.push(id);
            wasm.push(u8::try_from(body.len()).expect("short section"));
            wasm.extend(body);
        }

        let core = elaborate_spec(spec).expect("spec");
        let prepared = PreparedProgram::new(&core);
        let rt = WasmHookRuntime::from_wasm_bytes(&wasm, GuestPoolConfig::default())
            .expect("wasm runtime")
            .with_tape_mode(TapeMode::FullCassette);
        let hooks: WasmHooks = BTreeMap::from([("Sensor".to_owned(), Arc::new(rt))]);
        let init_tapes = BTreeMap::from([("last".to_owned(), Val::Z(0.into()))]);

        let mut sess = MachineSession::init_with_hooks(
            &prepared,
            "Reader",
            init_tapes.clone(),
            hooks.clone(),
            NormativeLimits::DEFAULT,
        )
        .expect("init");
        sess.fire("sample", vec![Val::Z(1.into())]).expect("first call");
        assert_eq!(
            sess.save().hook_cursors().get("Sensor"),
            Some(&1),
            "MachineSession::save() must capture live hook tape cursor directly"
        );
        let cp1 = save_session_with_hooks(&sess, &hooks);
        assert_eq!(cp1.hook_cursors().get("Sensor"), Some(&1));

        sess.fire("sample", vec![Val::Z(2.into())]).expect("second call");
        let cassettes = ReplayItfMeta::extract_hook_cassettes(&hooks);
        assert_eq!(cassettes["Sensor"].calls.len(), 2);

        // Restore at cp1 (cursor 1) and run the second call purely from cassette!
        let base_rt = WasmHookRuntime::from_wasm_bytes(&wasm, GuestPoolConfig::default())
            .expect("base runtime");
        let base_hooks: WasmHooks = BTreeMap::from([("Sensor".to_owned(), Arc::new(base_rt))]);
        let (mut restored, replay_hooks) = restore_session_with_cassettes(
            &prepared,
            "Reader",
            &cp1,
            &base_hooks,
            &cassettes,
            NormativeLimits::DEFAULT,
        )
        .expect("restore at cursor 1");
        assert_eq!(
            replay_hooks["Sensor"]
                .hook_tape()
                .and_then(SharedHookTape::cursor),
            Some(1)
        );
        restored
            .fire("sample", vec![Val::Z(2.into())])
            .expect("replayed second call");
        assert_eq!(restored.tapes()["last"], Val::Z(42.into()));
        assert_eq!(
            replay_hooks["Sensor"]
                .hook_tape()
                .and_then(SharedHookTape::cursor),
            Some(2)
        );
        replay_hooks["Sensor"]
            .finish_replay()
            .expect("cassette replay matched cleanly");
    }

    #[test]
    #[expect(clippy::too_many_lines, reason = "comprehensive v2 streaming writer, verifier, and ITF export test")]
    fn kayotrc_v2_streaming_writer_auto_checkpoints_and_verify_ktrc_replay() {
        use crate::lang::itf_replay::replay_itf_trace;

        let spec = "
            fn inc_fn(v: U64) -> U64 { v + 1 }
            machine Streamer {
                tapes { n: U64, }
                states { Ready, Boot, }
                rule tick: Boot -> Boot { n: v => inc_fn(v), } where { requires v < 1100; }
            }
        ";
        let core = elaborate_spec(spec).expect("spec");
        let resealed = prepare_core_for_init_state(&core, &core.machines[0], Some("Boot"))
            .expect("reseal Boot");
        let prepared = PreparedProgram::new(&resealed);
        let init_tapes = BTreeMap::from([("n".to_owned(), Val::Int(IntWidth::U64, 0))]);
        let limits = NormativeLimits {
            machine_steps: 2_000,
            call_depth: 64,
            call_fuel: 50_000,
        };
        let actions = vec![
            ReplayAction::ResumeSteps { max_steps: 600 },
            ReplayAction::ResumeSteps { max_steps: 500 },
        ];
        let meta = ReplayItfMeta::from_run(
            &core,
            "Streamer",
            init_tapes.clone(),
            Some("Boot".to_owned()),
            limits,
            actions.clone(),
            BTreeMap::new(),
        )
        .expect("meta")
        .with_source_digest("src_digest_abc")
        .with_def_digests(collect_def_digests(&core));

        // Stream steps directly via KayotrcWriter with automatic 512-step checkpoints.
        let mut writer =
            KayotrcWriter::new(KayotrcWriterConfig::from_replay_meta(&meta)).expect("writer");
        for action in &actions {
            writer.push_action(action).expect("push action");
        }
        let hooks = WasmHooks::new();
        let mut sess =
            MachineSession::init_with_hooks(&prepared, "Streamer", init_tapes, hooks.clone(), limits)
                .expect("init");
        let step0 = StepTraceEntry {
            step_index: 0,
            rule_name: "kayo::init".to_owned(),
            inputs: Vec::new(),
            state_after: Val::Step(Arc::new(StepVal {
                machine: "Streamer".to_owned(),
                tapes: sess.tapes().clone(),
                state: sess.state().clone(),
                event: Val::None,
            })),
            emitted_events: Vec::new(),
        };
        writer
            .push_step_with_session(&step0, 0, 0, 0, &sess, &hooks)
            .expect("push step 0");

        for s in 1..=1_100_u64 {
            let SessionStep::Stepped(sv) = sess.step() else {
                panic!("expected step {s}");
            };
            let rule_name = sess.last_fired_rule_name().unwrap_or("tick").to_owned();
            let (action_idx, action_steps_consumed) = if s <= 600 { (0, s) } else { (1, s - 600) };
            let entry = StepTraceEntry {
                step_index: usize::try_from(s).expect("usize"),
                rule_name,
                inputs: Vec::new(),
                state_after: sv,
                emitted_events: Vec::new(),
            };
            writer
                .push_step_with_session(&entry, 0, action_idx, action_steps_consumed, &sess, &hooks)
                .expect("push step");
        }
        let ktrc_bytes = writer.finish_bytes().expect("finish ktrc v2");

        // Verify v2 version header and rejection of v1 container version.
        assert_eq!(u16::from_le_bytes([ktrc_bytes[8], ktrc_bytes[9]]), 2);
        let mut v1_bytes = ktrc_bytes.clone();
        v1_bytes[8..10].copy_from_slice(&1_u16.to_le_bytes());
        let hash_prefix = v1_bytes.len() - 40;
        let patched_hash = *blake3::hash(&v1_bytes[..hash_prefix]).as_bytes();
        v1_bytes[hash_prefix..hash_prefix + 32].copy_from_slice(&patched_hash);
        assert!(matches!(
            KayotrcReader::from_bytes(v1_bytes),
            Err(KayotrcError::Malformed(msg)) if msg.contains("version 1")
        ));

        let mut reader = KayotrcReader::from_bytes(ktrc_bytes).expect("open v2");
        assert_eq!(reader.header().total_steps, 1_101);
        assert_eq!(reader.header().source_digest.as_deref(), Some("src_digest_abc"));
        assert!(reader.header().def_digests.contains_key("fn::inc_fn"));
        // Automatic checkpoints at step 0, 512, 1024.
        assert_eq!(reader.index().checkpoints.len(), 3);
        assert_eq!(reader.index().checkpoints[0].step, 0);
        assert_eq!(reader.index().checkpoints[1].step, 512);
        assert_eq!(reader.index().checkpoints[2].step, 1024);

        // Zero-clone read_step_ref works cleanly.
        assert_eq!(
            reader.read_step_ref(1_100).expect("step ref").tapes["n"],
            WireVal::Int(WireIntWidth::U64, 1_100)
        );

        // Streaming verify_ktrc_replay passes cleanly (with non-default init_state + schema v2)!
        verify_ktrc_replay(&mut reader, &core, &WasmHooks::new(), None)
            .expect("verify_ktrc_replay passes");

        // StaleDigest includes offline DeclDigestDiff from header.def_digests!
        let edited_spec = spec.replace("v + 1", "v + 2");
        let edited_core = elaborate_spec(&edited_spec).expect("edited spec");
        let stale_err = verify_ktrc_replay(&mut reader, &edited_core, &WasmHooks::new(), None)
            .expect_err("stale digest expected");
        match stale_err {
            ReplayError::StaleDigest { diff: Some(d), .. } => {
                assert!(d.changed.contains(&"fn::inc_fn".to_owned()), "{d:?}");
            }
            other => panic!("expected StaleDigest with diff, got {other:?}"),
        }

        // Export to ADR-015 ITF JSON and verify replay_itf_trace succeeds!
        let exported_itf = export_ktrc_to_itf_json(&mut reader).expect("export to itf");
        assert_eq!(exported_itf["#meta"]["format"], "ITF");
        assert_eq!(exported_itf["#meta"]["kayo"]["replay"]["init_state"], "Boot");
        assert_eq!(
            exported_itf["#meta"]["kayo"]["replay"]["source_digest"],
            "src_digest_abc"
        );
        replay_itf_trace(&core, &exported_itf, None).expect("exported ITF replays cleanly");
    }

    #[test]
    #[expect(clippy::too_many_lines, reason = "end-to-end crash + refinement extensions + ITF export test")]
    fn kayotrc_v2_crash_incarnations_refinement_extensions_and_export_to_itf_json() {
        let spec = "
            machine Disk {
                tapes { disk: U8, }
                rule write(v: U8) { disk: _ => v, }
            }
        ";
        let core = elaborate_spec(spec).expect("spec");
        let inc0 = MachineTraceRecorder::record(
            &core,
            "Disk",
            BTreeMap::from([("disk".to_owned(), Val::Int(IntWidth::U8, 0))]),
            &[TraceAction::Invoke {
                rule: "write",
                args: vec![Val::Int(IntWidth::U8, 7)],
            }],
            &BTreeMap::new(),
            NormativeLimits::DEFAULT,
        );
        let inc1 = MachineTraceRecorder::record(
            &core,
            "Disk",
            BTreeMap::from([("disk".to_owned(), Val::Int(IntWidth::U8, 0))]),
            &[TraceAction::Invoke {
                rule: "write",
                args: vec![Val::Int(IntWidth::U8, 9)],
            }],
            &BTreeMap::new(),
            NormativeLimits::DEFAULT,
        );
        let faults = [("disk".to_owned(), Val::Int(IntWidth::U8, 0))];
        let crash_meta = WireCrashMeta {
            entry: "disk.kayo".to_owned(),
            spec_world1_digest: core.semantic_digest.clone(),
            refinement: "DiskRefinesSpec".to_owned(),
            depth: 1,
            diagnosis: "lost-write".to_owned(),
            observed_mismatch: "disk reverted to 0".to_owned(),
        };
        let mut write_in = KayotrcWriteInput::from_crash_incarnations(
            "Disk",
            &[
                CrashIncarnationInput {
                    incarnation: 0,
                    crash_faults: &[],
                    trace: &inc0,
                },
                CrashIncarnationInput {
                    incarnation: 1,
                    crash_faults: &faults,
                    trace: &inc1,
                },
            ],
            crash_meta.clone(),
            None,
        )
        .expect("crash write input");

        let ref_meta = WireRefinementMeta {
            name: "DiskRefinesSpec".to_owned(),
            verdict: "Diverged".to_owned(),
            step: 2,
            mismatched_field: "disk".to_owned(),
            resume_steps: vec![None],
            spec_machine: Some("SpecDisk".to_owned()),
            map_fn: Some("agree".to_owned()),
            lockstep: vec![LockstepEntry {
                impl_step: 0,
                impl_rule: "kayo::init".to_owned(),
                impl_state: String::new(),
                matched: true,
                spec_frontier_size: 1,
                spec_frontier: vec![SpecStateSnapshot {
                    state: String::new(),
                    state_value: None,
                    tapes: BTreeMap::from([("disk".to_owned(), json!({ "#bigint": "0" }))]),
                    script: Vec::new(),
                }],
                note: Some("init".to_owned()),
            }],
            last_good_spec_states: vec![SpecStateSnapshot {
                state: String::new(),
                state_value: None,
                tapes: BTreeMap::from([("disk".to_owned(), json!({ "#bigint": "7" }))]),
                script: vec!["write".to_owned()],
            }],
            dead_spec_candidates_json: vec![json!({ "reason": "map_false", "spec_steps": 1 })],
        };
        if let Some(ext) = write_in.extensions.as_mut() {
            ext.refinement = Some(ref_meta.clone());
        }

        let bytes = write_kayotrc_bytes(&write_in).expect("write crash ktrc");
        let tmp = tempfile::tempdir().expect("temp");
        let ktrc_path = tmp.path().join("crash.ktrc");
        std::fs::write(&ktrc_path, &bytes).expect("write file");
        assert!(is_ktrc_file(&ktrc_path).expect("is_ktrc_file"));

        let mut reader = KayotrcReader::open(&ktrc_path).expect("open crash ktrc");
        let ext = reader.header().extensions.as_ref().expect("extensions");
        assert_eq!(ext.crash.as_ref(), Some(&crash_meta));
        assert_eq!(ext.refinement.as_ref(), Some(&ref_meta));
        assert_eq!(reader.header().incarnations.len(), 2);
        assert_eq!(reader.read_step_ref(2).expect("crash step").rule_name, "kayo::crash");

        let itf = export_ktrc_to_itf_json(&mut reader).expect("export crash to itf");
        assert_eq!(itf["#meta"]["kayo"]["crash"]["refinement"], "DiskRefinesSpec");
        assert_eq!(itf["#meta"]["kayo"]["crash"]["mismatch"], "disk reverted to 0");
        assert_eq!(itf["#meta"]["kayo"]["refinement"]["name"], "DiskRefinesSpec");
        assert_eq!(itf["#meta"]["kayo"]["refinement"]["verdict"], "Diverged");
        assert_eq!(itf["#meta"]["kayo"]["refinement"]["lockstep"][0]["impl_step"], 0);
        assert_eq!(
            itf["#meta"]["kayo"]["refinement"]["dead_spec_candidates"][0]["reason"],
            "map_false"
        );
        assert_eq!(itf["states"][2]["kayo::rule"], "kayo::crash");
        assert_eq!(itf["states"][2]["kayo::incarnation"], json!({ "#bigint": "1" }));
        assert_eq!(itf["states"][2]["kayo::inputs"][0]["tape"], "disk");

        // Verify oversized inline cassette is rejected.
        let mut oversized = write_in;
        oversized
            .inline_hook_cassettes
            .insert("Big".to_owned(), vec![0_u8; MAX_INLINE_CASSETTE_BYTES + 1]);
        assert!(matches!(
            write_kayotrc_bytes(&oversized),
            Err(KayotrcError::LimitExceeded(_))
        ));
    }

    #[test]
    fn verify_ktrc_replay_rejects_tampered_events_and_inputs() {
        let spec = "
            machine Emitter emits U8 {
                tapes { x: U8, }
                states { Idle, Busy, }
                rule add(k: U8): Idle -> Busy { x: v => v + k, } where { emit k; }
                rule settle: Busy -> Idle { x: v => v, } where { emit v; }
            }
        ";
        let core = elaborate_spec(spec).expect("spec");
        let init_tapes = BTreeMap::from([("x".to_owned(), Val::Int(IntWidth::U8, 1))]);
        let actions = vec![
            ReplayAction::invoke("add", vec![Val::Int(IntWidth::U8, 4)]),
            ReplayAction::Resume,
        ];
        let trace_actions: Vec<TraceAction<'_>> =
            actions.iter().map(ReplayAction::to_trace_action).collect();
        let recorder = MachineTraceRecorder::record(
            &core,
            "Emitter",
            init_tapes.clone(),
            &trace_actions,
            &BTreeMap::new(),
            NormativeLimits::DEFAULT,
        );
        let meta = ReplayItfMeta::from_run(
            &core,
            "Emitter",
            init_tapes,
            None,
            NormativeLimits::DEFAULT,
            actions,
            BTreeMap::new(),
        )
        .expect("meta");

        let base_in = KayotrcWriteInput::from_recorder_and_meta(&recorder, &meta);
        let mut clean_reader =
            KayotrcReader::from_bytes(write_kayotrc_bytes(&base_in).expect("clean ktrc"))
                .expect("open clean");
        verify_ktrc_replay(&mut clean_reader, &core, &WasmHooks::new(), None)
            .expect("clean trace verifies");

        // 1. Tamper emitted_events on Invoke step (step 1).
        let mut tampered_event_in = base_in.clone();
        tampered_event_in.steps[1].emitted_events = vec![Val::Int(IntWidth::U8, 99)];
        let mut ev_reader = KayotrcReader::from_bytes(
            write_kayotrc_bytes(&tampered_event_in).expect("tampered event ktrc"),
        )
        .expect("open tampered event");
        let ev_err = verify_ktrc_replay(&mut ev_reader, &core, &WasmHooks::new(), None)
            .expect_err("tampered invoke event must fail");
        match ev_err {
            ReplayError::StateMismatch {
                step: 1,
                recorded,
                replayed,
            } => {
                assert_eq!(recorded["kayo::events"], json!([{ "#bigint": "99" }]));
                assert_eq!(replayed["kayo::events"], json!([{ "#bigint": "4" }]));
            }
            other => panic!("expected StateMismatch at step 1 for tampered event, got {other:?}"),
        }

        // 2. Tamper inputs on Invoke step (step 1).
        let mut tampered_input_in = base_in.clone();
        tampered_input_in.steps[1].inputs = vec![Val::Int(IntWidth::U8, 77)];
        let mut in_reader = KayotrcReader::from_bytes(
            write_kayotrc_bytes(&tampered_input_in).expect("tampered input ktrc"),
        )
        .expect("open tampered input");
        let in_err = verify_ktrc_replay(&mut in_reader, &core, &WasmHooks::new(), None)
            .expect_err("tampered invoke inputs must fail");
        match in_err {
            ReplayError::StateMismatch {
                step: 1,
                recorded,
                replayed,
            } => {
                assert_eq!(recorded["kayo::inputs"], json!([{ "#bigint": "77" }]));
                assert_eq!(replayed["kayo::inputs"], json!([{ "#bigint": "4" }]));
            }
            other => panic!("expected StateMismatch at step 1 for tampered inputs, got {other:?}"),
        }

        // 3. Tamper emitted_events on automatic Resume step (step 2).
        let mut tampered_auto_ev = base_in;
        tampered_auto_ev.steps[2].emitted_events = Vec::new();
        let mut auto_reader = KayotrcReader::from_bytes(
            write_kayotrc_bytes(&tampered_auto_ev).expect("tampered auto event ktrc"),
        )
        .expect("open tampered auto event");
        let auto_err = verify_ktrc_replay(&mut auto_reader, &core, &WasmHooks::new(), None)
            .expect_err("tampered automatic event must fail");
        assert!(
            matches!(auto_err, ReplayError::StateMismatch { step: 2, .. }),
            "{auto_err:?}"
        );
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "end-to-end mid-ResumeSteps checkpoint seek test"
    )]
    fn embedded_mid_resume_steps_checkpoint_preserves_action_steps_consumed_and_stops_at_boundary() {
        let spec = "
            machine TickPoke {
                tapes { n: U64, k: U64, }
                rule tick { n: v => v + 1, } where { requires v < 10; }
                rule poke() { k: _ => if n == 5 { 99 } else { 1 }, }
            }
        ";
        let core = elaborate_spec(spec).expect("spec");
        let prepared = PreparedProgram::new(&core);
        let init_tapes = BTreeMap::from([
            ("n".to_owned(), Val::Int(IntWidth::U64, 0)),
            ("k".to_owned(), Val::Int(IntWidth::U64, 0)),
        ]);
        let actions = vec![
            ReplayAction::ResumeSteps { max_steps: 5 },
            ReplayAction::invoke("poke", vec![]),
        ];
        let meta = ReplayItfMeta::from_run(
            &core,
            "TickPoke",
            init_tapes.clone(),
            None,
            NormativeLimits::DEFAULT,
            actions.clone(),
            BTreeMap::new(),
        )
        .expect("meta");

        let mut cfg = KayotrcWriterConfig::from_replay_meta(&meta);
        cfg.checkpoint_interval = 2;
        let mut writer = KayotrcWriter::new(cfg).expect("writer");
        for action in &actions {
            writer.push_action(action).expect("push action");
        }
        let hooks = WasmHooks::new();
        let mut sess = MachineSession::init_with_hooks(
            &prepared,
            "TickPoke",
            init_tapes.clone(),
            hooks.clone(),
            NormativeLimits::DEFAULT,
        )
        .expect("init");
        let step0 = StepTraceEntry {
            step_index: 0,
            rule_name: "kayo::init".to_owned(),
            inputs: Vec::new(),
            state_after: Val::Step(Arc::new(StepVal {
                machine: "TickPoke".to_owned(),
                tapes: sess.tapes().clone(),
                state: sess.state().clone(),
                event: Val::None,
            })),
            emitted_events: Vec::new(),
        };
        writer
            .push_step_with_session(&step0, 0, 0, 0, &sess, &hooks)
            .expect("push step 0");
        for s in 1..=5_u64 {
            let SessionStep::Stepped(sv) = sess.step() else {
                panic!("expected tick at step {s}");
            };
            let entry = StepTraceEntry {
                step_index: usize::try_from(s).expect("usize"),
                rule_name: "tick".to_owned(),
                inputs: Vec::new(),
                state_after: sv,
                emitted_events: Vec::new(),
            };
            writer
                .push_step_with_session(&entry, 0, 0, s, &sess, &hooks)
                .expect("push tick");
        }
        let fired = sess.fire("poke", vec![]).expect("fire poke");
        let step6 = StepTraceEntry {
            step_index: 6,
            rule_name: "poke".to_owned(),
            inputs: Vec::new(),
            state_after: fired.state_after,
            emitted_events: fired.events,
        };
        writer
            .push_step_with_session(&step6, 0, 1, 0, &sess, &hooks)
            .expect("push poke");
        let bytes = writer.finish_bytes().expect("finish");

        let mut reader = KayotrcReader::from_bytes(bytes).expect("open");
        // Embedded checkpoints should exist at steps 0, 2 (mid-ResumeSteps!), 4 (mid-ResumeSteps!), 6.
        let cp_idx = reader.nearest_checkpoint_index(3).expect("cp <= 3");
        let (cp_entry, cp_saved) = reader
            .read_checkpoint(cp_idx, Some(core.consts.len()))
            .expect("read cp at step 2");
        assert_eq!(cp_entry.step, 2);
        assert_eq!(cp_entry.action_index, 0);
        assert_eq!(cp_entry.action_steps_consumed, 2);

        // Seed cache ONLY with the mid-ResumeSteps checkpoint at step 2 and seek to step 6 (`poke`).
        // If `action_steps_consumed` were lost as 0, ResumeSteps(5) would run to n=7 instead of n=5!
        let mut cache = CheckpointCache::new(4);
        cache.insert_with_action(
            cp_entry.step,
            usize::try_from(cp_entry.action_index).expect("usize"),
            cp_entry.action_steps_consumed,
            cp_saved,
        );
        let sought = seek_session_at(
            &prepared,
            "TickPoke",
            &init_tapes,
            &actions,
            &hooks,
            &BTreeMap::new(),
            NormativeLimits::DEFAULT,
            &mut cache,
            6,
        )
        .expect("seek to step 6 from mid-ResumeSteps checkpoint");
        assert_eq!(sought.step_count(), 6);
        assert_eq!(sought.tapes()["n"], Val::Int(IntWidth::U64, 5));
        assert_eq!(sought.tapes()["k"], Val::Int(IntWidth::U64, 99));
    }

    #[test]
    fn export_ktrc_to_itf_json_gates_replay_meta_on_non_empty_schema() {
        use crate::lang::itf_replay::replay_itf_trace;
        use crate::lang::trace_engine::TraceEngine;

        // (a) Non-replay crash trace (replay_meta: None) leaves schema empty, opens cleanly in
        //     TraceEngine, omits `#meta.kayo.replay` on export, and fails closed in verify_ktrc_replay.
        let crash_spec = "machine D { tapes { x: U8, } rule w(v: U8) { x: _ => v, } }";
        let crash_core = elaborate_spec(crash_spec).expect("crash spec");
        let inc0 = MachineTraceRecorder::record(
            &crash_core,
            "D",
            BTreeMap::from([("x".to_owned(), Val::Int(IntWidth::U8, 0))]),
            &[],
            &BTreeMap::new(),
            NormativeLimits::DEFAULT,
        );
        let crash_in = KayotrcWriteInput::from_crash_incarnations(
            "D",
            &[CrashIncarnationInput {
                incarnation: 0,
                crash_faults: &[],
                trace: &inc0,
            }],
            WireCrashMeta {
                entry: "d.kayo".to_owned(),
                spec_world1_digest: crash_core.semantic_digest.clone(),
                refinement: "R".to_owned(),
                depth: 0,
                diagnosis: "diag".to_owned(),
                observed_mismatch: "mm".to_owned(),
            },
            None,
        )
        .expect("crash write in");
        assert!(crash_in.schema.is_empty());
        let crash_bytes = write_kayotrc_bytes(&crash_in).expect("write crash ktrc");
        let crash_engine = TraceEngine::from_ktrc_bytes(crash_bytes.clone()).expect("open in TraceEngine");
        assert_eq!(crash_engine.total_steps(), 1);

        let mut crash_reader = KayotrcReader::from_bytes(crash_bytes).expect("open crash reader");
        let crash_itf = export_ktrc_to_itf_json(&mut crash_reader).expect("export crash itf");
        assert!(
            crash_itf["#meta"]["kayo"].get("replay").is_none(),
            "non-replay crash trace must not emit bogus #meta.kayo.replay"
        );
        assert!(crash_itf["#meta"]["kayo"].get("crash").is_some());
        let verify_err = verify_ktrc_replay(&mut crash_reader, &crash_core, &WasmHooks::new(), None)
            .expect_err("crash-only trace without schema must fail closed in verify_ktrc_replay");
        assert!(
            matches!(verify_err, ReplayError::UnsupportedSchema { ref found } if found.is_empty()),
            "{verify_err:?}"
        );

        // (b) Genuine stateless, 0-tape, 0-action replay trace preserves `#meta.kayo.replay`.
        let empty_spec = "machine Empty { tapes {} }";
        let empty_core = elaborate_spec(empty_spec).expect("empty spec");
        let empty_rec = MachineTraceRecorder::record(
            &empty_core,
            "Empty",
            BTreeMap::new(),
            &[],
            &BTreeMap::new(),
            NormativeLimits::DEFAULT,
        );
        let empty_meta = ReplayItfMeta::from_run(
            &empty_core,
            "Empty",
            BTreeMap::new(),
            None,
            NormativeLimits::DEFAULT,
            Vec::new(),
            BTreeMap::new(),
        )
        .expect("empty meta");
        let empty_in = KayotrcWriteInput::from_recorder_and_meta(&empty_rec, &empty_meta);
        assert_eq!(empty_in.schema, REPLAY_SCHEMA_V1);
        let empty_bytes = write_kayotrc_bytes(&empty_in).expect("write empty ktrc");
        let mut empty_reader = KayotrcReader::from_bytes(empty_bytes).expect("open empty ktrc");
        verify_ktrc_replay(&mut empty_reader, &empty_core, &WasmHooks::new(), None)
            .expect("0-tape 0-action trace verifies");
        let empty_itf = export_ktrc_to_itf_json(&mut empty_reader).expect("export empty itf");
        assert_eq!(empty_itf["#meta"]["kayo"]["replay"]["machine"], "Empty");
        assert_eq!(empty_itf["#meta"]["kayo"]["replay"]["schema"], REPLAY_SCHEMA_V1);
        replay_itf_trace(&empty_core, &empty_itf, None)
            .expect("0-tape 0-action exported ITF replays cleanly");
    }
}
