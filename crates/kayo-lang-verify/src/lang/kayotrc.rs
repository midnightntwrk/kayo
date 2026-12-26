#![forbid(unsafe_code)]
//! Tier-2 `KAYOTRC` v1 binary time-travel trace format, bounded `WireVal` / `WireSavedSession`
//! codec, 2-level `DimId` mutation index, fuel/step hybrid checkpoint LRU cache, and CAS tag-25
//! pinning helpers.

use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::fs::File;
use std::io::{Read as _, Seek as _, SeekFrom};
use std::path::Path;
use std::sync::Arc;

use kayo_budget::NormativeLimits;
use kayo_cas_core::fs::decode_bounded;
#[cfg(not(target_arch = "wasm32"))]
use kayo_cas_core::store::CasStore;
#[cfg(not(target_arch = "wasm32"))]
use kayo_cas_core::{ArtifactKind, CAS_BLOB_SCHEMA_VERSION, ContentDigest};
use kayo_hooks::tape::HookCassette;
use kayo_hooks::{SharedHookTape, WasmHookRuntime};
use kayo_native_rt::{KayoF32, KayoF64, KayoInt};
use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};
use smallvec::SmallVec;
use thiserror::Error;

use super::core_eval::{
    EvalOutcome, MachineSession, MachineTraceRecorder, PreparedProgram, SavedSession, SessionStep,
    StepTraceEntry, TraceEnd,
};
use super::core_ir::IntWidth;
use super::itf_replay::{REPLAY_SCHEMA_V1, REPLAY_SCHEMA_V2, ReplayAction, ReplayItfMeta};
use super::project::WasmHooks;
use super::u256::KayoU256;
use super::val::{CtorStructVal, CtorVal, StepVal, StructVal, Val};

/// File magic prefix of a `KAYOTRC` v1 trace archive.
pub const KAYOTRC_MAGIC: [u8; 8] = *b"KAYOTRC\0";

/// Trailing footer magic marker of a `KAYOTRC` v1 trace archive.
pub const KAYOTRC_FOOTER_MAGIC: [u8; 8] = *b"KTRCEOF\0";

/// Current `KAYOTRC` binary format version.
pub const KAYOTRC_FORMAT_VERSION: u16 = 1;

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

/// Maximum serialized header byte length (4 MiB).
pub const MAX_HEADER_BYTES: usize = 4 * 1024 * 1024;

/// Maximum uncompressed trailing index byte length (32 MiB).
pub const MAX_INDEX_BYTES: usize = 32 * 1024 * 1024;

const HEADER_PREFIX_LEN: usize = 8 + 2 + 4;
const FOOTER_LEN: usize = 8 + 4 + 4 + 32 + 8;

/// Errors produced when encoding, decoding, seeking, or pinning `KAYOTRC` v1 traces.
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
}

fn decode_postcard_bounded<T: serde::de::DeserializeOwned>(
    raw: &[u8],
) -> Result<T, KayotrcError> {
    WIRE_VAL_DEPTH_EXCEEDED.with(|flag| flag.set(false));
    let res = kayo_par::with_worker_stack(|| postcard::from_bytes(raw));
    match res {
        Ok(val) => Ok(val),
        Err(e) => {
            if WIRE_VAL_DEPTH_EXCEEDED.with(|flag| flag.replace(false)) {
                Err(KayotrcError::LimitExceeded(format!(
                    "WireVal nesting depth exceeds MAX_WIRE_VAL_DEPTH ({MAX_WIRE_VAL_DEPTH})"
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
// KAYOTRC v1 header, trailing index, writer, and reader
// ============================================================================

/// Header metadata written at the start of a `KAYOTRC` v1 file.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct KayotrcHeader {
    /// Target machine name.
    pub machine: String,
    /// Executable-only machine digest or World-1 spec digest.
    pub spec_digest: String,
    /// Replay schema string (e.g. [`REPLAY_SCHEMA_V1`] or [`REPLAY_SCHEMA_V2`]).
    pub schema: String,
    /// Optional CAS digest of the [`super::itf_replay::ReplaySpecSnapshot`] (`ElaboratedCore`).
    pub spec_snapshot_digest: Option<String>,
    /// Optional CAS digests of recorded Wasm hook tapes (`ArtifactKind::HookTape`), keyed by hook.
    pub hook_tape_digests: BTreeMap<String, String>,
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
}

/// Trailing directory and 2-level `DimId` index stored at the end of a `KAYOTRC` v1 file.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct KayotrcIndex {
    /// Ordered 4,096-entry chunk directory.
    pub chunks: Vec<ChunkEntry>,
    /// Ordered periodic checkpoint directory.
    pub checkpoints: Vec<CheckpointEntry>,
    /// 2-level `DimId` mutation index.
    pub dim_index: DimIndex,
}

/// Input specification for writing a `KAYOTRC` v1 archive.
#[derive(Debug, Clone)]
pub struct KayotrcWriteInput {
    /// Target machine name.
    pub machine: String,
    /// Executable-only machine digest or World-1 spec digest.
    pub spec_digest: String,
    /// Replay schema string (`REPLAY_SCHEMA_V1` / `REPLAY_SCHEMA_V2`).
    pub schema: String,
    /// Optional CAS digest of the `ReplaySpecSnapshot`.
    pub spec_snapshot_digest: Option<String>,
    /// Optional CAS digests of recorded hook tapes.
    pub hook_tape_digests: BTreeMap<String, String>,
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
}

impl KayotrcWriteInput {
    /// Constructs a [`KayotrcWriteInput`] directly from a [`MachineTraceRecorder`] and
    /// [`ReplayItfMeta`].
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
        Self {
            machine: meta.machine.clone(),
            spec_digest: meta.machine_digest.clone(),
            schema,
            spec_snapshot_digest: meta.spec_snapshot_digest.clone(),
            hook_tape_digests: BTreeMap::new(),
            init_tapes: meta.init_tapes.clone(),
            init_state: meta.init_state.clone(),
            limits: meta.limits,
            actions: meta.actions.clone(),
            steps: trace.steps().to_vec(),
            step_incarnations: Vec::new(),
            incarnations: Vec::new(),
            end: trace.end().clone(),
            checkpoints: Vec::new(),
        }
    }
}

fn extract_step_tapes_and_state(state_after: &Val) -> (BTreeMap<String, Val>, Val) {
    match state_after {
        Val::Step(step) => (step.tapes.clone(), step.state.clone()),
        other => (BTreeMap::new(), other.clone()),
    }
}

/// Encodes `input` into a complete, self-verifying `KAYOTRC` v1 byte buffer.
///
/// # Errors
///
/// Returns [`KayotrcError`] if normative bounds are exceeded or serialization/compression fails.
#[expect(clippy::too_many_lines, reason = "linear binary archive assembly")]
pub fn write_kayotrc_bytes(input: &KayotrcWriteInput) -> Result<Vec<u8>, KayotrcError> {
    if input.steps.len() > MAX_ACTIONS || input.actions.len() > MAX_ACTIONS {
        return Err(KayotrcError::LimitExceeded(format!(
            "steps ({}) or actions ({}) exceed MAX_ACTIONS ({MAX_ACTIONS})",
            input.steps.len(),
            input.actions.len()
        )));
    }

    // Collect deterministic dimension table from init_tapes + all recorded steps.
    let mut dim_set: BTreeSet<String> = input.init_tapes.keys().cloned().collect();
    let mut has_non_unit_state = false;
    for step in &input.steps {
        let (tapes, state) = extract_step_tapes_and_state(&step.state_after);
        dim_set.extend(tapes.keys().cloned());
        if state != Val::Unit {
            has_non_unit_state = true;
        }
    }
    if has_non_unit_state {
        dim_set.insert("kayo::state".to_owned());
    }
    if dim_set.len() > MAX_DIMS {
        return Err(KayotrcError::LimitExceeded(format!(
            "dim count {} exceeds MAX_DIMS ({MAX_DIMS})",
            dim_set.len()
        )));
    }
    let dim_table: Vec<String> = dim_set.into_iter().collect();
    let dim_lookup: FxHashMap<&str, u32> = dim_table
        .iter()
        .enumerate()
        .map(|(i, name)| (name.as_str(), u32::try_from(i).unwrap_or(u32::MAX)))
        .collect();

    // Convert steps and compute per-step changed_dims + per-dim change lists.
    let mut per_dim_changes: Vec<Vec<u32>> = vec![Vec::new(); dim_table.len()];
    let mut wire_steps: Vec<WireStepEntry> = Vec::with_capacity(input.steps.len());
    let mut prev_tapes: Option<BTreeMap<String, Val>> = None;
    let mut prev_state: Option<Val> = None;

    for (idx, step) in input.steps.iter().enumerate() {
        let step_u32 = u32::try_from(idx)
            .map_err(|_| KayotrcError::LimitExceeded("step index overflows u32".to_owned()))?;
        let (tapes, state) = extract_step_tapes_and_state(&step.state_after);
        let mut changed_dims: SmallVec<[u32; 8]> = SmallVec::new();
        if let (Some(pt), Some(ps)) = (&prev_tapes, &prev_state) {
            for (name, &dim_id) in &dim_lookup {
                let mutated = if *name == "kayo::state" {
                    state != *ps
                } else {
                    tapes.get(*name) != pt.get(*name)
                };
                if mutated {
                    changed_dims.push(dim_id);
                    if let Some(bucket) = per_dim_changes.get_mut(dim_id as usize) {
                        bucket.push(step_u32);
                    }
                }
            }
            changed_dims.sort_unstable();
        }

        let mut wire_tapes = BTreeMap::new();
        for (k, v) in &tapes {
            wire_tapes.insert(k.clone(), WireVal::from_val(v)?);
        }
        let wire_state = WireVal::from_val(&state)?;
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
        let incarnation = input.step_incarnations.get(idx).copied().unwrap_or(0);

        wire_steps.push(WireStepEntry {
            step_index: idx as u64,
            incarnation,
            rule_name: step.rule_name.clone(),
            inputs: wire_inputs,
            tapes: wire_tapes,
            state: wire_state,
            events: wire_events,
            changed_dims,
        });
        prev_tapes = Some(tapes);
        prev_state = Some(state);
    }

    let wire_actions = input
        .actions
        .iter()
        .map(WireReplayAction::from_action)
        .collect::<Result<Vec<_>, _>>()?;

    let mut wire_init_tapes = BTreeMap::new();
    for (k, v) in &input.init_tapes {
        wire_init_tapes.insert(k.clone(), WireVal::from_val(v)?);
    }

    let header = KayotrcHeader {
        machine: input.machine.clone(),
        spec_digest: input.spec_digest.clone(),
        schema: input.schema.clone(),
        spec_snapshot_digest: input.spec_snapshot_digest.clone(),
        hook_tape_digests: input.hook_tape_digests.clone(),
        dim_table,
        init_tapes: wire_init_tapes,
        init_state: input.init_state.clone(),
        limits: input.limits.into(),
        total_steps: wire_steps.len() as u64,
        total_actions: wire_actions.len() as u64,
        end: WireTraceEnd::from(&input.end),
        incarnations: input.incarnations.clone(),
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

    let mut out = Vec::new();
    out.extend_from_slice(&KAYOTRC_MAGIC);
    out.extend_from_slice(&KAYOTRC_FORMAT_VERSION.to_le_bytes());
    out.extend_from_slice(&header_len_u32.to_le_bytes());
    out.extend_from_slice(&header_bytes);

    // Emit 4,096-entry zstd-L3 chunks.
    let item_count = wire_steps.len().max(wire_actions.len());
    let num_chunks = if item_count == 0 {
        0
    } else {
        item_count.div_ceil(KAYOTRC_CHUNK_SIZE)
    };
    if num_chunks > MAX_CHUNKS {
        return Err(KayotrcError::LimitExceeded(format!(
            "chunk count {num_chunks} exceeds MAX_CHUNKS ({MAX_CHUNKS})"
        )));
    }

    let mut chunk_entries = Vec::with_capacity(num_chunks);
    for c in 0..num_chunks {
        let start = c * KAYOTRC_CHUNK_SIZE;
        let step_end = (start + KAYOTRC_CHUNK_SIZE).min(wire_steps.len());
        let act_end = (start + KAYOTRC_CHUNK_SIZE).min(wire_actions.len());
        let steps_slice = if start < wire_steps.len() {
            wire_steps[start..step_end].to_vec()
        } else {
            Vec::new()
        };
        let actions_slice = if start < wire_actions.len() {
            wire_actions[start..act_end].to_vec()
        } else {
            Vec::new()
        };
        let chunk_count = steps_slice.len().max(actions_slice.len());
        let chunk = KayotrcChunk {
            actions: actions_slice,
            steps: steps_slice,
        };
        let raw = postcard::to_allocvec(&chunk).map_err(|e| KayotrcError::Codec(e.to_string()))?;
        if raw.len() > MAX_CHUNK_UNCOMPRESSED {
            return Err(KayotrcError::LimitExceeded(format!(
                "chunk {c} uncompressed size {} exceeds MAX_CHUNK_UNCOMPRESSED ({MAX_CHUNK_UNCOMPRESSED})",
                raw.len()
            )));
        }
        let digest = *blake3::hash(&raw).as_bytes();
        let compressed = zstd::encode_all(raw.as_slice(), 3).map_err(KayotrcError::Io)?;
        let offset = out.len() as u64;
        let compressed_len = u32::try_from(compressed.len())
            .map_err(|_| KayotrcError::LimitExceeded("chunk compressed_len overflow".to_owned()))?;
        let uncompressed_len = u32::try_from(raw.len()).map_err(|_| {
            KayotrcError::LimitExceeded("chunk uncompressed_len overflow".to_owned())
        })?;
        let action_count = u32::try_from(chunk_count)
            .map_err(|_| KayotrcError::LimitExceeded("chunk action_count overflow".to_owned()))?;
        out.extend_from_slice(&compressed);
        chunk_entries.push(ChunkEntry {
            start_step: start as u64,
            action_count,
            offset,
            compressed_len,
            uncompressed_len,
            blake3: digest,
        });
    }

    // Emit optional checkpoint blobs (sorted monotonically by step for binary search).
    let mut sorted_checkpoints: Vec<&(u64, u64, u64, SavedSession)> =
        input.checkpoints.iter().collect();
    sorted_checkpoints.sort_by_key(|(step, action_idx, _, _)| (*step, *action_idx));
    if sorted_checkpoints.len() > MAX_CHUNKS {
        return Err(KayotrcError::LimitExceeded(format!(
            "checkpoint count {} exceeds MAX_CHUNKS ({MAX_CHUNKS})",
            sorted_checkpoints.len()
        )));
    }
    let mut checkpoint_entries = Vec::with_capacity(sorted_checkpoints.len());
    for (step, action_index, fuel_consumed, saved) in sorted_checkpoints {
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
        let offset = out.len() as u64;
        let compressed_len = u32::try_from(compressed.len()).map_err(|_| {
            KayotrcError::LimitExceeded("checkpoint compressed_len overflow".to_owned())
        })?;
        let uncompressed_len = u32::try_from(raw.len()).map_err(|_| {
            KayotrcError::LimitExceeded("checkpoint uncompressed_len overflow".to_owned())
        })?;
        out.extend_from_slice(&compressed);
        checkpoint_entries.push(CheckpointEntry {
            step: *step,
            action_index: *action_index,
            fuel_consumed: *fuel_consumed,
            offset,
            compressed_len,
            uncompressed_len,
            blake3: digest,
        });
    }

    // Build and emit trailing compressed index.
    let dim_index = DimIndex::build(
        wire_steps.len() as u64,
        KAYOTRC_SEGMENT_STEPS,
        &per_dim_changes,
    )?;
    let index = KayotrcIndex {
        chunks: chunk_entries,
        checkpoints: checkpoint_entries,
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
    let index_compressed = zstd::encode_all(index_raw.as_slice(), 3).map_err(KayotrcError::Io)?;
    let index_offset = out.len() as u64;
    let index_compressed_len = u32::try_from(index_compressed.len())
        .map_err(|_| KayotrcError::LimitExceeded("index compressed_len overflow".to_owned()))?;
    let index_uncompressed_len = u32::try_from(index_raw.len())
        .map_err(|_| KayotrcError::LimitExceeded("index uncompressed_len overflow".to_owned()))?;
    out.extend_from_slice(&index_compressed);

    // Emit footer + total BLAKE3.
    out.extend_from_slice(&index_offset.to_le_bytes());
    out.extend_from_slice(&index_compressed_len.to_le_bytes());
    out.extend_from_slice(&index_uncompressed_len.to_le_bytes());
    let total_blake3 = *blake3::hash(&out).as_bytes();
    out.extend_from_slice(&total_blake3);
    out.extend_from_slice(&KAYOTRC_FOOTER_MAGIC);

    if out.len() > MAX_FILE_BYTES {
        return Err(KayotrcError::LimitExceeded(format!(
            "encoded kayotrc file {} bytes exceeds MAX_FILE_BYTES ({MAX_FILE_BYTES})",
            out.len()
        )));
    }
    Ok(out)
}

/// Writes a `KAYOTRC` v1 archive directly to `path`.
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

    /// Reads, verifies, and bounded-decodes chunk `chunk_idx`.
    ///
    /// # Errors
    ///
    /// Returns [`KayotrcError`] if `chunk_idx` is out of bounds, decompression exceeds
    /// [`MAX_CHUNK_UNCOMPRESSED`], or the chunk BLAKE3 digest does not match.
    pub fn read_chunk(&mut self, chunk_idx: usize) -> Result<KayotrcChunk, KayotrcError> {
        if let Some((cached_idx, chunk)) = &self.last_chunk
            && *cached_idx == chunk_idx
        {
            return Ok(chunk.clone());
        }
        let entry = self
            .index
            .chunks
            .get(chunk_idx)
            .ok_or_else(|| KayotrcError::Malformed(format!("chunk index {chunk_idx} out of range")))?
            .clone();
        let compressed = self
            .backing
            .read_slice(entry.offset, entry.compressed_len as usize)?;
        let cap = (entry.uncompressed_len as usize).min(MAX_CHUNK_UNCOMPRESSED);
        let raw = decode_bounded(&compressed, cap)
            .map_err(|e| KayotrcError::LimitExceeded(format!("chunk {chunk_idx} decode failed: {e}")))?;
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
        let chunk: KayotrcChunk = decode_postcard_bounded(&raw)?;
        self.last_chunk = Some((chunk_idx, chunk.clone()));
        Ok(chunk)
    }

    /// Reads the recorded [`WireStepEntry`] at global `step` in O(1) chunk lookup.
    ///
    /// # Errors
    ///
    /// Returns [`KayotrcError`] if `step >= total_steps` or chunk decoding fails.
    pub fn read_step(&mut self, step: u64) -> Result<WireStepEntry, KayotrcError> {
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
        let chunk = self.read_chunk(chunk_idx)?;
        chunk.steps.get(local_idx).cloned().ok_or_else(|| {
            KayotrcError::Malformed(format!(
                "chunk {chunk_idx} missing local step {local_idx} for global step {step}"
            ))
        })
    }

    /// Reads all [`ReplayAction`]s stored across all chunks in order.
    ///
    /// # Errors
    ///
    /// Returns [`KayotrcError`] if any chunk fails verification or value decoding.
    pub fn read_all_actions(&mut self) -> Result<Vec<ReplayAction>, KayotrcError> {
        let mut actions = Vec::new();
        for c in 0..self.index.chunks.len() {
            let chunk = self.read_chunk(c)?;
            if actions.len().saturating_add(chunk.actions.len()) > MAX_ACTIONS {
                return Err(KayotrcError::LimitExceeded(format!(
                    "decoded action count exceeds MAX_ACTIONS ({MAX_ACTIONS})"
                )));
            }
            for wire_action in chunk.actions {
                actions.push(wire_action.into_action()?);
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
            spec_snapshot_digest: None,
            hook_tape_digests: BTreeMap::new(),
            dim_table,
            init_tapes: BTreeMap::new(),
            init_state: None,
            limits: NormativeLimits::DEFAULT.into(),
            total_steps,
            total_actions,
            end: WireTraceEnd::Ok,
            incarnations: Vec::new(),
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
                    fuel_consumed: 0,
                    offset: body_offset,
                    compressed_len: 0,
                    uncompressed_len: 0,
                    blake3: [0; 32],
                },
                CheckpointEntry {
                    step: 2,
                    action_index: 0,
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
}
