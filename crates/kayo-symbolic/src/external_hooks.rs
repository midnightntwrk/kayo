//! In-process custom Rust hook registry and guest-dispatcher bridge with automatic strictly
//! symbolic fallback (`M6-2`).
//!
//! External hooks are invoked ONLY when every argument simplifies to a concrete domain value.
//! Whenever any argument contains a symbolic variable, unevaluated application, or non-domain
//! subterm, the external closure is NOT invoked and the original application term is preserved
//! untouched so symbolic simplification equations, rewrite rules, and SMT axioms take over.

use std::collections::BTreeMap;
use std::fmt;
use std::sync::Arc;

use blake3::Hasher;
use kayo_hooks::{EntryIndex, GuestHookDispatch, SmallInt};
use kayo_kore::ContentDigest;
use serde::{Deserialize, Serialize};

use crate::native::symbol::{SortId, SortRef, Symbol, SymbolTable};
use crate::native::term::{Term, TermKind};

const EXTERNAL_HOOK_REGISTRY_DIGEST_DOMAIN: &[u8] = b"kayo-symbolic:v2:external-hook-registry";
const GUEST_ABI_VERSION: u8 = 1;
const MAX_VALUE_NESTING_DEPTH: usize = 128;

const TAG_INT: u8 = 1;
const TAG_BOOL: u8 = 2;
const TAG_STRING: u8 = 3;
const TAG_BYTES: u8 = 4;
const TAG_LIST: u8 = 5;
const TAG_MAP: u8 = 6;
const TAG_SET: u8 = 7;

const RESP_TAG_NONE: u8 = 0;
const RESP_TAG_SOME: u8 = 1;
const RESP_TAG_ERR: u8 = 2;

/// Pure-data domain value exchanged with custom Rust hooks and guest hook dispatchers.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ExternalHookValue {
    /// Arbitrary-precision integer (`SortInt`).
    Int(SmallInt),
    /// Boolean value (`SortBool`).
    Bool(bool),
    /// UTF-8 string value (`SortString`).
    String(String),
    /// Raw byte buffer (`SortBytes`).
    Bytes(Vec<u8>),
    /// Ordered list of domain values (`SortList`).
    List(Vec<Self>),
    /// Key-value map of domain values (`SortMap`).
    Map(Vec<(Self, Self)>),
    /// Set of domain values (`SortSet`).
    Set(Vec<Self>),
}

impl ExternalHookValue {
    /// Borrows the underlying [`SmallInt`] if this value is [`Self::Int`].
    #[must_use]
    pub const fn as_int(&self) -> Option<&SmallInt> {
        match self {
            Self::Int(v) => Some(v),
            _ => None,
        }
    }

    /// Returns the underlying `bool` if this value is [`Self::Bool`].
    #[must_use]
    pub const fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Bool(b) => Some(*b),
            _ => None,
        }
    }

    /// Borrows the underlying `&str` if this value is [`Self::String`].
    #[must_use]
    pub fn as_str(&self) -> Option<&str> {
        match self {
            Self::String(s) => Some(s.as_str()),
            _ => None,
        }
    }

    /// Borrows the underlying byte slice if this value is [`Self::Bytes`].
    #[must_use]
    pub fn as_bytes(&self) -> Option<&[u8]> {
        match self {
            Self::Bytes(b) => Some(b.as_slice()),
            _ => None,
        }
    }

    /// Borrows the underlying list items if this value is [`Self::List`].
    #[must_use]
    pub fn as_list(&self) -> Option<&[Self]> {
        match self {
            Self::List(items) => Some(items.as_slice()),
            _ => None,
        }
    }

    /// Borrows the underlying map entries if this value is [`Self::Map`].
    #[must_use]
    pub fn as_map(&self) -> Option<&[(Self, Self)]> {
        match self {
            Self::Map(entries) => Some(entries.as_slice()),
            _ => None,
        }
    }

    /// Borrows the underlying set elements if this value is [`Self::Set`].
    #[must_use]
    pub fn as_set(&self) -> Option<&[Self]> {
        match self {
            Self::Set(elements) => Some(elements.as_slice()),
            _ => None,
        }
    }

    const fn kind_label(&self) -> &'static str {
        match self {
            Self::Int(_) => "Int",
            Self::Bool(_) => "Bool",
            Self::String(_) => "String",
            Self::Bytes(_) => "Bytes",
            Self::List(_) => "List",
            Self::Map(_) => "Map",
            Self::Set(_) => "Set",
        }
    }
}

impl From<SmallInt> for ExternalHookValue {
    fn from(value: SmallInt) -> Self {
        Self::Int(value)
    }
}

impl From<i64> for ExternalHookValue {
    fn from(value: i64) -> Self {
        Self::Int(SmallInt::from(value))
    }
}

impl From<i32> for ExternalHookValue {
    fn from(value: i32) -> Self {
        Self::Int(SmallInt::from(value))
    }
}

impl From<u32> for ExternalHookValue {
    fn from(value: u32) -> Self {
        Self::Int(SmallInt::from(value))
    }
}

impl From<u64> for ExternalHookValue {
    fn from(value: u64) -> Self {
        Self::Int(SmallInt::from(value))
    }
}

impl From<bool> for ExternalHookValue {
    fn from(value: bool) -> Self {
        Self::Bool(value)
    }
}

impl From<String> for ExternalHookValue {
    fn from(value: String) -> Self {
        Self::String(value)
    }
}

impl From<&str> for ExternalHookValue {
    fn from(value: &str) -> Self {
        Self::String(value.to_owned())
    }
}

impl From<Vec<u8>> for ExternalHookValue {
    fn from(value: Vec<u8>) -> Self {
        Self::Bytes(value)
    }
}

impl From<&[u8]> for ExternalHookValue {
    fn from(value: &[u8]) -> Self {
        Self::Bytes(value.to_vec())
    }
}

/// Thread-safe custom Rust hook callback signature.
///
/// - Returning `Ok(Some(value))` reduces the hook application to the corresponding domain term of
///   the symbol's result sort.
/// - Returning `Ok(None)` leaves the application unevaluated so partial domain inputs or symbolic
///   equational rules can take over cleanly.
/// - Returning `Err(msg)` propagates a fatal [`crate::SymbolicError::Hook`] error out of
///   simplification and symbolic execution.
pub type ExternalHookFn =
    Arc<dyn Fn(&[ExternalHookValue]) -> Result<Option<ExternalHookValue>, String> + Send + Sync>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum HookBindingKind {
    HostClosure,
    GuestDispatcher {
        entry: EntryIndex,
        engine_identity: &'static str,
        fuel_per_call: u64,
        max_memory_bytes: usize,
        module_identity: Option<[u8; 32]>,
    },
}

#[derive(Clone)]
struct RegisteredHook {
    kind: HookBindingKind,
    func: ExternalHookFn,
}

/// Registry of in-process Rust hook closures and guest dispatchers attached to a
/// [`crate::NativeSymbolicEngine`].
///
/// Hooks are keyed by their canonical KORE `[hook("...")]` string (for example `"CRYPTO.blake3"`).
/// When attached to a symbolic engine, registered hooks execute ONLY on fully concrete domain
/// arguments and never fire on symbolic terms.
#[derive(Clone, Default)]
pub struct ExternalHookRegistry {
    hooks: BTreeMap<String, RegisteredHook>,
}

impl fmt::Debug for ExternalHookRegistry {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let names: Vec<&str> = self.hooks.keys().map(String::as_str).collect();
        f.debug_struct("ExternalHookRegistry")
            .field("len", &self.hooks.len())
            .field("hooks", &names)
            .finish()
    }
}

impl ExternalHookRegistry {
    /// Creates an empty external hook registry.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            hooks: BTreeMap::new(),
        }
    }

    /// Registers a custom Rust hook closure under `hook_name`, replacing any previous binding.
    pub fn register(
        &mut self,
        hook_name: impl Into<String>,
        func: impl Fn(&[ExternalHookValue]) -> Result<Option<ExternalHookValue>, String>
        + Send
        + Sync
        + 'static,
    ) -> &mut Self {
        self.hooks.insert(
            hook_name.into(),
            RegisteredHook {
                kind: HookBindingKind::HostClosure,
                func: Arc::new(func),
            },
        );
        self
    }

    /// Registers a pre-wrapped [`ExternalHookFn`] under `hook_name`, replacing any previous
    /// binding.
    pub fn register_arc(&mut self, hook_name: impl Into<String>, func: ExternalHookFn) -> &mut Self {
        self.hooks.insert(
            hook_name.into(),
            RegisteredHook {
                kind: HookBindingKind::HostClosure,
                func,
            },
        );
        self
    }

    /// Builder-style helper registering a custom Rust hook closure under `hook_name`.
    #[must_use]
    pub fn with_hook(
        mut self,
        hook_name: impl Into<String>,
        func: impl Fn(&[ExternalHookValue]) -> Result<Option<ExternalHookValue>, String>
        + Send
        + Sync
        + 'static,
    ) -> Self {
        self.register(hook_name, func);
        self
    }

    /// Registers a [`GuestHookDispatch`] entry under `hook_name` using the deterministic
    /// [`encode_guest_hook_args`] / [`decode_guest_hook_response`] binary ABI.
    pub fn register_guest_dispatcher(
        &mut self,
        hook_name: impl Into<String>,
        entry: EntryIndex,
        dispatcher: Arc<dyn GuestHookDispatch>,
    ) -> &mut Self {
        let engine_identity = dispatcher.engine_identity();
        let module_identity = dispatcher.module_identity();
        let cfg = *dispatcher.pool_config();
        let func: ExternalHookFn = Arc::new(move |args: &[ExternalHookValue]| {
            if !dispatcher.supports_entry(entry) {
                return Err(format!(
                    "guest hook dispatcher does not support entry {}",
                    entry.0
                ));
            }
            let request_payload = encode_guest_hook_args(args)?;
            let response = dispatcher
                .invoke(entry, &request_payload)
                .map_err(|err| err.to_string())?;
            decode_guest_hook_response(&response.payload)
        });
        self.hooks.insert(
            hook_name.into(),
            RegisteredHook {
                kind: HookBindingKind::GuestDispatcher {
                    entry,
                    engine_identity,
                    fuel_per_call: cfg.fuel_per_call,
                    max_memory_bytes: cfg.max_memory_bytes,
                    module_identity,
                },
                func,
            },
        );
        self
    }

    /// Builder-style helper registering a [`GuestHookDispatch`] entry under `hook_name`.
    #[must_use]
    pub fn with_guest_dispatcher(
        mut self,
        hook_name: impl Into<String>,
        entry: EntryIndex,
        dispatcher: Arc<dyn GuestHookDispatch>,
    ) -> Self {
        self.register_guest_dispatcher(hook_name, entry, dispatcher);
        self
    }

    /// Returns `true` when no external hooks are registered.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.hooks.is_empty()
    }

    /// Returns the number of registered external hooks.
    #[must_use]
    pub fn len(&self) -> usize {
        self.hooks.len()
    }

    /// Returns `true` when `hook_name` is registered.
    #[must_use]
    pub fn contains(&self, hook_name: &str) -> bool {
        self.hooks.contains_key(hook_name)
    }

    /// Looks up the registered callback for `hook_name`.
    #[must_use]
    pub fn get(&self, hook_name: &str) -> Option<&ExternalHookFn> {
        self.hooks.get(hook_name).map(|entry| &entry.func)
    }

    /// Returns the deterministically sorted list of registered hook names.
    #[must_use]
    pub fn hook_names(&self) -> Vec<&str> {
        self.hooks.keys().map(String::as_str).collect()
    }

    /// Invokes a registered hook directly on concrete `args`.
    ///
    /// Returns `Ok(None)` if `hook_name` is not registered or if the hook returns `Ok(None)`.
    ///
    /// # Errors
    /// Returns the error message produced by the hook closure or guest dispatcher.
    pub fn invoke(
        &self,
        hook_name: &str,
        args: &[ExternalHookValue],
    ) -> Result<Option<ExternalHookValue>, String> {
        let Some(entry) = self.hooks.get(hook_name) else {
            return Ok(None);
        };
        (entry.func)(args)
    }

    /// Returns [`Self::content_digest`] only when every binding is a guest dispatcher that names
    /// its loaded code; host closures (and opaque custom dispatchers) cannot be keyed, so
    /// persistent caches must bypass on `None`.
    #[must_use]
    pub fn cache_identity(&self) -> Option<ContentDigest> {
        self.hooks
            .values()
            .all(|hook| {
                matches!(
                    hook.kind,
                    HookBindingKind::GuestDispatcher {
                        module_identity: Some(_),
                        ..
                    }
                )
            })
            .then(|| self.content_digest())
    }

    /// Computes a deterministic BLAKE3 [`ContentDigest`] over the sorted set of registered hook
    /// names, binding kinds, and guest module identities (module bytes, engine profile, Wasmtime
    /// version) so [`crate::RuntimeConfig`] and caches distinguish engines with different
    /// external hook bindings.
    #[must_use]
    pub fn content_digest(&self) -> ContentDigest {
        let mut hasher = Hasher::new();
        let domain_len =
            u64::try_from(EXTERNAL_HOOK_REGISTRY_DIGEST_DOMAIN.len()).unwrap_or(u64::MAX);
        hasher.update(&domain_len.to_le_bytes());
        hasher.update(EXTERNAL_HOOK_REGISTRY_DIGEST_DOMAIN);

        let count = u64::try_from(self.hooks.len()).unwrap_or(u64::MAX);
        hasher.update(&count.to_le_bytes());
        for (name, entry) in &self.hooks {
            let name_len = u64::try_from(name.len()).unwrap_or(u64::MAX);
            hasher.update(&name_len.to_le_bytes());
            hasher.update(name.as_bytes());
            match entry.kind {
                HookBindingKind::HostClosure => {
                    hasher.update(&[0_u8]);
                }
                HookBindingKind::GuestDispatcher {
                    entry: idx,
                    engine_identity,
                    fuel_per_call,
                    max_memory_bytes,
                    module_identity,
                } => {
                    hasher.update(&[1_u8]);
                    hasher.update(&idx.0.to_le_bytes());
                    let eng_len = u64::try_from(engine_identity.len()).unwrap_or(u64::MAX);
                    hasher.update(&eng_len.to_le_bytes());
                    hasher.update(engine_identity.as_bytes());
                    hasher.update(&fuel_per_call.to_le_bytes());
                    let mem = u64::try_from(max_memory_bytes).unwrap_or(u64::MAX);
                    hasher.update(&mem.to_le_bytes());
                    match module_identity {
                        Some(id) => {
                            hasher.update(&[1_u8]);
                            hasher.update(&id);
                        }
                        None => {
                            hasher.update(&[0_u8]);
                        }
                    }
                }
            }
        }
        ContentDigest::from_bytes(*hasher.finalize().as_bytes())
    }
}

/// Encodes concrete external hook arguments into the versioned binary guest-hook request ABI.
///
/// # Errors
/// Returns an error if a value exceeds the maximum nesting depth or `u32::MAX` length bound.
pub fn encode_guest_hook_args(args: &[ExternalHookValue]) -> Result<Vec<u8>, String> {
    let mut buf = Vec::new();
    buf.push(GUEST_ABI_VERSION);
    write_u32_len(&mut buf, args.len(), "argument count")?;
    for arg in args {
        encode_value(&mut buf, arg, 0)?;
    }
    Ok(buf)
}

/// Decodes a binary guest-hook request payload produced by [`encode_guest_hook_args`].
///
/// # Errors
/// Returns an error if the version byte is unsupported, the payload is truncated, or trailing
/// bytes remain unconsumed.
pub fn decode_guest_hook_args(payload: &[u8]) -> Result<Vec<ExternalHookValue>, String> {
    let mut cursor = ByteCursor::new(payload);
    let version = cursor.read_u8("ABI version")?;
    if version != GUEST_ABI_VERSION {
        return Err(format!(
            "unsupported guest hook ABI version {version} (expected {GUEST_ABI_VERSION})"
        ));
    }
    let count = cursor.read_u32("argument count")? as usize;
    let mut args = Vec::with_capacity(count.min(1024));
    for _ in 0..count {
        args.push(decode_value(&mut cursor, 0)?);
    }
    cursor.expect_eof()?;
    Ok(args)
}

/// Encodes a guest hook response (`Ok(Some(val))`, `Ok(None)`, or `Err(msg)`) into the versioned
/// binary guest-hook response ABI.
///
/// # Errors
/// Returns an error if a value exceeds the maximum nesting depth or `u32::MAX` length bound.
pub fn encode_guest_hook_response(
    result: Result<Option<&ExternalHookValue>, &str>,
) -> Result<Vec<u8>, String> {
    let mut buf = Vec::new();
    buf.push(GUEST_ABI_VERSION);
    match result {
        Ok(None) => {
            buf.push(RESP_TAG_NONE);
        }
        Ok(Some(val)) => {
            buf.push(RESP_TAG_SOME);
            encode_value(&mut buf, val, 0)?;
        }
        Err(msg) => {
            buf.push(RESP_TAG_ERR);
            write_bytes_with_len(&mut buf, msg.as_bytes(), "error message")?;
        }
    }
    Ok(buf)
}

/// Decodes a binary guest-hook response payload produced by [`encode_guest_hook_response`].
///
/// # Errors
/// Returns an error if the payload is malformed, uses an unsupported ABI version, or encodes a
/// guest-side error outcome.
pub fn decode_guest_hook_response(payload: &[u8]) -> Result<Option<ExternalHookValue>, String> {
    let mut cursor = ByteCursor::new(payload);
    let version = cursor.read_u8("ABI version")?;
    if version != GUEST_ABI_VERSION {
        return Err(format!(
            "unsupported guest hook ABI version {version} (expected {GUEST_ABI_VERSION})"
        ));
    }
    let tag = cursor.read_u8("response tag")?;
    match tag {
        RESP_TAG_NONE => {
            cursor.expect_eof()?;
            Ok(None)
        }
        RESP_TAG_SOME => {
            let value = decode_value(&mut cursor, 0)?;
            cursor.expect_eof()?;
            Ok(Some(value))
        }
        RESP_TAG_ERR => {
            let msg_bytes = cursor.read_len_prefixed_bytes("error message")?;
            cursor.expect_eof()?;
            let msg = std::str::from_utf8(msg_bytes)
                .map_err(|err| format!("invalid UTF-8 in guest hook error message: {err}"))?;
            Err(msg.to_owned())
        }
        other => Err(format!("unknown guest hook response tag {other}")),
    }
}

fn write_u32_len(buf: &mut Vec<u8>, len: usize, label: &str) -> Result<(), String> {
    let len_u32 =
        u32::try_from(len).map_err(|_| format!("guest hook {label} ({len}) exceeds u32::MAX"))?;
    buf.extend_from_slice(&len_u32.to_le_bytes());
    Ok(())
}

fn write_bytes_with_len(buf: &mut Vec<u8>, bytes: &[u8], label: &str) -> Result<(), String> {
    write_u32_len(buf, bytes.len(), label)?;
    buf.extend_from_slice(bytes);
    Ok(())
}

fn encode_value(buf: &mut Vec<u8>, value: &ExternalHookValue, depth: usize) -> Result<(), String> {
    if depth >= MAX_VALUE_NESTING_DEPTH {
        return Err(format!(
            "external hook value exceeded maximum nesting depth ({MAX_VALUE_NESTING_DEPTH})"
        ));
    }
    match value {
        ExternalHookValue::Int(v) => {
            buf.push(TAG_INT);
            let decimal = v.to_string();
            write_bytes_with_len(buf, decimal.as_bytes(), "integer decimal length")?;
        }
        ExternalHookValue::Bool(b) => {
            buf.push(TAG_BOOL);
            buf.push(u8::from(*b));
        }
        ExternalHookValue::String(s) => {
            buf.push(TAG_STRING);
            write_bytes_with_len(buf, s.as_bytes(), "string length")?;
        }
        ExternalHookValue::Bytes(b) => {
            buf.push(TAG_BYTES);
            write_bytes_with_len(buf, b, "bytes length")?;
        }
        ExternalHookValue::List(items) => {
            buf.push(TAG_LIST);
            write_u32_len(buf, items.len(), "list length")?;
            for item in items {
                encode_value(buf, item, depth + 1)?;
            }
        }
        ExternalHookValue::Map(entries) => {
            buf.push(TAG_MAP);
            write_u32_len(buf, entries.len(), "map length")?;
            for (k, v) in entries {
                encode_value(buf, k, depth + 1)?;
                encode_value(buf, v, depth + 1)?;
            }
        }
        ExternalHookValue::Set(elements) => {
            buf.push(TAG_SET);
            write_u32_len(buf, elements.len(), "set length")?;
            for elem in elements {
                encode_value(buf, elem, depth + 1)?;
            }
        }
    }
    Ok(())
}

struct ByteCursor<'a> {
    bytes: &'a [u8],
    offset: usize,
}

impl<'a> ByteCursor<'a> {
    const fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, offset: 0 }
    }

    fn read_u8(&mut self, label: &str) -> Result<u8, String> {
        let Some(&b) = self.bytes.get(self.offset) else {
            return Err(format!("truncated guest hook payload while reading {label}"));
        };
        self.offset += 1;
        Ok(b)
    }

    fn read_u32(&mut self, label: &str) -> Result<u32, String> {
        let slice = self.read_exact(4, label)?;
        let arr: [u8; 4] = slice
            .try_into()
            .map_err(|_| format!("invalid u32 slice while reading {label}"))?;
        Ok(u32::from_le_bytes(arr))
    }

    fn read_exact(&mut self, len: usize, label: &str) -> Result<&'a [u8], String> {
        let end = self
            .offset
            .checked_add(len)
            .ok_or_else(|| format!("guest hook payload offset overflow while reading {label}"))?;
        let Some(slice) = self.bytes.get(self.offset..end) else {
            return Err(format!("truncated guest hook payload while reading {label}"));
        };
        self.offset = end;
        Ok(slice)
    }

    fn read_len_prefixed_bytes(&mut self, label: &str) -> Result<&'a [u8], String> {
        let len = self.read_u32(label)? as usize;
        self.read_exact(len, label)
    }

    fn expect_eof(&self) -> Result<(), String> {
        if self.offset == self.bytes.len() {
            Ok(())
        } else {
            Err(format!(
                "guest hook payload had {} trailing unconsumed bytes",
                self.bytes.len() - self.offset
            ))
        }
    }
}

fn decode_value(cursor: &mut ByteCursor<'_>, depth: usize) -> Result<ExternalHookValue, String> {
    if depth >= MAX_VALUE_NESTING_DEPTH {
        return Err(format!(
            "guest hook value exceeded maximum nesting depth ({MAX_VALUE_NESTING_DEPTH})"
        ));
    }
    let tag = cursor.read_u8("value tag")?;
    match tag {
        TAG_INT => {
            let raw = cursor.read_len_prefixed_bytes("integer value")?;
            let text = std::str::from_utf8(raw)
                .map_err(|err| format!("invalid UTF-8 in guest hook integer: {err}"))?;
            let int_val = SmallInt::parse_radix(text, 10)
                .map_err(|err| format!("invalid decimal integer `{text}` in guest hook: {err}"))?;
            Ok(ExternalHookValue::Int(int_val))
        }
        TAG_BOOL => {
            let b = cursor.read_u8("bool value")?;
            match b {
                0 => Ok(ExternalHookValue::Bool(false)),
                1 => Ok(ExternalHookValue::Bool(true)),
                other => Err(format!("invalid guest hook bool byte {other}")),
            }
        }
        TAG_STRING => {
            let raw = cursor.read_len_prefixed_bytes("string value")?;
            let text = std::str::from_utf8(raw)
                .map_err(|err| format!("invalid UTF-8 in guest hook string: {err}"))?;
            Ok(ExternalHookValue::String(text.to_owned()))
        }
        TAG_BYTES => {
            let raw = cursor.read_len_prefixed_bytes("bytes value")?;
            Ok(ExternalHookValue::Bytes(raw.to_vec()))
        }
        TAG_LIST => {
            let count = cursor.read_u32("list length")? as usize;
            let mut items = Vec::with_capacity(count.min(1024));
            for _ in 0..count {
                items.push(decode_value(cursor, depth + 1)?);
            }
            Ok(ExternalHookValue::List(items))
        }
        TAG_MAP => {
            let count = cursor.read_u32("map length")? as usize;
            let mut entries = Vec::with_capacity(count.min(1024));
            for _ in 0..count {
                let k = decode_value(cursor, depth + 1)?;
                let v = decode_value(cursor, depth + 1)?;
                entries.push((k, v));
            }
            Ok(ExternalHookValue::Map(entries))
        }
        TAG_SET => {
            let count = cursor.read_u32("set length")? as usize;
            let mut elements = Vec::with_capacity(count.min(1024));
            for _ in 0..count {
                elements.push(decode_value(cursor, depth + 1)?);
            }
            Ok(ExternalHookValue::Set(elements))
        }
        other => Err(format!("unknown guest hook value tag {other}")),
    }
}

/// Outcome of evaluating an external hook on simplified argument terms.
pub(crate) enum ExternalHookEval {
    /// Hook evaluated soundly to a concrete domain [`Term`].
    Result(Term),
    /// At least one argument was symbolic/non-domain or the hook returned `Ok(None)`; leave
    /// the original application untouched.
    Symbolic,
    /// Hook invocation or return-sort conversion failed.
    Error(String),
}

/// Evaluates an external hook registered under `hook_name` on `args`, strictly preserving
/// symbolic soundness by refusing to invoke the hook if ANY argument is non-concrete.
pub(crate) fn eval_external_hook(
    registry: &ExternalHookRegistry,
    hook_name: &str,
    symbol: &Symbol,
    args: &[Term],
    table: &SymbolTable,
) -> ExternalHookEval {
    let Some(func) = registry.get(hook_name) else {
        return ExternalHookEval::Symbolic;
    };

    let mut concrete_args = Vec::with_capacity(args.len());
    for arg in args {
        let Some(value) = try_term_to_external_value(arg, 0) else {
            return ExternalHookEval::Symbolic;
        };
        concrete_args.push(value);
    }

    match func(&concrete_args) {
        Ok(Some(value)) => match external_value_to_term(value, symbol.result_sort(), table, 0) {
            Ok(term) => ExternalHookEval::Result(term),
            Err(err) => ExternalHookEval::Error(format!(
                "external hook `{hook_name}` result sort mismatch: {err}"
            )),
        },
        Ok(None) => ExternalHookEval::Symbolic,
        Err(msg) => ExternalHookEval::Error(format!("external hook `{hook_name}` failed: {msg}")),
    }
}

/// Converts a concrete domain [`Term`] into an [`ExternalHookValue`].
///
/// Returns `None` if `term` or any nested subterm is symbolic (contains any element or set
/// variable), an unevaluated or constructor application, bottom, or a non-builtin domain value.
pub(crate) fn try_term_to_external_value(term: &Term, depth: usize) -> Option<ExternalHookValue> {
    if depth >= MAX_VALUE_NESTING_DEPTH || !term.is_ground() {
        return None;
    }
    match term.kind() {
        TermKind::Int(v) => Some(ExternalHookValue::Int(v.clone())),
        TermKind::Bool(b) => Some(ExternalHookValue::Bool(*b)),
        TermKind::String(s) => Some(ExternalHookValue::String(s.to_string())),
        TermKind::Bytes(b) => Some(ExternalHookValue::Bytes(b.to_vec())),
        TermKind::Injection { child, .. } => try_term_to_external_value(child, depth + 1),
        TermKind::BuiltinList { items, .. } => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(try_term_to_external_value(item, depth + 1)?);
            }
            Some(ExternalHookValue::List(out))
        }
        TermKind::BuiltinSet { elements, .. } => {
            let mut out = Vec::with_capacity(elements.len());
            for elem in elements {
                out.push(try_term_to_external_value(elem, depth + 1)?);
            }
            Some(ExternalHookValue::Set(out))
        }
        TermKind::BuiltinMap { entries, .. } => {
            let mut out = Vec::with_capacity(entries.len());
            for (k, v) in entries {
                out.push((
                    try_term_to_external_value(k, depth + 1)?,
                    try_term_to_external_value(v, depth + 1)?,
                ));
            }
            Some(ExternalHookValue::Map(out))
        }
        TermKind::Variable { .. }
        | TermKind::DomainValue { .. }
        | TermKind::Application { .. }
        | TermKind::As { .. }
        | TermKind::Bottom { .. } => None,
    }
}

/// Converts an [`ExternalHookValue`] back into a well-sorted [`Term`] matching `result_sort`.
pub(crate) fn external_value_to_term(
    value: ExternalHookValue,
    result_sort: SortId,
    table: &SymbolTable,
    depth: usize,
) -> Result<Term, String> {
    if depth >= MAX_VALUE_NESTING_DEPTH {
        return Err(format!(
            "external hook return value exceeded maximum nesting depth ({MAX_VALUE_NESTING_DEPTH})"
        ));
    }
    let sort_name = table.sort(result_sort).map_or("", SortRef::name);

    if sort_name == "SortKItem" {
        let natural_name = natural_sort_name(&value);
        if let Some(sub_sort) = table.sort_by_name(natural_name).map(SortRef::id) {
            let inner = external_value_to_term(value, sub_sort, table, depth + 1)?;
            return Ok(Term::injection(sub_sort, result_sort, inner));
        }
    }

    match value {
        ExternalHookValue::Int(v) => {
            ensure_compatible_sort(sort_name, "SortInt", "Int")?;
            Ok(Term::int_literal(result_sort, v))
        }
        ExternalHookValue::Bool(b) => {
            ensure_compatible_sort(sort_name, "SortBool", "Bool")?;
            Ok(Term::bool_literal(result_sort, b))
        }
        ExternalHookValue::String(s) => {
            ensure_compatible_sort(sort_name, "SortString", "String")?;
            Ok(Term::string_literal(result_sort, s))
        }
        ExternalHookValue::Bytes(b) => {
            ensure_compatible_sort(sort_name, "SortBytes", "Bytes")?;
            Ok(Term::bytes_literal(result_sort, b))
        }
        ExternalHookValue::List(items) => {
            ensure_compatible_sort(sort_name, "SortList", "List")?;
            let mut converted = Vec::with_capacity(items.len());
            for item in items {
                let elem_sort = collection_element_sort(&item, table)?;
                converted.push(external_value_to_term(item, elem_sort, table, depth + 1)?);
            }
            Ok(Term::builtin_list(result_sort, converted))
        }
        ExternalHookValue::Set(elements) => {
            ensure_compatible_sort(sort_name, "SortSet", "Set")?;
            let mut converted = Vec::with_capacity(elements.len());
            for elem in elements {
                let elem_sort = collection_element_sort(&elem, table)?;
                converted.push(external_value_to_term(elem, elem_sort, table, depth + 1)?);
            }
            Ok(Term::builtin_set(result_sort, converted))
        }
        ExternalHookValue::Map(entries) => {
            ensure_compatible_sort(sort_name, "SortMap", "Map")?;
            let mut converted = Vec::with_capacity(entries.len());
            for (k, v) in entries {
                let key_sort = collection_element_sort(&k, table)?;
                let val_sort = collection_element_sort(&v, table)?;
                let key_term = external_value_to_term(k, key_sort, table, depth + 1)?;
                let val_term = external_value_to_term(v, val_sort, table, depth + 1)?;
                converted.push((key_term, val_term));
            }
            Ok(Term::builtin_map(result_sort, converted))
        }
    }
}

const fn natural_sort_name(value: &ExternalHookValue) -> &'static str {
    match value {
        ExternalHookValue::Int(_) => "SortInt",
        ExternalHookValue::Bool(_) => "SortBool",
        ExternalHookValue::String(_) => "SortString",
        ExternalHookValue::Bytes(_) => "SortBytes",
        ExternalHookValue::List(_) => "SortList",
        ExternalHookValue::Map(_) => "SortMap",
        ExternalHookValue::Set(_) => "SortSet",
    }
}

fn ensure_compatible_sort(
    actual_sort_name: &str,
    expected_sort_name: &str,
    value_label: &str,
) -> Result<(), String> {
    if actual_sort_name == expected_sort_name {
        return Ok(());
    }
    let conflicting_builtin = matches!(
        actual_sort_name,
        "SortInt" | "SortBool" | "SortString" | "SortBytes" | "SortList" | "SortSet" | "SortMap"
    );
    if conflicting_builtin {
        Err(format!(
            "returned {value_label} value for symbol with result sort `{actual_sort_name}` (expected `{expected_sort_name}`)"
        ))
    } else {
        Ok(())
    }
}

fn collection_element_sort(
    value: &ExternalHookValue,
    table: &SymbolTable,
) -> Result<SortId, String> {
    if let Some(kitem) = table.sort_by_name("SortKItem") {
        return Ok(kitem.id());
    }
    let natural = natural_sort_name(value);
    table
        .sort_by_name(natural)
        .map(SortRef::id)
        .ok_or_else(|| {
            format!(
                "symbol table missing sort `{natural}` (and `SortKItem`) for nested {} collection element",
                value.kind_label()
            )
        })
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;
    use std::sync::atomic::{AtomicUsize, Ordering};

    use kayo_hooks::{
        EntryIndex, GuestAllocationStrategy, GuestCallResponse, GuestHookDispatch,
        GuestPoolConfig, HookError, SmallInt,
    };
    use kayo_kore::{parse_definition, parse_pattern};
    use kayo_telemetry::NullTelemetrySink;

    use super::{
        decode_guest_hook_args, decode_guest_hook_response, encode_guest_hook_args,
        encode_guest_hook_response,
    };
    use crate::{
        ExecutionBudget, ExternalHookRegistry, ExternalHookValue, NativeSymbolicEngine,
        ReadingPolicy, RequestCacheKey, RunRequest, RuntimeConfig, StopReason, SymbolicEngine,
        SymbolicError,
    };

    #[test]
    fn guest_abi_codec_round_trips_all_external_hook_value_variants() {
        let big = SmallInt::parse_radix("1234567890123456789012345678901234567890", 10)
            .expect("big integer parses");
        let args = vec![
            ExternalHookValue::Int(SmallInt::from(-42_i64)),
            ExternalHookValue::Int(big),
            ExternalHookValue::Bool(true),
            ExternalHookValue::Bool(false),
            ExternalHookValue::String("hello\nworld".to_owned()),
            ExternalHookValue::Bytes(vec![0x00, 0xde, 0xad, 0xbe, 0xef]),
            ExternalHookValue::List(vec![
                ExternalHookValue::from(1_i64),
                ExternalHookValue::from("two"),
            ]),
            ExternalHookValue::Map(vec![(
                ExternalHookValue::from("k"),
                ExternalHookValue::from(b"val".as_slice()),
            )]),
            ExternalHookValue::Set(vec![
                ExternalHookValue::from(10_i64),
                ExternalHookValue::from(20_i64),
            ]),
        ];

        let encoded = encode_guest_hook_args(&args).expect("args encode");
        let decoded = decode_guest_hook_args(&encoded).expect("args decode");
        assert_eq!(decoded, args);

        let some_val = ExternalHookValue::List(args);
        let resp_some = encode_guest_hook_response(Ok(Some(&some_val))).expect("some encodes");
        assert_eq!(
            decode_guest_hook_response(&resp_some).expect("some decodes"),
            Some(some_val)
        );

        let resp_none = encode_guest_hook_response(Ok(None)).expect("none encodes");
        assert_eq!(
            decode_guest_hook_response(&resp_none).expect("none decodes"),
            None
        );

        let resp_err = encode_guest_hook_response(Err("domain overflow")).expect("err encodes");
        assert_eq!(
            decode_guest_hook_response(&resp_err),
            Err("domain overflow".to_owned())
        );
    }

    #[test]
    fn registry_content_digest_is_deterministic_order_independent_and_sensitive() {
        let reg_a = ExternalHookRegistry::new()
            .with_hook("CRYPTO.blake3", |_| Ok(None))
            .with_hook("CRYPTO.poseidon", |_| Ok(None));
        let reg_b = ExternalHookRegistry::new()
            .with_hook("CRYPTO.poseidon", |_| Ok(None))
            .with_hook("CRYPTO.blake3", |_| Ok(None));
        let reg_c = ExternalHookRegistry::new().with_hook("CRYPTO.blake3", |_| Ok(None));

        assert_eq!(reg_a.len(), 2);
        assert!(!reg_a.is_empty());
        assert!(reg_a.contains("CRYPTO.blake3"));
        assert!(!reg_a.contains("CRYPTO.missing"));
        assert_eq!(reg_a.hook_names(), vec!["CRYPTO.blake3", "CRYPTO.poseidon"]);
        assert_eq!(reg_a.content_digest(), reg_b.content_digest());
        assert_ne!(reg_a.content_digest(), reg_c.content_digest());
        assert_ne!(
            reg_a.content_digest(),
            ExternalHookRegistry::new().content_digest()
        );

        let cfg_plain = RuntimeConfig::new();
        let cfg_hooks = RuntimeConfig::new().with_external_hooks_registry(&reg_a);
        assert_ne!(cfg_plain.semantic_digest(), cfg_hooks.semantic_digest());

        let def_digest = kayo_kore::digest_bytes(b"crypto-def");
        let req = RunRequest::single_path(
            parse_pattern(r#"\dv{SortInt{}}("0")"#).expect("int pattern parses"),
        );
        assert_ne!(
            RequestCacheKey::compute(def_digest, &cfg_plain, &req),
            RequestCacheKey::compute(def_digest, &cfg_hooks, &req)
        );
    }

    fn build_blake3_test_hooks() -> ExternalHookRegistry {
        ExternalHookRegistry::new()
            .with_hook("CRYPTO.blake3", |args| {
                let [ExternalHookValue::Bytes(data)] = args else {
                    return Err("expected 1 Bytes argument".to_owned());
                };
                let hash = blake3::hash(data);
                Ok(Some(ExternalHookValue::Bytes(hash.as_bytes().to_vec())))
            })
            .with_hook("CRYPTO.blake3Hex", |args| {
                let [ExternalHookValue::String(text)] = args else {
                    return Err("expected 1 String argument".to_owned());
                };
                let hex = blake3::hash(text.as_bytes()).to_hex().to_string();
                Ok(Some(ExternalHookValue::String(hex)))
            })
            .with_hook("CRYPTO.blake3Tag", |args| {
                let [ExternalHookValue::Int(n)] = args else {
                    return Err("expected 1 Int argument".to_owned());
                };
                let digest = blake3::hash(n.to_string().as_bytes());
                let first8: [u8; 8] = digest.as_bytes()[0..8]
                    .try_into()
                    .expect("32-byte digest has 8-byte prefix");
                let tag = i64::from_le_bytes(first8) & 0x7fff_ffff_ffff_ffff;
                Ok(Some(ExternalHookValue::from(tag)))
            })
    }

    #[test]
    fn concrete_blake3_external_hook_reduces_bytes_string_and_int() {
        let kore = r#"
[]
module CRYPTO-TEST
  hooked-sort SortInt{} [hook{}("INT.Int")]
  hooked-sort SortString{} [hook{}("STRING.String")]
  hooked-sort SortBytes{} [hook{}("BYTES.Bytes")]
  hooked-symbol blake3Bytes{}(SortBytes{}) : SortBytes{} [function{}(), total{}(), hook{}("CRYPTO.blake3")]
  hooked-symbol blake3Hex{}(SortString{}) : SortString{} [function{}(), total{}(), hook{}("CRYPTO.blake3Hex")]
  hooked-symbol blake3Tag{}(SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("CRYPTO.blake3Tag")]
endmodule []
"#;
        let def = parse_definition(kore).expect("KORE definition parses");
        let hooks = build_blake3_test_hooks();

        let engine = NativeSymbolicEngine::from_kore_definition(
            &def,
            "CRYPTO-TEST",
            RuntimeConfig::new().into_arc(),
        )
        .expect("engine initializes")
        .with_external_hooks(Arc::new(hooks));

        let hex_pat =
            parse_pattern(r#"blake3Hex{}(\dv{SortString{}}("kayo-symbolic"))"#).expect("parses");
        let hex_out = engine
            .simplify(
                &hex_pat,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                &NullTelemetrySink,
            )
            .expect("blake3Hex simplifies");
        assert_eq!(hex_out.stop_reason, StopReason::Finished);
        let expected_hex = blake3::hash(b"kayo-symbolic").to_hex().to_string();
        assert_eq!(
            hex_out.states,
            vec![
                parse_pattern(&format!(r#"\dv{{SortString{{}}}}("{expected_hex}")"#))
                    .expect("expected string pattern parses")
            ]
        );

        let bytes_pat =
            parse_pattern(r#"blake3Bytes{}(\dv{SortBytes{}}("abc"))"#).expect("bytes call parses");
        let bytes_out = engine
            .simplify(
                &bytes_pat,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                &NullTelemetrySink,
            )
            .expect("blake3Bytes simplifies");
        let expected_bytes = blake3::hash(b"abc");
        let expected_latin1: String = expected_bytes
            .as_bytes()
            .iter()
            .map(|&b| char::from(b))
            .collect();
        match &bytes_out.states[0] {
            kayo_kore::Pattern::DomainValue { value, .. } => {
                assert_eq!(value, &expected_latin1);
            }
            other => panic!("expected SortBytes DomainValue, got {other:?}"),
        }

        let int_pat =
            parse_pattern(r#"blake3Tag{}(\dv{SortInt{}}("42"))"#).expect("int call parses");
        let int_out = engine
            .simplify(
                &int_pat,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                &NullTelemetrySink,
            )
            .expect("blake3Tag simplifies");
        let digest_42 = blake3::hash(b"42");
        let prefix: [u8; 8] = digest_42.as_bytes()[0..8]
            .try_into()
            .expect("8-byte prefix");
        let expected_tag = i64::from_le_bytes(prefix) & 0x7fff_ffff_ffff_ffff;
        assert_eq!(
            int_out.states,
            vec![
                parse_pattern(&format!(r#"\dv{{SortInt{{}}}}("{expected_tag}")"#))
                    .expect("expected int parses")
            ]
        );
    }

    #[test]
    fn strictly_symbolic_fallback_skips_closure_and_preserves_symbolic_rewriting() {
        let kore = r#"
[]
module SYMBOLIC-HOOK-TEST
  sort SortState{} []
  hooked-sort SortInt{} [hook{}("INT.Int")]
  hooked-symbol hashInt{}(SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("CRYPTO.hashInt")]
  symbol start{}(SortInt{}) : SortState{} [constructor{}()]
  symbol done{}(SortInt{}) : SortState{} [constructor{}()]

  axiom{} \rewrites{SortState{}}(
    start{}(hashInt{}(X:SortInt{})),
    done{}(hashInt{}(X:SortInt{}))
  ) []
endmodule []
"#;
        let def = parse_definition(kore).expect("KORE parses");
        let call_count = Arc::new(AtomicUsize::new(0));
        let counter = Arc::clone(&call_count);

        let hooks = ExternalHookRegistry::new().with_hook("CRYPTO.hashInt", move |args| {
            counter.fetch_add(1, Ordering::SeqCst);
            let [ExternalHookValue::Int(n)] = args else {
                return Err("expected 1 Int".to_owned());
            };
            if n == &SmallInt::from(-1_i64) {
                return Ok(None);
            }
            if n == &SmallInt::from(-999_i64) {
                return Err("sentinel error".to_owned());
            }
            let sum = n.add(&SmallInt::from(100_i64));
            Ok(Some(ExternalHookValue::Int(sum)))
        });

        let engine = NativeSymbolicEngine::from_kore_definition(
            &def,
            "SYMBOLIC-HOOK-TEST",
            RuntimeConfig::new().into_arc(),
        )
        .expect("engine builds")
        .with_external_hooks(Arc::new(hooks));

        // 1. Symbolic argument X:SortInt{}: closure MUST NOT be invoked, term stays symbolic,
        //    and the symbolic rewrite rule `start(hashInt(X)) => done(hashInt(X))` still fires!
        let sym_initial =
            parse_pattern("start{}(hashInt{}(X:SortInt{}))").expect("symbolic start parses");
        let sym_expected =
            parse_pattern("done{}(hashInt{}(X:SortInt{}))").expect("symbolic done parses");
        let sym_out = engine
            .run(&RunRequest::single_path(sym_initial), &NullTelemetrySink)
            .expect("symbolic run succeeds");
        assert_eq!(call_count.load(Ordering::SeqCst), 0);
        assert_eq!(sym_out.stop_reason, StopReason::Finished);
        assert_eq!(sym_out.steps, 1);
        assert_eq!(sym_out.states, vec![sym_expected]);

        // 2. Concrete input returning Ok(None): closure runs once, leaves term unevaluated.
        let partial_pat =
            parse_pattern(r#"hashInt{}(\dv{SortInt{}}("-1"))"#).expect("partial parses");
        let partial_out = engine
            .simplify(
                &partial_pat,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                &NullTelemetrySink,
            )
            .expect("partial simplify succeeds");
        assert_eq!(call_count.load(Ordering::SeqCst), 1);
        assert_eq!(partial_out.states, vec![partial_pat]);

        // 3. Concrete input returning Ok(Some(val)): closure runs and reduces term.
        let ground_pat =
            parse_pattern(r#"hashInt{}(\dv{SortInt{}}("7"))"#).expect("ground parses");
        let ground_out = engine
            .simplify(
                &ground_pat,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                &NullTelemetrySink,
            )
            .expect("ground simplify succeeds");
        assert_eq!(call_count.load(Ordering::SeqCst), 2);
        assert_eq!(
            ground_out.states,
            vec![parse_pattern(r#"\dv{SortInt{}}("107")"#).expect("107 parses")]
        );

        // 4. Concrete input returning Err(msg): propagates clean SymbolicError::Hook.
        let err_pat =
            parse_pattern(r#"hashInt{}(\dv{SortInt{}}("-999"))"#).expect("err pat parses");
        let err_res = engine.simplify(
            &err_pat,
            ReadingPolicy::strict(),
            ExecutionBudget::unbounded(),
            &NullTelemetrySink,
        );
        assert_eq!(call_count.load(Ordering::SeqCst), 3);
        assert!(matches!(err_res, Err(SymbolicError::Hook(_))));
    }

    struct MockGuestHasher {
        config: GuestPoolConfig,
        calls: Arc<AtomicUsize>,
    }

    impl GuestHookDispatch for MockGuestHasher {
        fn pool_config(&self) -> &GuestPoolConfig {
            &self.config
        }

        fn supports_entry(&self, entry: EntryIndex) -> bool {
            entry == EntryIndex(7)
        }

        fn invoke(
            &self,
            entry: EntryIndex,
            request_payload: &[u8],
        ) -> Result<GuestCallResponse, HookError> {
            self.calls.fetch_add(1, Ordering::SeqCst);
            if !self.supports_entry(entry) {
                return Err(HookError::UnknownHook(format!("entry {}", entry.0)));
            }
            let args = decode_guest_hook_args(request_payload).map_err(HookError::GuestTrap)?;
            let [ExternalHookValue::Bytes(data)] = args.as_slice() else {
                return Err(HookError::GuestTrap("expected single Bytes arg".to_owned()));
            };
            let digest = blake3::hash(data);
            let hex = ExternalHookValue::String(digest.to_hex().to_string());
            let payload =
                encode_guest_hook_response(Ok(Some(&hex))).map_err(HookError::GuestTrap)?;
            Ok(GuestCallResponse {
                payload,
                strategy_used: GuestAllocationStrategy::Pooled,
            })
        }
    }

    struct IdentifiedGuest {
        config: GuestPoolConfig,
        identity: Option<[u8; 32]>,
    }

    impl GuestHookDispatch for IdentifiedGuest {
        fn pool_config(&self) -> &GuestPoolConfig {
            &self.config
        }

        fn module_identity(&self) -> Option<[u8; 32]> {
            self.identity
        }

        fn supports_entry(&self, _entry: EntryIndex) -> bool {
            false
        }

        fn invoke(
            &self,
            entry: EntryIndex,
            _request_payload: &[u8],
        ) -> Result<GuestCallResponse, HookError> {
            Err(HookError::UnknownHook(format!("entry {}", entry.0)))
        }
    }

    fn guest_registry(identity: Option<[u8; 32]>) -> ExternalHookRegistry {
        ExternalHookRegistry::new().with_guest_dispatcher(
            "WASM.hook",
            EntryIndex(0),
            Arc::new(IdentifiedGuest {
                config: GuestPoolConfig::default(),
                identity,
            }),
        )
    }

    #[test]
    fn registry_cache_identity_none_with_host_closure() {
        let empty = ExternalHookRegistry::new();
        assert_eq!(empty.cache_identity(), Some(empty.content_digest()));

        let host = ExternalHookRegistry::new().with_hook("CRYPTO.blake3", |_| Ok(None));
        assert_eq!(host.cache_identity(), None, "host closures are unkeyable");

        let guest = guest_registry(Some([7; 32]));
        assert_eq!(guest.cache_identity(), Some(guest.content_digest()));

        let opaque = guest_registry(None);
        assert_eq!(opaque.cache_identity(), None, "opaque dispatchers are unkeyable");

        let mixed = guest_registry(Some([7; 32])).with_hook("CRYPTO.blake3", |_| Ok(None));
        assert_eq!(mixed.cache_identity(), None);
    }

    #[test]
    fn registry_digest_differs_on_module_bytes() {
        let wasm_a = kayo_hooks::guest_module_identity(
            kayo_hooks::GUEST_ENGINE_ID,
            kayo_hooks::CORE_ENGINE_PROFILE,
            &[b"module-a"],
        );
        let wasm_b = kayo_hooks::guest_module_identity(
            kayo_hooks::GUEST_ENGINE_ID,
            kayo_hooks::CORE_ENGINE_PROFILE,
            &[b"module-b"],
        );
        assert_eq!(
            guest_registry(Some(wasm_a)).content_digest(),
            guest_registry(Some(wasm_a)).content_digest()
        );
        assert_ne!(
            guest_registry(Some(wasm_a)).content_digest(),
            guest_registry(Some(wasm_b)).content_digest(),
            "same name, entry and fuel with different .wasm must not share a key"
        );
        assert_ne!(
            guest_registry(None).content_digest(),
            guest_registry(Some(wasm_a)).content_digest()
        );
    }

    #[test]
    fn guest_hook_dispatch_bridge_evaluates_ground_and_skips_symbolic() {
        let kore = r#"
[]
module GUEST-BRIDGE-TEST
  hooked-sort SortBytes{} [hook{}("BYTES.Bytes")]
  hooked-sort SortString{} [hook{}("STRING.String")]
  hooked-symbol guestDigest{}(SortBytes{}) : SortString{} [function{}(), total{}(), hook{}("WASM.blake3Hex")]
endmodule []
"#;
        let def = parse_definition(kore).expect("KORE parses");
        let guest_calls = Arc::new(AtomicUsize::new(0));
        let dispatcher = Arc::new(MockGuestHasher {
            config: GuestPoolConfig::default(),
            calls: Arc::clone(&guest_calls),
        });

        let mut hooks = ExternalHookRegistry::new();
        hooks.register_guest_dispatcher("WASM.blake3Hex", EntryIndex(7), dispatcher);

        let engine = NativeSymbolicEngine::from_kore_definition(
            &def,
            "GUEST-BRIDGE-TEST",
            RuntimeConfig::new().into_arc(),
        )
        .expect("engine builds")
        .with_external_hooks(Arc::new(hooks));

        // Symbolic arg MUST NOT call guest dispatcher.
        let sym_pat =
            parse_pattern("guestDigest{}(B:SortBytes{})").expect("symbolic guest call parses");
        let sym_out = engine
            .simplify(
                &sym_pat,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                &NullTelemetrySink,
            )
            .expect("symbolic simplify succeeds");
        assert_eq!(guest_calls.load(Ordering::SeqCst), 0);
        assert_eq!(sym_out.states.len(), 1);
        assert!(matches!(
            &sym_out.states[0],
            kayo_kore::Pattern::Application { symbol, args, .. }
                if symbol.as_str() == "guestDigest"
                    && matches!(args.as_ref(), [kayo_kore::Pattern::ElementVariable { .. }])
        ));

        // Ground arg invokes guest dispatcher and reduces to expected hex digest.
        let ground_pat =
            parse_pattern(r#"guestDigest{}(\dv{SortBytes{}}("wasm-guest"))"#).expect("parses");
        let ground_out = engine
            .simplify(
                &ground_pat,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                &NullTelemetrySink,
            )
            .expect("ground guest simplify succeeds");
        assert_eq!(guest_calls.load(Ordering::SeqCst), 1);
        let expected_hex = blake3::hash(b"wasm-guest").to_hex().to_string();
        assert_eq!(
            ground_out.states,
            vec![
                parse_pattern(&format!(r#"\dv{{SortString{{}}}}("{expected_hex}")"#))
                    .expect("expected hex parses")
            ]
        );
    }

    #[test]
    fn external_hooks_handle_collections_symbolic_elements_and_sort_mismatch() {
        let kore = r#"
[]
module COLL-HOOK-TEST
  sort SortKItem{} []
  hooked-sort SortInt{} [hook{}("INT.Int")]
  hooked-sort SortList{} [hook{}("LIST.List"), unit{}(Lbl'Stop'List{}()), element{}(LblListItem{}()), concat{}(Lbl'Unds'List'Unds'{}())]
  symbol inj{From, To}(From) : To [sortInjection{}()]
  hooked-symbol Lbl'Stop'List{}() : SortList{} [function{}(), total{}(), hook{}("LIST.unit")]
  hooked-symbol LblListItem{}(SortKItem{}) : SortList{} [function{}(), total{}(), hook{}("LIST.element")]
  hooked-symbol Lbl'Unds'List'Unds'{}(SortList{}, SortList{}) : SortList{} [function{}(), total{}(), hook{}("LIST.concat")]
  hooked-symbol sumList{}(SortList{}) : SortInt{} [function{}(), total{}(), hook{}("CUSTOM.sumList")]
  hooked-symbol badSort{}(SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("CUSTOM.badSort")]
endmodule []
"#;
        let def = parse_definition(kore).expect("KORE parses");
        let calls = Arc::new(AtomicUsize::new(0));
        let counter = Arc::clone(&calls);

        let hooks = ExternalHookRegistry::new()
            .with_hook("CUSTOM.sumList", move |args| {
                counter.fetch_add(1, Ordering::SeqCst);
                let [ExternalHookValue::List(items)] = args else {
                    return Err("expected single List arg".to_owned());
                };
                let mut total = SmallInt::ZERO;
                for item in items {
                    let Some(n) = item.as_int() else {
                        return Ok(None);
                    };
                    total = total.add(n);
                }
                Ok(Some(ExternalHookValue::Int(total)))
            })
            .with_hook("CUSTOM.badSort", |_| {
                Ok(Some(ExternalHookValue::String("wrong-sort".to_owned())))
            });

        let engine = NativeSymbolicEngine::from_kore_definition(
            &def,
            "COLL-HOOK-TEST",
            RuntimeConfig::new().into_arc(),
        )
        .expect("engine builds")
        .with_external_hooks(Arc::new(hooks));

        // Symbolic element inside a list MUST NOT invoke the external hook.
        let sym_list = parse_pattern(
            r#"sumList{}(Lbl'Unds'List'Unds'{}(LblListItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1"))), LblListItem{}(inj{SortInt{}, SortKItem{}}(X:SortInt{}))))"#,
        )
        .expect("symbolic list parses");
        let sym_out = engine
            .simplify(
                &sym_list,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                &NullTelemetrySink,
            )
            .expect("symbolic list simplifies");
        assert_eq!(calls.load(Ordering::SeqCst), 0);
        assert_eq!(sym_out.stop_reason, StopReason::Finished);

        // Concrete list invokes the external hook and sums all elements.
        let ground_list = parse_pattern(
            r#"sumList{}(Lbl'Unds'List'Unds'{}(LblListItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("10"))), LblListItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("32")))))"#,
        )
        .expect("ground list parses");
        let ground_out = engine
            .simplify(
                &ground_list,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                &NullTelemetrySink,
            )
            .expect("ground list simplifies");
        assert_eq!(calls.load(Ordering::SeqCst), 1);
        assert_eq!(
            ground_out.states,
            vec![parse_pattern(r#"\dv{SortInt{}}("42")"#).expect("42 parses")]
        );

        // Returning a value incompatible with symbol.result_sort() fails cleanly.
        let bad_pat = parse_pattern(r#"badSort{}(\dv{SortInt{}}("1"))"#).expect("badSort parses");
        let bad_res = engine.simplify(
            &bad_pat,
            ReadingPolicy::strict(),
            ExecutionBudget::unbounded(),
            &NullTelemetrySink,
        );
        assert!(matches!(bad_res, Err(SymbolicError::Hook(_))));
    }

    #[cfg(feature = "wasm-hooks")]
    fn build_test_oracle_wasm(encoded_response: &[u8]) -> Vec<u8> {
        fn push_uleb128(buf: &mut Vec<u8>, mut value: u32) {
            loop {
                let mut byte = (value & 0x7F) as u8;
                value >>= 7;
                if value != 0 {
                    byte |= 0x80;
                }
                buf.push(byte);
                if value == 0 {
                    break;
                }
            }
        }

        fn push_sleb128_i64(buf: &mut Vec<u8>, mut value: i64) {
            loop {
                let byte = u8::try_from(value & 0x7F).expect("7-bit value fits in u8");
                value >>= 7;
                let done =
                    (value == 0 && (byte & 0x40) == 0) || (value == -1 && (byte & 0x40) != 0);
                if done {
                    buf.push(byte);
                    break;
                }
                buf.push(byte | 0x80);
            }
        }

        fn push_section(wasm: &mut Vec<u8>, section_id: u8, payload: &[u8]) {
            wasm.push(section_id);
            push_uleb128(wasm, u32::try_from(payload.len()).expect("u32 len"));
            wasm.extend_from_slice(payload);
        }

        fn push_name(buf: &mut Vec<u8>, name: &str) {
            push_uleb128(buf, u32::try_from(name.len()).expect("u32 len"));
            buf.extend_from_slice(name.as_bytes());
        }

        fn push_func_body(code_sec: &mut Vec<u8>, locals: &[(u32, u8)], body: &[u8]) {
            let mut func = Vec::new();
            push_uleb128(&mut func, u32::try_from(locals.len()).expect("u32 len"));
            for &(count, val_ty) in locals {
                push_uleb128(&mut func, count);
                func.push(val_ty);
            }
            func.extend_from_slice(body);
            func.push(0x0B);
            push_uleb128(code_sec, u32::try_from(func.len()).expect("u32 len"));
            code_sec.extend_from_slice(&func);
        }

        let packed_resp = (64_i64 << 32) | i64::try_from(encoded_response.len()).expect("len");
        let mut call_body = vec![
            0x20, 0x00, 0x41, 0x01, 0x46, 0x04, 0x40, 0x42, 0x00, 0x0F, 0x0B, 0x20, 0x01, 0x2D,
            0x00, 0x00, 0x41, 0x01, 0x47, 0x04, 0x40, 0x42, 0x7F, 0x0F, 0x0B, 0x42,
        ];
        push_sleb128_i64(&mut call_body, packed_resp);

        let mut wasm = vec![0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00];
        push_section(
            &mut wasm,
            1,
            &[
                0x02, 0x60, 0x01, 0x7F, 0x01, 0x7F, 0x60, 0x03, 0x7F, 0x7F, 0x7F, 0x01, 0x7E,
            ],
        );
        push_section(&mut wasm, 3, &[0x02, 0x00, 0x01]);
        push_section(&mut wasm, 5, &[0x01, 0x00, 0x01]);
        push_section(&mut wasm, 6, &[0x01, 0x7F, 0x01, 0x41, 0x80, 0x08, 0x0B]);

        let mut exports = vec![0x03];
        push_name(&mut exports, "memory");
        exports.extend_from_slice(&[0x02, 0x00]);
        push_name(&mut exports, "kayo_alloc");
        exports.extend_from_slice(&[0x00, 0x00]);
        push_name(&mut exports, "kayo_hook_call");
        exports.extend_from_slice(&[0x00, 0x01]);
        push_section(&mut wasm, 7, &exports);

        let mut code = vec![0x02];
        push_func_body(
            &mut code,
            &[(1, 0x7F)],
            &[0x23, 0x00, 0x22, 0x01, 0x20, 0x00, 0x6A, 0x24, 0x00, 0x20, 0x01],
        );
        push_func_body(&mut code, &[], &call_body);
        push_section(&mut wasm, 10, &code);

        let mut data = vec![0x01, 0x00, 0x41, 0xC0, 0x00, 0x0B];
        push_uleb128(&mut data, u32::try_from(encoded_response.len()).expect("len"));
        data.extend_from_slice(encoded_response);
        push_section(&mut wasm, 11, &data);
        wasm
    }

    #[cfg(feature = "wasm-hooks")]
    #[test]
    fn wasmi_guest_dispatcher_end_to_end_concrete_and_symbolic_soundness() {
        use kayo_hooks::WasmGuestDispatcher;

        let encoded_777 = encode_guest_hook_response(Ok(Some(&ExternalHookValue::from(777_i64))))
            .expect("encode 777");
        let wasm = build_test_oracle_wasm(&encoded_777);
        let dispatcher = Arc::new(
            WasmGuestDispatcher::from_wasm_bytes(&wasm, GuestPoolConfig::default())
                .expect("wasm guest loads"),
        );

        let kore = r#"
[]
module WASMI-E2E-TEST
  hooked-sort SortInt{} [hook{}("INT.Int")]
  hooked-symbol wasmOracle{}(SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("WASM.oracle")]
  hooked-symbol wasmPartial{}(SortInt{}) : SortInt{} [function{}(), hook{}("WASM.partial")]
endmodule []
"#;
        let def = parse_definition(kore).expect("KORE parses");

        let mut hooks = ExternalHookRegistry::new();
        hooks.register_guest_dispatcher(
            "WASM.oracle",
            EntryIndex(0),
            Arc::clone(&dispatcher) as Arc<dyn GuestHookDispatch>,
        );
        hooks.register_guest_dispatcher(
            "WASM.partial",
            EntryIndex(1),
            Arc::clone(&dispatcher) as Arc<dyn GuestHookDispatch>,
        );

        let engine = NativeSymbolicEngine::from_kore_definition(
            &def,
            "WASMI-E2E-TEST",
            RuntimeConfig::new().into_arc(),
        )
        .expect("engine builds")
        .with_external_hooks(Arc::new(hooks));

        // Symbolic argument MUST skip the real .wasm guest with 0 invocations.
        let sym_pat = parse_pattern("wasmOracle{}(N:SortInt{})").expect("symbolic parses");
        let sym_out = engine
            .simplify(
                &sym_pat,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                &NullTelemetrySink,
            )
            .expect("symbolic simplify succeeds");
        assert_eq!(dispatcher.invocation_count(), 0);
        assert_eq!(sym_out.states.len(), 1);
        assert!(matches!(
            &sym_out.states[0],
            kayo_kore::Pattern::Application { symbol, args, .. }
                if symbol.as_str() == "wasmOracle"
                    && matches!(args.as_ref(), [kayo_kore::Pattern::ElementVariable { .. }])
        ));

        // Concrete argument invokes the real .wasm guest and reduces to 777.
        let concrete_pat =
            parse_pattern(r#"wasmOracle{}(\dv{SortInt{}}("10"))"#).expect("concrete parses");
        let concrete_out = engine
            .simplify(
                &concrete_pat,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                &NullTelemetrySink,
            )
            .expect("concrete simplify succeeds");
        assert_eq!(dispatcher.invocation_count(), 1);
        assert_eq!(
            concrete_out.states,
            vec![parse_pattern(r#"\dv{SortInt{}}("777")"#).expect("777 parses")]
        );

        // Partial guest returning 0 leaves application unreduced.
        let partial_pat =
            parse_pattern(r#"wasmPartial{}(\dv{SortInt{}}("10"))"#).expect("partial parses");
        let partial_out = engine
            .simplify(
                &partial_pat,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                &NullTelemetrySink,
            )
            .expect("partial simplify succeeds");
        assert_eq!(dispatcher.invocation_count(), 2);
        assert_eq!(partial_out.states, vec![partial_pat]);
    }
}
