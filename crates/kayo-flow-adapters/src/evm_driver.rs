#![forbid(unsafe_code)]
//! Ethereum Yellow Paper / Execution-Spec JSON state-test vector driver for `evm.kayo`.
//!
//! Reads JSON vectors describing `env`, `pre` accounts (`balance`, `nonce`, `code`, `storage`),
//! `tx` (`caller`, `to`, `value`, `gas_limit`, `data`, `is_static`), and `post` expectations
//! (`status`, `output`, `stack_top`, `storage` slots), lowers them into `Evm::run({ ... })`, and
//! runs them through `kayo check` with live `evm_crypto_wasm.component.wasm`.
//!
//! The schema is closed: unknown fields, forks, and status codes are rejected, and every numeric
//! literal is parsed into a canonical 256-bit value before it reaches the generated source.

use super::{from_json, to_json, unknown_action};
use kayo_lang_core::lang::span::LangError;
use kayo_lang_flow::lang::core_eval::NormativeLimits;
use kayo_lang_flow::lang::flow::{PreparedVector, VectorProjection};
use kayo_lang_verify::lang::adapter_proto::{
    ActionPayload, StepAdapter, StepEffect, StepOutcome,
};
use kayo_lang_verify::lang::compare::CanonicalOutcome;
use serde::de::{Error as _, MapAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize};
use serde_json::Value;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::marker::PhantomData;
use std::path::Path;

/// A 256-bit unsigned integer parsed from a `0x`-prefixed hex or a decimal string; limbs are
/// most-significant first, so the derived ordering is numeric.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(try_from = "String", into = "String")]
struct U256([u64; 4]);

impl U256 {
    fn parse(s: &str) -> Result<Self, String> {
        let t = s.trim();
        if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
            Self::parse_digits(hex, 16, s)
        } else {
            Self::parse_digits(t, 10, s)
        }
    }

    fn parse_digits(digits: &str, radix: u32, original: &str) -> Result<Self, String> {
        if digits.is_empty() {
            return Err(format!("empty numeric literal `{original}`"));
        }
        let mut limbs = [0_u64; 4];
        for ch in digits.chars() {
            let d = ch
                .to_digit(radix)
                .ok_or_else(|| format!("invalid digit `{ch}` in `{original}`"))?;
            let mut carry = u128::from(d);
            for limb in limbs.iter_mut().rev() {
                let wide = u128::from(*limb) * u128::from(radix) + carry;
                *limb = u64::try_from(wide & u128::from(u64::MAX)).unwrap_or(u64::MAX);
                carry = wide >> 64;
            }
            if carry != 0 {
                return Err(format!("`{original}` exceeds 256 bits"));
            }
        }
        Ok(Self(limbs))
    }

    fn bits(self) -> u32 {
        self.0
            .iter()
            .position(|&limb| limb != 0)
            .map_or(0, |i| {
                let rest = u32::try_from(3 - i).unwrap_or(0);
                64 * rest + (64 - self.0[i].leading_zeros())
            })
    }

    fn address(s: &str) -> Result<Self, String> {
        let v = Self::parse(s)?;
        if v.bits() > 160 {
            return Err(format!("address `{s}` exceeds 160 bits"));
        }
        Ok(v)
    }

    /// Canonical `evm.kayo` literal: `0` or minimal lowercase hex.
    fn to_kayo(self) -> String {
        let Some(first) = self.0.iter().position(|&limb| limb != 0) else {
            return "0".to_owned();
        };
        let mut out = format!("0x{:x}", self.0[first]);
        for limb in &self.0[first + 1..] {
            let _ = write!(out, "{limb:016x}");
        }
        out
    }
}

impl TryFrom<String> for U256 {
    type Error = String;

    fn try_from(s: String) -> Result<Self, String> {
        Self::parse(&s)
    }
}

impl From<U256> for String {
    fn from(v: U256) -> Self {
        v.to_kayo()
    }
}

impl std::fmt::Display for U256 {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.to_kayo())
    }
}

/// A [`U256`] of at most 160 bits.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(try_from = "String", into = "String")]
struct Address(U256);

impl Address {
    /// Whether a fork up to Osaka assigns this address to a precompile, which has no code and may
    /// have no account.
    fn is_precompile(self) -> bool {
        matches!(self.0.0, [0, 0, 0, 0x1..=0x11 | 0x100])
    }
}

impl TryFrom<String> for Address {
    type Error = String;

    fn try_from(s: String) -> Result<Self, String> {
        U256::address(&s).map(Self)
    }
}

impl From<Address> for String {
    fn from(v: Address) -> Self {
        v.0.into()
    }
}

impl std::fmt::Display for Address {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}

/// Deserializes a map, rejecting keys that are equal after canonicalisation (e.g. `"0x01"` and
/// `"1"`).
fn unique_keys<'de, D, K, V>(deserializer: D) -> Result<BTreeMap<K, V>, D::Error>
where
    D: Deserializer<'de>,
    K: Deserialize<'de> + Ord + Copy + std::fmt::Display,
    V: Deserialize<'de>,
{
    struct UniqueKeys<K, V>(PhantomData<(K, V)>);

    impl<'de, K, V> Visitor<'de> for UniqueKeys<K, V>
    where
        K: Deserialize<'de> + Ord + Copy + std::fmt::Display,
        V: Deserialize<'de>,
    {
        type Value = BTreeMap<K, V>;

        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("a map with unique keys")
        }

        fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
            let mut out = BTreeMap::new();
            while let Some((key, value)) = map.next_entry::<K, V>()? {
                if out.insert(key, value).is_some() {
                    return Err(A::Error::custom(format!("duplicate key {key}")));
                }
            }
            Ok(out)
        }
    }

    deserializer.deserialize_map(UniqueKeys(PhantomData))
}

/// Hard forks defined by `semantics/evm/schedule.kayo`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
enum Fork {
    Frontier,
    Homestead,
    TangerineWhistle,
    SpuriousDragon,
    Byzantium,
    Constantinople,
    Petersburg,
    Istanbul,
    Berlin,
    London,
    Merge,
    Shanghai,
    #[default]
    Cancun,
    Prague,
    Osaka,
}

impl Fork {
    const fn kayo_name(self) -> &'static str {
        match self {
            Self::Frontier => "Frontier",
            Self::Homestead => "Homestead",
            Self::TangerineWhistle => "TangerineWhistle",
            Self::SpuriousDragon => "SpuriousDragon",
            Self::Byzantium => "Byzantium",
            Self::Constantinople => "Constantinople",
            Self::Petersburg => "Petersburg",
            Self::Istanbul => "Istanbul",
            Self::Berlin => "Berlin",
            Self::London => "London",
            Self::Merge => "Merge",
            Self::Shanghai => "Shanghai",
            Self::Cancun => "Cancun",
            Self::Prague => "Prague",
            Self::Osaka => "Osaka",
        }
    }
}

/// Termination status codes defined by `semantics/evm/state.kayo`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
enum StatusCode {
    Success,
    Revert,
    OutOfGas,
    StackUnderflow,
    StackOverflow,
    InvalidJumpDest,
    InvalidInstruction,
    InvalidMemoryAccess,
    StaticModeViolation,
    PrecompileFailure,
    CreateCollision,
    CodeSizeExceeded,
    InvalidCodePrefix,
}

impl StatusCode {
    const fn kayo_name(self) -> &'static str {
        match self {
            Self::Success => "Success",
            Self::Revert => "Revert",
            Self::OutOfGas => "OutOfGas",
            Self::StackUnderflow => "StackUnderflow",
            Self::StackOverflow => "StackOverflow",
            Self::InvalidJumpDest => "InvalidJumpDest",
            Self::InvalidInstruction => "InvalidInstruction",
            Self::InvalidMemoryAccess => "InvalidMemoryAccess",
            Self::StaticModeViolation => "StaticModeViolation",
            Self::PrecompileFailure => "PrecompileFailure",
            Self::CreateCollision => "CreateCollision",
            Self::CodeSizeExceeded => "CodeSizeExceeded",
            Self::InvalidCodePrefix => "InvalidCodePrefix",
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct EvmVectorFile {
    #[serde(default)]
    fork: Fork,
    #[serde(default)]
    env: EvmEnvJson,
    #[serde(default, deserialize_with = "unique_keys")]
    pre: BTreeMap<Address, EvmAccountJson>,
    tx: EvmTxJson,
    post: EvmPostJson,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct EvmEnvJson {
    #[serde(default = "default_chain_id")]
    chain_id: u64,
    #[serde(default = "default_number")]
    number: u64,
    #[serde(default = "default_timestamp")]
    timestamp: u64,
    #[serde(default = "default_base_fee")]
    base_fee: u64,
}

impl Default for EvmEnvJson {
    fn default() -> Self {
        Self {
            chain_id: default_chain_id(),
            number: default_number(),
            timestamp: default_timestamp(),
            base_fee: default_base_fee(),
        }
    }
}

const fn default_chain_id() -> u64 { 1 }
const fn default_number() -> u64 { 19_000_000 }
const fn default_timestamp() -> u64 { 1_710_000_000 }
const fn default_base_fee() -> u64 { 10 }

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct EvmAccountJson {
    #[serde(default)]
    balance: U256,
    #[serde(default)]
    nonce: u64,
    #[serde(default)]
    code: String,
    #[serde(default, deserialize_with = "unique_keys")]
    storage: BTreeMap<U256, U256>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct EvmTxJson {
    #[serde(default = "default_caller")]
    caller: Address,
    to: Address,
    #[serde(default)]
    value: U256,
    #[serde(default = "default_gas")]
    gas_limit: u64,
    #[serde(default)]
    data: String,
    #[serde(default)]
    is_static: bool,
}

const fn default_caller() -> Address { Address(U256([0, 0, 0, 0x1111])) }
const fn default_gas() -> u64 { 200_000 }

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct EvmPostJson {
    /// Expected termination status.
    status: StatusCode,
    /// Optional expected hex output bytes (`"0x..."`).
    #[serde(default)]
    output: Option<String>,
    /// Optional expected top-of-stack value; requires a non-empty final stack.
    #[serde(default)]
    stack_top: Option<U256>,
    /// Optional expected storage slot values (`addr -> (slot -> value)`).
    #[serde(default, deserialize_with = "unique_keys")]
    storage: BTreeMap<Address, Slots>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(transparent)]
struct Slots(#[serde(deserialize_with = "unique_keys")] BTreeMap<U256, U256>);

fn backend_err(detail: impl Into<String>) -> LangError {
    LangError::Backend {
        backend: "evm-driver",
        detail: detail.into(),
    }
}

fn decode_hex_bytes(s: &str) -> Result<Vec<u8>, String> {
    let t = s.trim();
    let hex = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")).unwrap_or(t);
    if hex.is_empty() {
        return Ok(Vec::new());
    }
    let (pairs, []) = hex.as_bytes().as_chunks::<2>() else {
        return Err(format!("odd-length hex string `{s}`"));
    };
    let digit = |c: u8| {
        char::from(c)
            .to_digit(16)
            .and_then(|d| u8::try_from(d).ok())
            .ok_or_else(|| format!("bad hex `{s}`"))
    };
    pairs
        .iter()
        .map(|&[hi, lo]| Ok(digit(hi)? << 4 | digit(lo)?))
        .collect()
}

fn emit_bytes_expr(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "Bytes::empty()".to_owned();
    }
    let elems: Vec<String> = bytes.iter().map(|b| format!("0x{b:02x}")).collect();
    format!("Bytes::from_list([{}])", elems.join(", "))
}

fn emit_storage_expr(storage: &BTreeMap<U256, U256>) -> String {
    storage
        .iter()
        .fold("Map::empty()".to_owned(), |acc, (slot, val)| {
            format!("Map::insert({acc}, {slot}, {val})")
        })
}

/// Parse an Ethereum JSON vector file and prepare a runnable [`PreparedVector`] for `evm.kayo`.
///
/// # Errors
///
/// Returns [`LangError`] on I/O, JSON schema violations (unknown fields, forks, or status
/// codes), malformed hex or numeric literals, duplicate canonical keys, or a `tx.to` account
/// missing from `pre`.
pub fn prepare_evm_json_vectors(
    base_id: &str,
    json_path: &Path,
) -> Result<Vec<PreparedVector>, LangError> {
    let raw = fs::read_to_string(json_path).map_err(|e| LangError::Io {
        context: json_path.display().to_string(),
        detail: e.to_string(),
    })?;
    let vec_file: EvmVectorFile = serde_json::from_str(&raw)
        .map_err(|e| backend_err(format!("{}: {e}", json_path.display())))?;
    let kayo_test_src = build_evm_test(base_id, vec_file)
        .map_err(|detail| backend_err(format!("{}: {detail}", json_path.display())))?;
    let tname = evm_test_name(base_id);
    Ok(vec![PreparedVector {
        id: base_id.to_owned(),
        kayo_test_src,
        test_name: tname,
        oracle_outcome: Some("pass".to_owned()),
        oracle_phase: None,
        pinned_expect: None,
        projection: VectorProjection::Driver("evm"),
        limits: NormativeLimits::DEFAULT,
    }])
}

fn evm_test_name(base_id: &str) -> String {
    format!("evm_vec_{}", base_id.replace(['-', '.', '/'], "_"))
}

fn build_evm_test(base_id: &str, vec_file: EvmVectorFile) -> Result<String, String> {
    let to_addr = vec_file.tx.to;
    let caller_addr = vec_file.tx.caller;
    let call_val = vec_file.tx.value;
    let calldata_bytes = decode_hex_bytes(&vec_file.tx.data)?;

    let mut target_code_bytes = None;
    let mut s = String::new();
    let _ = writeln!(s, "test {} {{", evm_test_name(base_id));
    let mut accts_expr = "Map::empty()".to_owned();
    for (idx, (addr, acct)) in vec_file.pre.into_iter().enumerate() {
        let code_bs = decode_hex_bytes(&acct.code)?;
        let stor_expr = emit_storage_expr(&acct.storage);
        let _ = writeln!(
            s,
            "    let acct_{idx} = new Account {{ balance: {}, nonce: {}, code: {}, code_hash: {}, storage: {stor_expr}, orig_storage: {stor_expr} }};",
            acct.balance,
            acct.nonce,
            emit_bytes_expr(&code_bs),
            idx + 1,
        );
        accts_expr = format!("Map::insert({accts_expr}, {addr}, acct_{idx})");
        if addr == to_addr {
            target_code_bytes = Some(code_bs);
        }
    }
    let target_code_bytes = target_code_bytes
        .or_else(|| to_addr.is_precompile().then(Vec::new))
        .ok_or_else(|| format!("tx.to {to_addr} has no account in `pre`"))?;

    let _ = writeln!(s, "    let entry_code = {};", emit_bytes_expr(&target_code_bytes));
    let _ = writeln!(s, "    let tx_ctx = new TxContext {{ origin: {caller_addr}, gas_price: 1, blob_hashes: [] }};");
    let _ = writeln!(
        s,
        "    let blk_ctx = new BlockContext {{ chain_id: {}, coinbase: 0xfeed, timestamp: {}, number: {}, prevrandao: 0, gas_limit: 30000000, base_fee: {}, excess_blob_gas: 0, block_hashes: Map::empty() }};",
        vec_file.env.chain_id, vec_file.env.timestamp, vec_file.env.number, vec_file.env.base_fee
    );
    let _ = writeln!(
        s,
        "    let tr = Evm::run({{ schedule: schedule(Fork::{}), tx: tx_ctx, block: blk_ctx, phase: ExecPhase::Fetch, pc: 0, output: Bytes::empty(), return_data: Bytes::empty(), code: entry_code, jumpdests: compute_jumpdests(entry_code), stack: [], memory: Bytes::empty(), mem_words: 0, calldata: {}, id: {to_addr}, caller: {caller_addr}, call_value: {call_val}, code_addr: {to_addr}, is_static: {}, call_depth: 0, gas: Gas::Finite({}), refund: 0, logs: [], selfdestructs: Set::empty(), accessed_accounts: Set::empty(), accessed_storage: Set::empty(), created_accounts: Set::empty(), accounts: {accts_expr}, transient_storage: Map::empty(), frames: [] }});",
        vec_file.fork.kayo_name(),
        emit_bytes_expr(&calldata_bytes),
        vec_file.tx.is_static,
        vec_file.tx.gas_limit
    );
    let _ = writeln!(
        s,
        "    let ok_status = tr.last.tapes.phase == ExecPhase::Halted(StatusCode::{});",
        vec_file.post.status.kayo_name()
    );
    let mut checks = vec!["ok_status".to_owned()];
    append_evm_post_checks(&mut s, &mut checks, vec_file.post)?;
    let _ = writeln!(s, "    ({})", checks.join(" && "));
    s.push_str("}\n");
    Ok(s)
}

fn append_evm_post_checks(
    s: &mut String,
    checks: &mut Vec<String>,
    post: EvmPostJson,
) -> Result<(), String> {
    if let Some(exp_out_hex) = &post.output {
        let exp_bs = decode_hex_bytes(exp_out_hex)?;
        let _ = writeln!(
            s,
            "    let ok_output = tr.last.tapes.output == {};",
            emit_bytes_expr(&exp_bs)
        );
        checks.push("ok_output".to_owned());
    }
    if let Some(exp_top) = post.stack_top {
        let _ = writeln!(
            s,
            "    let ok_stack = List::len(tr.last.tapes.stack) > 0 && List::get_or(tr.last.tapes.stack, 0, 0) == {exp_top};"
        );
        checks.push("ok_stack".to_owned());
    }
    let mut sidx = 0_usize;
    for (addr, Slots(slots)) in post.storage {
        for (slot, val) in slots {
            let _ = writeln!(
                s,
                "    let ok_s_{sidx} = Map::get_or(get_account(tr.last.tapes.accounts, {addr}).storage, {slot}, 0) == {val};"
            );
            checks.push(format!("ok_s_{sidx}"));
            sidx += 1;
        }
    }
    Ok(())
}

/// Project `CanonicalOutcome` of an EVM post-state check `Bool` into `"pass"` / `"fail"`.
#[must_use]
pub fn project_evm_outcome(out: &CanonicalOutcome) -> String {
    match out {
        CanonicalOutcome::Finished { value } if value == "bool(true)" => "pass".to_owned(),
        CanonicalOutcome::Finished { value } if value == "bool(false)" => "fail:post-mismatch".to_owned(),
        CanonicalOutcome::Finished { value } => format!("fail:{value}"),
        CanonicalOutcome::Refused { code, .. } => format!("refused:{code}"),
        CanonicalOutcome::Error { message } => format!("error:{message}"),
        CanonicalOutcome::Incomplete { reason } => format!("incomplete:{reason}"),
        CanonicalOutcome::SoundnessFault { reason } => format!("soundness-fault:{reason}"),
        CanonicalOutcome::NotRun { reason } => format!("not-run:{reason}"),
        CanonicalOutcome::NotApplicable => "not-applicable".to_owned(),
    }
}

/// Transaction pre-state exchanged over `kayo-adapter/1`.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EvmState {
    fork: Fork,
    env: EvmEnvJson,
    #[serde(deserialize_with = "unique_keys")]
    pre: BTreeMap<Address, EvmAccountJson>,
}

/// `transact` action exchanged over `kayo-adapter/1`.
#[derive(Debug, Clone)]
pub struct EvmTransact(EvmTxJson);

/// `kayo-adapter/1` adapter of the EVM vector model.
///
/// It has no EVM implementation, so `step` checks its inputs and reports
/// [`StepOutcome::Incomplete`]. Numbers must be canonical (`0` or minimal lowercase hex).
#[derive(Debug, Clone, Copy, Default)]
pub struct EvmStepAdapter;

impl StepAdapter for EvmStepAdapter {
    type State = EvmState;
    type Action = EvmTransact;
    type Event = std::convert::Infallible;

    fn decode_state(&self, state: &Value) -> Result<EvmState, String> {
        let state: EvmState = from_json(state)?;
        for account in state.pre.values() {
            decode_hex_bytes(&account.code)?;
        }
        Ok(state)
    }

    fn encode_state(&self, state: &EvmState) -> Result<Value, String> {
        to_json(state)
    }

    fn decode_action(&self, action: &ActionPayload) -> Result<EvmTransact, String> {
        let ("transact", [tx]) = (action.rule.as_str(), action.inputs.as_slice()) else {
            return Err(unknown_action(action));
        };
        let tx: EvmTxJson = from_json(tx)?;
        decode_hex_bytes(&tx.data)?;
        Ok(EvmTransact(tx))
    }

    fn encode_action(&self, action: &EvmTransact) -> Result<ActionPayload, String> {
        Ok(ActionPayload {
            rule: "transact".to_owned(),
            inputs: vec![to_json(&action.0)?],
        })
    }

    fn decode_event(&self, event: &Value) -> Result<Self::Event, String> {
        Err(format!("the evm adapter emits no events, got {event}"))
    }

    fn encode_event(&self, event: &Self::Event) -> Result<Value, String> {
        match *event {}
    }

    fn step(
        &mut self,
        _state: &mut EvmState,
        _action: &EvmTransact,
    ) -> Result<StepEffect<Self::Event>, String> {
        Ok(StepEffect {
            events: Vec::new(),
            outcome: StepOutcome::Incomplete {
                reason: "the evm adapter has no EVM implementation".to_owned(),
            },
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use kayo_lang_verify::lang::adapter_proto::{
        AdapterEndpoint as _, AdapterOp, AdapterReply, AdapterRequest, AdapterServer, EchoPayload,
    };
    use serde_json::json;

    const BASE: &str = r#"{
        "fork": "Cancun",
        "pre": { "0x2222": { "balance": "0", "nonce": 1, "code": "0x600160005500" } },
        "tx": { "caller": "0x1111", "to": "0x2222", "gas_limit": 200000 },
        "post": { "status": "Success" }
    }"#;

    fn build(json: &str) -> Result<String, String> {
        let file: EvmVectorFile = serde_json::from_str(json).map_err(|e| e.to_string())?;
        build_evm_test("t", file)
    }

    #[test]
    fn u256_literals_parse_to_canonical_values() {
        assert_eq!(U256::parse("0x00ab").expect("hex"), U256::parse("171").expect("dec"));
        assert_eq!(U256::parse("0").expect("zero"), U256::default());
        assert_eq!(U256::parse("0x00").expect("zero").to_kayo(), "0");
        assert_eq!(U256::parse("0xAB").expect("hex").to_kayo(), "0xab");
        let max = format!("0x{}", "f".repeat(64));
        assert_eq!(U256::parse(&max).expect("max").to_kayo(), max);
        assert_eq!(
            U256::parse("0x10000000000000000").expect("limb").to_kayo(),
            "0x10000000000000000"
        );
        assert!(U256::parse(&format!("0x1{}", "0".repeat(64))).is_err());
        assert!(U256::parse("").is_err());
        assert!(U256::parse("1; Evm::bad()").is_err());
        assert!(U256::parse("0xzz").is_err());
        assert_eq!(
            U256::parse("18446744073709551616").expect("2^64"),
            U256::parse("0x10000000000000000").expect("2^64 hex")
        );
    }

    #[test]
    fn addresses_are_limited_to_160_bits() {
        assert!(U256::address(&format!("0x{}", "f".repeat(40))).is_ok());
        assert!(U256::address(&format!("0x1{}", "0".repeat(40))).is_err());
    }

    #[test]
    fn unknown_forks_statuses_and_fields_are_rejected() {
        assert!(build(&BASE.replace("Cancun", "Atlantis")).is_err());
        assert!(build(&BASE.replace("\"Success\"", "\"Sucess\"")).is_err());
        assert!(build(&BASE.replace("\"gas_limit\"", "\"gaslimit\"")).is_err());
        assert!(build(&BASE.replace("\"status\"", "\"status\": \"Success\", \"extra\"")).is_err());
    }

    #[test]
    fn tx_to_matches_pre_accounts_by_canonical_value() {
        let src = build(&BASE.replace("\"to\": \"0x2222\"", "\"to\": \"0x002222\"")).expect("match");
        assert!(src.contains("let entry_code = Bytes::from_list([0x60, 0x01"), "{src}");
        let err = build(&BASE.replace("\"to\": \"0x2222\"", "\"to\": \"0x3333\"")).expect_err("missing");
        assert!(err.contains("no account in `pre`"), "{err}");
    }

    #[test]
    fn precompile_callees_need_no_account() {
        for to in ["0x1", "0x11", "0x100"] {
            let src = build(&BASE.replace("\"to\": \"0x2222\"", &format!("\"to\": \"{to}\""))).expect(to);
            assert!(src.contains("let entry_code = Bytes::empty();"), "{src}");
        }
        for to in ["0x0", "0x12", "0x101"] {
            assert!(build(&BASE.replace("\"to\": \"0x2222\"", &format!("\"to\": \"{to}\""))).is_err());
        }
    }

    #[test]
    fn colliding_canonical_keys_are_rejected() {
        let json = BASE.replace(
            r#""pre": { "0x2222": { "balance": "0", "nonce": 1, "code": "0x600160005500" } }"#,
            r#""pre": { "0x2222": {}, "8738": {} }"#,
        );
        let err = build(&json).expect_err("duplicate");
        assert!(err.contains("duplicate"), "{err}");
    }

    #[test]
    fn stack_top_requires_a_non_empty_stack() {
        let src = build(&BASE.replace(
            r#""status": "Success""#,
            r#""status": "Success", "stack_top": "0""#,
        ))
        .expect("build");
        assert!(src.contains("List::len(tr.last.tapes.stack) > 0 && "), "{src}");
    }

    #[test]
    fn echo_keeps_canonical_payloads_and_exposes_changed_ones() {
        let mut server = AdapterServer::new(EvmStepAdapter);
        let mut echo = |payload: EchoPayload| {
            server
                .handle(&AdapterRequest::new(1, AdapterOp::Echo { payload }))
                .reply
        };
        let state = |balance: &str| EchoPayload::State {
            state: json!({
                "fork": "Prague",
                "env": { "chain_id": 1, "number": 2, "timestamp": 3, "base_fee": 4 },
                "pre": { "0x2222": {
                    "balance": balance, "nonce": 1, "code": "0x6001", "storage": { "0x1": "0xab" },
                } },
            }),
        };
        let canonical = state("0xff");
        assert_eq!(echo(canonical.clone()), AdapterReply::Echoed { payload: canonical });
        let padded = state("0x00ff");
        assert_ne!(echo(padded.clone()), AdapterReply::Echoed { payload: padded });
        assert!(matches!(
            echo(EchoPayload::State { state: json!({ "fork": "Atlantis" }) }),
            AdapterReply::Error { .. }
        ));
        let action = EchoPayload::Action(ActionPayload {
            rule: "transact".to_owned(),
            inputs: vec![json!({
                "caller": "0x1111", "to": "0x2222", "value": "0x1",
                "gas_limit": 9, "data": "", "is_static": true,
            })],
        });
        assert_eq!(echo(action.clone()), AdapterReply::Echoed { payload: action });
    }

    #[test]
    fn step_without_an_implementation_is_incomplete() {
        let mut state = EvmState {
            fork: Fork::Cancun,
            env: EvmEnvJson::default(),
            pre: BTreeMap::new(),
        };
        let tx = serde_json::from_value(json!({ "to": "0x2222" })).expect("tx");
        let effect = EvmStepAdapter
            .step(&mut state, &EvmTransact(tx))
            .expect("step");
        assert!(matches!(effect.outcome, StepOutcome::Incomplete { .. }));
    }

    #[test]
    fn hex_bytes_reject_signs() {
        for bad in ["0x+f", "+f", "0xab+1", "-f", "0xg0"] {
            assert!(decode_hex_bytes(bad).is_err(), "must refuse `{bad}`");
        }
        assert_eq!(decode_hex_bytes("0xAb"), Ok(vec![0xab]));
        assert_eq!(decode_hex_bytes(""), Ok(Vec::new()));
    }

    #[test]
    fn duplicate_json_keys_are_rejected() {
        let account = r#""0x2222": { "balance": "0", "nonce": 1, "code": "0x600160005500" }"#;
        let status = r#""status": "Success""#;
        assert!(BASE.contains(account) && BASE.contains(status));
        for (at, with) in [
            (account, r#""0x2222": {}, "0x2222": {}"#),
            (account, r#""0x2222": {}, "0x02222": {}"#),
            (account, r#""0x2222": { "storage": { "1": "1", "1": "2" } }"#),
            (account, r#""0x2222": { "storage": { "0x01": "1", "1": "2" } }"#),
            (status, r#""status": "Success", "storage": { "0x2222": {}, "0x2222": {} }"#),
            (status, r#""status": "Success", "storage": { "0x2222": {}, "8738": {} }"#),
            (status, r#""status": "Success", "storage": { "0x2222": { "1": "1", "1": "2" } }"#),
            (status, r#""status": "Success", "storage": { "0x2222": { "0x01": "1", "1": "2" } }"#),
        ] {
            let err = build(&BASE.replace(at, with)).expect_err(with);
            assert!(err.contains("duplicate"), "{with}: {err}");
        }
    }

    #[test]
    fn adapter_payloads_canonicalize_addresses_and_slots() {
        let state = |address: &str, slot: &str| {
            json!({
                "fork": "Prague",
                "env": { "chain_id": 1, "number": 2, "timestamp": 3, "base_fee": 4 },
                "pre": { address: {
                    "balance": "0", "nonce": 1, "code": "", "storage": { slot: "0xab" },
                } },
            })
        };
        let canonical = state("0x2222", "0x1");
        for (address, slot) in [("0x2222", "0x1"), ("0x002222", "0x1"), ("8738", "1")] {
            let decoded = EvmStepAdapter.decode_state(&state(address, slot)).expect("state");
            assert_eq!(EvmStepAdapter.encode_state(&decoded).expect("json"), canonical);
        }
        let transact = |caller: &str, to: &str| ActionPayload {
            rule: "transact".to_owned(),
            inputs: vec![json!({
                "caller": caller, "to": to, "value": "0", "gas_limit": 9, "data": "", "is_static": false,
            })],
        };
        let decoded = EvmStepAdapter.decode_action(&transact("0x001111", "8738")).expect("action");
        assert_eq!(
            EvmStepAdapter.encode_action(&decoded).expect("json"),
            transact("0x1111", "0x2222")
        );
        let wide = format!("0x1{}", "0".repeat(40));
        assert!(EvmStepAdapter.decode_state(&state(&wide, "0x1")).is_err());
        assert!(EvmStepAdapter.decode_action(&transact(&wide, "0x1")).is_err());
        assert!(EvmStepAdapter.decode_action(&transact("0x1", &wide)).is_err());
    }
}
