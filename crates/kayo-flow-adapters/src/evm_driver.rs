#![forbid(unsafe_code)]
//! Ethereum Yellow Paper / Execution-Spec JSON state-test vector driver for `evm.kayo`.
//!
//! Reads JSON vectors describing `env`, `pre` accounts (`balance`, `nonce`, `code`, `storage`),
//! `tx` (`from`, `to`, `value`, `gas_limit`, `data`, `fork`), and `post` expectations (`status`,
//! `output`, `stack_top`, `storage` slots), lowers them into `Evm::run({ ... })`, and runs them
//! through `kayo check` with live `evm_crypto_wasm.component.wasm`.

use kayo_lang_core::lang::span::LangError;
use kayo_lang_flow::lang::flow::{PreparedVector, VectorProjection};
use kayo_lang_verify::lang::compare::CanonicalOutcome;
use serde::Deserialize;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::Path;

#[derive(Debug, Deserialize)]
struct EvmVectorFile {
    #[serde(default = "default_fork")]
    fork: String,
    #[serde(default)]
    env: EvmEnvJson,
    #[serde(default)]
    pre: BTreeMap<String, EvmAccountJson>,
    tx: EvmTxJson,
    post: EvmPostJson,
}

fn default_fork() -> String {
    "Cancun".to_owned()
}

#[derive(Debug, Default, Deserialize)]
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

const fn default_chain_id() -> u64 { 1 }
const fn default_number() -> u64 { 19_000_000 }
const fn default_timestamp() -> u64 { 1_710_000_000 }
const fn default_base_fee() -> u64 { 10 }

#[derive(Debug, Default, Deserialize)]
struct EvmAccountJson {
    #[serde(default)]
    balance: String,
    #[serde(default)]
    nonce: u64,
    #[serde(default)]
    code: String,
    #[serde(default)]
    storage: BTreeMap<String, String>,
}

#[derive(Debug, Deserialize)]
struct EvmTxJson {
    #[serde(default = "default_caller")]
    caller: String,
    to: String,
    #[serde(default)]
    value: String,
    #[serde(default = "default_gas")]
    gas_limit: u64,
    #[serde(default)]
    data: String,
    #[serde(default)]
    is_static: bool,
}

fn default_caller() -> String { "0x1111".to_owned() }
const fn default_gas() -> u64 { 200_000 }

#[derive(Debug, Deserialize)]
struct EvmPostJson {
    /// Expected `StatusCode` variant name (e.g. `"Success"`, `"Revert"`, `"InvalidJumpDest"`, `"OutOfGas"`).
    status: String,
    /// Optional expected hex output bytes (`"0x..."`).
    #[serde(default)]
    output: Option<String>,
    /// Optional expected top-of-stack U256 hex/decimal string.
    #[serde(default)]
    stack_top: Option<String>,
    /// Optional expected storage slot values (`addr -> (slot -> value)`).
    #[serde(default)]
    storage: BTreeMap<String, BTreeMap<String, String>>,
}

fn decode_hex_bytes(s: &str) -> Result<Vec<u8>, String> {
    let hex = s.trim().strip_prefix("0x").or_else(|| s.trim().strip_prefix("0X")).unwrap_or(s.trim());
    if hex.is_empty() {
        return Ok(Vec::new());
    }
    if !hex.len().is_multiple_of(2) {
        return Err(format!("odd-length hex string `{s}`"));
    }
    let mut out = Vec::with_capacity(hex.len() / 2);
    for chunk in hex.as_bytes().as_chunks::<2>().0 {
        let pair = std::str::from_utf8(chunk).map_err(|e| e.to_string())?;
        let byte = u8::from_str_radix(pair, 16).map_err(|e| format!("bad hex `{s}`: {e}"))?;
        out.push(byte);
    }
    Ok(out)
}

fn normalize_u256_lit(s: &str) -> String {
    let trimmed = s.trim();
    if trimmed.is_empty() {
        "0".to_owned()
    } else {
        trimmed.to_owned()
    }
}

fn emit_bytes_expr(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "Bytes::empty()".to_owned();
    }
    let elems: Vec<String> = bytes.iter().map(|b| format!("0x{b:02x}")).collect();
    format!("Bytes::from_list([{}])", elems.join(", "))
}

/// Parse an Ethereum JSON vector file and prepare a runnable [`PreparedVector`] for `evm.kayo`.
///
/// # Errors
///
/// Returns [`LangError`] on I/O, JSON parse, or malformed hex data.
pub fn prepare_evm_json_vectors(
    base_id: &str,
    json_path: &Path,
) -> Result<Vec<PreparedVector>, LangError> {
    let raw = fs::read_to_string(json_path).map_err(|e| LangError::Io {
        context: json_path.display().to_string(),
        detail: e.to_string(),
    })?;
    let vec_file: EvmVectorFile = serde_json::from_str(&raw).map_err(|e| LangError::Backend {
        backend: "evm-driver",
        detail: format!("{}: {e}", json_path.display()),
    })?;

    let to_addr = normalize_u256_lit(&vec_file.tx.to);
    let caller_addr = normalize_u256_lit(&vec_file.tx.caller);
    let call_val = normalize_u256_lit(&vec_file.tx.value);
    let calldata_bytes = decode_hex_bytes(&vec_file.tx.data).map_err(|detail| LangError::Backend {
        backend: "evm-driver",
        detail,
    })?;

    let mut target_code_bytes = Vec::new();
    let mut s = String::new();
    let tname = format!("evm_vec_{}", base_id.replace(['-', '.', '/'], "_"));
    let _ = writeln!(s, "test {tname} {{");
    let mut accts_expr = "Map::empty()".to_owned();
    for (idx, (addr_raw, acct)) in vec_file.pre.iter().enumerate() {
        let addr = normalize_u256_lit(addr_raw);
        let code_bs = decode_hex_bytes(&acct.code).map_err(|detail| LangError::Backend {
            backend: "evm-driver",
            detail,
        })?;
        if addr.eq_ignore_ascii_case(&to_addr) {
            target_code_bytes.clone_from(&code_bs);
        }
        let mut stor_expr = "Map::empty()".to_owned();
        for (slot, val) in &acct.storage {
            stor_expr = format!(
                "Map::insert({stor_expr}, {}, {})",
                normalize_u256_lit(slot),
                normalize_u256_lit(val)
            );
        }
        let _ = writeln!(
            s,
            "    let acct_{idx} = new Account {{ balance: {}, nonce: {}, code: {}, code_hash: {}, storage: {stor_expr}, orig_storage: {stor_expr} }};",
            normalize_u256_lit(&acct.balance),
            acct.nonce,
            emit_bytes_expr(&code_bs),
            idx + 1,
        );
        accts_expr = format!("Map::insert({accts_expr}, {addr}, acct_{idx})");
    }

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
        vec_file.fork,
        emit_bytes_expr(&calldata_bytes),
        vec_file.tx.is_static,
        vec_file.tx.gas_limit
    );
    let _ = writeln!(
        s,
        "    let ok_status = tr.last.tapes.phase == ExecPhase::Halted(StatusCode::{});",
        vec_file.post.status
    );
    let mut checks = vec!["ok_status".to_owned()];
    append_evm_post_checks(&mut s, &mut checks, &vec_file.post)?;
    let _ = writeln!(s, "    ({})", checks.join(" && "));
    s.push_str("}\n");

    Ok(vec![PreparedVector {
        id: base_id.to_owned(),
        kayo_test_src: s,
        test_name: tname,
        oracle_outcome: Some("pass".to_owned()),
        oracle_phase: None,
        pinned_expect: None,
        projection: VectorProjection::Driver("evm"),
    }])
}

fn append_evm_post_checks(
    s: &mut String,
    checks: &mut Vec<String>,
    post: &EvmPostJson,
) -> Result<(), LangError> {
    if let Some(exp_out_hex) = &post.output {
        let exp_bs = decode_hex_bytes(exp_out_hex).map_err(|detail| LangError::Backend {
            backend: "evm-driver",
            detail,
        })?;
        let _ = writeln!(
            s,
            "    let ok_output = tr.last.tapes.output == {};",
            emit_bytes_expr(&exp_bs)
        );
        checks.push("ok_output".to_owned());
    }
    if let Some(exp_top) = &post.stack_top {
        let _ = writeln!(
            s,
            "    let ok_stack = List::get_or(tr.last.tapes.stack, 0, 0) == {};",
            normalize_u256_lit(exp_top)
        );
        checks.push("ok_stack".to_owned());
    }
    let mut sidx = 0_usize;
    for (addr, slots) in &post.storage {
        for (slot, val) in slots {
            let _ = writeln!(
                s,
                "    let ok_s_{sidx} = Map::get_or(get_account(tr.last.tapes.accounts, {}).storage, {}, 0) == {};",
                normalize_u256_lit(addr),
                normalize_u256_lit(slot),
                normalize_u256_lit(val)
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
        CanonicalOutcome::NotRun { reason } => format!("not-run:{reason}"),
        CanonicalOutcome::NotApplicable => "not-applicable".to_owned(),
    }
}
