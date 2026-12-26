#![forbid(unsafe_code)]
//! Experiment 1 end-to-end validation: real MCP JSON-RPC 2.0 agent debugging loops over
//! `kayo serve mcp --stdio` diagnosing and verifying fixes for BOTH real storage crash
//! counterexamples (`BuggyWalDepth2` and `UnsyncedReadLeak`) from
//! `semantics/kayo-storage/spec/wal_examples.kayo` on native `.ktrc` crash traces in `<= 4` turns
//! and `< 4,000` response tokens, plus backwards-interop verification on `.itf.json`.

use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::time::Duration;

use kayo_dsl::lang::core_eval::{
    CrashDiagnosis, CrashRefinementConfig, CrashStatus, MachineTraceRecorder,
    check_crash_refinement,
};
use kayo_dsl::lang::elaborate_project_or_path;
use kayo_lang_verify::lang::itf_export::CrashIncarnationInput;
use kayo_lang_verify::lang::kayotrc::{
    KayotrcReader, KayotrcWriteInput, WireCrashMeta, export_ktrc_to_itf_json, write_kayotrc_file,
};
use kayo_process::{ProcessSpec, StderrMode, StreamingChild};
use serde_json::{Value, json};
use tempfile::tempdir;

fn storage_spec_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kayo-storage/spec")
}

const fn crash_diagnosis_label(d: &CrashDiagnosis) -> &'static str {
    match d {
        CrashDiagnosis::MissingBarrier { .. } => "missing-barrier",
        CrashDiagnosis::AtomicityOrRecovery { .. } => "atomicity-or-recovery",
        CrashDiagnosis::RecoveryFailed { .. } => "recovery-failed",
    }
}

struct McpAgentClient {
    child: StreamingChild,
    stdin: Option<std::process::ChildStdin>,
    stdout: BufReader<std::process::ChildStdout>,
    next_id: u64,
    turns: usize,
    total_payload_bytes: usize,
    total_wire_bytes: usize,
    total_word_tokens: usize,
}

impl McpAgentClient {
    fn spawn(workspace_root: &Path) -> Self {
        let proc_spec = ProcessSpec::new(env!("CARGO_BIN_EXE_kayo"))
            .args([
                "serve",
                "mcp",
                "--stdio",
                "--workspace-root",
                workspace_root.to_str().expect("utf8 workspace root"),
            ])
            .stderr_mode(StderrMode::default())
            .timeout(Duration::from_secs(120));
        let mut child = StreamingChild::spawn(&proc_spec).expect("spawn kayo mcp");
        let stdin = child.take_stdin().expect("stdin");
        let stdout = BufReader::new(child.take_stdout().expect("stdout"));
        let mut client = Self {
            child,
            stdin: Some(stdin),
            stdout,
            next_id: 1,
            turns: 0,
            total_payload_bytes: 0,
            total_wire_bytes: 0,
            total_word_tokens: 0,
        };
        let init = client.raw_request(
            "initialize",
            &json!({
                "protocolVersion": "2025-11-25",
                "capabilities": {},
                "clientInfo": { "name": "exp1-agent", "version": "0.1" }
            }),
        );
        assert_eq!(init["result"]["protocolVersion"], "2025-11-25", "{init}");
        client.send_notification(&json!({
            "jsonrpc": "2.0",
            "method": "notifications/initialized"
        }));
        client
    }

    fn send_notification(&mut self, msg: &Value) {
        let stdin = self.stdin.as_mut().expect("stdin open");
        let line = serde_json::to_string(msg).expect("encode notification");
        stdin.write_all(line.as_bytes()).expect("write notif");
        stdin.write_all(b"\n").expect("write newline");
        stdin.flush().expect("flush");
    }

    fn raw_request(&mut self, method: &str, params: &Value) -> Value {
        let id = self.next_id;
        self.next_id += 1;
        let req = json!({
            "jsonrpc": "2.0",
            "id": id,
            "method": method,
            "params": params,
        });
        let stdin = self.stdin.as_mut().expect("stdin open");
        let line = serde_json::to_string(&req).expect("encode request");
        stdin.write_all(line.as_bytes()).expect("write request");
        stdin.write_all(b"\n").expect("write newline");
        stdin.flush().expect("flush");

        let mut resp_line = String::new();
        let n = self.stdout.read_line(&mut resp_line).expect("read response");
        assert!(
            n > 0,
            "unexpected EOF from kayo mcp; stderr={}",
            self.child.stderr_tail()
        );
        let resp: Value = serde_json::from_str(resp_line.trim()).expect("valid JSON-RPC");
        assert_eq!(resp["id"], json!(id));
        resp
    }

    fn call_tool(&mut self, name: &str, arguments: &Value) -> Value {
        self.turns += 1;
        let resp = self.raw_request(
            "tools/call",
            &json!({
                "name": name,
                "arguments": arguments,
            }),
        );
        assert!(resp.get("error").is_none(), "unexpected RPC error: {resp}");
        assert_eq!(resp["result"]["isError"], json!(false), "{resp}");

        let text = resp["result"]["content"][0]["text"]
            .as_str()
            .expect("content[0].text");
        let parsed: Value = serde_json::from_str(text).expect("valid JSON content");
        assert_eq!(
            resp["result"]["structuredContent"], parsed,
            "structuredContent must match content[0].text"
        );

        self.total_payload_bytes += text.len();
        let wire_len = serde_json::to_string(&resp)
            .expect("encode resp")
            .len();
        self.total_wire_bytes += wire_len;
        self.total_word_tokens += estimate_word_tokens(text);
        parsed
    }

    fn byte_tokens(&self) -> usize {
        self.total_payload_bytes.div_ceil(4)
    }

    fn close(mut self) {
        self.stdin.take();
        let status = self.child.wait().expect("wait kayo mcp");
        assert!(
            status.success(),
            "expected clean exit, got {status:?}; stderr={}",
            self.child.stderr_tail()
        );
    }
}

fn estimate_word_tokens(text: &str) -> usize {
    text.split(|c: char| !c.is_alphanumeric() && c != '_')
        .filter(|tok| !tok.is_empty())
        .count()
}

fn generate_crash_trace_ktrc(
    ws: &Path,
    wal_path: &Path,
    refinement: &str,
    max_depth: usize,
    out_name: &str,
) -> PathBuf {
    let core = elaborate_project_or_path(wal_path).expect("elaborate wal_examples.kayo");
    let config = CrashRefinementConfig {
        max_depth,
        ..CrashRefinementConfig::default()
    };
    let report = check_crash_refinement(&core, refinement, &config);
    assert_eq!(
        report.status,
        CrashStatus::Failed,
        "expected {refinement} to produce a crash counterexample: {report:?}"
    );
    let failure = report
        .failures
        .first()
        .expect("at least one crash failure");

    let traces: Vec<MachineTraceRecorder> = failure
        .epochs
        .iter()
        .map(|e| MachineTraceRecorder::from_parts(e.steps.clone(), e.end.clone()))
        .collect();
    let incarnations: Vec<CrashIncarnationInput<'_>> = failure
        .epochs
        .iter()
        .zip(&traces)
        .map(|(e, trace)| CrashIncarnationInput {
            incarnation: e.incarnation,
            crash_faults: &e.crash_faults,
            trace,
        })
        .collect();
    let crash_meta = WireCrashMeta {
        entry: "wal_examples.kayo".to_owned(),
        spec_world1_digest: core.semantic_digest.clone(),
        refinement: failure.refinement.clone(),
        depth: failure.depth as u64,
        diagnosis: crash_diagnosis_label(&failure.diagnosis).to_owned(),
        observed_mismatch: failure.observed_mismatch.clone(),
    };
    let write_input = KayotrcWriteInput::from_crash_incarnations(
        &report.impl_machine,
        &incarnations,
        crash_meta,
        None,
    )
    .expect("build crash ktrc input");
    let out_path = ws.join(out_name);
    write_kayotrc_file(&out_path, &write_input).expect("write crash ktrc");
    out_path
}

fn durable_bytes_hex<'a>(disk_json: &'a Value, key: &str) -> Option<&'a str> {
    disk_json["durable"]["#map"]
        .as_array()?
        .iter()
        .find(|pair| pair[0] == json!(key))
        .and_then(|pair| pair[1]["value"].as_str())
}

fn pending_bytes_hex<'a>(disk_json: &'a Value, key: &str) -> Option<&'a str> {
    disk_json["pending"]
        .as_array()?
        .iter()
        .rev()
        .find(|w| w["key"] == json!(key))
        .and_then(|w| w["op"]["value"]["value"].as_str())
}

fn pending_len(disk_json: &Value) -> usize {
    disk_json["pending"].as_array().map_or(0, Vec::len)
}

fn setup_wal_workspace(
    refinement: &str,
    max_depth: usize,
    trace_filename: &str,
    patch_old: &str,
    patch_new: &str,
    patched_filename: &str,
) -> (tempfile::TempDir, PathBuf, PathBuf, PathBuf, PathBuf) {
    let tmp = tempdir().expect("tempdir");
    let ws = tmp.path().join("ws");
    fs::create_dir_all(&ws).expect("mkdir ws");

    let spec_src_dir = storage_spec_dir();
    fs::copy(spec_src_dir.join("kv_disk.kayo"), ws.join("kv_disk.kayo")).expect("copy kv_disk");
    let wal_path = ws.join("wal_examples.kayo");
    fs::copy(spec_src_dir.join("wal_examples.kayo"), &wal_path).expect("copy wal_examples");

    let trace_path =
        generate_crash_trace_ktrc(&ws, &wal_path, refinement, max_depth, trace_filename);
    let orig_wal = fs::read_to_string(&wal_path).expect("read wal_examples.kayo");
    assert!(
        orig_wal.contains(patch_old),
        "expected target snippet for {refinement} in wal_examples.kayo"
    );
    let patched_wal_path = ws.join(patched_filename);
    fs::write(
        &patched_wal_path,
        orig_wal.replacen(patch_old, patch_new, 1),
    )
    .expect("write patched wal");

    (tmp, ws, wal_path, patched_wal_path, trace_path)
}

fn assert_exp1_budget(label: &str, agent: McpAgentClient) {
    let turns = agent.turns;
    let payload_bytes = agent.total_payload_bytes;
    let byte_tokens = agent.byte_tokens();
    let word_tokens = agent.total_word_tokens;
    let wire_bytes = agent.total_wire_bytes;
    agent.close();

    eprintln!(
        "[EXP1 {label}] turns={turns}, payload_bytes={payload_bytes}, wire_bytes={wire_bytes}, byte_tokens={byte_tokens}, word_tokens={word_tokens}"
    );
    assert!(turns <= 4, "expected <= 4 turns, got {turns}");
    assert!(
        byte_tokens < 4_000,
        "expected < 4,000 byte-based tokens, got {byte_tokens} ({payload_bytes} bytes)"
    );
    assert!(
        word_tokens < 4_000,
        "expected < 4,000 word-based tokens, got {word_tokens}"
    );
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "end-to-end 4-turn MCP Experiment 1 validation for BuggyWalDepth2"
)]
fn exp1_buggy_wal_depth2_diagnosed_and_verified_via_mcp_in_four_turns() {
    let target_rule = r#"    rule boot_apply: Apply -> ClearWal {
        disk: d => d1,
        wal_val: w => Option::None,
    } where {
        let (d1, _) = d.put("data", encode(decode(w)));
    }"#;
    let patched_rule = r#"    rule boot_apply: Apply -> ClearWal {
        disk: d => d2,
        wal_val: w => Option::None,
    } where {
        let (d1, _) = d.put("data", encode(decode(w)));
        let d2 = d1.sync_all();
    }"#;
    let (_tmp, ws, wal_path, patched_wal_path, trace_path) = setup_wal_workspace(
        "BuggyWalDepth2RefinesKv",
        2,
        "buggy_wal_depth2.ktrc",
        target_rule,
        patched_rule,
        "wal_examples_patched.kayo",
    );

    let trace_s = trace_path.to_str().expect("trace path");
    let wal_s = wal_path.to_str().expect("wal path");
    let patched_s = patched_wal_path.to_str().expect("patched path");

    let mut agent = McpAgentClient::spawn(&ws);

    // Turn 1: Summary overview -> identify depth-2 crash incarnations & recovery phase.
    let summary = agent.call_tool(
        "kayo_trace_summary",
        &json!({
            "trace_path": trace_s,
            "mode": "overview",
        }),
    );
    assert_eq!(summary["source_kind"], json!("ktrc"), "{summary}");
    assert_eq!(
        summary["crash_meta"]["refinement"],
        json!("BuggyWalDepth2RefinesKv")
    );
    let incarnations = summary["incarnations"].as_array().expect("incarnations");
    assert!(
        incarnations.len() >= 3,
        "expected depth-2 crash (>=3 incarnations): {summary}"
    );
    let crash2_start = incarnations[2]["start_step"]
        .as_u64()
        .expect("inc2 start_step");
    let phases = summary["phases"].as_array().expect("phases");
    let inc1_apply_step = phases
        .iter()
        .find(|p| p["incarnation"] == json!(1) && p["state_tag"] == json!("Apply"))
        .and_then(|p| p["start_step"].as_u64())
        .expect("incarnation 1 Apply phase step");

    // Turn 2: Watch `disk` backward from just before crash 2 to locate the unsynced recovery write.
    let watch = agent.call_tool(
        "kayo_trace_watch",
        &json!({
            "trace_path": trace_s,
            "dim_path": "disk",
            "from_step": crash2_start.saturating_sub(1),
            "direction": "backward",
        }),
    );
    assert_eq!(watch["found"], json!(true), "{watch}");
    let pre_crash_mut_step = watch["match_step"].as_u64().expect("match_step");
    let pre_crash_rule = watch["rule"].as_str().expect("rule");
    assert!(
        matches!(pre_crash_rule, "boot_clear" | "boot_apply"),
        "expected recovery rule before crash 2, got `{pre_crash_rule}`: {watch}"
    );

    // Turn 3: Inspect step (diff_only + why_value on `disk`) -> confirm unsynced pending writes!
    let step_info = agent.call_tool(
        "kayo_trace_step",
        &json!({
            "trace_path": trace_s,
            "step": pre_crash_mut_step,
            "diff_only": true,
            "include_unchanged_keys": true,
            "why_value_dim": "disk",
            "spec_path": wal_s,
        }),
    );
    let disk_after = &step_info["diff"]["changed"]["disk"]["after"];
    let expected_new_data_hex = pending_bytes_hex(disk_after, "data")
        .expect("unsynced pending write to `data` before crash 2")
        .to_owned();
    let stale_durable_hex = durable_bytes_hex(disk_after, "data");
    assert!(
        pending_len(disk_after) >= 1 && stale_durable_hex != Some(expected_new_data_hex.as_str()),
        "expected unsynced pending writes with `data` stale in durable before crash 2: {step_info}"
    );
    assert_eq!(
        step_info["why_value"]["defining_step"],
        json!(pre_crash_mut_step)
    );

    // Turn 4: Fork at incarnation 1 `Apply` state against patched spec and verify `boot_apply`
    // flushes `data` durably before `boot_clear` removes `wal`!
    let probe = agent.call_tool(
        "kayo_trace_replay_probe",
        &json!({
            "trace_path": trace_s,
            "fork_at": inc1_apply_step,
            "spec_path": patched_s,
            "max_steps": 16,
        }),
    );
    assert_eq!(probe["machine"], json!("BuggyWalDepth2"));
    assert_eq!(probe["end_kind"], json!("ok"), "{probe}");
    let probe_steps = probe["steps"].as_array().expect("probe steps");
    let boot_apply_step = probe_steps
        .iter()
        .find(|s| s["rule"] == json!("boot_apply"))
        .expect("patched boot_apply step");
    let fixed_disk_after_apply = &boot_apply_step["state"]["disk"];
    assert_eq!(
        durable_bytes_hex(fixed_disk_after_apply, "data"),
        Some(expected_new_data_hex.as_str()),
        "patched boot_apply must flush new `data` durably before clearing WAL: {boot_apply_step}"
    );
    assert_eq!(
        pending_len(fixed_disk_after_apply),
        0,
        "patched boot_apply must flush pending writes: {boot_apply_step}"
    );

    assert_exp1_budget("BuggyWalDepth2", agent);
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "end-to-end 4-turn MCP Experiment 1 validation for UnsyncedReadLeak"
)]
fn exp1_unsynced_read_leak_diagnosed_and_verified_via_mcp_in_four_turns() {
    let target_machine = r#"pub machine UnsyncedReadLeak : KvAbi {
    tapes {
        disk: KvDisk,
    }

    states {
        Ready,
    }

    rule put(v: U8): Ready -> Ready {
        disk: d => d1,
    } where {
        let (d1, _) = d.put("data", encode(v));
    }"#;
    let patched_machine = r#"pub machine UnsyncedReadLeak : KvAbi {
    tapes {
        disk: KvDisk,
    }

    states {
        Ready,
    }

    rule put(v: U8): Ready -> Ready {
        disk: d => d2,
    } where {
        let (d1, _) = d.put("data", encode(v));
        let d2 = d1.sync_all();
    }"#;
    let (_tmp, ws, wal_path, patched_wal_path, trace_path) = setup_wal_workspace(
        "UnsyncedReadLeakRefinesKv",
        1,
        "unsynced_read_leak.ktrc",
        target_machine,
        patched_machine,
        "wal_examples_patched_leak.kayo",
    );

    let trace_s = trace_path.to_str().expect("trace path");
    let wal_s = wal_path.to_str().expect("wal path");
    let patched_s = patched_wal_path.to_str().expect("patched path");

    let mut agent = McpAgentClient::spawn(&ws);

    // Turn 1: Summary overview -> locate depth-1 crash boundary.
    let summary = agent.call_tool(
        "kayo_trace_summary",
        &json!({
            "trace_path": trace_s,
            "mode": "overview",
        }),
    );
    assert_eq!(summary["source_kind"], json!("ktrc"), "{summary}");
    assert_eq!(
        summary["crash_meta"]["refinement"],
        json!("UnsyncedReadLeakRefinesKv")
    );
    let incarnations = summary["incarnations"].as_array().expect("incarnations");
    assert!(
        incarnations.len() >= 2,
        "expected depth-1 crash (>=2 incarnations): {summary}"
    );
    let crash1_start = incarnations[1]["start_step"]
        .as_u64()
        .expect("inc1 start_step");

    // Turn 2: Watch `disk` backward from before crash 1 -> locates unsynced `put`.
    let watch = agent.call_tool(
        "kayo_trace_watch",
        &json!({
            "trace_path": trace_s,
            "dim_path": "disk",
            "from_step": crash1_start.saturating_sub(1),
            "direction": "backward",
        }),
    );
    assert_eq!(watch["found"], json!(true), "{watch}");
    assert_eq!(watch["rule"], json!("put"), "{watch}");
    let put_step = watch["match_step"].as_u64().expect("put step");

    // Turn 3: Inspect `put` step (diff_only + why_value on `disk`) -> confirm pending write never synced!
    let step_info = agent.call_tool(
        "kayo_trace_step",
        &json!({
            "trace_path": trace_s,
            "step": put_step,
            "diff_only": true,
            "include_unchanged_keys": true,
            "why_value_dim": "disk",
            "spec_path": wal_s,
        }),
    );
    let disk_after_put = &step_info["diff"]["changed"]["disk"]["after"];
    let expected_new_data_hex = pending_bytes_hex(disk_after_put, "data")
        .expect("unsynced pending write to `data` after put")
        .to_owned();
    let stale_durable_hex = durable_bytes_hex(disk_after_put, "data");
    assert!(
        pending_len(disk_after_put) >= 1 && stale_durable_hex != Some(expected_new_data_hex.as_str()),
        "expected UnsyncedReadLeak::put to leave new `data` unsynced in pending: {step_info}"
    );
    let put_inputs = step_info["inputs"].clone();

    // Turn 4: Fork immediately before `put` against patched spec and replay the exact `put` action!
    let probe = agent.call_tool(
        "kayo_trace_replay_probe",
        &json!({
            "trace_path": trace_s,
            "fork_at": put_step.saturating_sub(1),
            "spec_path": patched_s,
            "actions": [
                {
                    "kind": "invoke",
                    "rule": "put",
                    "args": put_inputs,
                }
            ],
            "max_steps": 16,
        }),
    );
    assert_eq!(probe["machine"], json!("UnsyncedReadLeak"));
    assert_eq!(probe["end_kind"], json!("ok"), "{probe}");
    let fixed_disk = &probe["steps"][1]["state"]["disk"];
    assert_eq!(
        durable_bytes_hex(fixed_disk, "data"),
        Some(expected_new_data_hex.as_str()),
        "patched put must persist new `data` into durable: {probe}"
    );
    assert_eq!(
        pending_len(fixed_disk),
        0,
        "patched put must leave zero unsynced pending writes: {probe}"
    );

    assert_exp1_budget("UnsyncedReadLeak", agent);

    // Backwards-interop assertion: exporting the native `.ktrc` crash trace to ADR-015 `.itf.json`
    // must produce identical MCP summary/watch results over `.itf.json`.
    let mut reader = KayotrcReader::open(&trace_path).expect("open ktrc for itf export");
    let itf_doc = export_ktrc_to_itf_json(&mut reader).expect("export ktrc to itf");
    let itf_path = ws.join("unsynced_read_leak.itf.json");
    fs::write(
        &itf_path,
        serde_json::to_string_pretty(&itf_doc).expect("serialize itf"),
    )
    .expect("write itf");
    let itf_s = itf_path.to_str().expect("itf path");

    let mut itf_agent = McpAgentClient::spawn(&ws);
    let itf_summary = itf_agent.call_tool(
        "kayo_trace_summary",
        &json!({
            "trace_path": itf_s,
            "mode": "overview",
        }),
    );
    assert_eq!(itf_summary["source_kind"], json!("itf"), "{itf_summary}");
    assert_eq!(
        itf_summary["crash_meta"]["refinement"],
        json!("UnsyncedReadLeakRefinesKv")
    );
    let itf_watch = itf_agent.call_tool(
        "kayo_trace_watch",
        &json!({
            "trace_path": itf_s,
            "dim_path": "disk",
            "from_step": crash1_start.saturating_sub(1),
            "direction": "backward",
        }),
    );
    assert_eq!(itf_watch["found"], json!(true), "{itf_watch}");
    assert_eq!(itf_watch["match_step"], json!(put_step), "{itf_watch}");
    assert_eq!(itf_watch["rule"], json!("put"), "{itf_watch}");
    itf_agent.close();
}
