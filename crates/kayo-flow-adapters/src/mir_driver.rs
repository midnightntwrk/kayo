#![forbid(unsafe_code)]
//! Rust / Stable-MIR vector driver & live `rustc` reference oracle adapter for `mir.kayo`.
//!
//! Reads a JSON MIR vector (`{ "rust_src": "...", "mir": { ... } }` or standalone `.json` with
//! functions/blocks/statements/terminators):
//! - When `use_rustc_oracle == true` and `rust_src` is present, compiles `rust_src` live with
//!   `rustc --edition 2021`, executes the native binary, and captures its exact return value or
//!   panic outcome as the ground-truth reference oracle!
//! - Lowers the Stable-MIR CFG into `mir.kayo` `MirProgram` + `Mir::run({ ... })`!

use kayo_lang_core::lang::span::LangError;
use kayo_lang_flow::lang::flow::{PreparedVector, VectorProjection};
use kayo_lang_verify::lang::compare::CanonicalOutcome;
use serde::Deserialize;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};

static RUSTC_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Debug, Deserialize)]
struct MirVectorFile {
    /// Optional real Rust source defining `fn entry() -> i64` executed live by `rustc` as oracle.
    #[serde(default)]
    rust_src: Option<String>,
    /// Fallback expected result when `rustc` oracle is disabled (`"ok:42"` or `"panic"`).
    #[serde(default)]
    expect: Option<String>,
    /// Stable-MIR bodies (entry function is `fn_id == 0`).
    functions: Vec<MirFnJson>,
}

#[derive(Debug, Deserialize)]
struct MirFnJson {
    fn_id: u32,
    arg_count: u32,
    local_count: usize,
    blocks: Vec<MirBlockJson>,
}

#[derive(Debug, Deserialize)]
struct MirBlockJson {
    #[serde(default)]
    statements: Vec<MirStmtJson>,
    terminator: MirTermJson,
}

#[derive(Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum MirStmtJson {
    Assign {
        local: u32,
        #[serde(default)]
        projections: Vec<MirProjJson>,
        rvalue: MirRvalueJson,
    },
    Nop,
}

#[derive(Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum MirProjJson {
    Deref,
    Field { index: u32 },
    Index { local: u32 },
    ConstantIndex { offset: u64, from_end: bool },
}

#[derive(Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum MirRvalueJson {
    Use {
        operand: MirOpJson,
    },
    UnaryOp {
        op: String,
        operand: MirOpJson,
    },
    BinaryOp {
        op: String,
        lhs: MirOpJson,
        rhs: MirOpJson,
    },
    CheckedBinaryOp {
        op: String,
        lhs: MirOpJson,
        rhs: MirOpJson,
    },
    Ref {
        mutable: bool,
        local: u32,
    },
    CastInt {
        dst_bits: u16,
        dst_signed: bool,
        operand: MirOpJson,
    },
    Aggregate {
        agg: String,
        operands: Vec<MirOpJson>,
    },
}

#[derive(Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum MirOpJson {
    Copy {
        local: u32,
        #[serde(default)]
        projections: Vec<MirProjJson>,
    },
    Move {
        local: u32,
        #[serde(default)]
        projections: Vec<MirProjJson>,
    },
    Int {
        value: i64,
        bits: u16,
        signed: bool,
    },
    Bool {
        value: bool,
    },
    FunPtr {
        fn_id: u32,
    },
}

#[derive(Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum MirTermJson {
    Goto {
        target: u32,
    },
    SwitchInt {
        discr: MirOpJson,
        branches: Vec<(u128, u32)>,
        otherwise: u32,
    },
    Assert {
        cond: MirOpJson,
        expected: bool,
        msg: String,
        target: u32,
        #[serde(default)]
        cleanup: Option<u32>,
    },
    Call {
        fn_id: u32,
        args: Vec<MirOpJson>,
        dest: u32,
        target: u32,
        #[serde(default)]
        cleanup: Option<u32>,
    },
    Return,
    Resume,
    Unreachable,
}

fn emit_proj(p: &MirProjJson) -> String {
    match p {
        MirProjJson::Deref => "ProjectionElem::Deref".to_owned(),
        MirProjJson::Field { index } => format!("ProjectionElem::Field({index})"),
        MirProjJson::Index { local } => format!("ProjectionElem::Index({local})"),
        MirProjJson::ConstantIndex { offset, from_end } => {
            format!("ProjectionElem::ConstantIndex {{ offset: {offset}, from_end: {from_end} }}")
        }
    }
}

fn emit_place(local: u32, projs: &[MirProjJson]) -> String {
    if projs.is_empty() {
        format!("local_place({local})")
    } else {
        let ps: Vec<String> = projs.iter().map(emit_proj).collect();
        format!("new Place {{ local: {local}, projections: [{}] }}", ps.join(", "))
    }
}

fn emit_op(op: &MirOpJson) -> String {
    match op {
        MirOpJson::Copy { local, projections } => {
            format!("Operand::Copy({})", emit_place(*local, projections))
        }
        MirOpJson::Move { local, projections } => {
            format!("Operand::Move({})", emit_place(*local, projections))
        }
        MirOpJson::Int { value, bits, signed } => {
            let v_expr = if *value < 0 {
                format!("(0 - {})", value.unsigned_abs())
            } else {
                value.to_string()
            };
            format!("Operand::Constant(Value::Integer {{ value: {v_expr}, bits: {bits}, signed: {signed} }})")
        }
        MirOpJson::Bool { value } => format!("Operand::Constant(Value::BoolVal({value}))"),
        MirOpJson::FunPtr { fn_id } => format!("Operand::Constant(Value::FunPtr({fn_id}))"),
    }
}

fn emit_rvalue(rv: &MirRvalueJson) -> String {
    match rv {
        MirRvalueJson::Use { operand } => format!("Rvalue::Use({})", emit_op(operand)),
        MirRvalueJson::UnaryOp { op, operand } => format!(
            "Rvalue::UnaryOp {{ op: UnOp::{op}, operand: {} }}",
            emit_op(operand)
        ),
        MirRvalueJson::BinaryOp { op, lhs, rhs } => format!(
            "Rvalue::BinaryOp {{ op: BinOp::{op}, lhs: {}, rhs: {} }}",
            emit_op(lhs),
            emit_op(rhs)
        ),
        MirRvalueJson::CheckedBinaryOp { op, lhs, rhs } => format!(
            "Rvalue::CheckedBinaryOp {{ op: BinOp::{op}, lhs: {}, rhs: {} }}",
            emit_op(lhs),
            emit_op(rhs)
        ),
        MirRvalueJson::Ref { mutable, local } => {
            let m = if *mutable { "Mutability::Mut" } else { "Mutability::Not" };
            format!("Rvalue::Ref {{ mutability: {m}, place: local_place({local}) }}")
        }
        MirRvalueJson::CastInt { dst_bits, dst_signed, operand } => format!(
            "Rvalue::Cast {{ kind: CastKind::IntToInt {{ dst_bits: {dst_bits}, dst_signed: {dst_signed} }}, operand: {} }}",
            emit_op(operand)
        ),
        MirRvalueJson::Aggregate { agg, operands } => {
            let ops: Vec<String> = operands.iter().map(emit_op).collect();
            format!(
                "Rvalue::Aggregate {{ kind: AggregateKind::{agg}, operands: [{}] }}",
                ops.join(", ")
            )
        }
    }
}

fn emit_term(term: &MirTermJson) -> String {
    let unwind = |c: Option<u32>| match c {
        Some(bb) => format!("UnwindAction::Cleanup({bb})"),
        None => "UnwindAction::Continue".to_owned(),
    };
    let kind = match term {
        MirTermJson::Goto { target } => format!("TerminatorKind::Goto({target})"),
        MirTermJson::SwitchInt { discr, branches, otherwise } => {
            let bs: Vec<String> = branches.iter().map(|(v, bb)| format!("({v}, {bb})")).collect();
            format!(
                "TerminatorKind::SwitchInt {{ discr: {}, targets: new SwitchTargets {{ branches: [{}], otherwise: {otherwise} }} }}",
                emit_op(discr),
                bs.join(", ")
            )
        }
        MirTermJson::Assert { cond, expected, msg, target, cleanup } => format!(
            "TerminatorKind::Assert {{ cond: {}, expected: {expected}, msg: {msg:?}, target: {target}, unwind: {} }}",
            emit_op(cond),
            unwind(*cleanup)
        ),
        MirTermJson::Call { fn_id, args, dest, target, cleanup } => {
            let as_: Vec<String> = args.iter().map(emit_op).collect();
            format!(
                "TerminatorKind::Call {{ func: Operand::Constant(Value::FunPtr({fn_id})), args: [{}], dest: local_place({dest}), target: Option::Some({target}), unwind: {} }}",
                as_.join(", "),
                unwind(*cleanup)
            )
        }
        MirTermJson::Return => "TerminatorKind::Return".to_owned(),
        MirTermJson::Resume => "TerminatorKind::Resume".to_owned(),
        MirTermJson::Unreachable => "TerminatorKind::Unreachable".to_owned(),
    };
    format!("new Terminator {{ kind: {kind}, span: 1 }}")
}

fn run_rustc_oracle(rust_src: &str) -> Result<String, String> {
    let seq = RUSTC_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("kayo-mir-oracle-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let src_path = dir.join("oracle.rs");
    let bin_path = dir.join("oracle_bin");
    let wrapped = format!(
        "{rust_src}\nfn main() {{\n    match std::panic::catch_unwind(entry) {{\n        Ok(v) => println!(\"ok:{{v}}\"),\n        Err(_) => println!(\"panic\"),\n    }}\n}}\n"
    );
    fs::write(&src_path, wrapped).map_err(|e| e.to_string())?;
    let build = kayo_process::run(
        &kayo_process::ProcessSpec::new("rustc")
            .args(["--edition", "2021", "-C", "overflow-checks=on", "-o"])
            .arg(&bin_path)
            .arg(&src_path),
    )
    .map_err(|e| format!("invoke rustc: {e}"))?;
    if !build.success() {
        let stderr = build.stderr_lossy();
        let _ = fs::remove_dir_all(&dir);
        return Err(format!("rustc oracle compile failed: {stderr}"));
    }
    let run = kayo_process::run(
        &kayo_process::ProcessSpec::new(&bin_path).timeout(std::time::Duration::from_secs(30)),
    )
    .map_err(|e| format!("run rustc oracle bin: {e}"))?;
    let _ = fs::remove_dir_all(&dir);
    if !run.success() {
        return Ok("panic".to_owned());
    }
    Ok(run.stdout_lossy().trim().to_owned())
}

fn extract_mir_from_rust_src(rust_src: &str) -> Result<Vec<MirFnJson>, String> {
    let seq = RUSTC_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("kayo-mir-emit-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let src_path = dir.join("spec.rs");
    let mir_path = dir.join("spec.mir");
    fs::write(&src_path, rust_src).map_err(|e| e.to_string())?;
    let build = kayo_process::run(
        &kayo_process::ProcessSpec::new("rustc")
            .args([
                "--edition",
                "2021",
                "-C",
                "overflow-checks=on",
                "--crate-type=lib",
                "--emit=mir",
                "-o",
            ])
            .arg(&mir_path)
            .arg(&src_path),
    )
    .map_err(|e| format!("invoke rustc --emit=mir: {e}"))?;
    if !build.success() {
        let stderr = build.stderr_lossy();
        let _ = fs::remove_dir_all(&dir);
        return Err(format!("rustc --emit=mir failed: {stderr}"));
    }
    let mir_text = fs::read_to_string(&mir_path).map_err(|e| e.to_string())?;
    let _ = fs::remove_dir_all(&dir);
    parse_rustc_mir_dump(&mir_text)
}

fn parse_rustc_mir_dump(text: &str) -> Result<Vec<MirFnJson>, String> {
    // Pass 1: split top-level `fn <name>(...) -> ... { ... }` bodies and assign `fn_id`s (`entry` = 0).
    let mut raw_fns: Vec<(String, u32, Vec<String>)> = Vec::new();
    let lines: Vec<&str> = text.lines().collect();
    let mut i = 0;
    while i < lines.len() {
        let trimmed = lines[i].trim();
        if let Some(rest) = trimmed.strip_prefix("fn ")
            && let Some(paren) = rest.find('(')
            && trimmed.ends_with('{')
        {
            let name = rest[..paren].trim().to_owned();
            let params_str = rest[paren + 1..]
                .split(')')
                .next()
                .unwrap_or("")
                .trim();
            let arg_count = if params_str.is_empty() {
                0_u32
            } else {
                u32::try_from(params_str.split(',').count()).unwrap_or(0)
            };
            let mut body_lines = Vec::new();
            let mut depth = 1_usize;
            i += 1;
            while i < lines.len() && depth > 0 {
                let l = lines[i];
                for ch in l.chars() {
                    if ch == '{' {
                        depth += 1;
                    } else if ch == '}' {
                        depth = depth.saturating_sub(1);
                    }
                }
                if depth > 0 {
                    body_lines.push(l.to_owned());
                }
                i += 1;
            }
            raw_fns.push((name, arg_count, body_lines));
        } else {
            i += 1;
        }
    }

    let mut fn_ids: BTreeMap<String, u32> = BTreeMap::new();
    let mut next_id = 1_u32;
    for (name, _, _) in &raw_fns {
        if name == "entry" {
            fn_ids.insert(name.clone(), 0);
        } else {
            fn_ids.insert(name.clone(), next_id);
            next_id += 1;
        }
    }
    if !fn_ids.contains_key("entry") {
        return Err("rustc MIR dump missing `fn entry()`".to_owned());
    }

    let mut out = Vec::new();
    for (name, arg_count, body_lines) in raw_fns {
        let fn_id = fn_ids[&name];
        out.push(parse_rustc_mir_fn(fn_id, arg_count, &body_lines, &fn_ids)?);
    }
    Ok(out)
}

fn parse_rustc_mir_fn(
    fn_id: u32,
    arg_count: u32,
    lines: &[String],
    fn_ids: &BTreeMap<String, u32>,
) -> Result<MirFnJson, String> {
    let mut max_local = arg_count as usize;
    let mut blocks_map: BTreeMap<usize, MirBlockJson> = BTreeMap::new();
    let mut i = 0;

    while i < lines.len() {
        let t = lines[i].trim();
        if let Some(rest) = t.strip_prefix("let mut _").or_else(|| t.strip_prefix("let _"))
            && let Some(colon) = rest.find(':')
            && let Ok(idx) = rest[..colon].trim().parse::<usize>()
        {
            max_local = max_local.max(idx);
            i += 1;
            continue;
        }
        if let Some(rest) = t.strip_prefix("bb")
            && let Some(colon) = rest.find(':')
            && let Ok(bb_idx) = rest[..colon].trim().parse::<usize>()
            && t.ends_with('{')
        {
            i += 1;
            let mut stmts = Vec::new();
            let mut term: Option<MirTermJson> = None;
            while i < lines.len() {
                let bt = lines[i].trim();
                if bt == "}" {
                    i += 1;
                    break;
                }
                if bt.is_empty() || bt.starts_with("//") {
                    i += 1;
                    continue;
                }
                let stmt_str = bt.strip_suffix(';').unwrap_or(bt).trim();
                if let Some(parsed_term) = try_parse_mir_term(stmt_str, fn_ids)? {
                    term = Some(parsed_term);
                } else if let Some(parsed_stmt) = try_parse_mir_stmt(stmt_str, &mut max_local)? {
                    stmts.push(parsed_stmt);
                }
                i += 1;
            }
            blocks_map.insert(
                bb_idx,
                MirBlockJson {
                    statements: stmts,
                    terminator: term.unwrap_or(MirTermJson::Unreachable),
                },
            );
            continue;
        }
        i += 1;
    }

    let max_bb = blocks_map.keys().next_back().copied().unwrap_or(0);
    let mut blocks = Vec::with_capacity(max_bb + 1);
    for idx in 0..=max_bb {
        blocks.push(
            blocks_map
                .remove(&idx)
                .unwrap_or(MirBlockJson {
                    statements: Vec::new(),
                    terminator: MirTermJson::Unreachable,
                }),
        );
    }

    Ok(MirFnJson {
        fn_id,
        arg_count,
        local_count: max_local + 1,
        blocks,
    })
}

fn parse_bb_num(s: &str) -> Result<u32, String> {
    s.trim()
        .strip_prefix("bb")
        .ok_or_else(|| format!("expected bbN, got `{s}`"))?
        .parse::<u32>()
        .map_err(|e| format!("bad bb `{s}`: {e}"))
}

fn parse_unwind_tail(s: &str) -> Option<u32> {
    if let Some(pos) = s.find("unwind cleanup(bb") {
        let rest = &s[pos + "unwind cleanup(bb".len()..];
        let digits: String = rest.chars().take_while(char::is_ascii_digit).collect();
        digits.parse::<u32>().ok()
    } else {
        None
    }
}

fn split_top_level_args(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut depth = 0_usize;
    let mut in_str = false;
    let mut esc = false;
    for ch in s.chars() {
        if in_str {
            cur.push(ch);
            if esc {
                esc = false;
            } else if ch == '\\' {
                esc = true;
            } else if ch == '"' {
                in_str = false;
            }
            continue;
        }
        match ch {
            '"' => {
                in_str = true;
                cur.push(ch);
            }
            '(' | '[' | '{' => {
                depth += 1;
                cur.push(ch);
            }
            ')' | ']' | '}' => {
                depth = depth.saturating_sub(1);
                cur.push(ch);
            }
            ',' if depth == 0 => {
                out.push(cur.trim().to_owned());
                cur.clear();
            }
            _ => cur.push(ch),
        }
    }
    if !cur.trim().is_empty() {
        out.push(cur.trim().to_owned());
    }
    out
}

#[expect(clippy::too_many_lines)]
fn try_parse_mir_term(
    s: &str,
    fn_ids: &BTreeMap<String, u32>,
) -> Result<Option<MirTermJson>, String> {
    if s == "return" {
        return Ok(Some(MirTermJson::Return));
    }
    if s == "resume" {
        return Ok(Some(MirTermJson::Resume));
    }
    if s == "unreachable" {
        return Ok(Some(MirTermJson::Unreachable));
    }
    if let Some(rest) = s.strip_prefix("goto -> ") {
        return Ok(Some(MirTermJson::Goto {
            target: parse_bb_num(rest)?,
        }));
    }
    if let Some(rest) = s.strip_prefix("switchInt(")
        && let Some((discr_str, arrow_rest)) = rest.split_once(") -> [")
    {
        let discr = parse_mir_operand(discr_str)?;
        let inner = arrow_rest
            .strip_suffix(']')
            .ok_or_else(|| format!("unterminated switchInt targets in `{s}`"))?;
        let mut branches = Vec::new();
        let mut otherwise = None;
        for part in inner.split(',') {
            let p = part.trim();
            if let Some(ow) = p.strip_prefix("otherwise:") {
                if otherwise.replace(parse_bb_num(ow)?).is_some() {
                    return Err(format!("duplicate switchInt otherwise in `{s}`"));
                }
            } else {
                let (val_s, bb_s) = p
                    .split_once(':')
                    .ok_or_else(|| format!("malformed switchInt arm `{p}` in `{s}`"))?;
                let v = val_s
                    .trim()
                    .parse::<u128>()
                    .map_err(|e| format!("bad switchInt value `{}` in `{s}`: {e}", val_s.trim()))?;
                branches.push((v, parse_bb_num(bb_s)?));
            }
        }
        let otherwise =
            otherwise.ok_or_else(|| format!("switchInt missing otherwise target in `{s}`"))?;
        return Ok(Some(MirTermJson::SwitchInt {
            discr,
            branches,
            otherwise,
        }));
    }
    if let Some(rest) = s.strip_prefix("assert(")
        && let Some((args_str, tail)) = rest.rsplit_once(") -> [")
    {
        let args = split_top_level_args(args_str);
        let cond_raw = args.first().map_or("", String::as_str).trim();
        let (expected, cond_expr) = if let Some(inner) = cond_raw.strip_prefix('!') {
            (false, inner.trim())
        } else {
            (true, cond_raw)
        };
        let cond = parse_mir_operand(cond_expr)?;
        let msg = args
            .get(1)
            .map_or("assert failed", String::as_str)
            .trim()
            .trim_matches('"')
            .to_owned();
        let success_part = tail
            .split(',')
            .next()
            .and_then(|p| p.trim().strip_prefix("success:"))
            .ok_or_else(|| format!("assert missing success target in `{s}`"))?;
        let target = parse_bb_num(success_part)?;
        let cleanup = parse_unwind_tail(tail);
        return Ok(Some(MirTermJson::Assert {
            cond,
            expected,
            msg,
            target,
            cleanup,
        }));
    }
    // Function call terminator: `_0 = helper(const 20_i64) -> [return: bb1, unwind continue]`
    if let Some((lhs, rhs)) = s.split_once(" = ")
        && let Some((call_part, tail)) = rhs.rsplit_once(" -> [")
        && let Some(paren) = call_part.find('(')
        && call_part.ends_with(')')
    {
        let callee_name = call_part[..paren].trim();
        let clean_callee = callee_name
            .rsplit("::")
            .next()
            .unwrap_or(callee_name);
        if let Some(&callee_id) = fn_ids.get(callee_name).or_else(|| fn_ids.get(clean_callee)) {
            let (dest, _) = parse_mir_place(lhs.trim())?;
            let args_inner = &call_part[paren + 1..call_part.len() - 1];
            let mut args = Vec::new();
            for a in split_top_level_args(args_inner) {
                args.push(parse_mir_operand(&a)?);
            }
            let ret_part = tail
                .split(',')
                .next()
                .and_then(|p| p.trim().strip_prefix("return:"))
                .ok_or_else(|| format!("call missing return target in `{s}`"))?;
            let target = parse_bb_num(ret_part)?;
            let cleanup = parse_unwind_tail(tail);
            return Ok(Some(MirTermJson::Call {
                fn_id: callee_id,
                args,
                dest,
                target,
                cleanup,
            }));
        }
        // `core::panicking::panic(...) -> unwind ...`
        if callee_name.contains("panicking") {
            return Ok(Some(MirTermJson::Assert {
                cond: MirOpJson::Bool { value: false },
                expected: true,
                msg: "explicit panic".to_owned(),
                target: 0,
                cleanup: parse_unwind_tail(tail),
            }));
        }
    }
    Ok(None)
}

fn try_parse_mir_stmt(s: &str, max_local: &mut usize) -> Result<Option<MirStmtJson>, String> {
    if s.starts_with("StorageLive(")
        || s.starts_with("StorageDead(")
        || s == "nop"
        || s.starts_with("drop(")
    {
        return Ok(Some(MirStmtJson::Nop));
    }
    let Some((lhs, rhs)) = s.split_once(" = ") else {
        return Ok(None);
    };
    let (local, projections) = parse_mir_place(lhs.trim())?;
    *max_local = (*max_local).max(local as usize);
    let rvalue = parse_mir_rvalue(rhs.trim())?;
    Ok(Some(MirStmtJson::Assign {
        local,
        projections,
        rvalue,
    }))
}

fn parse_int_type_spec(ty: &str) -> Option<(u16, bool)> {
    match ty.trim() {
        "u8" => Some((8, false)),
        "u16" => Some((16, false)),
        "u32" => Some((32, false)),
        "u64" | "usize" => Some((64, false)),
        "i8" => Some((8, true)),
        "i16" => Some((16, true)),
        "i32" => Some((32, true)),
        "i64" | "isize" => Some((64, true)),
        _ => None,
    }
}

fn parse_mir_rvalue(s: &str) -> Result<MirRvalueJson, String> {
    let s = s.trim();
    if let Some(rest) = s.strip_prefix("&mut ") {
        let (local, _) = parse_mir_place(rest.trim())?;
        return Ok(MirRvalueJson::Ref {
            mutable: true,
            local,
        });
    }
    if let Some(rest) = s.strip_prefix('&') {
        let (local, _) = parse_mir_place(rest.trim())?;
        return Ok(MirRvalueJson::Ref {
            mutable: false,
            local,
        });
    }
    // Cast: `<op> as u8 (IntToInt)`
    if let Some((op_part, rest)) = s.rsplit_once(" as ") {
        let dst_ty = rest.split_whitespace().next().unwrap_or("");
        if let Some((dst_bits, dst_signed)) = parse_int_type_spec(dst_ty) {
            return Ok(MirRvalueJson::CastInt {
                dst_bits,
                dst_signed,
                operand: parse_mir_operand(op_part.trim())?,
            });
        }
    }
    // Array aggregate: `[op1, op2, ...]`
    if s.starts_with('[') && s.ends_with(']') {
        let inner = &s[1..s.len() - 1];
        let mut ops = Vec::new();
        for item in split_top_level_args(inner) {
            ops.push(parse_mir_operand(&item)?);
        }
        return Ok(MirRvalueJson::Aggregate {
            agg: "Array".to_owned(),
            operands: ops,
        });
    }
    // Named BinOp / CheckedBinOp / UnOp call: `AddWithOverflow(a, b)`, `Gt(a, b)`, `Neg(a)`
    if let Some(paren) = s.find('(')
        && s.ends_with(')')
    {
        let head = s[..paren].trim();
        let inner = &s[paren + 1..s.len() - 1];
        let args = split_top_level_args(inner);
        match head {
            "AddWithOverflow" | "SubWithOverflow" | "MulWithOverflow" if args.len() == 2 => {
                let op = head.strip_suffix("WithOverflow").unwrap_or(head).to_owned();
                return Ok(MirRvalueJson::CheckedBinaryOp {
                    op,
                    lhs: parse_mir_operand(&args[0])?,
                    rhs: parse_mir_operand(&args[1])?,
                });
            }
            "Add" | "Sub" | "Mul" | "Div" | "Rem" | "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge"
            | "BitAnd" | "BitOr" | "BitXor"
                if args.len() == 2 =>
            {
                return Ok(MirRvalueJson::BinaryOp {
                    op: head.to_owned(),
                    lhs: parse_mir_operand(&args[0])?,
                    rhs: parse_mir_operand(&args[1])?,
                });
            }
            "Neg" | "Not" if args.len() == 1 => {
                return Ok(MirRvalueJson::UnaryOp {
                    op: head.to_owned(),
                    operand: parse_mir_operand(&args[0])?,
                });
            }
            _ => {}
        }
    }
    // Tuple aggregate: `(op1, op2)`
    if s.starts_with('(') && s.ends_with(')') && s.contains(',') {
        let inner = &s[1..s.len() - 1];
        let mut ops = Vec::new();
        for item in split_top_level_args(inner) {
            ops.push(parse_mir_operand(&item)?);
        }
        return Ok(MirRvalueJson::Aggregate {
            agg: "Tuple".to_owned(),
            operands: ops,
        });
    }
    Ok(MirRvalueJson::Use {
        operand: parse_mir_operand(s)?,
    })
}

fn parse_mir_place(raw: &str) -> Result<(u32, Vec<MirProjJson>), String> {
    let mut s = raw.trim();
    // Strip outer parens like `(*_2)` or `(_4.1: bool)`
    while s.starts_with('(') && s.ends_with(')') {
        s = &s[1..s.len() - 1];
        // Strip type annotation `: T` inside field projection `(_4.1: bool)`
        if let Some(colon) = s.rfind(':') {
            s = s[..colon].trim();
        }
    }
    if let Some(inner) = s.strip_prefix('*') {
        let (local, mut projs) = parse_mir_place(inner)?;
        projs.push(MirProjJson::Deref);
        return Ok((local, projs));
    }
    if let Some(br) = s.find('[')
        && s.ends_with(']')
    {
        let base = &s[..br];
        let idx_str = &s[br + 1..s.len() - 1].trim();
        let (local, mut projs) = parse_mir_place(base)?;
        if let Some(idx_local) = idx_str.strip_prefix('_')
            && let Ok(n) = idx_local.parse::<u32>()
        {
            projs.push(MirProjJson::Index { local: n });
            return Ok((local, projs));
        }
    }
    if let Some((base, fld)) = s.rsplit_once('.')
        && let Ok(fidx) = fld.trim().parse::<u32>()
    {
        let (local, mut projs) = parse_mir_place(base)?;
        projs.push(MirProjJson::Field { index: fidx });
        return Ok((local, projs));
    }
    if let Some(num) = s.strip_prefix('_')
        && let Ok(n) = num.parse::<u32>()
    {
        return Ok((n, Vec::new()));
    }
    Err(format!("unsupported rustc MIR place `{raw}`"))
}

fn parse_mir_operand(raw: &str) -> Result<MirOpJson, String> {
    let s = raw.trim();
    if let Some(rest) = s.strip_prefix("const ") {
        let rest = rest.trim();
        if rest == "true" {
            return Ok(MirOpJson::Bool { value: true });
        }
        if rest == "false" {
            return Ok(MirOpJson::Bool { value: false });
        }
        match rest {
            "i8::MIN" => return Ok(MirOpJson::Int { value: i64::from(i8::MIN), bits: 8, signed: true }),
            "i8::MAX" => return Ok(MirOpJson::Int { value: i64::from(i8::MAX), bits: 8, signed: true }),
            "i16::MIN" => return Ok(MirOpJson::Int { value: i64::from(i16::MIN), bits: 16, signed: true }),
            "i16::MAX" => return Ok(MirOpJson::Int { value: i64::from(i16::MAX), bits: 16, signed: true }),
            "i32::MIN" => return Ok(MirOpJson::Int { value: i64::from(i32::MIN), bits: 32, signed: true }),
            "i32::MAX" => return Ok(MirOpJson::Int { value: i64::from(i32::MAX), bits: 32, signed: true }),
            "i64::MIN" | "isize::MIN" => return Ok(MirOpJson::Int { value: i64::MIN, bits: 64, signed: true }),
            "i64::MAX" | "isize::MAX" => return Ok(MirOpJson::Int { value: i64::MAX, bits: 64, signed: true }),
            _ => {}
        }
        if let Some((val_s, ty_s)) = rest.rsplit_once('_')
            && let Some((bits, signed)) = parse_int_type_spec(ty_s)
            && let Ok(v) = val_s.parse::<i64>()
        {
            return Ok(MirOpJson::Int {
                value: v,
                bits,
                signed,
            });
        }
        return Err(format!("unsupported rustc MIR const `{raw}`"));
    }
    if let Some(rest) = s.strip_prefix("copy ") {
        let (local, projections) = parse_mir_place(rest)?;
        return Ok(MirOpJson::Copy { local, projections });
    }
    if let Some(rest) = s.strip_prefix("move ") {
        let (local, projections) = parse_mir_place(rest)?;
        return Ok(MirOpJson::Move { local, projections });
    }
    Err(format!("unsupported rustc MIR operand `{raw}`"))
}

/// Prepare a runnable [`PreparedVector`] for `mir.kayo` (and run live `rustc` as oracle when enabled).
///
/// Accepts EITHER:
/// - Real `.rs` Rust source files (extracted live via `rustc --emit=mir` AND executed live via `rustc`!), or
/// - Structured `.json` Stable-MIR vector files.
///
/// # Errors
///
/// Returns [`LangError`] on I/O, JSON/MIR parse, or `rustc` invocation error.
pub fn prepare_mir_vectors(
    base_id: &str,
    vec_path: &Path,
    use_rustc_oracle: bool,
) -> Result<Vec<PreparedVector>, LangError> {
    let raw = fs::read_to_string(vec_path).map_err(|e| LangError::Io {
        context: vec_path.display().to_string(),
        detail: e.to_string(),
    })?;
    let vf: MirVectorFile = if vec_path
        .extension()
        .is_some_and(|ext| ext.eq_ignore_ascii_case("rs"))
    {
        let functions = extract_mir_from_rust_src(&raw).map_err(|detail| LangError::Backend {
            backend: "mir-driver",
            detail: format!("{}: {detail}", vec_path.display()),
        })?;
        MirVectorFile {
            rust_src: Some(raw),
            expect: None,
            functions,
        }
    } else {
        serde_json::from_str(&raw).map_err(|e| LangError::Backend {
            backend: "mir-driver",
            detail: format!("{}: {e}", vec_path.display()),
        })?
    };

    let oracle_outcome = if use_rustc_oracle
        && let Some(ref rust_src) = vf.rust_src
    {
        Some(run_rustc_oracle(rust_src).map_err(|detail| LangError::Backend {
            backend: "rustc-oracle",
            detail,
        })?)
    } else {
        vf.expect.clone()
    };

    let tname = format!("mir_vec_{}", base_id.replace(['-', '.', '/'], "_"));
    let mut s = String::new();
    let _ = writeln!(s, "test {tname} {{");
    let mut fn_map = "Map::empty()".to_owned();
    let mut entry_var = "fn_0".to_owned();
    for f in &vf.functions {
        let mut block_exprs = Vec::new();
        for b in &f.blocks {
            let stmts: Vec<String> = b
                .statements
                .iter()
                .map(|st| match st {
                    MirStmtJson::Assign { local, projections, rvalue } => format!(
                        "new Statement {{ kind: StatementKind::Assign {{ place: {}, rvalue: {} }}, span: 1 }}",
                        emit_place(*local, projections),
                        emit_rvalue(rvalue)
                    ),
                    MirStmtJson::Nop => "new Statement { kind: StatementKind::Nop, span: 1 }".to_owned(),
                })
                .collect();
            block_exprs.push(format!(
                "new BasicBlock {{ statements: [{}], terminator: {} }}",
                stmts.join(", "),
                emit_term(&b.terminator)
            ));
        }
        let decls: Vec<&str> = (0..f.local_count).map(|_| "local_decl_mut(1)").collect();
        let var = format!("fn_{}", f.fn_id);
        if f.fn_id == 0 {
            entry_var.clone_from(&var);
        }
        let _ = writeln!(
            s,
            "    let {var} = new MirBody {{ fn_id: {}, arg_count: {}, local_decls: [{}], blocks: [{}] }};",
            f.fn_id,
            f.arg_count,
            decls.join(", "),
            block_exprs.join(", ")
        );
        fn_map = format!("Map::insert({fn_map}, {}, {var})", f.fn_id);
    }
    let _ = writeln!(s, "    let program = new MirProgram {{ functions: {fn_map}, static_allocs: Map::empty() }};");
    let _ = writeln!(
        s,
        "    let tr = Mir::run({{ program: program, phase: MirPhase::EnterBlock(0), current_span: 0, current_fn: 0, current_blocks: {entry_var}.blocks, locals: build_frame_locals({entry_var}.local_decls, [], 0), frames: [], heap: Map::empty(), next_alloc: 1 }});"
    );
    s.push_str("    tr.last.tapes.phase\n}\n");

    Ok(vec![PreparedVector {
        id: base_id.to_owned(),
        kayo_test_src: s,
        test_name: tname,
        oracle_outcome,
        oracle_phase: None,
        pinned_expect: None,
        projection: VectorProjection::Driver("mir"),
    }])
}

/// Project `CanonicalOutcome` of `Mir::run`'s final `MirPhase` into `"ok:<int>"` or `"panic"`.
#[must_use]
pub fn project_mir_outcome(out: &CanonicalOutcome) -> String {
    let CanonicalOutcome::Finished { value } = out else {
        return format!("{out:?}");
    };
    if value.contains("MirPhase::Aborted(")
        || value.contains("MirPhase::Unwinding(")
        || value.contains("TerminatorKind::Resume")
    {
        return "panic".to_owned();
    }
    // `ctor(MirPhase::Returned(ctor_struct(Value::Integer{bits: int(...), signed: bool(...), value: int(<N>)})))`
    if let Some(pos) = value.find("value: int(") {
        let rest = &value[pos + "value: int(".len()..];
        if let Some(end) = rest.find(')') {
            return format!("ok:{}", &rest[..end]);
        }
    }
    value.clone()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn switch(s: &str) -> Result<Option<MirTermJson>, String> {
        try_parse_mir_term(s, &BTreeMap::new())
    }

    #[test]
    fn switch_int_arms_parse_as_u128() {
        let max = u128::MAX;
        let term = switch(&format!(
            "switchInt(move _2) -> [0: bb1, {max}: bb2, otherwise: bb3]"
        ))
        .expect("parses")
        .expect("is a terminator");
        match term {
            MirTermJson::SwitchInt {
                branches,
                otherwise,
                ..
            } => {
                assert_eq!(branches, vec![(0, 1), (max, 2)]);
                assert_eq!(otherwise, 3);
            }
            other => panic!("expected switchInt, got {other:?}"),
        }
    }

    #[test]
    fn switch_int_fails_closed_on_malformed_arms() {
        for bad in [
            "switchInt(move _2) -> [-1: bb1, otherwise: bb2]",
            "switchInt(move _2) -> [x: bb1, otherwise: bb2]",
            "switchInt(move _2) -> [340282366920938463463374607431768211456: bb1, otherwise: bb2]",
            "switchInt(move _2) -> [0 bb1, otherwise: bb2]",
            "switchInt(move _2) -> [0: bb1]",
            "switchInt(move _2) -> [0: bb1, otherwise: bb2, otherwise: bb3]",
            "switchInt(move _2) -> [0: bb1, otherwise: bb2",
        ] {
            assert!(switch(bad).is_err(), "must refuse `{bad}`");
        }
    }
}
