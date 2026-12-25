#![forbid(unsafe_code)]
//! Rust / Stable-MIR vector driver & live `rustc` reference oracle adapter for `mir.kayo`.
//!
//! Reads a JSON MIR vector (`{ "rust_src": "...", "mir": { ... } }` or standalone `.json` with
//! functions/blocks/statements/terminators):
//! - When `use_rustc_oracle == true` and `rust_src` is present, compiles `rust_src` live with
//!   `rustc --edition 2021`, executes the native binary, and captures its exact return value or
//!   panic outcome as the ground-truth reference oracle!
//! - Lowers the Stable-MIR CFG into `mir.kayo` `MirProgram` + `Mir::run({ ... })`!

use super::wasm_component::emit_kayo_str;
use super::{from_json, to_json, unknown_action};
use kayo_lang_core::lang::span::LangError;
use kayo_lang_flow::lang::core_eval::NormativeLimits;
use kayo_lang_flow::lang::flow::{PreparedVector, VectorProjection};
use kayo_lang_verify::lang::adapter_proto::{
    ActionPayload, StepAdapter, StepEffect, StepOutcome,
};
use kayo_lang_verify::lang::compare::CanonicalOutcome;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use syn::buffer::{Cursor, TokenBuffer};

/// Largest `local_count` accepted for one MIR body.
const MAX_MIR_LOCALS: usize = 1 << 16;

/// Prefix of the single line the `rustc` oracle wrapper prints to report its outcome.
const ORACLE_TAG: &str = "KAYO-ORACLE ";

/// `UnOp` variants of `semantics/mir/body.kayo`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
enum MirUnOp {
    Not,
    Neg,
    PtrMetadata,
}

impl MirUnOp {
    const ALL: [(Self, &'static str); 3] = [
        (Self::Not, "Not"),
        (Self::Neg, "Neg"),
        (Self::PtrMetadata, "PtrMetadata"),
    ];

    fn name(self) -> &'static str {
        Self::ALL.iter().find(|(op, _)| *op == self).map_or("", |(_, n)| n)
    }

    fn from_name(s: &str) -> Option<Self> {
        Self::ALL.iter().find(|(_, n)| *n == s).map(|(op, _)| *op)
    }
}

/// `BinOp` variants of `semantics/mir/body.kayo`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
enum MirBinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    BitXor,
    BitAnd,
    BitOr,
    Shl,
    Shr,
    Eq,
    Lt,
    Le,
    Ne,
    Ge,
    Gt,
    Cmp,
    AddUnchecked,
    SubUnchecked,
    MulUnchecked,
    ShlUnchecked,
    ShrUnchecked,
    Offset,
}

impl MirBinOp {
    const ALL: [(Self, &'static str); 23] = [
        (Self::Add, "Add"),
        (Self::Sub, "Sub"),
        (Self::Mul, "Mul"),
        (Self::Div, "Div"),
        (Self::Rem, "Rem"),
        (Self::BitXor, "BitXor"),
        (Self::BitAnd, "BitAnd"),
        (Self::BitOr, "BitOr"),
        (Self::Shl, "Shl"),
        (Self::Shr, "Shr"),
        (Self::Eq, "Eq"),
        (Self::Lt, "Lt"),
        (Self::Le, "Le"),
        (Self::Ne, "Ne"),
        (Self::Ge, "Ge"),
        (Self::Gt, "Gt"),
        (Self::Cmp, "Cmp"),
        (Self::AddUnchecked, "AddUnchecked"),
        (Self::SubUnchecked, "SubUnchecked"),
        (Self::MulUnchecked, "MulUnchecked"),
        (Self::ShlUnchecked, "ShlUnchecked"),
        (Self::ShrUnchecked, "ShrUnchecked"),
        (Self::Offset, "Offset"),
    ];

    fn name(self) -> &'static str {
        Self::ALL.iter().find(|(op, _)| *op == self).map_or("", |(_, n)| n)
    }

    fn from_name(s: &str) -> Option<Self> {
        Self::ALL.iter().find(|(_, n)| *n == s).map(|(op, _)| *op)
    }
}

/// `AggregateKind` variants of `semantics/mir/body.kayo`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
enum MirAggKind {
    Tuple,
    Array,
    Adt { variant: u32 },
    UnsafeCell,
}

impl MirAggKind {
    fn emit(self) -> String {
        match self {
            Self::Tuple => "AggregateKind::Tuple".to_owned(),
            Self::Array => "AggregateKind::Array".to_owned(),
            Self::Adt { variant } => format!("AggregateKind::Adt {{ variant: {variant} }}"),
            Self::UnsafeCell => "AggregateKind::UnsafeCell".to_owned(),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct MirVectorFile {
    /// Optional real Rust source defining `fn entry() -> i64` executed live by `rustc` as oracle.
    #[serde(default)]
    rust_src: Option<String>,
    /// Expected result when `rustc` does not judge the vector: `"ok:42"`, `"panic:<kind>"`,
    /// `"abort:<MirError variant>"`, or `"panic"` for a run that aborts with an unstated error.
    #[serde(default)]
    expect: Option<String>,
    /// Stable-MIR bodies (entry function is `fn_id == 0`).
    functions: Vec<MirFnJson>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct MirFnJson {
    fn_id: u32,
    arg_count: u32,
    local_count: usize,
    blocks: Vec<MirBlockJson>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct MirBlockJson {
    #[serde(default)]
    statements: Vec<MirStmtJson>,
    terminator: MirTermJson,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum MirStmtJson {
    Assign {
        local: u32,
        #[serde(default)]
        projections: Vec<MirProjJson>,
        rvalue: MirRvalueJson,
    },
    Nop {},
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum MirProjJson {
    Downcast { variant: u32 },
    Deref {},
    Field { index: u32 },
    Index { local: u32 },
    ConstantIndex { offset: u64, from_end: bool },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum MirRvalueJson {
    Use {
        operand: MirOpJson,
    },
    UnaryOp {
        op: MirUnOp,
        operand: MirOpJson,
    },
    BinaryOp {
        op: MirBinOp,
        lhs: MirOpJson,
        rhs: MirOpJson,
    },
    CheckedBinaryOp {
        op: MirBinOp,
        lhs: MirOpJson,
        rhs: MirOpJson,
    },
    Ref {
        mutable: bool,
        local: u32,
        #[serde(default)]
        projections: Vec<MirProjJson>,
    },
    CastInt {
        dst_bits: u16,
        dst_signed: bool,
        operand: MirOpJson,
    },
    Discriminant {
        local: u32,
        #[serde(default)]
        projections: Vec<MirProjJson>,
    },
    Aggregate {
        agg: MirAggKind,
        operands: Vec<MirOpJson>,
    },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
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

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum MirTermJson {
    Goto {
        target: u32,
    },
    SwitchInt {
        discr: MirOpJson,
        #[serde(with = "switch_branches")]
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
    Return {},
    Resume {},
    Unreachable {},
}

/// JSON form of `switch_int` branches: a value above `u64::MAX` is a decimal string, because
/// internally tagged enums cannot hold a `u128`.
mod switch_branches {
    use serde::{Deserialize, Deserializer, Serialize, Serializer, de::Error as _};

    #[derive(Serialize, Deserialize)]
    #[serde(untagged)]
    enum Discr {
        Number(u64),
        Decimal(String),
    }

    pub(super) fn serialize<S: Serializer>(
        branches: &[(u128, u32)],
        serializer: S,
    ) -> Result<S::Ok, S::Error> {
        serializer.collect_seq(branches.iter().map(|&(value, block)| {
            let discr = u64::try_from(value)
                .map_or_else(|_| Discr::Decimal(value.to_string()), Discr::Number);
            (discr, block)
        }))
    }

    pub(super) fn deserialize<'de, D: Deserializer<'de>>(
        deserializer: D,
    ) -> Result<Vec<(u128, u32)>, D::Error> {
        Vec::<(Discr, u32)>::deserialize(deserializer)?
            .into_iter()
            .map(|(discr, block)| {
                let value = match discr {
                    Discr::Number(n) => n.into(),
                    Discr::Decimal(text) => text.parse().map_err(D::Error::custom)?,
                };
                Ok((value, block))
            })
            .collect()
    }
}

fn emit_proj(p: &MirProjJson) -> String {
    match p {
        MirProjJson::Downcast { variant } => format!("ProjectionElem::Downcast({variant})"),
        MirProjJson::Deref {} => "ProjectionElem::Deref".to_owned(),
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
            "Rvalue::UnaryOp {{ op: UnOp::{}, operand: {} }}",
            op.name(),
            emit_op(operand)
        ),
        MirRvalueJson::BinaryOp { op, lhs, rhs } => format!(
            "Rvalue::BinaryOp {{ op: BinOp::{}, lhs: {}, rhs: {} }}",
            op.name(),
            emit_op(lhs),
            emit_op(rhs)
        ),
        MirRvalueJson::CheckedBinaryOp { op, lhs, rhs } => format!(
            "Rvalue::CheckedBinaryOp {{ op: BinOp::{}, lhs: {}, rhs: {} }}",
            op.name(),
            emit_op(lhs),
            emit_op(rhs)
        ),
        MirRvalueJson::Ref {
            mutable,
            local,
            projections,
        } => {
            let m = if *mutable { "Mutability::Mut" } else { "Mutability::Not" };
            format!(
                "Rvalue::Ref {{ mutability: {m}, place: {} }}",
                emit_place(*local, projections)
            )
        }
        MirRvalueJson::CastInt { dst_bits, dst_signed, operand } => format!(
            "Rvalue::Cast {{ kind: CastKind::IntToInt {{ dst_bits: {dst_bits}, dst_signed: {dst_signed} }}, operand: {} }}",
            emit_op(operand)
        ),
        MirRvalueJson::Discriminant { local, projections } => {
            format!("Rvalue::Discriminant({})", emit_place(*local, projections))
        }
        MirRvalueJson::Aggregate { agg, operands } => {
            let ops: Vec<String> = operands.iter().map(emit_op).collect();
            format!(
                "Rvalue::Aggregate {{ kind: {}, operands: [{}] }}",
                agg.emit(),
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
            "TerminatorKind::Assert {{ cond: {}, expected: {expected}, msg: {}, target: {target}, unwind: {} }}",
            emit_op(cond),
            emit_kayo_str(msg),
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
        MirTermJson::Return {} => "TerminatorKind::Return".to_owned(),
        MirTermJson::Resume {} => "TerminatorKind::Resume".to_owned(),
        MirTermJson::Unreachable {} => "TerminatorKind::Unreachable".to_owned(),
    };
    format!("new Terminator {{ kind: {kind}, span: 1 }}")
}

/// Creates a private (`0700`, unpredictable name) scratch directory; it is removed when the
/// returned guard drops, so callers keep it alive until every child process has finished.
fn scratch_dir() -> Result<tempfile::TempDir, String> {
    tempfile::Builder::new()
        .prefix("kayo-mir-")
        .tempdir()
        .map_err(|e| format!("create rustc scratch dir: {e}"))
}

/// Reads the oracle outcome from the wrapper's tagged output: exactly one
/// `KAYO-ORACLE ok:<int>` or `KAYO-ORACLE panic:<message>` line and a successful exit. Anything
/// else, including aborts and signals that never reach the tag, is an error rather than a panic.
/// The message is reduced to its [`panic_kind`].
fn parse_oracle_output(success: bool, status: &str, stdout: &str) -> Result<String, String> {
    let tagged: Vec<&str> = stdout
        .lines()
        .filter_map(|line| line.trim_end().strip_prefix(ORACLE_TAG))
        .collect();
    let outcome = match tagged.as_slice() {
        [one] if success => *one,
        _ => {
            return Err(format!(
                "rustc oracle binary ended without exactly one tagged outcome \
                 (status {status}, {} tagged lines)",
                tagged.len()
            ));
        }
    };
    if let Some(message) = outcome.strip_prefix("panic:") {
        return Ok(format!("panic:{}", panic_kind(message)));
    }
    match outcome.strip_prefix("ok:") {
        Some(v) if v.parse::<i128>().is_ok() => Ok(outcome.to_owned()),
        _ => Err(format!("rustc oracle reported malformed outcome `{outcome}`")),
    }
}

/// The kind of a Rust panic. `rustc` words the compile-time assertion and the runtime message of
/// one check differently, so the kinds are compared rather than the messages. A user panic whose
/// text equals a `rustc` message has the kind of that message.
fn panic_kind(message: &str) -> &'static str {
    match message {
        "attempt to compute `{} + {}`, which would overflow"
        | "attempt to compute `{} - {}`, which would overflow"
        | "attempt to compute `{} * {}`, which would overflow"
        | "attempt to compute `{} / {}`, which would overflow"
        | "attempt to compute the remainder of `{} % {}`, which would overflow"
        | "attempt to negate `{}`, which would overflow"
        | "attempt to shift left by `{}`, which would overflow"
        | "attempt to shift right by `{}`, which would overflow"
        | "attempt to add with overflow"
        | "attempt to subtract with overflow"
        | "attempt to multiply with overflow"
        | "attempt to divide with overflow"
        | "attempt to calculate the remainder with overflow"
        | "attempt to negate with overflow"
        | "attempt to shift left with overflow"
        | "attempt to shift right with overflow" => "overflow",
        "attempt to divide `{}` by zero"
        | "attempt to calculate the remainder of `{}` with a divisor of zero"
        | "attempt to divide by zero"
        | "attempt to calculate the remainder with a divisor of zero" => "division-by-zero",
        "index out of bounds: the length is {} but the index is {}" => "index-out-of-bounds",
        _ if is_runtime_index_message(message) => "index-out-of-bounds",
        _ => "explicit",
    }
}

fn is_decimal(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())
}

fn is_runtime_index_message(message: &str) -> bool {
    message
        .strip_prefix("index out of bounds: the len is ")
        .and_then(|rest| rest.split_once(" but the index is "))
        .is_some_and(|(len, index)| is_decimal(len) && is_decimal(index))
}

fn run_rustc_oracle(rust_src: &str) -> Result<String, String> {
    let dir = scratch_dir()?;
    let src_path = dir.path().join("oracle.rs");
    let bin_path = dir.path().join("oracle_bin");
    let wrapped = format!(
        "{rust_src}\nfn main() {{\n    match std::panic::catch_unwind(entry) {{\n        Ok(v) => println!(\"{ORACLE_TAG}ok:{{v}}\"),\n        Err(e) => println!(\"{ORACLE_TAG}panic:{{}}\", e.downcast_ref::<String>().map(String::as_str).or(e.downcast_ref::<&str>().copied()).unwrap_or_default().escape_debug()),\n    }}\n}}\n"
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
        return Err(format!("rustc oracle compile failed: {}", build.stderr_lossy()));
    }
    let run = kayo_process::run(
        &kayo_process::ProcessSpec::new(&bin_path).timeout(std::time::Duration::from_secs(30)),
    )
    .map_err(|e| format!("run rustc oracle bin: {e}"))?;
    let outcome = parse_oracle_output(run.success(), &run.status.to_string(), &run.stdout_lossy());
    drop(dir);
    outcome
}

fn extract_mir_from_rust_src(rust_src: &str) -> Result<Vec<MirFnJson>, String> {
    let dir = scratch_dir()?;
    let src_path = dir.path().join("spec.rs");
    let mir_path = dir.path().join("spec.mir");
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
        return Err(format!("rustc --emit=mir failed: {}", build.stderr_lossy()));
    }
    let mir_text = fs::read_to_string(&mir_path).map_err(|e| e.to_string())?;
    drop(dir);
    parse_rustc_mir_dump(&mir_text, &Adts::from_rust_src(rust_src)?)
}

/// Module-level enums and structs of the extracted source. MIR text names a variant, while
/// `mir.kayo` identifies it by index.
#[derive(Debug, Clone, Default)]
struct Adts {
    enums: BTreeMap<String, Vec<String>>,
    structs: BTreeSet<String>,
    /// Types that `rustc` declares for the locals of the current body.
    locals: BTreeMap<u32, String>,
}

/// Whether `Name(..)` in MIR text can be an operator application.
fn is_operator_name(name: &str) -> bool {
    MirBinOp::from_name(name).is_some()
        || MirUnOp::from_name(name).is_some()
        || matches!(name, "AddWithOverflow" | "SubWithOverflow" | "MulWithOverflow")
}

fn refuse_cfg<'a>(
    name: &syn::Ident,
    attrs: impl IntoIterator<Item = &'a syn::Attribute>,
) -> Result<(), String> {
    if attrs
        .into_iter()
        .any(|a| a.path().is_ident("cfg") || a.path().is_ident("cfg_attr"))
    {
        return Err(format!("`{name}` depends on a `cfg` predicate"));
    }
    Ok(())
}

/// Counts the `struct` and `enum` keywords in `tokens`, including macro definitions and arguments.
/// Source that another file provides is an error.
fn count_adt_keywords(mut tokens: Cursor<'_>) -> Result<usize, String> {
    let mut count = 0;
    while !tokens.eof() {
        tokens = if let Some((inside, _, _, rest)) = tokens.any_group() {
            count += count_adt_keywords(inside)?;
            rest
        } else if let Some((ident, rest)) = tokens.ident() {
            match ident.to_string().as_str() {
                "struct" | "enum" => count += 1,
                "include" => return Err("`include` is not supported".to_owned()),
                "mod" if rest.ident().and_then(|(_, body)| body.any_group()).is_none() => {
                    return Err("a `mod` without an inline body is not supported".to_owned());
                }
                _ => {}
            }
            rest
        } else if let Some((_, rest)) = tokens.token_tree() {
            rest
        } else {
            return Err("unreadable Rust token".to_owned());
        };
    }
    Ok(count)
}

impl Adts {
    /// `Rvalue::Discriminant` yields the variant index, so an enum that declares its own
    /// discriminants or representation is an error. So is every declaration that the table cannot
    /// hold, because MIR text does not say which declaration a short name denotes.
    fn from_rust_src(rust_src: &str) -> Result<Self, String> {
        let file = syn::parse_file(rust_src).map_err(|e| format!("parse Rust source: {e}"))?;
        let tokens = rust_src
            .parse()
            .map(TokenBuffer::new2)
            .map_err(|e| format!("tokenize Rust source: {e}"))?;
        let declared = count_adt_keywords(tokens.begin())?;
        let mut adts = Self::default();
        let mut visible = 0_usize;
        for item in file.items {
            match item {
                syn::Item::Enum(e) => {
                    visible += 1;
                    refuse_cfg(&e.ident, e.attrs.iter().chain(e.variants.iter().flat_map(|v| &v.attrs)))?;
                    if e.attrs.iter().any(|a| a.path().is_ident("repr"))
                        || e.variants.iter().any(|v| v.discriminant.is_some())
                    {
                        return Err(format!("enum `{}` declares its discriminants", e.ident));
                    }
                    let variants = e.variants.iter().map(|v| v.ident.to_string()).collect();
                    adts.enums.insert(e.ident.to_string(), variants);
                }
                syn::Item::Struct(s) => {
                    visible += 1;
                    refuse_cfg(&s.ident, &s.attrs)?;
                    let name = s.ident.to_string();
                    if is_operator_name(&name) {
                        return Err(format!("struct `{name}` has the name of a MIR operator"));
                    }
                    adts.structs.insert(name);
                }
                _ => {}
            }
        }
        if declared != visible {
            return Err(format!(
                "{declared} struct and enum declarations, but only {visible} at the top level"
            ));
        }
        Ok(adts)
    }

    fn index_in(variants: &[String], variant: &str) -> Option<u32> {
        variants
            .iter()
            .position(|v| v == variant)
            .and_then(|i| u32::try_from(i).ok())
    }

    /// Index of the variant in a `(place as Variant)` downcast, which omits the enum.
    fn downcast(&self, variant: &str) -> Result<u32, String> {
        let mut found = self
            .enums
            .values()
            .filter_map(|variants| Self::index_in(variants, variant));
        match (found.next(), found.next()) {
            (Some(index), None) => Ok(index),
            (None, _) => Err(format!("unknown enum variant `{variant}`")),
            (Some(_), Some(_)) => Err(format!("enum variant `{variant}` is ambiguous")),
        }
    }

    /// Declared type of a local, a dereference, or an index of these.
    fn place_type(&self, place: &str) -> Option<&str> {
        let place = place.trim();
        if let Some(local) = place.strip_prefix('_').and_then(|n| n.parse().ok()) {
            return self.locals.get(&local).map(String::as_str);
        }
        if let Some(inner) = place.strip_prefix("(*").and_then(|p| p.strip_suffix(')')) {
            let ty = self.place_type(inner)?;
            return ty.strip_prefix("&mut ").or_else(|| ty.strip_prefix('&'));
        }
        let (base, _) = place.strip_suffix(']')?.rsplit_once('[')?;
        let element = self.place_type(base)?.strip_prefix('[')?.strip_suffix(']')?;
        Some(element.rsplit_once("; ").map_or(element, |(ty, _)| ty))
    }

    /// Index of the variant in the downcast `(place as Variant)`, whose place must have an enum of
    /// this table as its declared type.
    fn downcast_place(&self, place: &str, variant: &str) -> Result<u32, String> {
        let index = self.downcast(variant)?;
        let ty = self
            .place_type(place)
            .ok_or_else(|| format!("unknown type of `{place}` in a downcast to `{variant}`"))?;
        let name = ty.split_once('<').map_or(ty, |(head, _)| head);
        if self.enums.get(name).is_some_and(|variants| variants.iter().any(|v| v == variant)) {
            Ok(index)
        } else {
            Err(format!("`{ty}` is not a declared enum with the variant `{variant}`"))
        }
    }

    /// Aggregate variant built by the constructor path `Struct` or `Enum::Variant`.
    fn constructor(&self, path: &str) -> Option<u32> {
        if self.structs.contains(path) {
            return Some(0);
        }
        let (name, variant) = path.rsplit_once("::")?;
        Self::index_in(self.enums.get(name)?, variant)
    }
}

/// Splits an ADT aggregate `Path`, `Path(op, ..)`, or `Path { field: op, .. }` into its path
/// and operands. `rustc` prints fields in declaration order.
fn split_adt_aggregate(s: &str) -> Result<(&str, Vec<String>), String> {
    if let Some((path, rest)) = s.split_once(" { ")
        && let Some(body) = rest.strip_suffix(" }")
    {
        let operands = split_top_level_args(body)
            .iter()
            .map(|field| {
                field
                    .split_once(": ")
                    .map(|(_, op)| op.to_owned())
                    .ok_or_else(|| format!("malformed aggregate field `{field}`"))
            })
            .collect::<Result<_, _>>()?;
        return Ok((path, operands));
    }
    if let Some((path, rest)) = s.split_once('(')
        && let Some(body) = rest.strip_suffix(')')
    {
        return Ok((path, split_top_level_args(body)));
    }
    Ok((s, Vec::new()))
}

/// Returns the text between the `(` at byte `open` and its matching `)`.
fn balanced_parens(s: &str, open: usize) -> Option<&str> {
    let mut depth = 0_usize;
    for (i, ch) in s[open..].char_indices() {
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(&s[open + 1..open + i]);
                }
            }
            _ => {}
        }
    }
    None
}

fn parse_rustc_mir_dump(text: &str, adts: &Adts) -> Result<Vec<MirFnJson>, String> {
    // Pass 1: split top-level `fn <name>(...) -> ... { ... }` bodies and assign `fn_id`s (`entry` = 0).
    let mut raw_fns: Vec<(String, Vec<String>, Vec<String>)> = Vec::new();
    let lines: Vec<&str> = text.lines().collect();
    let mut i = 0;
    let mut for_ctfe = false;
    while i < lines.len() {
        let trimmed = lines[i].trim();
        if trimmed == "// MIR FOR CTFE" {
            for_ctfe = true;
            i += 1;
        } else if let Some(rest) = trimmed.strip_prefix("fn ")
            && let Some(paren) = rest.find('(')
            && trimmed.ends_with('{')
        {
            let name = rest[..paren].trim().to_owned();
            let params_str = balanced_parens(rest, paren)
                .ok_or_else(|| format!("unbalanced parameter list in `{trimmed}`"))?;
            if is_operator_name(name.rsplit("::").next().unwrap_or(&name)) {
                return Err(format!("function `{name}` has the name of a MIR operator"));
            }
            let params = split_top_level_args(params_str);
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
            if !std::mem::take(&mut for_ctfe) {
                raw_fns.push((name, params, body_lines));
            }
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
    for (name, params, body_lines) in raw_fns {
        let fn_id = fn_ids[&name];
        let mut adts = adts.clone();
        let mut arg_count = 0_u32;
        for param in &params {
            arg_count += 1;
            let ty = param
                .strip_prefix(&format!("_{arg_count}: "))
                .ok_or_else(|| format!("unsupported parameter `{param}` of `{name}`"))?;
            adts.locals.insert(arg_count, ty.to_owned());
        }
        out.push(parse_rustc_mir_fn(fn_id, arg_count, &body_lines, &fn_ids, &adts)?);
    }
    Ok(out)
}

fn parse_rustc_mir_fn(
    fn_id: u32,
    arg_count: u32,
    lines: &[String],
    fn_ids: &BTreeMap<String, u32>,
    adts: &Adts,
) -> Result<MirFnJson, String> {
    let mut adts = adts.clone();
    let mut max_local = arg_count as usize;
    let mut blocks_map: BTreeMap<usize, MirBlockJson> = BTreeMap::new();
    let mut i = 0;

    while i < lines.len() {
        let t = lines[i].trim();
        if let Some(rest) = t.strip_prefix("let mut _").or_else(|| t.strip_prefix("let _"))
            && let Some(colon) = rest.find(':')
            && let Ok(idx) = rest[..colon].trim().parse::<u32>()
        {
            max_local = max_local.max(idx as usize);
            if let Some(ty) = rest[colon + 1..].strip_suffix(';') {
                adts.locals.insert(idx, ty.trim().to_owned());
            }
            i += 1;
            continue;
        }
        if let Some(rest) = t.strip_prefix("bb")
            && let Some(colon) = rest.find(':')
            && let Ok(bb_idx) = rest[..colon]
                .trim()
                .trim_end_matches("(cleanup)")
                .trim()
                .parse::<usize>()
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
                if term.is_some() {
                    return Err(format!("bb{bb_idx}: `{stmt_str}` follows the terminator"));
                }
                if let Some(parsed_term) = try_parse_mir_term(stmt_str, fn_ids, &adts)? {
                    term = Some(parsed_term);
                } else {
                    stmts.push(parse_mir_stmt(stmt_str, &mut max_local, &adts)?);
                }
                i += 1;
            }
            let terminator = term.ok_or_else(|| format!("bb{bb_idx} has no terminator"))?;
            if blocks_map
                .insert(
                    bb_idx,
                    MirBlockJson {
                        statements: stmts,
                        terminator,
                    },
                )
                .is_some()
            {
                return Err(format!("duplicate basic block bb{bb_idx}"));
            }
            continue;
        }
        i += 1;
    }

    let blocks: Vec<MirBlockJson> = blocks_map
        .into_iter()
        .enumerate()
        .map(|(expected, (idx, block))| {
            if idx == expected {
                Ok(block)
            } else {
                Err(format!("basic block bb{expected} is missing"))
            }
        })
        .collect::<Result<_, _>>()?;
    if blocks.is_empty() {
        return Err("MIR body has no basic blocks".to_owned());
    }

    Ok(MirFnJson {
        fn_id,
        arg_count,
        local_count: max_local
            .checked_add(1)
            .ok_or_else(|| "local index overflows".to_owned())?,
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

/// Parses the targets `[<label>: bbN, U]`, where `U` is `unwind continue` or `unwind: bbM`, into
/// `N` and the cleanup block `M`.
fn parse_targets(s: &str, label: &str) -> Result<(u32, Option<u32>), String> {
    let err = || format!("unsupported targets `{s}`, expected `[{label}: bbN, unwind ..]`");
    let (target, unwind) = s
        .strip_prefix('[')
        .and_then(|rest| rest.strip_suffix(']'))
        .and_then(|rest| rest.split_once(", "))
        .ok_or_else(err)?;
    let target = target
        .strip_prefix(label)
        .and_then(|rest| rest.strip_prefix(": "))
        .ok_or_else(err)?;
    let cleanup = if unwind == "unwind continue" {
        None
    } else {
        Some(parse_bb_num(unwind.strip_prefix("unwind: ").ok_or_else(err)?)?)
    };
    Ok((parse_bb_num(target)?, cleanup))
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
    adts: &Adts,
) -> Result<Option<MirTermJson>, String> {
    if s == "return" {
        return Ok(Some(MirTermJson::Return {}));
    }
    if s == "resume" {
        return Ok(Some(MirTermJson::Resume {}));
    }
    if s == "unreachable" {
        return Ok(Some(MirTermJson::Unreachable {}));
    }
    if let Some(rest) = s.strip_prefix("goto -> ") {
        return Ok(Some(MirTermJson::Goto {
            target: parse_bb_num(rest)?,
        }));
    }
    if let Some(rest) = s.strip_prefix("switchInt(")
        && let Some((discr_str, arrow_rest)) = rest.split_once(") -> [")
    {
        let discr = parse_mir_operand(discr_str, adts)?;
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
        && let Some((args_str, tail)) = rest.rsplit_once(") -> ")
    {
        let args = split_top_level_args(args_str);
        let cond_raw = args.first().map_or("", String::as_str).trim();
        let (expected, cond_expr) = if let Some(inner) = cond_raw.strip_prefix('!') {
            (false, inner.trim())
        } else {
            (true, cond_raw)
        };
        let cond = parse_mir_operand(cond_expr, adts)?;
        let msg = args
            .get(1)
            .and_then(|m| m.strip_prefix('"')?.strip_suffix('"'))
            .ok_or_else(|| format!("assert without a message in `{s}`"))?
            .to_owned();
        let (target, cleanup) = parse_targets(tail, "success")?;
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
        && let Some((call_part, tail)) = rhs.rsplit_once(" -> ")
        && let Some(paren) = call_part.find('(')
        && call_part.ends_with(')')
        && (tail.starts_with('[') || tail.starts_with("unwind ") || parse_bb_num(tail).is_ok())
    {
        if !tail.starts_with('[') {
            return Err(format!("unsupported call `{call_part}` with the target `{tail}`"));
        }
        let callee_name = call_part[..paren].trim();
        let &fn_id = fn_ids
            .get(callee_name)
            .ok_or_else(|| format!("unknown callee `{callee_name}` in `{s}`"))?;
        let (dest, projections) = parse_mir_place(lhs.trim(), adts)?;
        if !projections.is_empty() {
            return Err(format!("unsupported projected call destination in `{s}`"));
        }
        let args = split_top_level_args(&call_part[paren + 1..call_part.len() - 1])
            .iter()
            .map(|a| parse_mir_operand(a, adts))
            .collect::<Result<_, _>>()?;
        let (target, cleanup) = parse_targets(tail, "return")?;
        return Ok(Some(MirTermJson::Call {
            fn_id,
            args,
            dest,
            target,
            cleanup,
        }));
    }
    Ok(None)
}

/// Statements without runtime effect in the integer MIR subset.
const NOP_STATEMENT_PREFIXES: &[&str] = &[
    "StorageLive(",
    "StorageDead(",
    "PlaceMention(",
    "FakeRead(",
    "AscribeUserType(",
    "Coverage::",
    "ConstEvalCounter",
];

/// Parses a non-terminator statement; anything outside the supported subset is an error
/// rather than being dropped.
fn parse_mir_stmt(s: &str, max_local: &mut usize, adts: &Adts) -> Result<MirStmtJson, String> {
    if s == "nop" || NOP_STATEMENT_PREFIXES.iter().any(|p| s.starts_with(p)) {
        return Ok(MirStmtJson::Nop {});
    }
    let Some((lhs, rhs)) = s.split_once(" = ") else {
        return Err(format!("unsupported rustc MIR statement `{s}`"));
    };
    let (local, projections) = parse_mir_place(lhs.trim(), adts)?;
    *max_local = (*max_local).max(local as usize);
    let rvalue = parse_mir_rvalue(rhs.trim(), adts)?;
    Ok(MirStmtJson::Assign {
        local,
        projections,
        rvalue,
    })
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

fn parse_mir_rvalue(s: &str, adts: &Adts) -> Result<MirRvalueJson, String> {
    let s = s.trim();
    if let Some(inner) = s.strip_prefix("discriminant(").and_then(|r| r.strip_suffix(')')) {
        let (local, projections) = parse_mir_place(inner, adts)?;
        return Ok(MirRvalueJson::Discriminant { local, projections });
    }
    let (path, fields) = split_adt_aggregate(s)?;
    if let Some(variant) = adts.constructor(path) {
        let operands = fields
            .iter()
            .map(|op| parse_mir_operand(op, adts))
            .collect::<Result<_, _>>()?;
        return Ok(MirRvalueJson::Aggregate {
            agg: MirAggKind::Adt { variant },
            operands,
        });
    }
    if let Some((mutable, rest)) = s
        .strip_prefix("&mut ")
        .map(|r| (true, r))
        .or_else(|| s.strip_prefix('&').map(|r| (false, r)))
    {
        let (local, projections) = parse_mir_place(rest.trim(), adts)?;
        return Ok(MirRvalueJson::Ref {
            mutable,
            local,
            projections,
        });
    }
    // Cast: `<op> as u8 (IntToInt)`
    if let Some((op_part, rest)) = s.rsplit_once(" as ") {
        let dst_ty = rest.split_whitespace().next().unwrap_or("");
        if let Some((dst_bits, dst_signed)) = parse_int_type_spec(dst_ty) {
            return Ok(MirRvalueJson::CastInt {
                dst_bits,
                dst_signed,
                operand: parse_mir_operand(op_part.trim(), adts)?,
            });
        }
    }
    // Array aggregate: `[op1, op2, ...]`
    if s.starts_with('[') && s.ends_with(']') {
        let inner = &s[1..s.len() - 1];
        let mut ops = Vec::new();
        for item in split_top_level_args(inner) {
            ops.push(parse_mir_operand(&item, adts)?);
        }
        return Ok(MirRvalueJson::Aggregate {
            agg: MirAggKind::Array,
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
        let checked = head
            .strip_suffix("WithOverflow")
            .filter(|base| matches!(*base, "Add" | "Sub" | "Mul"))
            .and_then(MirBinOp::from_name);
        match (checked, MirBinOp::from_name(head), MirUnOp::from_name(head), args.as_slice()) {
            (Some(op), _, _, [lhs, rhs]) => {
                return Ok(MirRvalueJson::CheckedBinaryOp {
                    op,
                    lhs: parse_mir_operand(lhs, adts)?,
                    rhs: parse_mir_operand(rhs, adts)?,
                });
            }
            (None, Some(op), _, [lhs, rhs]) => {
                return Ok(MirRvalueJson::BinaryOp {
                    op,
                    lhs: parse_mir_operand(lhs, adts)?,
                    rhs: parse_mir_operand(rhs, adts)?,
                });
            }
            (None, None, Some(op), [operand]) => {
                return Ok(MirRvalueJson::UnaryOp {
                    op,
                    operand: parse_mir_operand(operand, adts)?,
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
            ops.push(parse_mir_operand(&item, adts)?);
        }
        return Ok(MirRvalueJson::Aggregate {
            agg: MirAggKind::Tuple,
            operands: ops,
        });
    }
    Ok(MirRvalueJson::Use {
        operand: parse_mir_operand(s, adts)?,
    })
}

fn parse_mir_place(raw: &str, adts: &Adts) -> Result<(u32, Vec<MirProjJson>), String> {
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
        let (local, mut projs) = parse_mir_place(inner, adts)?;
        projs.push(MirProjJson::Deref {});
        return Ok((local, projs));
    }
    if let Some((base, variant)) = s.rsplit_once(" as ")
        && variant.chars().all(|c| c.is_alphanumeric() || c == '_')
    {
        let (local, mut projs) = parse_mir_place(base, adts)?;
        projs.push(MirProjJson::Downcast {
            variant: adts.downcast_place(base, variant)?,
        });
        return Ok((local, projs));
    }
    if let Some(br) = s.find('[')
        && s.ends_with(']')
    {
        let base = &s[..br];
        let idx_str = &s[br + 1..s.len() - 1].trim();
        let (local, mut projs) = parse_mir_place(base, adts)?;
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
        let (local, mut projs) = parse_mir_place(base, adts)?;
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

fn parse_mir_operand(raw: &str, adts: &Adts) -> Result<MirOpJson, String> {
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
        let (local, projections) = parse_mir_place(rest, adts)?;
        return Ok(MirOpJson::Copy { local, projections });
    }
    if let Some(rest) = s.strip_prefix("move ") {
        let (local, projections) = parse_mir_place(rest, adts)?;
        return Ok(MirOpJson::Move { local, projections });
    }
    Err(format!("unsupported rustc MIR operand `{raw}`"))
}

fn check_local(fn_id: u32, local: u32, local_count: usize) -> Result<(), String> {
    if (local as usize) < local_count {
        Ok(())
    } else {
        Err(format!("fn {fn_id}: local _{local} is outside local_count {local_count}"))
    }
}

/// Checks the structural invariants the generated `MirProgram` relies on: unique function ids
/// with an entry `fn_id == 0`, a bounded `local_count` covering the return place, the
/// arguments, and every assigned local, and at least one basic block per body.
fn validate_mir_functions(functions: &[MirFnJson]) -> Result<(), String> {
    let mut ids = BTreeSet::new();
    for f in functions {
        if !ids.insert(f.fn_id) {
            return Err(format!("duplicate fn_id {}", f.fn_id));
        }
        if f.local_count > MAX_MIR_LOCALS {
            return Err(format!(
                "fn {}: local_count {} exceeds the {MAX_MIR_LOCALS}-local limit",
                f.fn_id, f.local_count
            ));
        }
        if (f.arg_count as usize) >= f.local_count {
            return Err(format!(
                "fn {}: local_count {} does not cover the return place and {} arguments",
                f.fn_id, f.local_count, f.arg_count
            ));
        }
        if f.blocks.is_empty() {
            return Err(format!("fn {}: no basic blocks", f.fn_id));
        }
        for b in &f.blocks {
            for st in &b.statements {
                if let MirStmtJson::Assign { local, .. } = st {
                    check_local(f.fn_id, *local, f.local_count)?;
                }
            }
            if let MirTermJson::Call { dest, .. } = &b.terminator {
                check_local(f.fn_id, *dest, f.local_count)?;
            }
        }
    }
    if !ids.contains(&0) {
        return Err("no entry function with fn_id 0".to_owned());
    }
    Ok(())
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

    validate_mir_functions(&vf.functions).map_err(|detail| LangError::Backend {
        backend: "mir-driver",
        detail: format!("{}: {detail}", vec_path.display()),
    })?;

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
                    MirStmtJson::Nop {} => "new Statement { kind: StatementKind::Nop, span: 1 }".to_owned(),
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
    s.push_str(if oracle_outcome.as_deref() == Some(UNSTATED_ABORT) {
        "    match tr.last.tapes.phase { MirPhase::Aborted(_) => Option::None, phase => Option::Some(phase) }\n}\n"
    } else {
        "    tr.last.tapes.phase\n}\n"
    });

    Ok(vec![PreparedVector {
        id: base_id.to_owned(),
        kayo_test_src: s,
        test_name: tname,
        oracle_outcome,
        oracle_phase: None,
        pinned_expect: None,
        projection: VectorProjection::Driver("mir"),
        limits: NormativeLimits::DEFAULT,
    }])
}

/// Expectation of a vector that aborts without stating the error. It accepts every `MirError`.
const UNSTATED_ABORT: &str = "panic";

/// Project `CanonicalOutcome` of `Mir::run`'s final `MirPhase` into `"ok:<int>"`,
/// `"panic:<kind>"` for a defined Rust panic, `"abort:<MirError variant>"` for any other error, or
/// [`UNSTATED_ABORT`].
#[must_use]
pub fn project_mir_outcome(out: &CanonicalOutcome) -> String {
    let CanonicalOutcome::Finished { value } = out else {
        return format!("{out:?}");
    };
    if value == "none" {
        return UNSTATED_ABORT.to_owned();
    }
    let phase = value
        .strip_prefix("some(")
        .and_then(|v| v.strip_suffix(')'))
        .unwrap_or(value);
    if let Some(n) = returned_integer(phase) {
        return format!("ok:{n}");
    }
    if let Some(error) = aborted_error(phase) {
        let end = error.find(|c: char| !c.is_alphanumeric()).unwrap_or(error.len());
        let (variant, payload) = error.split_at(end);
        return match variant {
            "AssertionFailed" => payload
                .strip_prefix("{msg: str(\"")
                .and_then(|m| m.strip_suffix("\")}"))
                .map_or_else(|| value.clone(), |m| format!("panic:{}", panic_kind(m))),
            "ArithmeticOverflow" => "panic:overflow".to_owned(),
            "DivisionByZero" => "panic:division-by-zero".to_owned(),
            "IndexOutOfBounds" => "panic:index-out-of-bounds".to_owned(),
            _ => format!("abort:{variant}"),
        };
    }
    value.clone()
}

/// `N` of `ctor(MirPhase::Returned(ctor_struct(Value::Integer{.., value: int(N)})))`.
fn returned_integer(phase: &str) -> Option<i128> {
    let (bits, rest) = phase
        .strip_prefix("ctor(MirPhase::Returned(ctor_struct(Value::Integer{bits: int(")?
        .strip_suffix(")})))")?
        .split_once("), signed: bool(")?;
    let (signed, value) = rest.split_once("), value: int(")?;
    (is_decimal(bits) && matches!(signed, "true" | "false"))
        .then(|| value.parse().ok())
        .flatten()
}

/// `E` of `ctor(MirPhase::Aborted(ctor(MirError::E)))`, where `E` is a variant and its payload.
fn aborted_error(phase: &str) -> Option<&str> {
    let error = phase
        .strip_prefix("ctor(MirPhase::Aborted(")?
        .strip_suffix("))")?;
    error
        .strip_prefix("ctor(")
        .or_else(|| error.strip_prefix("ctor_struct("))?
        .strip_suffix(')')?
        .strip_prefix("MirError::")
}

/// Rust program exchanged over `kayo-adapter/1`.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MirState {
    rust_src: String,
    functions: Vec<MirFnJson>,
}

/// `run` action exchanged over `kayo-adapter/1`.
#[derive(Debug, Clone, Copy)]
pub struct MirRun;

/// `kayo-adapter/1` adapter that runs `entry` of the Rust program with `rustc`.
///
/// `run` keeps the state and emits `"ok:<int>"` or `"panic"`.
#[derive(Debug, Clone, Copy, Default)]
pub struct MirStepAdapter;

impl StepAdapter for MirStepAdapter {
    type State = MirState;
    type Action = MirRun;
    type Event = String;

    fn decode_state(&self, state: &Value) -> Result<MirState, String> {
        let state: MirState = from_json(state)?;
        validate_mir_functions(&state.functions)?;
        Ok(state)
    }

    fn encode_state(&self, state: &MirState) -> Result<Value, String> {
        to_json(state)
    }

    fn decode_action(&self, action: &ActionPayload) -> Result<MirRun, String> {
        if action.rule == "run" && action.inputs.is_empty() {
            Ok(MirRun)
        } else {
            Err(unknown_action(action))
        }
    }

    fn encode_action(&self, _action: &MirRun) -> Result<ActionPayload, String> {
        Ok(ActionPayload {
            rule: "run".to_owned(),
            inputs: Vec::new(),
        })
    }

    fn decode_event(&self, event: &Value) -> Result<String, String> {
        from_json(event)
    }

    fn encode_event(&self, event: &String) -> Result<Value, String> {
        to_json(event)
    }

    fn step(
        &mut self,
        state: &mut MirState,
        _action: &MirRun,
    ) -> Result<StepEffect<String>, String> {
        Ok(StepEffect {
            events: vec![run_rustc_oracle(&state.rust_src)?],
            outcome: StepOutcome::Stepped,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use kayo_lang_verify::lang::adapter_proto::{
        AdapterEndpoint as _, AdapterOp, AdapterReply, AdapterRequest, AdapterServer,
        DifferentialCase, EchoPayload, Finding, InProcessTransport, StepObservation,
        run_differential,
    };
    use kayo_lang_verify::lang::compare::CompareLeg;
    use serde_json::json;

    fn switch(s: &str) -> Result<Option<MirTermJson>, String> {
        try_parse_mir_term(s, &BTreeMap::new(), &Adts::default())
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

    #[test]
    fn operator_and_aggregate_kinds_are_closed() {
        let bad = r#"{ "kind": "binary_op", "op": "Pow",
            "lhs": { "kind": "bool", "value": true }, "rhs": { "kind": "bool", "value": true } }"#;
        assert!(serde_json::from_str::<MirRvalueJson>(bad).is_err());
        let bad_un = r#"{ "kind": "unary_op", "op": "Inc", "operand": { "kind": "bool", "value": true } }"#;
        assert!(serde_json::from_str::<MirRvalueJson>(bad_un).is_err());
        let adt = r#"{ "kind": "aggregate", "agg": { "Adt": { "variant": 2 } }, "operands": [] }"#;
        let rv = serde_json::from_str::<MirRvalueJson>(adt).expect("adt");
        assert!(emit_rvalue(&rv).contains("AggregateKind::Adt { variant: 2 }"));
        assert!(serde_json::from_str::<MirRvalueJson>(&adt.replace("Adt", "Union")).is_err());
    }

    #[test]
    fn rustc_operator_names_map_to_closed_ops() {
        assert!(matches!(
            parse_mir_rvalue("AddWithOverflow(copy _1, const 1_u8)", &Adts::default()),
            Ok(MirRvalueJson::CheckedBinaryOp { op: MirBinOp::Add, .. })
        ));
        assert!(matches!(
            parse_mir_rvalue("Shl(copy _1, const 1_i32)", &Adts::default()),
            Ok(MirRvalueJson::BinaryOp { op: MirBinOp::Shl, .. })
        ));
        assert!(matches!(
            parse_mir_rvalue("Neg(copy _1)", &Adts::default()),
            Ok(MirRvalueJson::UnaryOp { op: MirUnOp::Neg, .. })
        ));
        assert!(parse_mir_rvalue("Pow(copy _1, copy _2)", &Adts::default()).is_err());
        assert!(parse_mir_rvalue("ShlWithOverflow(copy _1, copy _2)", &Adts::default()).is_err());
    }

    #[test]
    fn borrow_projections_are_preserved() {
        let rv = parse_mir_rvalue("&mut (*_1)", &Adts::default()).expect("reborrow");
        assert!(matches!(
            &rv,
            MirRvalueJson::Ref { mutable: true, local: 1, projections } if matches!(projections.as_slice(), [MirProjJson::Deref {}])
        ));
        assert!(emit_rvalue(&rv).contains("projections: [ProjectionElem::Deref]"));
        assert!(matches!(
            parse_mir_rvalue("&(_2.0: i64)", &Adts::default()),
            Ok(MirRvalueJson::Ref { mutable: false, local: 2, projections }) if matches!(projections.as_slice(), [MirProjJson::Field { index: 0 }])
        ));
        assert!(parse_mir_rvalue("&raw mut _1", &Adts::default()).is_err());
    }

    #[test]
    fn unrecognized_statements_fail_closed() {
        let mut max_local = 0;
        assert!(matches!(parse_mir_stmt("StorageLive(_1)", &mut max_local, &Adts::default()), Ok(MirStmtJson::Nop {})));
        for bad in ["Retag(_1)", "Deinit(_1)", "drop(_1) -> [return: bb1, unwind continue]"] {
            assert!(parse_mir_stmt(bad, &mut max_local, &Adts::default()).is_err(), "must refuse `{bad}`");
        }
        let no_term = vec!["bb0: {".to_owned(), "_0 = const 1_i64;".to_owned(), "}".to_owned()];
        let err = parse_rustc_mir_fn(0, 0, &no_term, &BTreeMap::new(), &Adts::default()).expect_err("no terminator");
        assert!(err.contains("no terminator"), "{err}");
        let gap = vec!["bb1: {".to_owned(), "return;".to_owned(), "}".to_owned()];
        assert!(parse_rustc_mir_fn(0, 0, &gap, &BTreeMap::new(), &Adts::default()).is_err());
    }

    #[test]
    fn tuple_parameters_count_as_one_argument() {
        let dump = "fn entry() -> i64 {\n    bb0: {\n        _0 = const 1_i64;\n        return;\n    }\n}\n\
                    fn helper(_1: (i64, i64), _2: i64) -> i64 {\n    bb0: {\n        _0 = copy _2;\n        return;\n    }\n}\n";
        let fns = parse_rustc_mir_dump(dump, &Adts::default()).expect("dump");
        let helper = fns.iter().find(|f| f.fn_id == 1).expect("helper");
        assert_eq!(helper.arg_count, 2);
        assert_eq!(helper.local_count, 3);
    }

    #[test]
    fn cleanup_blocks_are_parsed() {
        let lines: Vec<String> = ["bb0: {", "return;", "}", "bb1 (cleanup): {", "resume;", "}"]
            .iter()
            .map(|s| (*s).to_owned())
            .collect();
        let f = parse_rustc_mir_fn(0, 0, &lines, &BTreeMap::new(), &Adts::default()).expect("cleanup");
        assert_eq!(f.blocks.len(), 2);
        assert!(matches!(f.blocks[1].terminator, MirTermJson::Resume {}));
    }

    fn body(local_count: usize, arg_count: u32, local: u32) -> MirFnJson {
        MirFnJson {
            fn_id: 0,
            arg_count,
            local_count,
            blocks: vec![MirBlockJson {
                statements: vec![MirStmtJson::Assign {
                    local,
                    projections: Vec::new(),
                    rvalue: MirRvalueJson::Use {
                        operand: MirOpJson::Bool { value: true },
                    },
                }],
                terminator: MirTermJson::Return {},
            }],
        }
    }

    #[test]
    fn local_counts_are_bounded_and_cover_every_local() {
        assert!(validate_mir_functions(&[body(2, 1, 1)]).is_ok());
        assert!(validate_mir_functions(&[body(MAX_MIR_LOCALS + 1, 0, 0)]).is_err());
        assert!(validate_mir_functions(&[body(1, 1, 0)]).is_err());
        assert!(validate_mir_functions(&[body(2, 0, 2)]).is_err());
        let mut other = body(2, 0, 0);
        other.fn_id = 1;
        assert!(validate_mir_functions(&[other]).is_err());
    }

    #[test]
    fn assert_messages_are_escaped_as_kayo_strings() {
        let term = MirTermJson::Assert {
            cond: MirOpJson::Bool { value: true },
            expected: true,
            msg: "a\"b\\c\n".to_owned(),
            target: 0,
            cleanup: None,
        };
        assert!(emit_term(&term).contains(r#"msg: "a\"b\\c\n""#));
    }

    #[test]
    fn aborts_project_to_the_kind_that_rustc_reports() {
        let project = |error: &str| {
            project_mir_outcome(&CanonicalOutcome::Finished {
                value: format!("ctor(MirPhase::Aborted({error}))"),
            })
        };
        let assertion = |msg: &str| project(&format!("ctor_struct(MirError::AssertionFailed{{msg: str(\"{msg}\")}})"));
        for (actual, expected) in [
            (assertion("attempt to compute `{} + {}`, which would overflow"), "panic:overflow"),
            (assertion("attempt to divide `{}` by zero"), "panic:division-by-zero"),
            (assertion("index out of bounds: the length is {} but the index is {}"), "panic:index-out-of-bounds"),
            (assertion("boom"), "panic:explicit"),
            (project("ctor(MirError::DivisionByZero)"), "panic:division-by-zero"),
            (project("ctor_struct(MirError::UseOfMovedValue{local: int(1)})"), "abort:UseOfMovedValue"),
            (project("ctor(MirError::Unsupported)"), "abort:Unsupported"),
        ] {
            assert_eq!(actual, expected);
        }
        let unwinding = "ctor(MirPhase::Unwinding(ctor(MirError::DivisionByZero)))".to_owned();
        assert_eq!(project_mir_outcome(&CanonicalOutcome::Finished { value: unwinding.clone() }), unwinding);
    }

    #[test]
    fn oracle_output_requires_exactly_one_tag_and_a_clean_exit() {
        assert_eq!(
            parse_oracle_output(true, "exit status: 0", "noise\nKAYO-ORACLE ok:-42\n"),
            Ok("ok:-42".to_owned())
        );
        assert_eq!(
            parse_oracle_output(true, "exit status: 0", "KAYO-ORACLE panic:attempt to add with overflow\n"),
            Ok("panic:overflow".to_owned())
        );
        for (success, stdout) in [
            (false, ""),
            (false, "KAYO-ORACLE ok:1\n"),
            (true, ""),
            (true, "ok:1\n"),
            (true, "KAYO-ORACLE ok:1\nKAYO-ORACLE ok:2\n"),
            (true, "KAYO-ORACLE ok:x\n"),
            (true, "KAYO-ORACLE aborted\n"),
        ] {
            assert!(parse_oracle_output(success, "signal: 6", stdout).is_err(), "{stdout:?}");
        }
    }

    #[test]
    fn scratch_dirs_are_private_and_removed_on_drop() {
        let dir = scratch_dir().expect("tempdir");
        let path = dir.path().to_path_buf();
        assert!(
            path.file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n.starts_with("kayo-mir-") && n.len() > "kayo-mir-".len())
        );
        assert!(path.is_dir());
        drop(dir);
        assert!(!path.exists());
    }

    fn program() -> Value {
        json!({
            "rust_src": "fn entry() -> i64 { 41 + 1 }",
            "functions": [{
                "fn_id": 0, "arg_count": 0, "local_count": 2,
                "blocks": [
                    {
                        "statements": [{
                            "kind": "assign", "local": 1,
                            "projections": [{ "kind": "constant_index", "offset": 3, "from_end": true }],
                            "rvalue": {
                                "kind": "cast_int", "dst_bits": 64, "dst_signed": true,
                                "operand": { "kind": "int", "value": -7, "bits": 32, "signed": true },
                            },
                        }],
                        "terminator": {
                            "kind": "switch_int",
                            "discr": { "kind": "copy", "local": 1, "projections": [] },
                            "branches": [[1, 1], ["340282366920938463463374607431768211455", 1]],
                            "otherwise": 1,
                        },
                    },
                    { "statements": [], "terminator": { "kind": "return" } },
                ],
            }],
        })
    }

    #[test]
    fn echo_round_trips_mir_and_exposes_ignored_fields() {
        let mut server = AdapterServer::new(MirStepAdapter);
        let mut echo = |state: Value| {
            let payload = EchoPayload::State { state };
            let reply = server
                .handle(&AdapterRequest::new(1, AdapterOp::Echo { payload: payload.clone() }))
                .reply;
            (reply, AdapterReply::Echoed { payload })
        };
        let (reply, same) = echo(program());
        assert_eq!(reply, same);
        let mut ignored = program();
        ignored["functions"][0]["blocks"][0]["statements"][0]["volatile"] = json!(true);
        let (reply, same) = echo(ignored);
        assert_ne!(reply, same);
    }

    #[test]
    fn step_runs_the_program_with_rustc() {
        let observed = StepObservation {
            state: program(),
            events: vec![json!("ok:42")],
            outcome: StepOutcome::Stepped,
        };
        let case = DifferentialCase {
            case: "mir".to_owned(),
            init: program(),
            actions: vec![ActionPayload { rule: "run".to_owned(), inputs: Vec::new() }],
            kayo: BTreeMap::from([(CompareLeg::CoreEval, vec![observed])]),
            ..DifferentialCase::default()
        };
        let mut server = AdapterServer::new(MirStepAdapter);
        assert_eq!(
            run_differential(&mut InProcessTransport(&mut server), &case),
            Finding::Agree { steps: 1 }
        );
    }

    const ADT_SRC: &str = "
        // enum Commented { Circle }
        enum Shape { Circle(i64), Rect { w: i64, h: i64 }, Empty }
        struct Outer { a: i64, b: i64 }
        fn entry() -> i64 { 0 }";

    #[test]
    fn adt_names_lower_to_variant_indices() {
        let mut adts = Adts::from_rust_src(ADT_SRC).expect("adts");
        adts.locals.insert(1, "Shape".to_owned());
        for (mir, variant, arity) in [
            ("Shape::Circle(const 4_i64)", 0, 1),
            ("Shape::Rect { w: move _1, h: copy (_2.0: i64) }", 1, 2),
            ("Shape::Empty", 2, 0),
            ("Outer { a: move _2, b: const 4_i64 }", 0, 2),
        ] {
            match parse_mir_rvalue(mir, &adts) {
                Ok(MirRvalueJson::Aggregate { agg, operands }) => {
                    assert_eq!(agg, MirAggKind::Adt { variant }, "{mir}");
                    assert_eq!(operands.len(), arity, "{mir}");
                }
                other => panic!("`{mir}` lowered to {other:?}"),
            }
        }
        let field = parse_mir_operand("copy ((_1 as Rect).1: i64)", &adts).expect("downcast");
        assert_eq!(
            emit_op(&field),
            "Operand::Copy(new Place { local: 1, projections: [ProjectionElem::Downcast(1), ProjectionElem::Field(1)] })"
        );
        let tag = parse_mir_rvalue("discriminant((*_1))", &adts).expect("discriminant");
        assert_eq!(
            emit_rvalue(&tag),
            "Rvalue::Discriminant(new Place { local: 1, projections: [ProjectionElem::Deref] })"
        );
        for bad in ["Shape::Square(const 4_i64)", "Commented::Circle", "copy ((_1 as Square).0: i64)"] {
            assert!(parse_mir_rvalue(bad, &adts).is_err(), "must refuse `{bad}`");
        }
    }

    #[test]
    fn variants_without_a_unique_default_index_are_refused() {
        assert!(Adts::from_rust_src("enum E { A = 3, B }").is_err());
        assert!(Adts::from_rust_src("#[repr(u8)] enum E { A, B }").is_err());
        let adts = Adts::from_rust_src("enum E { A, B } enum F { B, A }").expect("adts");
        assert!(adts.downcast("A").is_err());
        assert_eq!(adts.constructor("F::A"), Some(1));
    }

    #[test]
    fn ctfe_bodies_do_not_duplicate_functions() {
        let body = "fn S(_1: i64) -> S {\n    bb0: {\n        return;\n    }\n}\n";
        let dump = format!("{}{body}// MIR FOR CTFE\n{body}", body.replace("S(_1: i64)", "entry()"));
        let fns = parse_rustc_mir_dump(&dump, &Adts::default()).expect("dump");
        assert_eq!(fns.len(), 2);
        validate_mir_functions(&fns).expect("unique ids");
    }

    #[test]
    fn json_switch_arms_deserialize() {
        let term = r#"{ "kind": "switch_int", "discr": { "kind": "copy", "local": 1 },
            "branches": [[18446744073709551615, 1]], "otherwise": 2 }"#;
        match serde_json::from_str(term).expect("switch_int") {
            MirTermJson::SwitchInt { branches, .. } => {
                assert_eq!(branches, vec![(u128::from(u64::MAX), 1)]);
            }
            other => panic!("expected switchInt, got {other:?}"),
        }
        assert!(serde_json::from_str::<MirTermJson>(&term.replace("[[1", "[[-1")).is_err());
    }

    #[test]
    fn panic_kinds_are_exact() {
        for (kind, messages) in [
            (
                "overflow",
                vec![
                    "attempt to compute `{} + {}`, which would overflow",
                    "attempt to compute `{} - {}`, which would overflow",
                    "attempt to compute `{} * {}`, which would overflow",
                    "attempt to compute `{} / {}`, which would overflow",
                    "attempt to compute the remainder of `{} % {}`, which would overflow",
                    "attempt to negate `{}`, which would overflow",
                    "attempt to shift left by `{}`, which would overflow",
                    "attempt to shift right by `{}`, which would overflow",
                    "attempt to add with overflow",
                    "attempt to subtract with overflow",
                    "attempt to multiply with overflow",
                    "attempt to divide with overflow",
                    "attempt to calculate the remainder with overflow",
                    "attempt to negate with overflow",
                    "attempt to shift left with overflow",
                    "attempt to shift right with overflow",
                ],
            ),
            (
                "division-by-zero",
                vec![
                    "attempt to divide `{}` by zero",
                    "attempt to calculate the remainder of `{}` with a divisor of zero",
                    "attempt to divide by zero",
                    "attempt to calculate the remainder with a divisor of zero",
                ],
            ),
            (
                "index-out-of-bounds",
                vec![
                    "index out of bounds: the length is {} but the index is {}",
                    "index out of bounds: the len is 3 but the index is 5",
                ],
            ),
            (
                "explicit",
                vec![
                    "",
                    "explicit panic",
                    "stack overflow in user code",
                    "divided by zero apples",
                    "index out of bounds: custom",
                    "index out of bounds: the len is x but the index is 5",
                    "index out of bounds: the len is 3 but the index is ",
                    "attempt to add with overflow!",
                ],
            ),
        ] {
            for message in messages {
                assert_eq!(panic_kind(message), kind, "{message}");
                assert_eq!(
                    parse_oracle_output(true, "exit status: 0", &format!("KAYO-ORACLE panic:{message}\n")),
                    Ok(format!("panic:{kind}")),
                    "{message}"
                );
            }
        }
    }

    #[test]
    fn rustc_reports_the_exact_panic_kinds() {
        for (body, kind) in [
            ("i64::MAX + std::hint::black_box(1)", "overflow"),
            ("i64::MIN % std::hint::black_box(-1)", "overflow"),
            ("1 % std::hint::black_box(0)", "division-by-zero"),
            ("[1, 2][std::hint::black_box(2)]", "index-out-of-bounds"),
            ("panic!(\"stack overflow by zero\")", "explicit"),
        ] {
            assert_eq!(
                run_rustc_oracle(&format!("fn entry() -> i64 {{ {body} }}")),
                Ok(format!("panic:{kind}")),
                "{body}"
            );
        }
    }

    #[test]
    fn cfg_attributes_are_refused() {
        for src in [
            "enum E { #[cfg(any())] A, B }",
            "enum E { #[cfg_attr(all(), doc = \"a\")] A, B }",
            "#[cfg(any())] enum E { A, B }",
            "#[cfg_attr(all(), repr(u8))] enum E { A, B }",
            "#[cfg(any())] struct S { a: i64 }",
        ] {
            let err = Adts::from_rust_src(src).expect_err(src);
            assert!(err.contains("cfg"), "{src}: {err}");
        }
        assert!(Adts::from_rust_src("#[derive(Clone)] enum E { #[doc = \"a\"] A, B }").is_ok());
    }

    #[test]
    fn hidden_adts_are_refused() {
        for src in [
            "macro_rules! mk { ($n:ident) => { pub struct $n(i64, i64); } } mk!(Lt);
             pub fn entry() -> i64 { let p = Lt(1, 2); p.0 }",
            "mod m { pub struct Lt(pub i64, pub i64); }
             pub fn entry() -> i64 { let p = m::Lt(1, 2); p.0 }",
            "pub fn entry() -> i64 { struct Lt(i64, i64); let p = Lt(1, 2); p.0 }",
            "pub enum Top { A, V(i64) }
             pub mod m { pub enum Hidden { V(i64), A } }
             pub fn f(h: m::Hidden) -> i64 { match h { m::Hidden::V(x) => x, m::Hidden::A => 0 } }
             pub fn entry() -> i64 { 0 }",
        ] {
            let err = extract_mir_from_rust_src(src).expect_err(src);
            assert!(err.contains("top level"), "{src}: {err}");
        }
        for src in ["include!(\"adts.rs\"); fn entry() -> i64 { 0 }", "mod adts; fn entry() -> i64 { 0 }"] {
            assert!(Adts::from_rust_src(src).is_err(), "must refuse `{src}`");
        }
        let visible = "/* struct A; */ /// an enum B {}\n struct S { a: i64 }
            mod inner { pub fn f(x: &str) -> i64 { 0 } }
            fn entry() -> i64 { inner::f(\"struct C; enum D {} include\") }";
        let adts = Adts::from_rust_src(visible).expect("words outside code");
        assert_eq!(adts.constructor("S"), Some(0));
    }

    #[test]
    fn operator_named_structs_are_refused() {
        for src in [
            "struct Lt(i64, i64);",
            "struct Add { a: i64, b: i64 }",
            "struct Not;",
            "struct MulWithOverflow(i64, i64);",
        ] {
            let err = Adts::from_rust_src(src).expect_err(src);
            assert!(err.contains("operator"), "{src}: {err}");
        }
        let entry = "fn entry() -> i64 {\n    bb0: {\n        _0 = const 0_i64;\n        return;\n    }\n}\n";
        let ctor = "fn Lt(_1: i64, _2: i64) -> Lt {\n    let mut _0: Lt;\n\n    bb0: {\n        _0 = Lt(move _1, move _2);\n        return;\n    }\n}\n";
        assert!(parse_rustc_mir_dump(entry, &Adts::default()).is_ok());
        for name in ["Lt", "m::Lt", "SubWithOverflow"] {
            let dump = format!("{entry}{}", ctor.replace("fn Lt", &format!("fn {name}")));
            let err = parse_rustc_mir_dump(&dump, &Adts::default()).expect_err(name);
            assert!(err.contains("operator"), "{err}");
        }
    }

    #[test]
    fn downcasts_use_the_declared_type() {
        let adts = Adts::from_rust_src("enum E { Some(i64), None }").expect("adts");
        let lower = |param: &str, local: &str, base: &str| {
            let dump = format!(
                "fn entry() -> i64 {{\n    bb0: {{\n        return;\n    }}\n}}\n\
                 fn f(_1: {param}, _2: usize) -> i64 {{\n    let mut _0: i64;\n    scope 1 {{\n        let _3: {local};\n    }}\n\n    \
                 bb0: {{\n        _0 = copy (({base} as Some).0: i64);\n        return;\n    }}\n}}\n"
            );
            parse_rustc_mir_dump(&dump, &adts)
        };
        for (param, local, base) in [
            ("E", "i64", "_1"),
            ("i64", "E", "_3"),
            ("&E", "i64", "(*_1)"),
            ("&mut E", "i64", "(*_1)"),
            ("[E; 2]", "i64", "_1[_2]"),
            ("&[E]", "i64", "(*_1)[_2]"),
        ] {
            let fns = lower(param, local, base).unwrap_or_else(|e| panic!("{param}/{local} {base}: {e}"));
            let json = to_json(&fns[1]).expect("json").to_string();
            assert!(json.contains(r#"{"kind":"downcast","variant":0}"#), "{json}");
        }
        for (param, local, base) in [
            ("std::option::Option<i64>", "i64", "_1"),
            ("Option<i64>", "i64", "_1"),
            ("i64", "std::option::Option<i64>", "_3"),
            ("&mut Option<i64>", "i64", "(*_1)"),
            ("[Option<i64>; 2]", "i64", "_1[_2]"),
            ("m::E", "i64", "_1"),
            ("E", "i64", "(*_1)"),
            ("&E", "i64", "_1"),
            ("E", "i64", "_1[_2]"),
            ("E", "i64", "_9"),
        ] {
            assert!(lower(param, local, base).is_err(), "must refuse {param}/{local} {base}");
        }
    }

    #[test]
    fn rustc_downcasts_use_the_declared_type() {
        let src = |f: &str| format!("pub enum E {{ Some(i64), None }}\n{f}\npub fn entry() -> i64 {{ 0 }}");
        for f in [
            "pub fn f(e: E) -> i64 { match e { E::Some(v) => v, E::None => 0 } }",
            "pub fn f(e: &E) -> i64 { match e { E::Some(v) => *v, E::None => 0 } }",
            "pub fn f(e: [E; 2], i: usize) -> i64 { match e[i] { E::Some(v) => v, E::None => 0 } }",
        ] {
            extract_mir_from_rust_src(&src(f)).unwrap_or_else(|e| panic!("{f}: {e}"));
        }
        for f in [
            "pub fn f(o: Option<i64>) -> i64 { match o { Some(v) => v, None => 0 } }",
            "pub fn f(o: i64) -> i64 { let p = &Some(o); if let Some(v) = p { *v } else { 0 } }",
        ] {
            assert!(extract_mir_from_rust_src(&src(f)).is_err(), "must refuse `{f}`");
        }
    }

    #[test]
    fn callees_resolve_by_full_name() {
        let fn_ids = BTreeMap::from([("max".to_owned(), 1), ("m::max".to_owned(), 2)]);
        let term = |callee: &str| {
            try_parse_mir_term(
                &format!("_0 = {callee}(const 1_i64) -> [return: bb1, unwind continue]"),
                &fn_ids,
                &Adts::default(),
            )
        };
        assert!(matches!(term("max"), Ok(Some(MirTermJson::Call { fn_id: 1, .. }))));
        assert!(matches!(term("m::max"), Ok(Some(MirTermJson::Call { fn_id: 2, .. }))));
        for callee in ["core::cmp::max", "core::num::<impl i64>::max", "max::<i64>", "copy _6"] {
            let err = term(callee).expect_err(callee);
            assert!(err.contains(callee), "{err}");
        }
    }

    #[test]
    fn rustc_callees_resolve_by_full_name() {
        let err = extract_mir_from_rust_src(
            "pub fn abs(x: i64) -> i64 { x }
             pub fn entry() -> i64 { let x: i64 = -3; x.abs() + abs(1) }",
        )
        .expect_err("library callee");
        assert!(err.contains("core::num::<impl i64>::abs"), "{err}");
        let fns = extract_mir_from_rust_src(
            "mod a { pub fn helper(x: i64) -> i64 { x } }
             mod b { pub fn helper(x: i64) -> i64 { x } pub fn unique(x: i64) -> i64 { x } }
             pub fn entry() -> i64 {
                 fn nested(x: i64) -> i64 { x }
                 nested(b::unique(a::helper(b::helper(1))))
             }",
        )
        .expect("user callees");
        let entry = fns.iter().find(|f| f.fn_id == 0).expect("entry");
        let callees: BTreeSet<u32> = entry
            .blocks
            .iter()
            .filter_map(|b| match b.terminator {
                MirTermJson::Call { fn_id, .. } => Some(fn_id),
                _ => None,
            })
            .collect();
        assert_eq!(callees, BTreeSet::from([1, 2, 3, 4]));
    }

    #[test]
    fn call_targets_are_closed() {
        let fn_ids = BTreeMap::from([("f".to_owned(), 1)]);
        let term = |s: &str| try_parse_mir_term(s, &fn_ids, &Adts::default());
        let assertion = "assert(copy _1, \"boom\")";
        for (unwind, expected) in [("unwind continue", None), ("unwind: bb3", Some(3))] {
            match term(&format!("_0 = f() -> [return: bb1, {unwind}]")) {
                Ok(Some(MirTermJson::Call { target: 1, cleanup, .. })) => assert_eq!(cleanup, expected),
                other => panic!("{unwind}: {other:?}"),
            }
            match term(&format!("{assertion} -> [success: bb1, {unwind}]")) {
                Ok(Some(MirTermJson::Assert { target: 1, cleanup, msg, .. })) => {
                    assert_eq!(cleanup, expected);
                    assert_eq!(msg, "boom");
                }
                other => panic!("{unwind}: {other:?}"),
            }
        }
        for (label, head) in [("return", "_0 = f()"), ("success", assertion)] {
            for tail in [
                "[L: bb1, unwind terminate(cleanup)]",
                "[L: bb1, unwind unreachable]",
                "[L: bb1, unwind: bb3, unwind continue]",
                "[L: bb1, unwind: x]",
                "[L: bb1]",
                "[unwind continue]",
                "[L: bb1, unwind continue",
                "unwind continue",
                "bb1",
            ] {
                let s = format!("{head} -> {}", tail.replace('L', label));
                let refused = term(&s).and_then(|t| match t {
                    Some(t) => Ok(format!("{t:?}")),
                    None => parse_mir_stmt(&s, &mut 0, &Adts::default()).map(|st| format!("{st:?}")),
                });
                assert!(refused.is_err(), "must refuse `{s}`, got {refused:?}");
            }
        }
        for bad in [
            "(_1.0: i64) = f() -> [return: bb1, unwind continue]",
            "(*_1) = f() -> [return: bb1, unwind continue]",
            "_1 = core::panicking::panic(const \"explicit panic\") -> [return: bb1, unwind continue]",
            "assert(copy _1) -> [success: bb1, unwind continue]",
        ] {
            assert!(term(bad).is_err(), "must refuse `{bad}`");
        }
        let err = term("_3 = panic(const \"explicit panic\") -> unwind continue").expect_err("panic");
        assert!(err.contains("panic(const"), "{err}");
        let cast = "_6 = entry::nested as fn(i64) -> i64 (PointerCoercion(ReifyFnPointer(Safe), Implicit))";
        assert!(matches!(term(cast), Ok(None)));
    }

    #[test]
    fn unknown_mir_json_fields_are_refused() {
        fn check<T: serde::de::DeserializeOwned>(good: &[Value]) {
            for value in good {
                assert!(serde_json::from_value::<T>(value.clone()).is_ok(), "{value}");
                let mut extra = value.clone();
                extra["cleanpu"] = json!(1);
                assert!(serde_json::from_value::<T>(extra).is_err(), "{value}");
            }
        }
        let unit = |kind: &str| json!({ "kind": kind });
        let op = || json!({ "kind": "bool", "value": true });
        check::<MirStmtJson>(&[
            unit("nop"),
            json!({ "kind": "assign", "local": 0, "rvalue": { "kind": "use", "operand": op() } }),
        ]);
        check::<MirProjJson>(&[unit("deref"), json!({ "kind": "field", "index": 0 })]);
        check::<MirRvalueJson>(&[json!({ "kind": "use", "operand": op() })]);
        check::<MirOpJson>(&[op(), json!({ "kind": "copy", "local": 1 })]);
        check::<MirTermJson>(&[
            unit("return"),
            unit("resume"),
            unit("unreachable"),
            json!({ "kind": "call", "fn_id": 1, "args": [], "dest": 0, "target": 1 }),
        ]);
        let adt = json!({ "Adt": { "variant": 1, "active_field": 2 } });
        assert!(serde_json::from_value::<MirAggKind>(adt).is_err());
        assert_eq!(to_json(&MirStmtJson::Nop {}), Ok(unit("nop")));
        assert_eq!(to_json(&MirTermJson::Return {}), Ok(unit("return")));
    }

    #[test]
    fn only_integer_results_project_as_ok() {
        let project = |value: &str| {
            project_mir_outcome(&CanonicalOutcome::Finished { value: value.to_owned() })
        };
        let int = |n: &str| format!("ctor_struct(Value::Integer{{bits: int(64), signed: bool(true), value: int({n})}})");
        for n in ["42", "-7", "0"] {
            let returned = format!("ctor(MirPhase::Returned({}))", int(n));
            assert_eq!(project(&returned), format!("ok:{n}"));
            assert_eq!(project(&format!("some({returned})")), format!("ok:{n}"));
        }
        for value in [
            format!("ctor(MirPhase::Returned(ctor(Value::Tuple(list[{}]))))", int("1")),
            format!("ctor(MirPhase::Returned(ctor_struct(Value::Adt{{fields: list[{}], variant: int(0)}})))", int("1")),
            "ctor(MirPhase::Returned(ctor(Value::Str(str(\"value: int(1)\")))))".to_owned(),
            format!("ctor(MirPhase::Unwinding({}))", int("1")),
            format!("ctor(MirPhase::Returned({}))", int("1), extra: int(2")),
            "ctor(MirPhase::Returned(ctor(Value::Str(str(\"MirPhase::Aborted(MirError::DivisionByZero\")))))".to_owned(),
        ] {
            assert_eq!(project(&value), value);
        }
    }
}
