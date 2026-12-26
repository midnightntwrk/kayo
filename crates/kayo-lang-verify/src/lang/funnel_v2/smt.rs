//! Sound over-approximating `QF_LIA` encoding of Core-IR guards for the adequacy gates.
//!
//! Checked arithmetic is encoded over mathematical integers: an execution that reaches a point
//! evaluated every enclosing operation without a refusal, so its values satisfy the encoding.
//! A subterm outside the fragment becomes a fresh variable bounded by its width, which only adds
//! models. An `unsat` answer therefore proves that no execution satisfies the encoded facts.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::time::Duration;

use kayo_process::ProcessSpec;

use crate::lang::ast::{BinOp, UnOp};
use crate::lang::core_ir::{BinaryMode, BuiltinOp, CoreTy, Expr, IntWidth, Pat, QualTarget};
use crate::lang::smt_ir::Z3_DEFAULT_RLIMIT;

/// Container kind whose length is tracked as a pure non-negative `U64` SMT term.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum LengthKind {
    Str,
    Bytes,
    List,
}

impl LengthKind {
    const fn tag(self) -> &'static str {
        match self {
            Self::Str => "str",
            Self::Bytes => "bytes",
            Self::List => "list",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum LengthKey {
    Var(LengthKind, u32),
    Field(LengthKind, u32, String),
}

/// Answer of one `check-sat`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SatAnswer {
    Sat,
    Unsat,
    Unknown,
}

pub(crate) fn width_bounds(w: IntWidth) -> Option<(String, String)> {
    let (lo, hi): (i128, i128) = match w {
        IntWidth::U8 => (0, 255),
        IntWidth::U16 => (0, 65_535),
        IntWidth::U32 => (0, 4_294_967_295),
        IntWidth::U64 => (0, i128::from(u64::MAX)),
        IntWidth::I64 => (i128::from(i64::MIN), i128::from(i64::MAX)),
        IntWidth::U256 => {
            return Some((
                "0".to_owned(),
                "115792089237316195423570985008687907853269984665640564039457584007913129639935"
                    .to_owned(),
            ));
        }
        IntWidth::Int => return None,
    };
    Some((smt_int(lo), smt_int(hi)))
}

fn unsigned(w: IntWidth) -> bool {
    matches!(
        w,
        IntWidth::U8 | IntWidth::U16 | IntWidth::U32 | IntWidth::U64 | IntWidth::U256
    )
}

pub(crate) fn smt_int(n: i128) -> String {
    if n < 0 {
        format!("(- {})", n.unsigned_abs())
    } else {
        n.to_string()
    }
}

/// Incremental `QF_LIA` script builder over Core-IR expressions.
#[derive(Default)]
pub(crate) struct Encoder {
    decls: String,
    asserts: Vec<String>,
    env: BTreeMap<u32, String>,
    fields: BTreeMap<(u32, String), String>,
    lengths: BTreeMap<LengthKey, String>,
    fresh: usize,
    /// Whether any subterm was over-approximated by a fresh variable.
    pub(crate) approximated: bool,
}

impl Encoder {
    pub(crate) fn declare_int(&mut self, name: &str, width: Option<IntWidth>) -> String {
        let _ = writeln!(self.decls, "(declare-const {name} Int)");
        if let Some((lo, hi)) = width.and_then(width_bounds) {
            self.asserts.push(format!("(<= {lo} {name})"));
            self.asserts.push(format!("(<= {name} {hi})"));
        }
        name.to_owned()
    }

    pub(crate) fn declare_bool(&mut self, name: &str) -> String {
        let _ = writeln!(self.decls, "(declare-const {name} Bool)");
        name.to_owned()
    }

    /// Declares a variable of sort `ty`; `None` for a sort outside the fragment.
    pub(crate) fn declare(&mut self, name: &str, ty: &CoreTy) -> Option<String> {
        match ty {
            CoreTy::Int(w) => Some(self.declare_int(name, Some(*w))),
            CoreTy::Bool => Some(self.declare_bool(name)),
            _ => None,
        }
    }

    pub(crate) fn bind_var(&mut self, id: u32, term: String) {
        self.env.insert(id, term);
    }

    pub(crate) fn bind_field(&mut self, id: u32, field: &str, term: String) {
        self.fields.insert((id, field.to_owned()), term);
    }

    pub(crate) fn assert(&mut self, term: String) {
        self.asserts.push(term);
    }

    /// Deterministic `U64` SMT term for the length of `target` (`Str::len`, `Bytes::len`,
    /// `List::len`). Returns `None` for non-canonical container expressions.
    pub(crate) fn length_of(&mut self, kind: LengthKind, target: &Expr) -> Option<String> {
        match target {
            Expr::Str(s, _) if kind == LengthKind::Str => {
                Some(smt_int(i128::try_from(s.len()).ok()?))
            }
            Expr::List(items, _) if kind == LengthKind::List => {
                Some(smt_int(i128::try_from(items.len()).ok()?))
            }
            Expr::Var(v, _) => {
                let key = LengthKey::Var(kind, v.id);
                if let Some(t) = self.lengths.get(&key) {
                    return Some(t.clone());
                }
                let name = format!("k!len_{}_v{}", kind.tag(), v.id);
                let t = self.declare_int(&name, Some(IntWidth::U64));
                self.lengths.insert(key, t.clone());
                Some(t)
            }
            Expr::Field { base, field, .. } => {
                let Expr::Var(v, _) = base.as_ref() else {
                    return None;
                };
                let key = LengthKey::Field(kind, v.id, field.clone());
                if let Some(t) = self.lengths.get(&key) {
                    return Some(t.clone());
                }
                let idx = self.lengths.len() + 1;
                let name = format!("k!len_{}_f{}", kind.tag(), idx);
                let t = self.declare_int(&name, Some(IntWidth::U64));
                self.lengths.insert(key, t.clone());
                Some(t)
            }
            _ => None,
        }
    }

    /// If `expr` is an indexed lookup (`Str::byte_at`, `Bytes::get`, `List::get`), returns
    /// `(kind, container_expr, index_expr)`.
    pub(crate) fn indexed_get(expr: &Expr) -> Option<(LengthKind, &Expr, &Expr)> {
        let Expr::QualCall {
            target: QualTarget::Builtin(op),
            args: Some(args),
            ..
        } = expr
        else {
            return None;
        };
        let [container, idx] = args.as_slice() else {
            return None;
        };
        let kind = match op {
            BuiltinOp::StrByteAt => LengthKind::Str,
            BuiltinOp::BytesGet => LengthKind::Bytes,
            BuiltinOp::ListGet => LengthKind::List,
            _ => return None,
        };
        Some((kind, container, idx))
    }

    fn fresh(&mut self, ty: &CoreTy) -> Option<String> {
        self.approximated = true;
        self.fresh += 1;
        let name = format!("k!fresh{}", self.fresh);
        self.declare(&name, ty)
    }

    /// Encodes `e`, over-approximating unsupported subterms; `None` when the sort of `e` itself
    /// is outside the fragment.
    pub(crate) fn expr(&mut self, e: &Expr) -> Option<String> {
        match e {
            Expr::Int(n, _) => Some(smt_int(*n)),
            Expr::Bool(b, _) => Some(b.to_string()),
            Expr::Var(v, ty) => {
                if let Some(t) = self.env.get(&v.id) {
                    return Some(t.clone());
                }
                let t = self.fresh(ty)?;
                self.env.insert(v.id, t.clone());
                Some(t)
            }
            Expr::Field {
                base,
                field,
                result_ty,
            } => {
                let Expr::Var(v, _) = base.as_ref() else {
                    return self.fresh(result_ty);
                };
                let key = (v.id, field.clone());
                if let Some(t) = self.fields.get(&key) {
                    return Some(t.clone());
                }
                let t = self.fresh(result_ty)?;
                self.fields.insert(key, t.clone());
                Some(t)
            }
            Expr::Unary {
                op,
                expr,
                result_ty,
            } => {
                let inner = self.expr(expr);
                match (op, result_ty, inner) {
                    (UnOp::Not, CoreTy::Bool, Some(t)) => Some(format!("(not {t})")),
                    (UnOp::Neg, CoreTy::Int(IntWidth::I64 | IntWidth::Int), Some(t)) => {
                        Some(format!("(- {t})"))
                    }
                    _ => self.fresh(result_ty),
                }
            }
            Expr::Binary {
                op,
                mode,
                lhs,
                rhs,
                result_ty,
            } => self.binary(*op, *mode, lhs, rhs, result_ty),
            Expr::If {
                cond,
                then_br,
                else_br,
                result_ty,
                ..
            } => {
                let c = self.expr(cond);
                let t = self.expr(then_br);
                let f = self.expr(else_br);
                match (c, t, f) {
                    (Some(c), Some(t), Some(f)) => Some(format!("(ite {c} {t} {f})")),
                    _ => self.fresh(result_ty),
                }
            }
            Expr::Let {
                pat, value, body, ..
            } => {
                if let Pat::Bind(v) = pat {
                    match self.expr(value) {
                        Some(t) => {
                            self.env.insert(v.id, t);
                        }
                        None => {
                            self.env.remove(&v.id);
                        }
                    }
                }
                self.expr(body)
            }
            Expr::QualCall {
                target: QualTarget::Builtin(op),
                args: Some(args),
                result_ty,
                ..
            } => {
                let len_kind = match op {
                    BuiltinOp::StrLen => Some(LengthKind::Str),
                    BuiltinOp::BytesLen => Some(LengthKind::Bytes),
                    BuiltinOp::ListLen => Some(LengthKind::List),
                    _ => None,
                };
                if let (Some(kind), [arg]) = (len_kind, args.as_slice())
                    && let Some(t) = self.length_of(kind, arg)
                {
                    return Some(t);
                }
                self.fresh(result_ty)
            }
            other => self.fresh(other.ty()),
        }
    }

    fn binary(
        &mut self,
        op: BinOp,
        mode: BinaryMode,
        lhs: &Expr,
        rhs: &Expr,
        result_ty: &CoreTy,
    ) -> Option<String> {
        if matches!(op, BinOp::Eq | BinOp::Ne) {
            let get_vs_none = if matches!(rhs, Expr::None(_)) {
                Self::indexed_get(lhs)
            } else if matches!(lhs, Expr::None(_)) {
                Self::indexed_get(rhs)
            } else {
                None
            };
            if let Some((kind, container, idx)) = get_vs_none
                && let (Some(len_t), Some(idx_t)) = (self.length_of(kind, container), self.expr(idx))
            {
                return Some(if op == BinOp::Eq {
                    format!("(>= {idx_t} {len_t})")
                } else {
                    format!("(< {idx_t} {len_t})")
                });
            }
        }
        let int_operands = matches!(lhs.ty(), CoreTy::Int(_)) && matches!(rhs.ty(), CoreTy::Int(_));
        let bool_operands = matches!(lhs.ty(), CoreTy::Bool) && matches!(rhs.ty(), CoreTy::Bool);
        let smt_op = match (op, mode) {
            (BinOp::And, _) if bool_operands => "and",
            (BinOp::Or, _) if bool_operands => "or",
            (BinOp::Implies, _) if bool_operands => "=>",
            (BinOp::Eq, _) if int_operands || bool_operands => "=",
            (BinOp::Ne, _) if int_operands || bool_operands => "distinct",
            (BinOp::Lt, _) if int_operands => "<",
            (BinOp::Le, _) if int_operands => "<=",
            (BinOp::Gt, _) if int_operands => ">",
            (BinOp::Ge, _) if int_operands => ">=",
            (BinOp::Add, BinaryMode::Numeric(_)) => "+",
            (BinOp::Sub, BinaryMode::Numeric(_)) => "-",
            (BinOp::Mul, BinaryMode::Numeric(_)) => "*",
            (BinOp::Div, BinaryMode::Numeric(w)) if unsigned(w) => "div",
            (BinOp::Rem, BinaryMode::Numeric(w)) if unsigned(w) => "mod",
            _ => return self.fresh(result_ty),
        };
        let a = self.expr(lhs);
        let b = self.expr(rhs);
        match (a, b) {
            (Some(a), Some(b)) => Some(format!("({smt_op} {a} {b})")),
            _ => self.fresh(result_ty),
        }
    }

    pub(crate) fn has_asserts(&self) -> bool {
        !self.asserts.is_empty()
    }

    /// Declarations and assertions without `(set-logic ...)` or `(check-sat)`, suitable for
    /// wrapping in `(push)` / `(pop)` inside a batched Z3 session.
    pub(crate) fn body(&self) -> String {
        let mut out = self.decls.clone();
        for a in &self.asserts {
            let _ = writeln!(out, "(assert {a})");
        }
        out
    }

    /// The `check-sat` script of every declaration and assertion.
    pub(crate) fn script(&self) -> String {
        let mut out = String::from("(set-logic ALL)\n");
        out.push_str(&self.body());
        out.push_str("(check-sat)\n");
        out
    }
}

fn run_z3_script(script: &str, wall_guard: Duration) -> Result<kayo_process::ProcessOutput, String> {
    let z3 = kayo_process::tools::resolved_z3()
        .ok_or_else(|| "z3 binary not found on PATH or KAYO_Z3_BIN".to_owned())?;
    ProcessSpec::new(&z3.path)
        .args(["-in", "-smt2"])
        .stdin_bytes(script.as_bytes().to_vec())
        .timeout(wall_guard)
        .run()
        .map_err(|e| format!("z3: {e}"))
}

/// Runs `bodies` through a single `z3` process using `(push)` / `(pop)` with a deterministic
/// `:rlimit`. Fails closed if Z3 does not emit exactly one answer per body.
pub(crate) fn check_sat_batch(
    bodies: &[String],
    _per_query_timeout_ms: u32,
) -> Result<Vec<SatAnswer>, String> {
    if bodies.is_empty() {
        return Ok(Vec::new());
    }
    let mut script = format!("(set-logic ALL)\n(set-option :rlimit {Z3_DEFAULT_RLIMIT})\n");
    for body in bodies {
        script.push_str("(push)\n");
        script.push_str(body);
        script.push_str("(check-sat)\n(pop)\n");
    }
    let out = run_z3_script(&script, Duration::from_secs(90))?;
    let text = String::from_utf8_lossy(&out.stdout);
    let mut answers = Vec::with_capacity(bodies.len());
    for line in text.lines().map(str::trim).filter(|l| !l.is_empty()) {
        match line {
            "sat" => answers.push(SatAnswer::Sat),
            "unsat" => answers.push(SatAnswer::Unsat),
            "unknown" | "timeout" => answers.push(SatAnswer::Unknown),
            other => {
                return Err(format!(
                    "z3 batch returned unexpected line `{other}` ({}): {}",
                    out.status,
                    out.stderr_lossy()
                ));
            }
        }
    }
    if answers.len() != bodies.len() {
        return Err(format!(
            "z3 batch returned {} answer(s) for {} query/queries",
            answers.len(),
            bodies.len()
        ));
    }
    Ok(answers)
}

/// Runs `script` through `z3` with deterministic `:rlimit` and returns the first `check-sat` answer.
pub(crate) fn check_sat(script: &str) -> Result<SatAnswer, String> {
    let bounded = format!("(set-option :rlimit {Z3_DEFAULT_RLIMIT})\n{script}");
    let out = run_z3_script(&bounded, Duration::from_secs(120))?;
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    match text.lines().map(str::trim).find(|l| !l.is_empty()) {
        Some("sat") => Ok(SatAnswer::Sat),
        Some("unsat") => Ok(SatAnswer::Unsat),
        Some("unknown" | "timeout") => Ok(SatAnswer::Unknown),
        _ => Err(format!(
            "z3 gave no check-sat answer ({}): {text}{}",
            out.status,
            out.stderr_lossy()
        )),
    }
}

/// Runs `script` with deterministic `:rlimit` and, when `sat`, reads the model values of `vars`
/// (integers in decimal, Booleans as `true` / `false`).
pub(crate) fn check_sat_values(
    script: &str,
    vars: &[String],
) -> Result<(SatAnswer, BTreeMap<String, String>), String> {
    let mut full = format!("(set-option :rlimit {Z3_DEFAULT_RLIMIT})\n{script}");
    if !vars.is_empty() {
        let _ = writeln!(full, "(get-value ({}))", vars.join(" "));
    }
    let out = run_z3_script(&full, Duration::from_secs(120))?;
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    let mut lines = text.lines().map(str::trim).filter(|l| !l.is_empty());
    let answer = match lines.next() {
        Some("sat") => SatAnswer::Sat,
        Some("unsat") => return Ok((SatAnswer::Unsat, BTreeMap::new())),
        Some("unknown" | "timeout") => return Ok((SatAnswer::Unknown, BTreeMap::new())),
        _ => return Err(format!("z3 gave no check-sat answer: {text}")),
    };
    let rest: String = lines.collect::<Vec<_>>().join(" ");
    Ok((answer, parse_values(&rest)))
}

fn parse_values(text: &str) -> BTreeMap<String, String> {
    let spaced = text.replace('(', " ( ").replace(')', " ) ");
    let toks: Vec<&str> = spaced.split_whitespace().collect();
    let mut out = BTreeMap::new();
    let mut i = 1;
    while toks.get(i) == Some(&"(") {
        let Some(name) = toks.get(i + 1) else { break };
        let (value, next) = match (toks.get(i + 2), toks.get(i + 3), toks.get(i + 4)) {
            (Some(&"("), Some(&"-"), Some(n)) => (format!("-{n}"), i + 7),
            (Some(v), Some(&")"), _) => ((*v).to_owned(), i + 4),
            _ => break,
        };
        out.insert((*name).to_owned(), value);
        i = next;
    }
    out
}

/// BLAKE3 digest (hex) of an SMT query under domain `context`.
pub(crate) fn query_digest(context: &str, script: &str) -> String {
    let mut h = blake3::Hasher::new_derive_key(context);
    h.update(script.as_bytes());
    h.finalize().to_hex().to_string()
}
