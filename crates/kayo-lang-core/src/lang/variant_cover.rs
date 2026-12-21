#![forbid(unsafe_code)]
//! Decoded-but-unhandled variant check (zoom-in F §3.4).
//!
//! * A variant `E::c` is **decoded** when a function, constant, test or grammar production
//!   constructs it. Rule bodies do not count: a rule producing `E::c` is a transition, not a
//!   decoder.
//! * A **discriminated position** of a machine is a tape-pattern path at which some rule matches
//!   a constructor of `E` or binds a value of type `E`.
//! * `E::c` is **unhandled** when, at every discriminated position of `E`, every rule of the
//!   machine definitely refuses a configuration holding `E::c` there: the rule's pattern demands
//!   a different constructor on the path, or the rule binds the position and one of its `where`
//!   clauses, tape updates or state target partially evaluates to a definite failure
//!   (`requires false`, a refuted `let`, or a propagated `None`/`Err`) with the binder set to
//!   `E::c`.
//!
//! The partial evaluator is three-valued and depth-bounded (8 nested calls). Anything it cannot
//! decide counts as handled, so relative to these definitions the check has no false positives;
//! it can miss cases.
//!
//! [`check_variant_cover`] reports every machine. `check_and_elaborate` enforces the check (as
//! `unhandled-variant` / `stale-stuck-optout` refusals) only for machines that carry at least
//! one `#[stuck(E::c, reason = "…")]` opt-out.

use std::collections::{BTreeMap, BTreeSet};

use super::ast::{BinOp, GrammarRhs, MachineDecl, Program, StuckOptOut, TopItem, TypeExpr, UnOp};
use super::core_ir::{
    BinaryMode, CalleeTarget, CoreExpr, CoreFieldPat, CoreFn, CoreMachine, CorePat, CoreProgram,
    CoreRule, CtorOwner, EnumDecl, FnOrigin, QualTarget, QueryClause, StructDecl, TryKind,
    VariantKind, WhereClause,
};
use super::span::{LangError, Span};

/// Maximum nesting of user-function calls the partial evaluator unfolds.
const DEPTH: u32 = 8;

/// One finding of the variant-cover check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VariantCoverFinding {
    /// `unhandled-variant` or `stale-stuck-optout`.
    pub code: &'static str,
    /// Machine name.
    pub machine: String,
    /// Enum name.
    pub enum_name: String,
    /// Variant name.
    pub variant: String,
    /// Human-readable message.
    pub message: String,
    /// Machine span (`unhandled-variant`) or opt-out attribute span (`stale-stuck-optout`).
    pub span: Span,
}

/// Run the check over every machine of `core`, honouring the `#[stuck]` opt-outs of `program`.
#[must_use]
pub fn check_variant_cover(program: &Program, core: &CoreProgram) -> Vec<VariantCoverFinding> {
    let decls = machine_decls(program);
    let ctx = Ctx::new(core);
    core.machines
        .iter()
        .flat_map(|m| ctx.check_machine(m, decls.get(m.name.as_str()).copied()))
        .collect()
}

/// Enforce the check for machines that carry at least one `#[stuck]` opt-out.
///
/// # Errors
///
/// Returns `unhandled-variant` when an opted-in machine leaves a decoded variant unhandled, and
/// `stale-stuck-optout` when one of its opt-outs suppresses nothing.
pub(crate) fn enforce_opted_in(program: &Program, core: &CoreProgram) -> Result<(), LangError> {
    let decls = machine_decls(program);
    if decls.values().all(|d| d.stuck.is_empty()) {
        return Ok(());
    }
    let ctx = Ctx::new(core);
    for m in &core.machines {
        let Some(decl) = decls.get(m.name.as_str()).copied() else {
            continue;
        };
        if decl.stuck.is_empty() {
            continue;
        }
        let findings = ctx.check_machine(m, Some(decl));
        if let Some(f) = findings.iter().find(|f| f.code == "unhandled-variant") {
            return Err(LangError::refusal("unhandled-variant", f.span, f.message.clone()));
        }
        if let Some(f) = findings.first() {
            return Err(LangError::refusal("stale-stuck-optout", f.span, f.message.clone()));
        }
    }
    Ok(())
}

fn machine_decls(program: &Program) -> BTreeMap<&str, &MachineDecl> {
    program
        .items
        .iter()
        .filter_map(|it| match it {
            TopItem::Machine(m) => Some((m.name.as_str(), m)),
            _ => None,
        })
        .collect()
}

/// One step from a tape value towards a discriminated position.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Step {
    /// Tuple argument `i` of constructor `variant`.
    Arg(String, usize),
    /// Named field of struct constructor `variant`.
    Field(String, String),
    /// Named field of a record struct.
    StructField(String),
    Head,
    Tail,
    Fst,
    Snd,
    Some,
    Ok,
    Err,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Position {
    tape: String,
    path: Vec<Step>,
    enum_name: String,
}

/// Position accumulator for one tape pattern.
struct Walk<'w> {
    tape: &'w str,
    path: Vec<Step>,
    out: &'w mut BTreeSet<Position>,
}

impl Walk<'_> {
    fn mark(&mut self, enum_name: String) {
        self.out.insert(Position {
            tape: self.tape.to_owned(),
            path: self.path.clone(),
            enum_name,
        });
    }
}

/// Abstract value of the partial evaluator.
#[derive(Debug, Clone, PartialEq, Eq)]
enum AbsVal {
    Unknown,
    Bool(bool),
    /// `args: None` when the payload is unknown.
    Ctor {
        variant: String,
        args: Option<Vec<AbsVal>>,
    },
    NoneV,
    SomeV(Box<AbsVal>),
    OkV(Box<AbsVal>),
    ErrV(Box<AbsVal>),
    Pair(Box<AbsVal>, Box<AbsVal>),
}

/// Evaluation outcome: a value, or a definite `?` propagation.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Flow {
    V(AbsVal),
    Prop(TryKind),
}

const UNKNOWN: Flow = Flow::V(AbsVal::Unknown);

impl Flow {
    fn map(self, f: impl FnOnce(AbsVal) -> AbsVal) -> Self {
        match self {
            Self::V(v) => Self::V(f(v)),
            p @ Self::Prop(_) => p,
        }
    }

    fn from_result(r: Result<AbsVal, TryKind>) -> Self {
        match r {
            Ok(v) => Self::V(v),
            Err(k) => Self::Prop(k),
        }
    }
}

/// Three-valued pattern-match result.
enum Tri {
    Yes(Vec<(u32, AbsVal)>),
    No,
    Maybe,
}

/// Where a rule's pattern leaves a position.
#[derive(Debug, PartialEq, Eq)]
enum Reach {
    /// The pattern cannot match a configuration holding the target variant there.
    Refuses,
    /// The pattern binds the position to this binder.
    Binder(u32),
    /// The pattern may match.
    Open,
}

type Env = BTreeMap<u32, AbsVal>;

fn list_elem(ty: Option<&TypeExpr>) -> Option<&TypeExpr> {
    match ty {
        Some(TypeExpr::List(t)) => Some(t.as_ref()),
        _ => None,
    }
}

fn option_inner(ty: Option<&TypeExpr>) -> Option<&TypeExpr> {
    match ty {
        Some(TypeExpr::Option(t)) => Some(t.as_ref()),
        _ => None,
    }
}

fn result_parts(ty: Option<&TypeExpr>) -> (Option<&TypeExpr>, Option<&TypeExpr>) {
    match ty {
        Some(TypeExpr::Result(t, e)) => (Some(t.as_ref()), Some(e.as_ref())),
        _ => (None, None),
    }
}

fn tuple_parts(ty: Option<&TypeExpr>) -> (Option<&TypeExpr>, Option<&TypeExpr>) {
    match ty {
        Some(TypeExpr::Tuple(a, b, _)) => (Some(a.as_ref()), Some(b.as_ref())),
        _ => (None, None),
    }
}

struct Ctx<'c> {
    enums: BTreeMap<&'c str, &'c EnumDecl>,
    structs: BTreeMap<&'c str, &'c StructDecl>,
    fns: BTreeMap<&'c str, &'c CoreFn>,
    decoded: BTreeSet<(String, String)>,
}

impl<'c> Ctx<'c> {
    fn new(core: &'c CoreProgram) -> Self {
        Self {
            enums: core.enums.iter().map(|e| (e.name.as_str(), e)).collect(),
            structs: core.structs.iter().map(|s| (s.name.as_str(), s)).collect(),
            fns: core.fns.iter().map(|f| (f.name.as_str(), f)).collect(),
            decoded: decoded_variants(core),
        }
    }

    fn check_machine(
        &self,
        m: &CoreMachine,
        decl: Option<&MachineDecl>,
    ) -> Vec<VariantCoverFinding> {
        let span = decl.map_or_else(Span::default, |d| d.span);
        let stuck: &[StuckOptOut] = decl.map_or(&[][..], |d| d.stuck.as_slice());
        let mut used = vec![false; stuck.len()];
        let mut out = Vec::new();
        let positions = self.positions(m);
        let mut by_enum: BTreeMap<&str, Vec<&Position>> = BTreeMap::new();
        for pos in &positions {
            by_enum.entry(pos.enum_name.as_str()).or_default().push(pos);
        }
        for (enum_name, group) in by_enum {
            let (Some(e), Some(pos)) = (self.enums.get(enum_name), group.first()) else {
                continue;
            };
            for v in &e.variants {
                let key = (e.name.clone(), v.name.clone());
                if !self.decoded.contains(&key)
                    || !group
                        .iter()
                        .all(|p| m.rules.iter().all(|r| self.rule_refuses(r, p, &v.name)))
                {
                    continue;
                }
                if let Some(i) = stuck
                    .iter()
                    .position(|s| s.enum_name == e.name && s.variant == v.name)
                {
                    used[i] = true;
                    continue;
                }
                out.push(VariantCoverFinding {
                    code: "unhandled-variant",
                    machine: m.name.clone(),
                    enum_name: e.name.clone(),
                    variant: v.name.clone(),
                    message: format!(
                        "{}::{} decoded but no rule of {} can step it (tape `{}`, path {:?})",
                        e.name, v.name, m.name, pos.tape, pos.path
                    ),
                    span,
                });
            }
        }
        for (s, _) in stuck.iter().zip(&used).filter(|(_, u)| !**u) {
            out.push(VariantCoverFinding {
                code: "stale-stuck-optout",
                machine: m.name.clone(),
                enum_name: s.enum_name.clone(),
                variant: s.variant.clone(),
                message: format!(
                    "`#[stuck({}::{})]` on machine {} suppresses nothing: that variant is not decoded-but-unhandled",
                    s.enum_name, s.variant, m.name
                ),
                span: s.span,
            });
        }
        out
    }

    // ---- discriminated positions -------------------------------------------------------

    fn positions(&self, m: &CoreMachine) -> BTreeSet<Position> {
        let mut out = BTreeSet::new();
        for r in &m.rules {
            for d in &r.diffs {
                let ty = m.tapes.iter().find(|t| t.name == d.tape).map(|t| &t.ty);
                let mut w = Walk {
                    tape: &d.tape,
                    path: Vec::new(),
                    out: &mut out,
                };
                self.walk(&d.pat, ty, &mut w);
            }
        }
        out
    }

    fn enum_of(&self, ty: Option<&TypeExpr>) -> Option<String> {
        match ty {
            Some(TypeExpr::Named(n, _)) if self.enums.contains_key(n.as_str()) => Some(n.clone()),
            _ => None,
        }
    }

    fn variant_kind(&self, enum_name: &str, variant: &str) -> Option<&'c VariantKind> {
        self.enums
            .get(enum_name)?
            .variants
            .iter()
            .find(|v| v.name == variant)
            .map(|v| &v.kind)
    }

    fn arg_ty(&self, enum_name: &str, variant: &str, i: usize) -> Option<&'c TypeExpr> {
        match self.variant_kind(enum_name, variant)? {
            VariantKind::Tuple(tys) => tys.get(i),
            VariantKind::Unit | VariantKind::Struct(_) => None,
        }
    }

    fn field_ty(&self, enum_name: &str, variant: &str, field: &str) -> Option<&'c TypeExpr> {
        match self.variant_kind(enum_name, variant)? {
            VariantKind::Struct(fs) => fs.iter().find(|f| f.name == field).map(|f| &f.ty),
            VariantKind::Unit | VariantKind::Tuple(_) => None,
        }
    }

    fn struct_field_ty(&self, name: Option<&str>, field: &str) -> Option<&'c TypeExpr> {
        self.structs
            .get(name?)?
            .fields
            .iter()
            .find(|f| f.name == field)
            .map(|f| &f.ty)
    }

    fn mark_ty(&self, ty: Option<&TypeExpr>, w: &mut Walk<'_>) {
        if let Some(e) = self.enum_of(ty) {
            w.mark(e);
        }
    }

    fn descend(&self, step: Step, p: &CorePat, ty: Option<&TypeExpr>, w: &mut Walk<'_>) {
        w.path.push(step);
        self.walk(p, ty, w);
        w.path.pop();
    }

    fn walk(&self, pat: &CorePat, ty: Option<&TypeExpr>, w: &mut Walk<'_>) {
        match pat {
            CorePat::Ctor {
                enum_name,
                owner: CtorOwner::Enum,
                variant,
                args,
            } => {
                w.mark(enum_name.clone());
                for (i, a) in args.iter().enumerate() {
                    let t = self.arg_ty(enum_name, variant, i);
                    self.descend(Step::Arg(variant.clone(), i), a, t, w);
                }
            }
            CorePat::CtorStruct {
                enum_name,
                owner: CtorOwner::Enum,
                variant,
                fields,
            } => {
                w.mark(enum_name.clone());
                for fp in fields {
                    match fp {
                        CoreFieldPat::Named(f, p) => {
                            let t = self.field_ty(enum_name, variant, f);
                            self.descend(Step::Field(variant.clone(), f.clone()), p, t, w);
                        }
                        CoreFieldPat::Shorthand(id) => {
                            let t = self.field_ty(enum_name, variant, &id.name_hint);
                            w.path.push(Step::Field(variant.clone(), id.name_hint.clone()));
                            self.mark_ty(t, w);
                            w.path.pop();
                        }
                        CoreFieldPat::Rest => {}
                    }
                }
            }
            CorePat::Struct { name, fields } => {
                let name = name.as_deref().or(match ty {
                    Some(TypeExpr::Named(n, _)) => Some(n.as_str()),
                    _ => None,
                });
                for fp in fields {
                    match fp {
                        CoreFieldPat::Named(f, p) => {
                            let t = self.struct_field_ty(name, f);
                            self.descend(Step::StructField(f.clone()), p, t, w);
                        }
                        CoreFieldPat::Shorthand(id) => {
                            let t = self.struct_field_ty(name, &id.name_hint);
                            w.path.push(Step::StructField(id.name_hint.clone()));
                            self.mark_ty(t, w);
                            w.path.pop();
                        }
                        CoreFieldPat::Rest => {}
                    }
                }
            }
            CorePat::Bind(_) => self.mark_ty(ty, w),
            CorePat::At(_, p) => {
                self.mark_ty(ty, w);
                self.walk(p, ty, w);
            }
            CorePat::Or(a, b) => {
                self.walk(a, ty, w);
                self.walk(b, ty, w);
            }
            CorePat::ListCons { head, tail } => {
                self.descend(Step::Head, head, list_elem(ty), w);
                self.descend(Step::Tail, tail, ty, w);
            }
            CorePat::ListSingle(p) => self.descend(Step::Head, p, list_elem(ty), w),
            CorePat::Tuple(a, b) => {
                let (ta, tb) = tuple_parts(ty);
                self.descend(Step::Fst, a, ta, w);
                self.descend(Step::Snd, b, tb, w);
            }
            CorePat::Some(p) => self.descend(Step::Some, p, option_inner(ty), w),
            CorePat::Ok(p) => self.descend(Step::Ok, p, result_parts(ty).0, w),
            CorePat::Err(p) => self.descend(Step::Err, p, result_parts(ty).1, w),
            _ => {}
        }
    }

    // ---- refusal -----------------------------------------------------------------------

    fn rule_refuses(&self, r: &CoreRule, pos: &Position, variant: &str) -> bool {
        let Some(d) = r.diffs.iter().find(|d| d.tape == pos.tape) else {
            return false;
        };
        match reach(&d.pat, &pos.path, variant) {
            Reach::Refuses => true,
            Reach::Binder(id) => self.rule_fails(r, id, variant),
            Reach::Open => false,
        }
    }

    /// `true` when `r` definitely fails with binder `id` set to the target variant.
    fn rule_fails(&self, rule: &CoreRule, id: u32, variant: &str) -> bool {
        let mut env = Env::new();
        env.insert(
            id,
            AbsVal::Ctor {
                variant: variant.to_owned(),
                args: None,
            },
        );
        for wc in &rule.where_clauses {
            match wc {
                WhereClause::Requires(expr) => match self.eval(expr, &env, 0) {
                    Flow::Prop(_) | Flow::V(AbsVal::Bool(false)) => return true,
                    Flow::V(_) => {}
                },
                WhereClause::Let(pat, expr) => match self.eval(expr, &env, 0) {
                    Flow::Prop(_) => return true,
                    Flow::V(val) => match pat_match(pat, &val) {
                        Tri::No => return true,
                        Tri::Yes(binds) => env.extend(binds),
                        Tri::Maybe => {}
                    },
                },
                WhereClause::Emit(expr) => {
                    if matches!(self.eval(expr, &env, 0), Flow::Prop(_)) {
                        return true;
                    }
                }
            }
        }
        rule.diffs
            .iter()
            .filter_map(|d| d.after.as_ref())
            .chain(rule.state_trans.as_ref().map(|s| &s.to))
            .chain(rule.ret_expr.as_ref())
            .any(|x| matches!(self.eval(x, &env, 0), Flow::Prop(_)))
    }

    // ---- partial evaluator -------------------------------------------------------------

    fn strict(&self, x: &CoreExpr, env: &Env, depth: u32) -> Result<AbsVal, TryKind> {
        match self.eval(x, env, depth) {
            Flow::V(v) => Ok(v),
            Flow::Prop(k) => Err(k),
        }
    }

    fn eval_all<'x>(
        &self,
        xs: impl IntoIterator<Item = &'x CoreExpr>,
        env: &Env,
        depth: u32,
    ) -> Result<Vec<AbsVal>, TryKind> {
        xs.into_iter().map(|x| self.strict(x, env, depth)).collect()
    }

    fn eval(&self, x: &CoreExpr, env: &Env, depth: u32) -> Flow {
        match x {
            CoreExpr::Bool(b, _) => Flow::V(AbsVal::Bool(*b)),
            CoreExpr::Var(v, _) => Flow::V(env.get(&v.id).cloned().unwrap_or(AbsVal::Unknown)),
            CoreExpr::None(_) => Flow::V(AbsVal::NoneV),
            CoreExpr::Some(e, _) => self.eval(e, env, depth).map(|v| AbsVal::SomeV(Box::new(v))),
            CoreExpr::Ok(e, _) => self.eval(e, env, depth).map(|v| AbsVal::OkV(Box::new(v))),
            CoreExpr::Err(e, _) => self.eval(e, env, depth).map(|v| AbsVal::ErrV(Box::new(v))),
            CoreExpr::Tuple(a, b, _) => Flow::from_result(
                self.strict(a, env, depth)
                    .and_then(|l| self.strict(b, env, depth).map(|r| (l, r)))
                    .map(|(l, r)| AbsVal::Pair(Box::new(l), Box::new(r))),
            ),
            CoreExpr::QualCall { target, args, .. } => {
                match (self.eval_all(args.iter().flatten(), env, depth), target) {
                    (Err(k), _) => Flow::Prop(k),
                    (
                        Ok(vals),
                        QualTarget::Ctor {
                            owner: CtorOwner::Enum,
                            variant,
                            ..
                        },
                    ) => Flow::V(AbsVal::Ctor {
                        variant: variant.clone(),
                        args: Some(vals),
                    }),
                    (Ok(_), _) => UNKNOWN,
                }
            }
            CoreExpr::CtorStruct {
                owner,
                variant,
                fields,
                ..
            } => match (self.eval_all(fields.iter().map(|(_, e)| e), env, depth), owner) {
                (Err(k), _) => Flow::Prop(k),
                (Ok(_), CtorOwner::Enum) => Flow::V(AbsVal::Ctor {
                    variant: variant.clone(),
                    args: None,
                }),
                (Ok(_), CtorOwner::MachineState) => UNKNOWN,
            },
            CoreExpr::Call { target, args, .. } => self.call(target, args, env, depth),
            CoreExpr::Try(e, _, _) => self.eval_try(e, env, depth),
            CoreExpr::If {
                cond,
                then_br,
                else_br,
                ..
            } => match self.eval(cond, env, depth) {
                Flow::V(AbsVal::Bool(true)) => self.eval(then_br, env, depth),
                Flow::V(AbsVal::Bool(false)) => self.eval(else_br, env, depth),
                p @ Flow::Prop(_) => p,
                Flow::V(_) => UNKNOWN,
            },
            CoreExpr::Match {
                scrutinee, arms, ..
            } => self.eval_match(scrutinee, arms, env, depth),
            CoreExpr::Let {
                pat, value, body, ..
            } => self.eval_let(pat, value, body, env, depth),
            CoreExpr::Binary {
                op, mode, lhs, rhs, ..
            } => self.eval_binary(*op, *mode, lhs, rhs, env, depth),
            CoreExpr::Unary { op, expr, .. } => match (op, self.eval(expr, env, depth)) {
                (UnOp::Not, Flow::V(AbsVal::Bool(b))) => Flow::V(AbsVal::Bool(!b)),
                (_, p @ Flow::Prop(_)) => p,
                (_, Flow::V(_)) => UNKNOWN,
            },
            CoreExpr::IsPat { expr, pat, .. } => match self.eval(expr, env, depth) {
                Flow::V(v) => match pat_match(pat, &v) {
                    Tri::Yes(_) => Flow::V(AbsVal::Bool(true)),
                    Tri::No => Flow::V(AbsVal::Bool(false)),
                    Tri::Maybe => UNKNOWN,
                },
                p @ Flow::Prop(_) => p,
            },
            _ => UNKNOWN,
        }
    }

    fn eval_try(&self, e: &CoreExpr, env: &Env, depth: u32) -> Flow {
        match self.eval(e, env, depth) {
            Flow::V(AbsVal::NoneV) => Flow::Prop(TryKind::Option),
            Flow::V(AbsVal::ErrV(_)) => Flow::Prop(TryKind::Result),
            Flow::V(AbsVal::SomeV(v) | AbsVal::OkV(v)) => Flow::V(*v),
            p @ Flow::Prop(_) => p,
            Flow::V(_) => UNKNOWN,
        }
    }

    fn eval_let(
        &self,
        pat: &CorePat,
        value: &CoreExpr,
        body: &CoreExpr,
        env: &Env,
        depth: u32,
    ) -> Flow {
        match self.eval(value, env, depth) {
            Flow::V(v) => match pat_match(pat, &v) {
                Tri::Yes(b) => {
                    let mut inner = env.clone();
                    inner.extend(b);
                    self.eval(body, &inner, depth)
                }
                Tri::No | Tri::Maybe => UNKNOWN,
            },
            p @ Flow::Prop(_) => p,
        }
    }

    fn call(&self, target: &CalleeTarget, args: &[CoreExpr], env: &Env, depth: u32) -> Flow {
        let vals = match self.eval_all(args, env, depth) {
            Ok(v) => v,
            Err(k) => return Flow::Prop(k),
        };
        let CalleeTarget::Fn(name) = target else {
            return UNKNOWN;
        };
        let Some(f) = self.fns.get(name.as_str()) else {
            return UNKNOWN;
        };
        if depth >= DEPTH || f.requires.is_some() {
            return UNKNOWN;
        }
        let callee: Env = f.params.iter().map(|p| p.id).zip(vals).collect();
        match self.eval(&f.body, &callee, depth + 1) {
            Flow::Prop(TryKind::Option) => Flow::V(AbsVal::NoneV),
            Flow::Prop(TryKind::Result) => Flow::V(AbsVal::ErrV(Box::new(AbsVal::Unknown))),
            v @ Flow::V(_) => v,
        }
    }

    fn eval_match(
        &self,
        scrutinee: &CoreExpr,
        arms: &[(CorePat, CoreExpr)],
        env: &Env,
        depth: u32,
    ) -> Flow {
        let v = match self.eval(scrutinee, env, depth) {
            Flow::V(v) => v,
            p @ Flow::Prop(_) => return p,
        };
        for (p, body) in arms {
            match pat_match(p, &v) {
                Tri::No => {}
                Tri::Yes(b) => {
                    let mut inner = env.clone();
                    inner.extend(b);
                    return self.eval(body, &inner, depth);
                }
                Tri::Maybe => return UNKNOWN,
            }
        }
        UNKNOWN
    }

    fn eval_binary(
        &self,
        op: BinOp,
        mode: BinaryMode,
        lhs: &CoreExpr,
        rhs: &CoreExpr,
        env: &Env,
        depth: u32,
    ) -> Flow {
        if mode == BinaryMode::Logical {
            let dominant = match op {
                BinOp::And => false,
                BinOp::Or => true,
                _ => return UNKNOWN,
            };
            return match self.eval(lhs, env, depth) {
                Flow::V(AbsVal::Bool(b)) if b == dominant => Flow::V(AbsVal::Bool(dominant)),
                Flow::V(AbsVal::Bool(_)) => self.eval(rhs, env, depth),
                p @ Flow::Prop(_) => p,
                Flow::V(_) => match self.eval(rhs, env, depth) {
                    Flow::V(AbsVal::Bool(b)) if b == dominant => Flow::V(AbsVal::Bool(dominant)),
                    _ => UNKNOWN,
                },
            };
        }
        let operands = self
            .strict(lhs, env, depth)
            .and_then(|l| self.strict(rhs, env, depth).map(|r| (l, r)));
        match operands {
            Err(k) => Flow::Prop(k),
            Ok((l, r)) => match (op, abs_eq(&l, &r)) {
                (BinOp::Eq, Some(eq)) => Flow::V(AbsVal::Bool(eq)),
                (BinOp::Ne, Some(eq)) => Flow::V(AbsVal::Bool(!eq)),
                _ => UNKNOWN,
            },
        }
    }
}

/// Definite structural equality of two abstract values, when decidable.
fn abs_eq(lhs: &AbsVal, rhs: &AbsVal) -> Option<bool> {
    match (lhs, rhs) {
        (AbsVal::Bool(lhs_b), AbsVal::Bool(rhs_b)) => Some(lhs_b == rhs_b),
        (
            AbsVal::Ctor {
                variant: lhs_var,
                args: lhs_args,
            },
            AbsVal::Ctor {
                variant: rhs_var,
                args: rhs_args,
            },
        ) => {
            if lhs_var != rhs_var {
                Some(false)
            } else if lhs_args.as_ref().is_some_and(Vec::is_empty)
                && rhs_args.as_ref().is_some_and(Vec::is_empty)
            {
                Some(true)
            } else {
                None
            }
        }
        (AbsVal::NoneV, AbsVal::NoneV) => Some(true),
        (AbsVal::NoneV, AbsVal::SomeV(_))
        | (AbsVal::SomeV(_), AbsVal::NoneV)
        | (AbsVal::OkV(_), AbsVal::ErrV(_))
        | (AbsVal::ErrV(_), AbsVal::OkV(_)) => Some(false),
        _ => None,
    }
}

/// Conjunction of sub-pattern results: any definite mismatch wins, then any `Maybe`.
fn all_of(parts: impl IntoIterator<Item = Tri>) -> Tri {
    let mut binds = Vec::new();
    let mut maybe = false;
    for p in parts {
        match p {
            Tri::No => return Tri::No,
            Tri::Maybe => maybe = true,
            Tri::Yes(b) => binds.extend(b),
        }
    }
    if maybe { Tri::Maybe } else { Tri::Yes(binds) }
}

fn pat_match(p: &CorePat, v: &AbsVal) -> Tri {
    match p {
        CorePat::Wild => Tri::Yes(Vec::new()),
        CorePat::Bind(id) => Tri::Yes(vec![(id.id, v.clone())]),
        CorePat::At(id, q) => match pat_match(q, v) {
            Tri::Yes(mut b) => {
                b.push((id.id, v.clone()));
                Tri::Yes(b)
            }
            other => other,
        },
        CorePat::Or(a, b) => match pat_match(a, v) {
            Tri::No => pat_match(b, v),
            other => other,
        },
        CorePat::Bool(b) => match v {
            AbsVal::Bool(x) if x == b => Tri::Yes(Vec::new()),
            AbsVal::Bool(_) => Tri::No,
            _ => Tri::Maybe,
        },
        CorePat::None => match v {
            AbsVal::NoneV => Tri::Yes(Vec::new()),
            AbsVal::SomeV(_) => Tri::No,
            _ => Tri::Maybe,
        },
        CorePat::Some(q) => match v {
            AbsVal::SomeV(x) => pat_match(q, x),
            AbsVal::NoneV => Tri::No,
            _ => Tri::Maybe,
        },
        CorePat::Ok(q) => match v {
            AbsVal::OkV(x) => pat_match(q, x),
            AbsVal::ErrV(_) => Tri::No,
            _ => Tri::Maybe,
        },
        CorePat::Err(q) => match v {
            AbsVal::ErrV(x) => pat_match(q, x),
            AbsVal::OkV(_) => Tri::No,
            _ => Tri::Maybe,
        },
        CorePat::Tuple(pat_a, pat_b) => match v {
            AbsVal::Pair(val_a, val_b) => all_of([pat_match(pat_a, val_a), pat_match(pat_b, val_b)]),
            _ => all_of([
                pat_match(pat_a, &AbsVal::Unknown),
                pat_match(pat_b, &AbsVal::Unknown),
            ]),
        },
        CorePat::Ctor { variant, args, .. } => match v {
            AbsVal::Ctor { variant: got, .. } if got != variant => Tri::No,
            AbsVal::Ctor { args: vals, .. } => all_of(args.iter().enumerate().map(|(i, q)| {
                let x = vals
                    .as_ref()
                    .and_then(|vs| vs.get(i))
                    .cloned()
                    .unwrap_or(AbsVal::Unknown);
                pat_match(q, &x)
            })),
            _ => Tri::Maybe,
        },
        CorePat::CtorStruct {
            variant, fields, ..
        } => match v {
            AbsVal::Ctor { variant: got, .. } if got != variant => Tri::No,
            AbsVal::Ctor { .. } => all_of(fields.iter().map(|fp| match fp {
                CoreFieldPat::Named(_, q) => pat_match(q, &AbsVal::Unknown),
                CoreFieldPat::Shorthand(id) => Tri::Yes(vec![(id.id, AbsVal::Unknown)]),
                CoreFieldPat::Rest => Tri::Yes(Vec::new()),
            })),
            _ => Tri::Maybe,
        },
        _ => Tri::Maybe,
    }
}

/// Follow `path` through a rule's tape pattern for a configuration holding `variant` at the end.
fn reach(pat: &CorePat, path: &[Step], variant: &str) -> Reach {
    let Some((step, rest)) = path.split_first() else {
        return match pat {
            CorePat::Ctor { variant: v, .. } | CorePat::CtorStruct { variant: v, .. } => {
                if v == variant { Reach::Open } else { Reach::Refuses }
            }
            CorePat::At(id, inner) => match reach(inner, path, variant) {
                Reach::Refuses => Reach::Refuses,
                Reach::Binder(_) | Reach::Open => Reach::Binder(id.id),
            },
            CorePat::Bind(id) => Reach::Binder(id.id),
            CorePat::Or(a, b) => either(reach(a, path, variant), reach(b, path, variant)),
            _ => Reach::Open,
        };
    };
    match (pat, step) {
        (CorePat::Ctor { variant: v, args, .. }, Step::Arg(want, i)) => {
            if v == want {
                args.get(*i).map_or(Reach::Open, |a| reach(a, rest, variant))
            } else {
                Reach::Refuses
            }
        }
        (CorePat::CtorStruct { variant: v, fields, .. }, Step::Field(want, f)) => {
            if v == want {
                reach_field(fields, f, rest, variant)
            } else {
                Reach::Refuses
            }
        }
        (CorePat::Struct { fields, .. }, Step::StructField(f)) => {
            reach_field(fields, f, rest, variant)
        }
        (CorePat::ListCons { head: p, .. } | CorePat::ListSingle(p), Step::Head)
        | (CorePat::ListCons { tail: p, .. }, Step::Tail)
        | (CorePat::Tuple(p, _), Step::Fst)
        | (CorePat::Tuple(_, p), Step::Snd)
        | (CorePat::Some(p), Step::Some)
        | (CorePat::Ok(p), Step::Ok)
        | (CorePat::Err(p), Step::Err) => reach(p, rest, variant),
        (CorePat::ListSingle(_), Step::Tail) if rest.first() == Some(&Step::Head) => {
            Reach::Refuses
        }
        (CorePat::ListEmpty, Step::Head | Step::Tail)
        | (CorePat::None, Step::Some)
        | (CorePat::Ok(_), Step::Err)
        | (CorePat::Err(_), Step::Ok) => Reach::Refuses,
        (CorePat::At(_, p), _) => reach(p, path, variant),
        (CorePat::Or(a, b), _) => either(reach(a, path, variant), reach(b, path, variant)),
        _ => Reach::Open,
    }
}

/// Follow `rest` through the pattern of field `f` in a struct or struct-constructor pattern.
fn reach_field(fields: &[CoreFieldPat], f: &str, rest: &[Step], variant: &str) -> Reach {
    for fp in fields {
        match fp {
            CoreFieldPat::Named(n, p) if n == f => return reach(p, rest, variant),
            CoreFieldPat::Shorthand(id) if id.name_hint == f && rest.is_empty() => {
                return Reach::Binder(id.id);
            }
            _ => {}
        }
    }
    Reach::Open
}

/// An or-pattern refuses only if both sides refuse; one refusing side leaves the other's verdict.
fn either(a: Reach, b: Reach) -> Reach {
    match (a, b) {
        (Reach::Refuses, x) | (x, Reach::Refuses) => x,
        _ => Reach::Open,
    }
}

// ---- decoded variants ------------------------------------------------------------------

fn decoded_variants(core: &CoreProgram) -> BTreeSet<(String, String)> {
    let mut out = BTreeSet::new();
    for f in core
        .fns
        .iter()
        .filter(|f| !matches!(f.origin, FnOrigin::Synthesized))
    {
        collect_ctors(&f.body, &mut out);
    }
    for c in &core.consts {
        collect_ctors(&c.value, &mut out);
    }
    for r in core
        .grammars
        .iter()
        .flat_map(|g| &g.nonterms)
        .flat_map(|nt| &nt.rules)
    {
        if let GrammarRhs::Ctor {
            enum_name, variant, ..
        }
        | GrammarRhs::UnitCtor { enum_name, variant } = &r.rhs
        {
            out.insert((enum_name.clone(), variant.clone()));
        }
    }
    for t in &core.tests {
        collect_ctors(&t.body, &mut out);
        for hb in &t.hook_binds {
            for a in &hb.args {
                collect_ctors(a, &mut out);
            }
            collect_ctors(&hb.result, &mut out);
        }
    }
    out
}

fn collect_ctors(e: &CoreExpr, out: &mut BTreeSet<(String, String)>) {
    if let CoreExpr::QualCall {
        target:
            QualTarget::Ctor {
                enum_name,
                owner: CtorOwner::Enum,
                variant,
            },
        ..
    }
    | CoreExpr::CtorStruct {
        enum_name,
        owner: CtorOwner::Enum,
        variant,
        ..
    } = e
    {
        out.insert((enum_name.clone(), variant.clone()));
    }
    for_each_child(e, &mut |c| collect_ctors(c, out));
}

/// Visit the direct sub-expressions of `e`. Exhaustive (no wildcard), so new variants fail to
/// compile here instead of being skipped silently.
#[expect(
    clippy::too_many_lines,
    reason = "exhaustive traversal over every `CoreExpr` variant without a wildcard arm"
)]
fn for_each_child(e: &CoreExpr, f: &mut dyn FnMut(&CoreExpr)) {
    match e {
        CoreExpr::Unconstrained(_)
        | CoreExpr::Unit(_)
        | CoreExpr::Int(..)
        | CoreExpr::BigInt(..)
        | CoreExpr::Float(..)
        | CoreExpr::Bool(..)
        | CoreExpr::Str(..)
        | CoreExpr::Var(..)
        | CoreExpr::Const(..)
        | CoreExpr::None(_) => {}
        CoreExpr::Coerce { value: x, .. }
        | CoreExpr::Some(x, _)
        | CoreExpr::Ok(x, _)
        | CoreExpr::Err(x, _)
        | CoreExpr::Try(x, _, _)
        | CoreExpr::Field { base: x, .. }
        | CoreExpr::Unary { expr: x, .. }
        | CoreExpr::IsPat { expr: x, .. }
        | CoreExpr::Quantifier { pred: x, .. } => f(x),
        CoreExpr::Tuple(a, b, _)
        | CoreExpr::ListCons {
            head: a, tail: b, ..
        }
        | CoreExpr::Binary { lhs: a, rhs: b, .. }
        | CoreExpr::Let {
            value: a, body: b, ..
        } => {
            f(a);
            f(b);
        }
        CoreExpr::MachineInit {
            fields, hook_binds, ..
        } => {
            for (_, x) in fields {
                f(x);
            }
            for hb in hook_binds {
                for a in &hb.args {
                    f(a);
                }
                f(&hb.result);
            }
        }
        CoreExpr::MachineRun {
            fields,
            handle_arms,
            hook_binds,
            ..
        } => {
            for (_, x) in fields {
                f(x);
            }
            for a in handle_arms {
                f(&a.arg);
            }
            for hb in hook_binds {
                for a in &hb.args {
                    f(a);
                }
                f(&hb.result);
            }
        }
        CoreExpr::ListFold {
            list, init, body, ..
        } => {
            f(list);
            f(init);
            f(body);
        }
        CoreExpr::QualCall { args, .. } => {
            for a in args.iter().flatten() {
                f(a);
            }
        }
        CoreExpr::CtorStruct { fields, .. } => {
            for (_, x) in fields {
                f(x);
            }
        }
        CoreExpr::StructLit { base, fields, .. } => {
            if let Some(b) = base {
                f(b);
            }
            for (_, x) in fields {
                f(x);
            }
        }
        CoreExpr::List(xs, _) | CoreExpr::Call { args: xs, .. } => {
            for x in xs {
                f(x);
            }
        }
        CoreExpr::MethodCall { base, args, .. } => {
            f(base);
            for a in args {
                f(a);
            }
        }
        CoreExpr::Assert { cond, rest, .. } => {
            f(cond);
            if let Some(r) = rest {
                f(r);
            }
        }
        CoreExpr::If {
            cond,
            then_br,
            else_br,
            ..
        } => {
            f(cond);
            f(then_br);
            f(else_br);
        }
        CoreExpr::Match {
            scrutinee, arms, ..
        } => {
            f(scrutinee);
            for (_, b) in arms {
                f(b);
            }
        }
        CoreExpr::TemporalMatch {
            trace,
            clauses,
            then_br,
            else_br,
            ..
        } => {
            f(trace);
            for c in clauses {
                match c {
                    QueryClause::Requires(x)
                    | QueryClause::Let(_, x)
                    | QueryClause::RequiresForall { pred: x, .. } => f(x),
                }
            }
            f(then_br);
            f(else_br);
        }
    }
}
