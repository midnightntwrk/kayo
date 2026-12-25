#![forbid(unsafe_code)]
//! Places readable without a clone, and final reads of owned locals that can be emitted as moves.

use super::super::collect_pat_vars;
use crate::lang::backend::native::types::{TypeCtx, bare_ident, var_ident};
use crate::lang::core_ir::BuiltinOp as B;
use crate::lang::core_ir::{
    BinOp, CoreProgram, CoreTy, Expr, Param, Pat, QueryClause, TypeExpr, VarId, for_each_child,
};
use std::collections::BTreeSet;

/// A Rust place expression rooted at a local variable.
pub(super) struct Place<'e> {
    /// Postfix-safe Rust source of the place.
    pub code: String,
    /// Local that owns or borrows the storage.
    pub root: &'e VarId,
    /// Leading struct and tuple projections from `root`.
    pub path: Vec<String>,
    /// Whether `path` is the whole projection, so the place can be moved out of an owned root.
    /// Boxed struct fields stay plain because Rust moves out of a dereferenced `Box`.
    pub plain: bool,
}

/// Name of `var` as a place of its value type.
pub(super) fn var_code(var: &VarId, ref_vars: &BTreeSet<VarId>) -> String {
    if ref_vars.contains(var) {
        format!("(*{})", var_ident(var))
    } else {
        var_ident(var)
    }
}

/// The place denoted by `expr`, if it is a local or a projection of one.
pub(super) fn place<'e>(
    expr: &'e Expr,
    types: &TypeCtx,
    ref_vars: &BTreeSet<VarId>,
) -> Option<Place<'e>> {
    match expr {
        Expr::Var(x, _) => Some(Place {
            code: var_code(x, ref_vars),
            root: x,
            path: Vec::new(),
            plain: true,
        }),
        Expr::Field { base, field, .. } => {
            let mut p = place(base, types, ref_vars)?;
            let code = &p.code;
            let id = bare_ident(field);
            let (code, plain) = match (base.ty().repr(), field.as_str()) {
                (_, "0" | "1") => (format!("{code}.{field}"), true),
                (Some(TypeExpr::Trace(_)), "last") => (format!("(*{code}.last_step()?)"), false),
                (Some(TypeExpr::Trace(_)), "first") => (format!("(*{code}.first_step()?)"), false),
                (Some(TypeExpr::List(_)), "last" | "first") => (
                    format!("(*{code}.{field}().ok_or(\"missing-field\")?)"),
                    false,
                ),
                (Some(TypeExpr::Trace(_) | TypeExpr::List(_)), _) => {
                    (format!("{code}.{id}"), false)
                }
                _ if matches!(base.ty(), CoreTy::Tapes(_)) => (format!("(*{code}.{id})"), false),
                (Some(TypeExpr::Named(owner, _)), _)
                    if types.is_boxed_struct_field(&owner, field) =>
                {
                    (format!("(*{code}.{id})"), true)
                }
                _ => (format!("{code}.{id}"), true),
            };
            p.code = code;
            p.plain &= plain;
            if p.plain {
                p.path.push(field.clone());
            }
            Some(p)
        }
        _ => None,
    }
}

/// Render a pattern made only of names, wildcards, and tuples as a Rust pattern.
pub(super) fn simple_pattern<'p>(pat: &'p Pat, vars: &mut Vec<&'p VarId>) -> Option<String> {
    match pat {
        Pat::Wild => Some("_".to_owned()),
        Pat::Bind(x) if vars.iter().all(|v| v.id != x.id) => {
            vars.push(x);
            Some(var_ident(x))
        }
        Pat::Tuple(a, b) => {
            let a = simple_pattern(a, vars)?;
            let b = simple_pattern(b, vars)?;
            Some(format!("({a}, {b})"))
        }
        _ => None,
    }
}

/// Whether the emitted call for `op` takes argument `index` by reference.
pub(super) const fn borrows_arg(op: B, index: usize) -> bool {
    match op {
        B::MapGet
        | B::MapGetOr
        | B::MapContains
        | B::SetContains
        | B::StrStartsWith
        | B::StrEndsWith
        | B::StrStripPrefix
        | B::StrStripSuffix => index < 2,
        B::MapRemove => index == 1,
        B::MapEntries
        | B::ListLen
        | B::ListGet
        | B::ListGetOr
        | B::StrLen
        | B::StrSlice
        | B::StrByteAt
        | B::StrUnescapeLit
        | B::BytesLen
        | B::BytesGet
        | B::BytesGetOr
        | B::BytesSlice
        | B::BytesToU256Be
        | B::U256FromHex => index == 0,
        _ => false,
    }
}

/// Identity of the local that `param` binds in its function body.
pub(super) fn param_var(param: &Param) -> VarId {
    VarId {
        id: param.id,
        name_hint: param.name.clone(),
    }
}

/// Whether cloning a value of `ty` never copies a heap allocation or a user-defined aggregate.
fn is_scalar(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Unit
        | TypeExpr::Bool
        | TypeExpr::U8
        | TypeExpr::U16
        | TypeExpr::U32
        | TypeExpr::U64
        | TypeExpr::I64
        | TypeExpr::U256
        | TypeExpr::Int
        | TypeExpr::F32
        | TypeExpr::F64 => true,
        TypeExpr::Option(t) => is_scalar(t),
        TypeExpr::Result(a, b) | TypeExpr::Tuple(a, b, ..) => is_scalar(a) && is_scalar(b),
        _ => false,
    }
}

/// Whether `expr` contains a direct self-call to `fn_name` in tail position.
pub(super) fn has_self_tail_call(fn_name: &str, expr: &Expr) -> bool {
    match expr {
        Expr::Call { callee, .. } => callee == fn_name,
        Expr::If {
            then_br, else_br, ..
        } => has_self_tail_call(fn_name, then_br) || has_self_tail_call(fn_name, else_br),
        Expr::Match { arms, .. } => arms
            .iter()
            .any(|(_, body)| has_self_tail_call(fn_name, body)),
        Expr::Let { body, .. } => has_self_tail_call(fn_name, body),
        Expr::Assert {
            rest: Some(rest), ..
        } => has_self_tail_call(fn_name, rest),
        _ => false,
    }
}

/// Decides which parameters each internal function takes as `&T`.
///
/// A parameter stays owned only when every path through the body moves the whole value (or when
/// the function uses a self tail-call loop that rebinds its parameters in place), so an owned
/// parameter never needs more clones than a borrowed one. That depends on which arguments the
/// callees borrow: the search starts with every parameter owned and borrows until stable.
pub(super) fn infer_borrowed_params(core: &CoreProgram, types: &mut TypeCtx) {
    types.by_ref = core
        .fns
        .iter()
        .map(|f| (f.name.clone(), vec![false; f.params.len()]))
        .collect();
    loop {
        let mut borrowed = Vec::new();
        for f in &core.fns {
            if has_self_tail_call(&f.name, &f.body) {
                continue;
            }
            for (i, p) in f.params.iter().enumerate() {
                if is_scalar(&p.ty) || types.param_by_ref(&f.name, i) {
                    continue;
                }
                let moves = LastUses::find(&param_var(p), &f.body, types)
                    .into_iter()
                    .collect();
                if !always_moves_whole(&f.body, &moves) {
                    borrowed.push((&f.name, i));
                }
            }
        }
        if borrowed.is_empty() {
            return;
        }
        for (name, i) in borrowed {
            if let Some(params) = types.by_ref.get_mut(name) {
                params[i] = true;
            }
        }
    }
}

/// Whether every path through `expr` evaluates a local that is one of the final reads `moves`.
fn always_moves_whole(expr: &Expr, moves: &BTreeSet<*const Expr>) -> bool {
    let all = |e: &Expr| always_moves_whole(e, moves);
    match expr {
        Expr::Var(..) => moves.contains(&std::ptr::from_ref(expr)),
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => all(cond) || (all(then_br) && all(else_br)),
        Expr::Match {
            scrutinee, arms, ..
        } => all(scrutinee) || (!arms.is_empty() && arms.iter().all(|(_, body)| all(body))),
        Expr::Binary {
            op: BinOp::And | BinOp::Or | BinOp::Implies,
            lhs,
            ..
        } => all(lhs),
        Expr::TemporalMatch { trace, .. } => all(trace),
        _ => {
            let mut found = false;
            for_each_child(expr, &mut |child| found = found || all(child));
            found
        }
    }
}

/// Backward liveness of one owned local over an expression, in emitted evaluation order.
pub(super) struct LastUses<'a> {
    var: &'a VarId,
    types: &'a TypeCtx,
    live: BTreeSet<Vec<String>>,
    pinned: bool,
    found: Vec<*const Expr>,
}

impl<'a> LastUses<'a> {
    /// Nodes of `body` that read `var`, or a field of it, for the last time on every path through
    /// them, outside loops and closures, and with no outstanding borrow of `var`.
    pub fn find(var: &'a VarId, body: &Expr, types: &'a TypeCtx) -> Vec<*const Expr> {
        let mut uses = Self {
            var,
            types,
            live: BTreeSet::new(),
            pinned: false,
            found: Vec::new(),
        };
        uses.value(body);
        uses.found
    }

    fn own_place(&self, expr: &Expr) -> Option<(Vec<String>, bool)> {
        place(expr, self.types, &BTreeSet::new())
            .filter(|p| p.root == self.var)
            .map(|p| (p.path, p.plain))
    }

    fn is_live(&self, path: &[String]) -> bool {
        self.live
            .iter()
            .any(|q| q.starts_with(path) || path.starts_with(q))
    }

    fn take(&mut self, node: &Expr, paths: Vec<Vec<String>>) {
        if !self.pinned && !paths.iter().any(|p| self.is_live(p)) {
            self.found.push(std::ptr::from_ref(node));
        }
        self.live.extend(paths);
    }

    fn read_var(&mut self) {
        self.live.insert(Vec::new());
    }

    fn borrowed(&mut self, expr: &Expr) {
        if let Some((path, _)) = self.own_place(expr) {
            self.live.insert(path);
        } else {
            self.value(expr);
        }
    }

    fn sequence(&mut self, items: &[(&Expr, bool)]) {
        let outer = self.pinned;
        for (i, (expr, by_ref)) in items.iter().enumerate().rev() {
            self.pinned = outer
                || items[..i]
                    .iter()
                    .any(|(e, held)| *held && self.own_place(e).is_some());
            if *by_ref {
                self.borrowed(expr);
            } else {
                self.value(expr);
            }
        }
        self.pinned = outer;
    }

    fn values<'e>(&mut self, items: impl IntoIterator<Item = &'e Expr>) {
        let items: Vec<_> = items.into_iter().map(|e| (e, false)).collect();
        self.sequence(&items);
    }

    fn repeated(&mut self, visit: impl FnOnce(&mut Self)) {
        let outer = std::mem::replace(&mut self.pinned, true);
        visit(self);
        self.pinned = outer;
    }

    fn branches<'e>(&mut self, arms: impl IntoIterator<Item = (Option<&'e Pat>, &'e Expr)>) {
        let after = self.live.clone();
        let mut before = after.clone();
        for (pat, body) in arms {
            self.live.clone_from(&after);
            self.value(body);
            if let Some(pat) = pat {
                self.pattern(pat);
            }
            before.append(&mut self.live);
        }
        self.live = before;
    }

    fn pattern(&mut self, pat: &Pat) {
        if simple_pattern(pat, &mut Vec::new()).is_none() {
            let mut names = BTreeSet::new();
            collect_pat_vars(pat, &mut names);
            if names.contains(&self.var.name_hint) {
                self.read_var();
            }
        }
    }

    fn quantifier(&mut self, list_id: &VarId, pred: &Expr) {
        self.repeated(|u| u.value(pred));
        if list_id == self.var {
            self.read_var();
        }
    }

    fn struct_lit(&mut self, name: &str, base: Option<&Expr>, fields: &[(String, Expr)]) {
        if let Some(b) = base {
            if let Some((path, plain)) = self.own_place(b) {
                // `emit_struct_lit` place fast-path evaluates fields first, then consumes/clones base.
                match self.types.structs.get(name).filter(|_| plain) {
                    Some(decl) => {
                        let rest = decl
                            .keys()
                            .filter(|f| !fields.iter().any(|(given, _)| given == *f))
                            .map(|f| path.iter().chain([f]).cloned().collect())
                            .collect();
                        self.take(b, rest);
                    }
                    None if plain => self.take(b, vec![path]),
                    None => {
                        self.live.insert(path);
                    }
                }
                self.values(fields.iter().map(|(_, e)| e));
            } else if place(b, self.types, &BTreeSet::new()).is_some() {
                self.values(fields.iter().map(|(_, e)| e));
            } else {
                // Non-place base is evaluated into a temporary before fields; backward order is
                // fields first, then base.
                self.values(fields.iter().map(|(_, e)| e));
                self.value(b);
            }
        } else {
            self.values(fields.iter().map(|(_, e)| e));
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive liveness transfer over every core expression"
    )]
    fn value(&mut self, expr: &Expr) {
        match expr {
            Expr::Unconstrained(_)
            | Expr::Unit(_)
            | Expr::Int(..)
            | Expr::BigInt(..)
            | Expr::Float(..)
            | Expr::Bool(..)
            | Expr::Str(..)
            | Expr::None(_)
            | Expr::Const(..)
            | Expr::ConstParam { .. } => {}
            Expr::Var(..) | Expr::Field { .. } => {
                if let Some((path, plain)) = self.own_place(expr) {
                    if plain {
                        self.take(expr, vec![path]);
                    } else {
                        self.live.insert(path);
                    }
                } else if let Expr::Field { base, .. } = expr {
                    self.value(base);
                }
            }
            Expr::Coerce { value: e, .. }
            | Expr::Some(e, _)
            | Expr::Ok(e, _)
            | Expr::Err(e, _)
            | Expr::Try(e, _, _)
            | Expr::Unary { expr: e, .. } => self.value(e),
            Expr::Tuple(a, b, _) => self.values([a.as_ref(), b.as_ref()]),
            Expr::ListCons { head, tail, .. } => self.values([head.as_ref(), tail.as_ref()]),
            Expr::List(es, _) => self.values(es),
            Expr::Call {
                callee,
                target,
                args,
                ..
            } => {
                let items: Vec<_> = args
                    .iter()
                    .enumerate()
                    .map(|(i, e)| (e, self.types.call_borrows_arg(callee, target, i)))
                    .collect();
                self.sequence(&items);
            }
            Expr::MethodCall { base, args, .. } => {
                self.values(std::iter::once(base.as_ref()).chain(args));
            }
            Expr::CtorStruct { fields, .. } => self.values(fields.iter().map(|(_, e)| e)),
            Expr::StructLit {
                name, base, fields, ..
            } => self.struct_lit(name, base.as_deref(), fields),
            Expr::Binary { op, lhs, rhs, .. } => {
                let by_ref = matches!(
                    op,
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
                );
                self.sequence(&[(lhs.as_ref(), by_ref), (rhs.as_ref(), by_ref)]);
            }
            Expr::QualCall { builtin, args, .. } => {
                let items: Vec<_> = args
                    .iter()
                    .flatten()
                    .enumerate()
                    .map(|(i, e)| (e, builtin.is_some_and(|op| borrows_arg(op, i))))
                    .collect();
                self.sequence(&items);
            }
            Expr::Quantifier { list_id, pred, .. } => self.quantifier(list_id, pred),
            Expr::ListFold {
                list, init, body, ..
            } => {
                self.repeated(|u| u.value(body));
                self.sequence(&[(list.as_ref(), true), (init.as_ref(), false)]);
            }
            Expr::Let {
                pat, value, body, ..
            } => {
                self.value(body);
                self.pattern(pat);
                if simple_pattern(pat, &mut Vec::new()).is_some() {
                    self.value(value);
                } else {
                    self.borrowed(value);
                }
            }
            Expr::If {
                cond,
                then_br,
                else_br,
                ..
            } => {
                self.branches([(None, then_br.as_ref()), (None, else_br.as_ref())]);
                self.value(cond);
            }
            Expr::Match {
                scrutinee, arms, ..
            } => {
                self.branches(arms.iter().map(|(pat, body)| (Some(pat), body)));
                self.borrowed(scrutinee);
            }
            Expr::IsPat { expr, pat, .. } => {
                self.pattern(pat);
                self.borrowed(expr);
            }
            Expr::Assert { cond, rest, .. } => {
                if let Some(rest) = rest {
                    self.value(rest);
                }
                self.value(cond);
            }
            Expr::TemporalMatch {
                trace,
                clauses,
                then_br,
                else_br,
                ..
            } => {
                self.value(else_br);
                self.repeated(|u| {
                    u.value(then_br);
                    for clause in clauses {
                        match clause {
                            QueryClause::Requires(e) => u.value(e),
                            QueryClause::RequiresForall { list_id, pred, .. } => {
                                u.quantifier(list_id, pred);
                            }
                            QueryClause::Let(pat, e) => {
                                u.pattern(pat);
                                u.value(e);
                            }
                        }
                    }
                });
                self.borrowed(trace);
            }
            Expr::MachineInit { .. } | Expr::MachineRun { .. } => {
                self.repeated(|u| for_each_child(expr, &mut |e| u.value(e)));
                self.read_var();
            }
        }
    }
}
