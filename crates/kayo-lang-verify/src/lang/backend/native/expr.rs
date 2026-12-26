#![forbid(unsafe_code)]
//! Compositional expression and labeled-block pattern compiler for `NativeLayer` (`A3`).

use crate::lang::backend::native::places::{LastUses, param_var, place, simple_pattern, var_code};
use crate::lang::backend::native::types::{
    TypeCtx, bare_ident, prefixed_ident, rust_int_lit, rust_type, var_ident,
};
use crate::lang::core_ir::state_pat_name;
use crate::lang::core_ir::{
    BinOp, BitField, CoreTy, Expr, FieldPat, FnDecl, HandleArm, HookBind, Pat, QueryClause,
    TypeExpr, UnOp, VarId,
};
use crate::lang::core_ir::{BuiltinOp as B, IntWidth as W};
use crate::lang::coverage::{LocalSite, LocalSiteKind, LocalSites, PrimSignal, expr_addr};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// How `?` behaves in the current compilation scope.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TryMode {
    /// At a boundary without a propagation target (`test`, `law`, contract, const, handle arm),
    /// or a `fn`/`query` whose return type cannot carry the failure: a failing `?` refuses with
    /// `try-without-target`.
    None,
    /// Inside a `fn` returning `Option<T>`: `None` early-returns `Ok(None)`.
    OptionFn,
    /// Inside a `fn` returning `Result<T, E>`: `Err(e)` early-returns `Ok(Err(e))`.
    ResultFn,
    /// Inside a machine rule `where` block: `None` breaks out of the rule label.
    RuleWhere(usize),
}

impl TryMode {
    /// The `?` mode of a body at `boundary` returning `ret`, per [`crate::lang::boundary::absorb`].
    #[must_use]
    pub fn for_boundary(boundary: crate::lang::boundary::Boundary, ret: &TypeExpr) -> Self {
        use crate::lang::boundary::{Abrupt, PropTarget, absorb};
        match (absorb(boundary), ret) {
            (Abrupt::Propagate(PropTarget::FnReturn | PropTarget::QueryReturn), TypeExpr::Option(_)) => {
                Self::OptionFn
            }
            (
                Abrupt::Propagate(PropTarget::FnReturn | PropTarget::QueryReturn),
                TypeExpr::Result(..),
            ) => Self::ResultFn,
            _ => Self::None,
        }
    }
}

/// Self tail-call target of the function being compiled.
#[derive(Debug, Clone)]
pub struct TailSelf {
    /// Source name of the function.
    pub fn_name: String,
    /// Rust spellings of its parameters, in order.
    pub params: Vec<String>,
    /// Whether a self tail call was emitted (parameters must then be `mut`).
    pub used: bool,
    /// Declared type of each parameter that mentions a type parameter of the function, `None`
    /// for a closed one.
    pub generic_tys: Vec<Option<TypeExpr>>,
}

impl TailSelf {
    /// Whether `callee(args)` re-enters this activation with the same type arguments, so that
    /// rebinding the parameters type-checks in the generic Rust body.
    fn accepts(&self, callee: &str, args: &[Expr]) -> bool {
        self.fn_name == callee
            && self.params.len() == args.len()
            && self
                .generic_tys
                .iter()
                .zip(args)
                .all(|(t, a)| t.as_ref().is_none_or(|t| a.ty().repr().as_ref() == Some(t)))
    }
}

/// Collect the names of the nullary `Named` types in `ty` at positions a checked type can match
/// (outside `Trace` and `Pool`): the candidate type variables of a declared signature. A declared
/// data type among them matches itself.
fn collect_nullary_named(ty: &TypeExpr, out: &mut BTreeSet<String>) {
    match ty {
        TypeExpr::Named(n, ps) if ps.is_empty() => {
            out.insert(n.clone());
        }
        TypeExpr::Named(_, ps) => ps.iter().for_each(|p| collect_nullary_named(p, out)),
        TypeExpr::Option(t)
        | TypeExpr::List(t)
        | TypeExpr::Set(t)
        | TypeExpr::MachineStates(t, _) => {
            collect_nullary_named(t, out);
        }
        TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
            collect_nullary_named(a, out);
            collect_nullary_named(b, out);
        }
        _ => {}
    }
}

/// `ty` with every nullary `Named` bound in `subst` replaced by its binding.
fn substitute_named(ty: &TypeExpr, subst: &BTreeMap<String, TypeExpr>) -> TypeExpr {
    let bx = |t: &TypeExpr| Box::new(substitute_named(t, subst));
    match ty {
        TypeExpr::Named(n, ps) if ps.is_empty() => {
            subst.get(n).cloned().unwrap_or_else(|| ty.clone())
        }
        TypeExpr::Named(n, ps) => TypeExpr::Named(
            n.clone(),
            ps.iter().map(|p| substitute_named(p, subst)).collect(),
        ),
        TypeExpr::Option(t) => TypeExpr::Option(bx(t)),
        TypeExpr::List(t) => TypeExpr::List(bx(t)),
        TypeExpr::Set(t) => TypeExpr::Set(bx(t)),
        TypeExpr::Pool(t) => TypeExpr::Pool(bx(t)),
        TypeExpr::MachineStates(t, states) => TypeExpr::MachineStates(bx(t), states.clone()),
        TypeExpr::Result(a, b) => TypeExpr::Result(bx(a), bx(b)),
        TypeExpr::Map(a, b) => TypeExpr::Map(bx(a), bx(b)),
        TypeExpr::Tuple(a, b, nested) => TypeExpr::Tuple(bx(a), bx(b), *nested),
        _ => ty.clone(),
    }
}

/// Label of the self tail-call loop wrapping a function body.
pub const TAIL_LABEL: &str = "'__kayo_tail";

/// Mutable state threaded through expression & pattern lowering.
pub struct EmitCtx<'a> {
    /// Program type lookup table.
    pub types: &'a TypeCtx,
    /// Current local variable types, keyed by hygienic Rust spelling ([`var_ident`]).
    pub locals: BTreeMap<String, TypeExpr>,
    /// Current `?` propagation mode.
    pub try_mode: TryMode,
    /// If compiling inside a recursive function with `#[decreases]`, its
    /// `(measure_owner, measure_var)`.
    pub self_decreases: Option<(String, String)>,
    /// Fresh identifier counter.
    pub next_id: usize,
    /// Self tail-call target when compiling a function body.
    pub tail_self: Option<TailSelf>,
    /// Whether the expression about to be emitted is in tail position of `tail_self`.
    pub in_tail: bool,
    /// Locals bound to `&T` instead of `T`.
    ref_vars: BTreeSet<VarId>,
    /// Type parameters of the function being compiled (in scope in the emitted Rust body).
    scope_type_params: BTreeSet<String>,
    /// Final reads of owned locals, emitted as moves.
    moves: BTreeSet<*const Expr>,
    /// Branch sites that the declaration being compiled numbers itself.
    pub(super) local_sites: LocalSites,
}

fn wide_literal(n: &str, ty: Option<&TypeExpr>) -> String {
    if ty == Some(&TypeExpr::U256) {
        let words = n
            .parse::<kayo_native_rt::KayoInt>()
            .expect("validated literal")
            .words();
        format!("KayoU256({words:?})")
    } else {
        format!(r#"{n:?}.parse::<KayoInt>().expect("validated literal")"#)
    }
}

impl<'a> EmitCtx<'a> {
    /// Create a fresh emitter context.
    #[must_use]
    pub fn new(types: &'a TypeCtx, try_mode: TryMode) -> Self {
        Self {
            types,
            locals: BTreeMap::new(),
            try_mode,
            self_decreases: None,
            next_id: 0,
            tail_self: None,
            in_tail: false,
            ref_vars: BTreeSet::new(),
            scope_type_params: BTreeSet::new(),
            moves: BTreeSet::new(),
            local_sites: LocalSites::new(),
        }
    }

    /// Generate a fresh emitter temporary `__t{n}_{prefix}`, disjoint from every [`var_ident`].
    pub fn fresh(&mut self, prefix: &str) -> String {
        let id = self.next_id;
        self.next_id += 1;
        format!("__t{id}_{prefix}")
    }

    fn local_site(&self, site: &Expr) -> Option<LocalSite> {
        self.local_sites.get(&expr_addr(site)).copied()
    }

    /// Statements that record the then and else branches of the `if` expression `site`.
    pub(super) fn if_hits(&self, site: &Expr) -> [String; 2] {
        let Some(slots) = &self.types.coverage else {
            return Default::default();
        };
        let ids = slots
            .schema
            .if_site(site.cov_site())
            .map(|(a, b)| [slots.branch(a), slots.branch(b)])
            .or_else(|| {
                let local = self.local_site(site)?;
                Some([slots.local(local, 0), slots.local(local, 1)])
            });
        ids.map_or_else(Default::default, |ids| {
            ids.map(|id| format!("__cov::hit({id}); "))
        })
    }

    /// Statements that record arm `arm` of the `match` expression `site`.
    pub(super) fn arm_hits(&self, site: &Expr, arm: usize) -> String {
        let mut out = String::new();
        let Some(slots) = &self.types.coverage else {
            return out;
        };
        let (branch, bits) = slots.schema.match_site(site.cov_site(), arm);
        let local = || {
            let outcome = u32::try_from(arm).ok()?;
            Some(slots.local(self.local_site(site)?, outcome))
        };
        if let Some(id) = branch.map(|id| slots.branch(id)).or_else(local) {
            let _ = write!(out, "__cov::hit({id}); ");
        }
        if let Some(key) = bits {
            let _ = write!(out, "__cov::mark({}); ", slots.id(key));
        }
        out
    }

    /// Counter slots of the ok and trap outcomes of the guarded primitive `site`.
    fn prim_hits(&self, site: &Expr) -> Option<([usize; 2], PrimSignal)> {
        let slots = self.types.coverage.as_ref()?;
        let local = self.local_site(site)?;
        let LocalSiteKind::Prim(op) = local.kind else {
            return None;
        };
        Some(([slots.local(local, 0), slots.local(local, 1)], op.signal()))
    }

    /// `code` of the guarded primitive `site`, recording an outcome that its result decides.
    fn cover_result(&self, site: &Expr, code: String) -> String {
        match self.prim_hits(site) {
            Some((ids, PrimSignal::Refusal)) => {
                let call = code.strip_suffix('?').expect("a refusing primitive ends in `?`");
                format!("__cov::fallible({ids:?}, {call})?")
            }
            Some((ids, PrimSignal::OptionNone)) => format!("__cov::optional({ids:?}, {code})"),
            Some((_, PrimSignal::ShiftCount | PrimSignal::Clamp)) | None => code,
        }
    }

    fn is_moved(&self, expr: &Expr) -> bool {
        self.moves.contains(&std::ptr::from_ref(expr))
    }

    fn mark_last_uses(&mut self, var: &VarId, body: &Expr) {
        self.moves.extend(LastUses::find(var, body, self.types));
    }

    /// Bind the parameters of `f` as `__kayo_fn_<name>` declares them.
    pub(super) fn bind_params(&mut self, f: &FnDecl) {
        self.scope_type_params = f.generic_param_names().into_iter().collect();
        for (i, p) in f.params.iter().enumerate() {
            let var = param_var(p);
            self.locals.insert(var_ident(&var), p.ty.clone());
            if self.types.param_by_ref(&f.name, i) {
                self.ref_vars.insert(var);
            } else {
                self.mark_last_uses(&var, &f.body);
            }
        }
    }

    /// Emit `expr` for a position that only reads it: a place without a clone when `expr` is a
    /// projection of a local, otherwise a parenthesized owned temporary.
    fn emit_operand(&mut self, expr: &Expr, expected: Option<&TypeExpr>) -> String {
        if let Some(p) = place(expr, self.types, &self.ref_vars) {
            return p.code;
        }
        format!("({})", self.emit_expr(expr, expected))
    }

    /// Emit `expr` as a shared reference without cloning locals or their fields.
    fn emit_expr_borrow(&mut self, expr: &Expr, expected: Option<&TypeExpr>) -> String {
        format!("&{}", self.emit_operand(expr, expected))
    }

    fn emit_key(&mut self, key: &Expr, expected: Option<&TypeExpr>) -> String {
        if matches!(expected, Some(TypeExpr::Trace(_))) {
            format!("({})", self.emit_numeric_arg(key, expected))
        } else {
            self.emit_operand(key, expected)
        }
    }

    /// Bind a pattern subject to a fresh variable, by reference when it is a projection of a
    /// local. Returns the `let` statement and the place that patterns inspect.
    pub(super) fn emit_subject(
        &mut self,
        subject: &Expr,
        ty: Option<&TypeExpr>,
        prefix: &str,
    ) -> (String, String) {
        let source = place(subject, self.types, &self.ref_vars);
        let by_ref = source.is_some();
        let value = source.map_or_else(|| self.emit_expr(subject, ty), |p| format!("&{}", p.code));
        let var = self.fresh(prefix);
        let ann = ty.map_or_else(String::new, |t| {
            format!(": {}{}", if by_ref { "&" } else { "" }, rust_type(t, self.types))
        });
        let access = if by_ref {
            format!("(*{var})")
        } else {
            var.clone()
        };
        (format!("let {var}{ann} = {value};"), access)
    }

    /// Emit a Rust expression evaluating `expr` with optional expected type `expected`.
    #[expect(clippy::too_many_lines, reason = "exhaustive core expression dispatch")]
    pub fn emit_expr(&mut self, expr: &Expr, expected: Option<&TypeExpr>) -> String {
        let tail = std::mem::take(&mut self.in_tail);
        match expr {
            Expr::Unconstrained(ty) => {
                let result = ty
                    .repr()
                    .as_ref()
                    .or(expected)
                    .map_or_else(|| "_".to_owned(), |t| rust_type(t, self.types));
                format!(r#"Err::<{result}, &'static str>("unconstrained")?"#)
            }
            Expr::Int(n, _) => rust_int_lit(*n, expected.or(expr.ty().repr().as_ref())),
            Expr::BigInt(n, _) => wide_literal(n, expected.or(expr.ty().repr().as_ref())),
            Expr::Float(crate::lang::core_ir::FloatWidth::F32, bits, _) => {
                format!("KayoF32::from_bits(0x{:08x}u32)", *bits)
            }
            Expr::Float(crate::lang::core_ir::FloatWidth::F64, bits, _) => {
                format!("KayoF64::from_bits(0x{:016x}u64)", *bits)
            }
            Expr::Bool(b, _) => b.to_string(),
            Expr::Str(s, _) => format!("String::from({s:?})"),
            Expr::Var(x, _) if self.is_moved(expr) => var_ident(x),
            Expr::Var(x, _) => format!("({}).clone()", var_code(x, &self.ref_vars)),
            Expr::Const(x, _) => self.emit_const(x),
            Expr::ConstParam { ty, .. } => {
                let result = ty
                    .repr()
                    .as_ref()
                    .map_or_else(|| "_".to_owned(), |t| rust_type(t, self.types));
                format!(r#"Err::<{result}, &'static str>("unbound-const-param")?"#)
            }
            Expr::Some(e, _) => {
                let inner = match expected {
                    Some(TypeExpr::Option(t)) => Some(t.as_ref()),
                    _ => None,
                };
                format!("Some({})", self.emit_expr(e, inner))
            }
            Expr::None(t) => match expected {
                Some(TypeExpr::Option(inner)) => format!("None::<{}>", rust_type(inner, self.types)),
                _ => match t.repr() {
                    Some(TypeExpr::Option(inner)) => format!("None::<{}>", rust_type(&inner, self.types)),
                    _ => "None".to_owned(),
                },
            },
            Expr::Ok(e, _) => {
                let inner = match expected {
                    Some(TypeExpr::Result(t, _)) => Some(t.as_ref()),
                    _ => None,
                };
                format!("Ok({})", self.emit_expr(e, inner))
            }
            Expr::Err(e, _) => {
                let inner = match expected {
                    Some(TypeExpr::Result(_, et)) => Some(et.as_ref()),
                    _ => None,
                };
                format!("Err({})", self.emit_expr(e, inner))
            }
            Expr::Tuple(a, b, _) => {
                let (ea, eb) = match expected {
                    Some(TypeExpr::Tuple(ta, tb, ..)) => (Some(ta.as_ref()), Some(tb.as_ref())),
                    _ => (None, None),
                };
                format!("({}, {})", self.emit_expr(a, ea), self.emit_expr(b, eb))
            }
            Expr::List(es, _) => self.emit_list(es, expected),
            Expr::ListCons { head, tail, .. } => self.emit_list_cons(head, tail, expected),
            Expr::Unary { op, expr, .. } => self.emit_unary(*op, expr, expected),
            Expr::Binary { op, lhs, rhs, .. } => {
                let code = self.emit_binary(expr, *op, lhs, rhs, expected);
                self.cover_result(expr, code)
            }
            Expr::Field { base, field, .. } => self.emit_field(expr, base, field),
            Expr::Try(e, _, _) => self.emit_try(e),
            Expr::Let {
                pat,
                ty,
                value,
                body,
                ..
            } => self.emit_let(pat, ty.as_deref(), value, body, expected, tail),
            Expr::If {
                cond,
                then_br,
                else_br,
                ..
            } => self.emit_if(expr, cond, then_br, else_br, expected, tail),
            Expr::Match {
                scrutinee, arms, ..
            } => self.emit_match(expr, scrutinee, arms, expected, tail),
            Expr::IsPat { expr, pat, .. } => self.emit_is_pat(expr, pat),
            Expr::Assert { cond, rest, .. } => self.emit_assert(cond, rest.as_deref(), expected),
            Expr::StructLit {
                name, base, fields, ..
            } => self.emit_struct_lit(name, base.as_deref(), fields),
            Expr::CtorStruct {
                enum_name,
                variant,
                fields,
                ..
            } => self.emit_ctor_struct(enum_name, variant, fields),
            Expr::Coerce {
                value,
                src,
                ns,
                op,
                result_ty,
            } => {
                let crate::lang::core_ir::CoreTy::Int(dst) = result_ty else {
                    unreachable!("verified integer conversion")
                };
                self.emit_qual_call(
                    ns,
                    op,
                    Some(B::IntCast(*src, *dst)),
                    Some(std::slice::from_ref(value.as_ref())),
                    expected,
                )
            }
            Expr::QualCall {
                target, result_ty, ..
            } if let Some(code) = crate::lang::resolve::undef_refusal(target) => {
                let refusal =
                    format!("match Err::<core::convert::Infallible, &'static str>({code:?})? {{}}");
                // Unlike `undef`, this refusal also stands in operand and scrutinee position,
                // where rustc does not coerce `!` to the type of the term.
                match result_ty.repr() {
                    Some(ty) if code == crate::lang::resolve::CONST_NAT_OUT_OF_RANGE => format!(
                        "{{ let __refused: {} = {refusal}; __refused }}",
                        rust_type(&ty, self.types)
                    ),
                    _ => refusal,
                }
            }
            Expr::QualCall {
                op,
                builtin: Some(code),
                args: Some(args),
                ..
            } if let Some((ids, PrimSignal::Clamp)) = self.prim_hits(expr) => {
                self.emit_covered_saturating(ids, *code, op, args)
            }
            Expr::QualCall {
                ns,
                op,
                builtin,
                args,
                ..
            } => {
                let code = self.emit_qual_call(ns, op, *builtin, args.as_deref(), expected);
                self.cover_result(expr, code)
            }
            Expr::Call {
                callee,
                target: crate::lang::core_ir::CalleeTarget::Fn(_),
                args,
                result_ty,
                ..
            } if tail && self.tail_self.as_ref().is_some_and(|t| t.accepts(callee, args)) =>
            {
                self.emit_self_tail_call(callee, args, result_ty)
            }
            Expr::Call {
                callee,
                target,
                args,
                result_ty,
                ..
            } => self.emit_call(callee, target, args, result_ty),
            Expr::Quantifier {
                universal: true,
                var,
                list_id,
                pred,
                ..
            } => self.emit_quantifier(true, var, list_id, pred),
            Expr::Quantifier {
                universal: false,
                var,
                list_id,
                pred,
                ..
            } => self.emit_quantifier(false, var, list_id, pred),
            Expr::ListFold {
                list,
                init,
                acc_var,
                elem_var,
                body,
                ..
            } => self.emit_list_fold(list, init, acc_var, elem_var, body, expected),
            Expr::TemporalMatch {
                trace,
                s1,
                mid,
                s2,
                clauses,
                then_br,
                else_br,
                ..
            } => self.emit_temporal_match(trace, s1, mid, s2, clauses, then_br, else_br, expected),
            Expr::MachineInit {
                machine,
                fields,
                hook_binds,
                ..
            } => self.emit_machine_init(machine, fields, hook_binds),
            Expr::MachineRun {
                machine,
                fields,
                handle_arms,
                hook_binds,
                ..
            } => self.emit_machine_run(machine, fields, handle_arms, hook_binds),
            Expr::MethodCall {
                base, method, args, ..
            } => self.emit_method_call(base, method, args),
            Expr::Unit(_) => "()".to_owned(),
        }
    }

    fn emit_const(&self, name: &str) -> String {
        if self.types.consts.contains_key(name) {
            if self.types.lazy.contains(name) {
                return format!("__kayo_lazy_{name}(__kayo_hooks)?");
            }
            return format!("(__kayo_const_{name}).clone()");
        }
        format!("({}).clone()", bare_ident(name))
    }

    /// Rust expression reading the list a quantifier ranges over: the local `list_id` when bound,
    /// else the top-level constant of that name (the same resolution as the evaluator).
    fn emit_quantified_list(&self, list_id: &VarId) -> (String, Option<TypeExpr>) {
        let local = var_ident(list_id);
        if let Some(ty) = self.locals.get(&local) {
            return (format!("({}).clone()", var_code(list_id, &self.ref_vars)), Some(ty.clone()));
        }
        if let Some(ty) = self.types.consts.get(&list_id.name_hint) {
            return (self.emit_const(&list_id.name_hint), Some(ty.clone()));
        }
        (format!("({}).clone()", var_code(list_id, &self.ref_vars)), None)
    }

    /// `f(args)` in tail position of `f` itself: evaluate every argument (left to right, into
    /// temporaries), rebind the parameters, and restart the body loop without growing the stack.
    fn emit_self_tail_call(&mut self, callee: &str, args: &[Expr], result_ty: &CoreTy) -> String {
        let ptys = self
            .types
            .fns
            .get(callee)
            .map(|(ptys, ret, _)| self.instantiate_params(ptys, ret, args, result_ty))
            .unwrap_or_default();
        let mut code = String::from("{ ");
        let mut temps = Vec::with_capacity(args.len());
        for (i, a) in args.iter().enumerate() {
            let v = self.emit_arg(a, ptys.get(i).and_then(Option::as_ref));
            let t = self.fresh("tail");
            let _ = write!(code, "let {t} = {v}; ");
            temps.push(t);
        }
        let tail = self.tail_self.as_mut().expect("checked by caller");
        tail.used = true;
        for (p, t) in tail.params.iter().zip(&temps) {
            let _ = write!(code, "{p} = {t}; ");
        }
        if let Some((ref owner, ref mvar)) = self.self_decreases
            && self.types.measure_owners.get(callee) == Some(owner)
        {
            let _ = write!(code, "__kayo_prev_dec = Some({mvar}.clone()); ");
        }
        let _ = write!(code, "continue {TAIL_LABEL}; }}");
        code
    }

    fn emit_if(
        &mut self,
        site: &Expr,
        cond: &Expr,
        then_br: &Expr,
        else_br: &Expr,
        expected: Option<&TypeExpr>,
        tail: bool,
    ) -> String {
        let br_ty = expected
            .cloned()
            .or_else(|| then_br.ty().repr().filter(|t| *t != TypeExpr::Int))
            .or_else(|| else_br.ty().repr().filter(|t| *t != TypeExpr::Int));
        let eff = br_ty.as_ref().or(expected);
        let c = self.emit_expr(cond, Some(&TypeExpr::Bool));
        self.in_tail = tail;
        let t = self.emit_expr(then_br, eff);
        self.in_tail = tail;
        let e = self.emit_expr(else_br, eff);
        let [then_hit, else_hit] = self.if_hits(site);
        format!("if {c} {{ {then_hit}{t} }} else {{ {else_hit}{e} }}")
    }

    fn emit_list(&mut self, es: &[Expr], expected: Option<&TypeExpr>) -> String {
        let inferred_et = match expected {
            Some(TypeExpr::List(t)) => Some(t.as_ref().clone()),
            _ => es
                .iter()
                .find_map(|e| e.ty().repr().filter(|t| *t != TypeExpr::Int)),
        };
        let elem_ty = inferred_et.as_ref();
        if es.is_empty() {
            return match elem_ty {
                Some(t) => format!("Vec::<{}>::new()", rust_type(t, self.types)),
                None => "Vec::new()".to_owned(),
            };
        }
        let items: Vec<String> = es.iter().map(|e| self.emit_expr(e, elem_ty)).collect();
        format!("vec![{}]", items.join(", "))
    }

    fn emit_list_cons(&mut self, head: &Expr, tail: &Expr, expected: Option<&TypeExpr>) -> String {
        let inferred_elem = match expected {
            Some(TypeExpr::List(t)) => Some(t.as_ref().clone()),
            _ => tail.ty().repr().and_then(|t| match t {
                TypeExpr::List(inner) => Some(*inner),
                _ => None,
            }),
        };
        let h = self.emit_expr(head, inferred_elem.as_ref());
        let t = self.emit_expr(tail, expected);
        let hv = self.fresh("head");
        let v = self.fresh("cons");
        format!("{{ let {hv} = {h}; let mut {v} = {t}; {v}.insert(0, {hv}); {v} }}")
    }

    fn emit_unary(&mut self, op: UnOp, expr: &Expr, expected: Option<&TypeExpr>) -> String {
        match op {
            UnOp::Not => format!("(!({}))", self.emit_expr(expr, Some(&TypeExpr::Bool))),
            UnOp::Neg => {
                let ty = Self::pick_concrete_int(expr, expr, expected);
                let e = self.emit_expr(expr, ty.as_ref());
                format!("__kayo_neg({e})?")
            }
        }
    }

    /// A saturating builtin that records whether the exact result is out of range.
    fn emit_covered_saturating(
        &mut self,
        ids: [usize; 2],
        code: B,
        op: &str,
        args: &[Expr],
    ) -> String {
        let (exact, width) = match code {
            B::IntSaturatingAdd(w) => ("__kayo_add", w),
            B::IntSaturatingSub(w) => ("__kayo_sub", w),
            B::IntSaturatingMul(w) => ("__kayo_mul", w),
            _ => unreachable!("only saturating builtins clamp"),
        };
        let wty = width.repr();
        let rty = rust_type(&wty, self.types);
        let a0 = self.emit_expr(&args[0], Some(&wty));
        let a1 = self.emit_expr(&args[1], Some(&wty));
        let op = bare_ident(op);
        format!("__cov::saturating::<{rty}>({ids:?}, {a0}, {a1}, {exact}::<{rty}>, <{rty}>::{op})")
    }

    fn emit_binary(
        &mut self,
        site: &Expr,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        expected: Option<&TypeExpr>,
    ) -> String {
        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul => {
                let ty = Self::pick_concrete_int(lhs, rhs, expected);
                let l = self.emit_expr(lhs, ty.as_ref());
                let r = self.emit_expr(rhs, ty.as_ref());
                let fname = match op {
                    BinOp::Add => "__kayo_add",
                    BinOp::Sub => "__kayo_sub",
                    BinOp::Mul => "__kayo_mul",
                    _ => unreachable!(),
                };
                format!("{fname}({l}, {r})?")
            }
            BinOp::Div | BinOp::Rem => {
                let ty = Self::pick_concrete_int(lhs, rhs, expected);
                let l = self.emit_expr(lhs, ty.as_ref());
                let r = self.emit_expr(rhs, ty.as_ref());
                if op == BinOp::Div {
                    format!("__kayo_div({l}, {r})?")
                } else {
                    format!("__kayo_rem({l}, {r})?")
                }
            }
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                let ty = Self::pick_concrete_int(lhs, rhs, expected);
                let l = self.emit_expr(lhs, ty.as_ref());
                let r = self.emit_expr(rhs, ty.as_ref());
                let sym = match op {
                    BinOp::BitAnd => "&",
                    BinOp::BitOr => "|",
                    BinOp::BitXor => "^",
                    _ => unreachable!(),
                };
                format!("(({l}) {sym} ({r}))")
            }
            BinOp::Shl | BinOp::Shr => {
                let ty = Self::pick_concrete_int(lhs, lhs, expected);
                let l = self.emit_expr(lhs, ty.as_ref());
                let r = self.emit_expr(rhs, ty.as_ref());
                let fname = if op == BinOp::Shl {
                    "__kayo_shl"
                } else {
                    "__kayo_shr"
                };
                match self.prim_hits(site) {
                    Some((ids, _)) => format!("__cov::shift({ids:?}, {l}, {r}, {fname})"),
                    None => format!("{fname}({l}, {r})"),
                }
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let (l, r) = self.comparison_operands(lhs, rhs);
                let sym = match op {
                    BinOp::Eq => "==",
                    BinOp::Ne => "!=",
                    BinOp::Lt => "<",
                    BinOp::Le => "<=",
                    BinOp::Gt => ">",
                    BinOp::Ge => ">=",
                    _ => unreachable!(),
                };
                format!("(({l}) {sym} ({r}))")
            }
            BinOp::And => {
                let l = self.emit_expr(lhs, Some(&TypeExpr::Bool));
                let r = self.emit_expr(rhs, Some(&TypeExpr::Bool));
                format!("(({l}) && ({r}))")
            }
            BinOp::Or => {
                let l = self.emit_expr(lhs, Some(&TypeExpr::Bool));
                let r = self.emit_expr(rhs, Some(&TypeExpr::Bool));
                format!("(({l}) || ({r}))")
            }
            BinOp::Implies => {
                let l = self.emit_expr(lhs, Some(&TypeExpr::Bool));
                let r = self.emit_expr(rhs, Some(&TypeExpr::Bool));
                format!("((!({l})) || ({r}))")
            }
            BinOp::Concat => self.emit_concat(lhs, rhs, expected),
        }
    }

    fn is_trace_value(&self, expr: &Expr) -> bool {
        if let Expr::Var(v, _) = expr
            && let Some(local_ty) = self.locals.get(&var_ident(v))
        {
            return matches!(local_ty, TypeExpr::Trace(_));
        }
        matches!(expr.ty().repr(), Some(TypeExpr::Trace(_)))
    }

    fn emit_list_operand(&mut self, expr: &Expr, expected: Option<&TypeExpr>) -> String {
        if self.is_trace_value(expr) {
            format!("{}.steps().to_vec()", self.emit_operand(expr, None))
        } else {
            self.emit_expr(expr, expected)
        }
    }

    fn emit_list_slice(&mut self, expr: &Expr) -> String {
        if self.is_trace_value(expr) {
            format!("{}.steps()", self.emit_operand(expr, None))
        } else {
            self.emit_expr_borrow(expr, None)
        }
    }

    fn list_elem_type(expr: &Expr) -> Option<TypeExpr> {
        match expr.ty().repr() {
            Some(TypeExpr::List(t)) => Some(*t),
            Some(TypeExpr::Trace(m)) => Some(match m.unrestricted() {
                TypeExpr::Named(mn, _) => TypeExpr::Named(format!("{mn}__Step"), Vec::new()),
                other => other.clone(),
            }),
            _ => None,
        }
    }

    fn emit_concat(&mut self, lhs: &Expr, rhs: &Expr, expected: Option<&TypeExpr>) -> String {
        let lt = lhs.ty().repr();
        let rt = rhs.ty().repr();
        if matches!(lt, Some(TypeExpr::List(_) | TypeExpr::Trace(_)))
            || matches!(rt, Some(TypeExpr::List(_) | TypeExpr::Trace(_)))
            || matches!(expected, Some(TypeExpr::List(_)))
        {
            let l = self.emit_list_operand(lhs, expected);
            let r = self.emit_list_operand(rhs, expected);
            format!("__kayo_list_concat({l}, {r})?")
        } else if matches!(lt, Some(TypeExpr::Bytes))
            || matches!(rt, Some(TypeExpr::Bytes))
            || matches!(expected, Some(TypeExpr::Bytes))
        {
            let l = self.emit_expr(lhs, Some(&TypeExpr::Bytes));
            let r = self.emit_expr(rhs, Some(&TypeExpr::Bytes));
            format!("__kayo_bytes_concat({l}, {r})?")
        } else {
            let l = self.emit_expr(lhs, Some(&TypeExpr::Str));
            let r = self.emit_expr(rhs, Some(&TypeExpr::Str));
            format!("__kayo_str_concat({l}, {r})?")
        }
    }

    fn pick_concrete_int(lhs: &Expr, rhs: &Expr, expected: Option<&TypeExpr>) -> Option<TypeExpr> {
        if let Some(e) = expected
            && is_int_type(e)
            && *e != TypeExpr::Int
        {
            return Some(e.clone());
        }
        for cand in [lhs.ty().repr(), rhs.ty().repr()] {
            if let Some(t) = cand
                && is_int_type(&t)
                && t != TypeExpr::Int
            {
                return Some(t);
            }
        }
        None
    }

    fn comparison_operands(&mut self, lhs: &Expr, rhs: &Expr) -> (String, String) {
        let (lt, rt) = TypeCtx::comparison_types(lhs, rhs);
        let ty = match (lt, rt) {
            (Some(TypeExpr::Int), Some(r)) => Some(r),
            (Some(l), _) => Some(l),
            (None, r) => r,
        };
        (
            self.emit_operand(lhs, ty.as_ref()),
            self.emit_operand(rhs, ty.as_ref()),
        )
    }

    fn emit_field(&mut self, expr: &Expr, base: &Expr, field: &str) -> String {
        if let Some(p) = place(expr, self.types, &self.ref_vars) {
            return if self.is_moved(expr) {
                p.code
            } else {
                format!("{}.clone()", p.code)
            };
        }
        let bt = base.ty().repr();
        let b = self.emit_expr(base, None);
        if matches!(field, "0" | "1") {
            return format!("({b}).{field}");
        }
        if matches!(bt, Some(TypeExpr::Trace(_))) {
            return match field {
                "last" => format!("({b}).last_step()?.clone()"),
                "first" => format!("({b}).first_step()?.clone()"),
                _ => format!("({b}).{}.clone()", bare_ident(field)),
            };
        }
        if matches!(bt, Some(TypeExpr::List(_))) {
            return match field {
                "last" => format!("({b}).last().cloned().ok_or(\"missing-field\")?"),
                "first" => format!("({b}).first().cloned().ok_or(\"missing-field\")?"),
                _ => format!("({b}).{}.clone()", bare_ident(field)),
            };
        }
        if matches!(base.ty(), crate::lang::core_ir::CoreTy::Tapes(_)) {
            return format!("(*({b}).{}).clone()", bare_ident(field));
        }
        if let Some(TypeExpr::Named(owner, _)) = &bt
            && self.types.is_boxed_struct_field(owner, field)
        {
            return format!("(*({b}).{})", bare_ident(field));
        }
        format!("({b}).{}", bare_ident(field))
    }

    fn emit_try(&mut self, e: &Expr) -> String {
        let inner = self.emit_expr(e, None);
        if self.try_mode == TryMode::None && matches!(e.ty().repr(), Some(TypeExpr::Result(..))) {
            return format!(
                "match ({inner}) {{ Ok(__v) => __v, Err(_) => return Err(\"try-without-target\") }}"
            );
        }
        match self.try_mode {
            TryMode::OptionFn => {
                format!("match ({inner}) {{ Some(__v) => __v, None => return Ok(None) }}")
            }
            TryMode::ResultFn => {
                format!("match ({inner}) {{ Ok(__v) => __v, Err(__e) => return Ok(Err(__e)) }}")
            }
            TryMode::RuleWhere(lbl) => {
                format!("match ({inner}) {{ Some(__v) => __v, None => break '__rule_{lbl} }}")
            }
            TryMode::None => {
                format!(
                    "match ({inner}) {{ Some(__v) => __v, None => return Err(\"try-without-target\") }}"
                )
            }
        }
    }

    fn emit_let(
        &mut self,
        pat: &Pat,
        ann_ty: Option<&TypeExpr>,
        value: &Expr,
        body: &Expr,
        expected: Option<&TypeExpr>,
        tail: bool,
    ) -> String {
        if let Some(code) = self.emit_simple_let(pat, ann_ty, value, body, expected, tail) {
            return code;
        }
        let vt = ann_ty.cloned().or_else(|| value.ty().repr());
        let (bind, access) = self.emit_subject(value, ann_ty, "letv");
        let saved_locals = self.locals.clone();
        if let Some(ref ty) = vt {
            self.types.bind_pat_idents(pat, ty, &mut self.locals);
        }
        let mut pat_code = String::new();
        let mut bound = BTreeSet::new();
        self.emit_pat_check(
            &mut pat_code,
            &access,
            pat,
            vt.as_ref(),
            &mut bound,
            "return Err(\"let-pattern-mismatch\")",
        );
        self.in_tail = tail;
        let b_expr = self.emit_expr(body, expected);
        self.locals = saved_locals;
        format!("{{ {bind} {pat_code} {b_expr} }}")
    }

    /// Emit a `let` whose pattern only names tuple components as a native Rust pattern, so an
    /// owned value is taken apart by move and a borrowed one by reference. Returns `None` when
    /// the value is an owned local that is read again later.
    fn emit_simple_let(
        &mut self,
        pat: &Pat,
        ann_ty: Option<&TypeExpr>,
        value: &Expr,
        body: &Expr,
        expected: Option<&TypeExpr>,
        tail: bool,
    ) -> Option<String> {
        let mut vars = Vec::new();
        let pattern = simple_pattern(pat, &mut vars)?;
        let source = place(value, self.types, &self.ref_vars);
        let borrowed = source
            .as_ref()
            .filter(|p| self.ref_vars.contains(p.root))
            .map(|p| format!("&{}", p.code));
        if source.is_some()
            && borrowed.is_none()
            && !matches!(pat, Pat::Bind(_))
            && !self.is_moved(value)
        {
            return None;
        }
        let ann = ann_ty.map_or_else(String::new, |t| {
            format!(
                ": {}{}",
                if borrowed.is_some() { "&" } else { "" },
                rust_type(t, self.types)
            )
        });
        let by_ref = borrowed.is_some();
        let rhs = borrowed.unwrap_or_else(|| self.emit_expr(value, ann_ty));
        let saved_locals = self.locals.clone();
        if let Some(ty) = ann_ty.cloned().or_else(|| value.ty().repr()) {
            self.types.bind_pat_idents(pat, &ty, &mut self.locals);
        }
        for &var in &vars {
            if by_ref {
                self.ref_vars.insert(var.clone());
            } else {
                self.mark_last_uses(var, body);
            }
        }
        self.in_tail = tail;
        let b_expr = self.emit_expr(body, expected);
        for &var in &vars {
            self.ref_vars.remove(var);
        }
        self.locals = saved_locals;
        Some(format!("{{ let {pattern}{ann} = {rhs}; {b_expr} }}"))
    }

    fn emit_match(
        &mut self,
        site: &Expr,
        scrutinee: &Expr,
        arms: &[(Pat, Expr)],
        expected: Option<&TypeExpr>,
        tail: bool,
    ) -> String {
        let st = scrutinee.ty().repr();
        let arm_ty = expected.cloned().or_else(|| {
            arms.iter()
                .find_map(|(_, body)| body.ty().repr().filter(|t| *t != TypeExpr::Int))
        });
        let eff = arm_ty.as_ref().or(expected);
        let (bind, access) = self.emit_subject(scrutinee, None, "scrut");
        let m_lbl = self.fresh("match");
        let mut out = format!("'{m_lbl}: {{ {bind} ");
        for (i, (pat, body)) in arms.iter().enumerate() {
            let a_lbl = format!("{m_lbl}_a{i}");
            let saved = self.locals.clone();
            if let Some(ref ty) = st {
                self.types.bind_pat_idents(pat, ty, &mut self.locals);
            }
            let mut pat_code = String::new();
            let mut bound = BTreeSet::new();
            self.emit_pat_check(
                &mut pat_code,
                &access,
                pat,
                st.as_ref(),
                &mut bound,
                &format!("break '{a_lbl}"),
            );
            self.in_tail = tail;
            pat_code.push_str(&self.arm_hits(site, i));
            let b_expr = self.emit_expr(body, eff);
            self.locals = saved;
            let _ = write!(
                out,
                "'{a_lbl}: {{ {pat_code} break '{m_lbl} ({b_expr}); }} "
            );
        }
        out.push_str("return Err(\"non-exhaustive-match\"); }");
        out
    }

    fn emit_is_pat(&mut self, expr: &Expr, pat: &Pat) -> String {
        let ty = expr.ty().repr();
        let (bind, access) = self.emit_subject(expr, None, "isv");
        let lbl = self.fresh("is");
        let mut pat_code = String::new();
        let mut bound = BTreeSet::new();
        self.emit_pat_check(
            &mut pat_code,
            &access,
            pat,
            ty.as_ref(),
            &mut bound,
            &format!("break '{lbl} false"),
        );
        format!("'{lbl}: {{ {bind} {pat_code} true }}")
    }

    fn emit_assert(
        &mut self,
        cond: &Expr,
        rest: Option<&Expr>,
        expected: Option<&TypeExpr>,
    ) -> String {
        let c = self.emit_expr(cond, Some(&TypeExpr::Bool));
        let tail = rest.map_or_else(|| "()".to_owned(), |r| self.emit_expr(r, expected));
        format!("{{ if !({c}) {{ return Err(\"assertion-failed\"); }} {tail} }}")
    }

    fn emit_struct_field_value(&mut self, owner: &str, field: &str, value: &Expr) -> String {
        let val = self.emit_expr(value, value.ty().repr().as_ref());
        if self.types.is_boxed_struct_field(owner, field) {
            format!("Box::new({val})")
        } else {
            val
        }
    }

    fn emit_struct_lit(
        &mut self,
        name: &str,
        base: Option<&Expr>,
        fields: &[(String, Expr)],
    ) -> String {
        let rname = self.types.rust_named_type(name);
        let Some(b) = base else {
            let mut parts = Vec::new();
            for (fname, fexpr) in fields {
                let val = self.emit_struct_field_value(name, fname, fexpr);
                parts.push(format!("{}: {val}", bare_ident(fname)));
            }
            return format!("{rname} {{ {} }}", parts.join(", "));
        };
        if let Some(p) = place(b, self.types, &self.ref_vars).filter(|p| p.plain) {
            let mut code = "{ ".to_owned();
            let mut parts = Vec::new();
            for (fname, fexpr) in fields {
                let val = self.emit_struct_field_value(name, fname, fexpr);
                let fv = self.fresh("field");
                let _ = write!(code, "let {fv} = {val}; ");
                parts.push(format!("{}: {fv}", bare_ident(fname)));
            }
            if self.is_moved(b) {
                parts.push(format!("..{}", p.code));
            } else {
                match self.types.structs.get(name) {
                    Some(decl) => parts.extend(
                        decl.keys()
                            .filter(|f| !fields.iter().any(|(given, _)| given == *f))
                            .map(|f| {
                                let id = bare_ident(f);
                                format!("{id}: {}.{id}.clone()", p.code)
                            }),
                    ),
                    None => parts.push(format!("..{}.clone()", p.code)),
                }
            }
            let _ = write!(code, "{rname} {{ {} }} }}", parts.join(", "));
            return code;
        }
        let b_expr = self.emit_expr(b, b.ty().repr().as_ref());
        let bv = self.fresh("base");
        let mut code = format!("{{ let {bv} = {b_expr}; ");
        let mut parts = Vec::new();
        for (fname, fexpr) in fields {
            let val = self.emit_struct_field_value(name, fname, fexpr);
            let fv = self.fresh("field");
            let _ = write!(code, "let {fv} = {val}; ");
            parts.push(format!("{}: {fv}", bare_ident(fname)));
        }
        parts.push(format!("..{bv}"));
        let _ = write!(code, "{rname} {{ {} }} }}", parts.join(", "));
        code
    }

    fn emit_ctor_struct(
        &mut self,
        enum_name: &str,
        variant: &str,
        fields: &[(String, Expr)],
    ) -> String {
        let ftypes = self
            .types
            .enum_structs
            .get(&(enum_name.to_owned(), variant.to_owned()))
            .cloned();
        let mut parts = Vec::new();
        for (fname, fexpr) in fields {
            let fty = ftypes.as_ref().and_then(|m| m.get(fname));
            let mut val = self.emit_expr(fexpr, fexpr.ty().repr().as_ref());
            if let Some(t) = fty
                && self.types.is_boxed_field(enum_name, t)
            {
                val = format!("Box::new({val})");
            }
            parts.push(format!("{}: {val}", bare_ident(fname)));
        }
        let owner = if self.types.machines.contains_key(enum_name) {
            format!("{}State", self.types.state_owner(enum_name))
        } else {
            self.types.rust_named_type(enum_name)
        };
        format!("{owner}::{variant} {{ {} }}", parts.join(", "))
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive qualified builtin and fixed-width op dispatch"
    )]
    fn emit_qual_call(
        &mut self,
        ns: &str,
        op: &str,
        builtin: Option<B>,
        args: Option<&[Expr]>,
        expected: Option<&TypeExpr>,
    ) -> String {
        let Some(as_) = args else {
            if self.types.machines.contains_key(ns) {
                return format!("{ns}State::{op}");
            }
            return format!("{}::{op}", self.types.rust_named_type(ns));
        };
        let Some(code) = builtin else {
            return self.emit_hook_or_ctor_qual_call(ns, op, as_);
        };
        let result = match code {
            B::MapEmpty
            | B::MapInsert
            | B::MapGet
            | B::MapGetOr
            | B::MapContains
            | B::MapRemove
            | B::MapEntries
            | B::SetEmpty
            | B::SetInsert
            | B::SetContains => self.emit_map_set_qual_call(code, as_, expected),
            B::ListLen
            | B::ListPush
            | B::ListGet
            | B::ListGetOr
            | B::ListSet
            | B::ListTake
            | B::ListDrop
            | B::ListReverse
            | B::ListConcat
            | B::StrLen
            | B::StrConcat
            | B::StrStartsWith
            | B::StrEndsWith
            | B::StrStripPrefix
            | B::StrStripSuffix
            | B::StrSlice
            | B::StrByteAt
            | B::StrUnescapeLit => self.emit_list_str_qual_call(code, as_, expected),
            B::BytesEmpty
            | B::BytesFromU8
            | B::BytesFromList
            | B::BytesZeros
            | B::BytesLen
            | B::BytesGet
            | B::BytesGetOr
            | B::BytesSlice
            | B::BytesConcat
            | B::BytesToU256Be
            | B::BytesFromU256Be => self.emit_bytes_qual_call(code, as_),
            B::IntCast(..) | B::IntToStr(_) | B::U256ToHex | B::U256FromHex => {
                self.emit_int_cast_qual_call(code, as_)
            }
            B::FloatFromBits(_)
            | B::FloatToBits(_)
            | B::FloatIsNaN(_)
            | B::FloatIsInfinite(_)
            | B::FloatNeg(_)
            | B::FloatAbs(_)
            | B::FloatAdd(_)
            | B::FloatSub(_)
            | B::FloatMul(_)
            | B::FloatDiv(_)
            | B::FloatRem(_)
            | B::FloatSqrt(_)
            | B::FloatIeeeEq(_)
            | B::FloatIeeeLt(_)
            | B::FloatIeeeLe(_)
            | B::FloatIeeeGt(_)
            | B::FloatIeeeGe(_)
            | B::FloatCast(_, _) => self.emit_float_qual_call(code, as_),
            B::SpanOf => None,
            B::SyntaxArenaRoot
            | B::SyntaxArenaNodeCount
            | B::SyntaxArenaNodeKind
            | B::SyntaxArenaNodeIsLeaf
            | B::SyntaxArenaNodeSpan
            | B::SyntaxArenaChildren
            | B::SyntaxArenaChildCount
            | B::SyntaxArenaChildAt
            | B::SyntaxArenaLeafText
            | B::SyntaxArenaSource => self.emit_syntax_arena_qual_call(code, as_),
            B::IntWrappingAdd(w)
            | B::IntWrappingSub(w)
            | B::IntWrappingMul(w)
            | B::IntCheckedAdd(w)
            | B::IntCheckedSub(w)
            | B::IntCheckedMul(w)
            | B::IntCheckedDiv(w)
            | B::IntCheckedRem(w)
            | B::IntTruncDiv(w)
            | B::IntTruncRem(w)
            | B::IntSaturatingAdd(w)
            | B::IntSaturatingSub(w)
            | B::IntSaturatingMul(w) => {
                let wty = w.repr();
                let a0 = self.emit_expr(&as_[0], Some(&wty));
                let a1 = self.emit_expr(&as_[1], Some(&wty));
                let rty = rust_type(&wty, self.types);
                Some(match code {
                    B::IntCheckedDiv(_) => format!("__kayo_checked_div::<{rty}>({a0}, {a1})"),
                    B::IntCheckedRem(_) => format!("__kayo_checked_rem::<{rty}>({a0}, {a1})"),
                    B::IntTruncDiv(_) => format!("__kayo_trunc_div::<{rty}>({a0}, {a1})?"),
                    B::IntTruncRem(_) => format!("__kayo_trunc_rem::<{rty}>({a0}, {a1})?"),
                    _ => format!("({a0}).{}({a1})", bare_ident(op)),
                })
            }
            B::IntClz(w)
            | B::IntCtz(w)
            | B::IntPopcnt(w)
            | B::IntRotl(w)
            | B::IntRotr(w)
            | B::IntLtS(w)
            | B::IntLeS(w)
            | B::IntGtS(w)
            | B::IntGeS(w)
            | B::IntDivS(w)
            | B::IntRemS(w)
            | B::IntCheckedDivS(w)
            | B::IntCheckedRemS(w)
            | B::IntShrSMasked(w)
            | B::IntShrSSat(w)
            | B::IntSext(w) => {
                let wty = w.repr();
                let rty = rust_type(&wty, self.types);
                let mut vals = Vec::with_capacity(as_.len());
                for (i, arg) in as_.iter().enumerate() {
                    let ty = if matches!(code, B::IntSext(_)) && i == 1 {
                        TypeExpr::U32
                    } else {
                        wty.clone()
                    };
                    vals.push(self.emit_expr(arg, Some(&ty)));
                }
                let name = code.fixed_width_op_name().unwrap_or("clz");
                let call = format!("<{rty} as KayoFixedWidth>::k_{name}({})", vals.join(", "));
                Some(if matches!(code, B::IntDivS(_) | B::IntRemS(_) | B::IntSext(_)) {
                    format!("{call}?")
                } else {
                    call
                })
            }
        };
        result.expect("verified builtin")
    }

    fn emit_numeric_arg(&mut self, arg: &Expr, expected: Option<&TypeExpr>) -> String {
        self.emit_arg(arg, expected)
    }
    fn emit_map_set_qual_call(
        &mut self,
        op: B,
        as_: &[Expr],
        expected: Option<&TypeExpr>,
    ) -> Option<String> {
        let out = match op {
            B::MapEmpty => match expected {
                Some(TypeExpr::Map(k, v)) => {
                    format!(
                        "BTreeMap::<{}, {}>::new()",
                        rust_type(k, self.types),
                        rust_type(v, self.types)
                    )
                }
                _ => "BTreeMap::new()".to_owned(),
            },
            B::MapInsert => {
                let mty = expected.cloned().or_else(|| as_[0].ty().repr());
                let (kt, vt) = match &mty {
                    Some(TypeExpr::Map(k, v)) => (Some(k.as_ref()), Some(v.as_ref())),
                    _ => (None, None),
                };
                let m = self.emit_expr(&as_[0], mty.as_ref());
                let k = self.emit_numeric_arg(&as_[1], kt);
                let v = self.emit_expr(&as_[2], vt);
                format!("__kayo_map_insert({m}, {k}, {v})")
            }
            B::MapEntries => {
                let m = self.emit_expr_borrow(&as_[0], None);
                format!(
                    "__kayo_map_entries({m}).map(|(k, v)| (k.clone(), v.clone())).collect::<Vec<_>>()"
                )
            }
            B::MapGet | B::MapRemove | B::MapContains => {
                let mty = as_[0].ty().repr();
                let kt = match &mty {
                    Some(TypeExpr::Map(k, _)) => Some(k.as_ref()),
                    _ => None,
                };
                let m = if op == B::MapRemove {
                    self.emit_expr(&as_[0], expected)
                } else {
                    self.emit_operand(&as_[0], None)
                };
                let k = self.emit_key(&as_[1], kt);
                match op {
                    B::MapGet => format!("__kayo_map_get(&{m}, &{k})"),
                    B::MapRemove => format!("__kayo_map_remove({m}, &{k})"),
                    _ => format!("{m}.contains_key(&{k})"),
                }
            }
            B::MapGetOr => {
                let mty = as_[0].ty().repr();
                let (kt, vt) = match &mty {
                    Some(TypeExpr::Map(k, v)) => (Some(k.as_ref()), Some(v.as_ref())),
                    _ => (None, expected),
                };
                let m = self.emit_expr_borrow(&as_[0], None);
                let k = self.emit_key(&as_[1], kt);
                let def = self.emit_expr(&as_[2], vt.or(expected));
                format!("__kayo_map_get_or({m}, &{k}, {def})")
            }
            B::SetEmpty => match expected {
                Some(TypeExpr::Set(t)) => {
                    format!("BTreeSet::<{}>::new()", rust_type(t, self.types))
                }
                _ => "BTreeSet::new()".to_owned(),
            },
            B::SetInsert => {
                let et = match expected {
                    Some(TypeExpr::Set(t)) => Some(t.as_ref()),
                    _ => None,
                };
                format!(
                    "__kayo_set_insert({}, {})",
                    self.emit_expr(&as_[0], expected),
                    self.emit_expr(&as_[1], et)
                )
            }
            B::SetContains => {
                let sty = as_[0].ty().repr();
                let et = match &sty {
                    Some(TypeExpr::Set(t)) => Some(t.as_ref()),
                    _ => None,
                };
                format!(
                    "{}.contains({})",
                    self.emit_operand(&as_[0], None),
                    self.emit_expr_borrow(&as_[1], et)
                )
            }
            _ => return None,
        };
        Some(out)
    }

    fn emit_list_str_qual_call(
        &mut self,
        op: B,
        as_: &[Expr],
        expected: Option<&TypeExpr>,
    ) -> Option<String> {
        let out = match op {
            B::ListLen => {
                let target = self.emit_operand(&as_[0], None);
                let suffix = if self.is_trace_value(&as_[0]) {
                    ".steps()"
                } else {
                    ""
                };
                format!("({target}{suffix}.len() as u64)")
            }
            B::ListPush => {
                let et = match expected {
                    Some(TypeExpr::List(t)) => Some(t.as_ref().clone()),
                    _ => Self::list_elem_type(&as_[0]),
                };
                format!(
                    "__kayo_list_push({}, {})",
                    self.emit_list_operand(&as_[0], expected),
                    self.emit_expr(&as_[1], et.as_ref())
                )
            }
            B::ListGet => format!(
                "__kayo_list_get({}, {})",
                self.emit_list_slice(&as_[0]),
                self.emit_expr(&as_[1], Some(&TypeExpr::U64))
            ),
            B::ListGetOr => {
                let et = Self::list_elem_type(&as_[0]);
                format!(
                    "__kayo_list_get_or({}, {}, {})",
                    self.emit_list_slice(&as_[0]),
                    self.emit_expr(&as_[1], Some(&TypeExpr::U64)),
                    self.emit_expr(&as_[2], et.as_ref().or(expected))
                )
            }
            B::ListSet => {
                let lty = expected.cloned().or_else(|| as_[0].ty().repr());
                let et = match &lty {
                    Some(TypeExpr::List(t)) => Some(t.as_ref().clone()),
                    _ => Self::list_elem_type(&as_[0]),
                };
                format!(
                    "__kayo_list_set({}, {}, {})",
                    self.emit_list_operand(&as_[0], lty.as_ref()),
                    self.emit_expr(&as_[1], Some(&TypeExpr::U64)),
                    self.emit_expr(&as_[2], et.as_ref())
                )
            }
            B::ListTake | B::ListDrop => {
                let op = if op == B::ListTake { "take" } else { "drop" };
                format!(
                    "__kayo_list_{op}({}, {})",
                    self.emit_list_operand(&as_[0], expected),
                    self.emit_expr(&as_[1], Some(&TypeExpr::U64))
                )
            }
            B::ListReverse => format!(
                "__kayo_list_reverse({})",
                self.emit_list_operand(&as_[0], expected)
            ),
            B::ListConcat => format!(
                "__kayo_list_concat({}, {})?",
                self.emit_list_operand(&as_[0], expected),
                self.emit_list_operand(&as_[1], expected)
            ),
            _ => return self.emit_str_qual_call(op, as_),
        };
        Some(out)
    }

    fn emit_str_qual_call(&mut self, op: B, as_: &[Expr]) -> Option<String> {
        let out = match op {
            B::StrLen => format!("({}.len() as u64)", self.emit_operand(&as_[0], None)),
            B::StrConcat => format!(
                "__kayo_str_concat({}, {})?",
                self.emit_expr(&as_[0], Some(&TypeExpr::Str)),
                self.emit_expr(&as_[1], Some(&TypeExpr::Str))
            ),
            B::StrStartsWith
            | B::StrEndsWith
            | B::StrStripPrefix
            | B::StrStripSuffix => {
                let helper = match op {
                    B::StrStartsWith => "__kayo_str_starts_with",
                    B::StrEndsWith => "__kayo_str_ends_with",
                    B::StrStripPrefix => "__kayo_str_strip_prefix",
                    _ => "__kayo_str_strip_suffix",
                };
                format!(
                    "{helper}({}, {})",
                    self.emit_expr_borrow(&as_[0], Some(&TypeExpr::Str)),
                    self.emit_expr_borrow(&as_[1], Some(&TypeExpr::Str))
                )
            }
            B::StrSlice => format!(
                "__kayo_str_slice({}, {}, {})",
                self.emit_expr_borrow(&as_[0], Some(&TypeExpr::Str)),
                self.emit_expr(&as_[1], Some(&TypeExpr::U64)),
                self.emit_expr(&as_[2], Some(&TypeExpr::U64))
            ),
            B::StrByteAt => format!(
                "__kayo_str_byte_at({}, {})",
                self.emit_expr_borrow(&as_[0], Some(&TypeExpr::Str)),
                self.emit_expr(&as_[1], Some(&TypeExpr::U64))
            ),
            B::StrUnescapeLit => format!(
                "__kayo_str_unescape_lit({})",
                self.emit_expr_borrow(&as_[0], Some(&TypeExpr::Str))
            ),
            _ => return None,
        };
        Some(out)
    }

    fn emit_syntax_arena_qual_call(&mut self, op: B, as_: &[Expr]) -> Option<String> {
        let arena_ty = TypeExpr::Named("SyntaxArena".to_owned(), Vec::new());
        let arena = self.emit_expr_borrow(&as_[0], Some(&arena_ty));
        let out = match op {
            B::SyntaxArenaRoot => format!("({arena}).root()"),
            B::SyntaxArenaNodeCount => format!("({arena}).node_count()"),
            B::SyntaxArenaNodeKind => format!(
                "String::from(({arena}).node_kind({}))",
                self.emit_expr(&as_[1], Some(&TypeExpr::U64))
            ),
            B::SyntaxArenaNodeIsLeaf => format!(
                "({arena}).node_is_leaf({})",
                self.emit_expr(&as_[1], Some(&TypeExpr::U64))
            ),
            B::SyntaxArenaNodeSpan => format!(
                "__kayo_arena_node_span({arena}, {})",
                self.emit_expr(&as_[1], Some(&TypeExpr::U64))
            ),
            B::SyntaxArenaChildren => format!(
                "({arena}).children({})",
                self.emit_expr(&as_[1], Some(&TypeExpr::U64))
            ),
            B::SyntaxArenaChildCount => format!(
                "({arena}).child_count({})",
                self.emit_expr(&as_[1], Some(&TypeExpr::U64))
            ),
            B::SyntaxArenaChildAt => format!(
                "({arena}).child_at({}, {})",
                self.emit_expr(&as_[1], Some(&TypeExpr::U64)),
                self.emit_expr(&as_[2], Some(&TypeExpr::U64))
            ),
            B::SyntaxArenaLeafText => format!(
                "String::from(({arena}).leaf_text({}))",
                self.emit_expr(&as_[1], Some(&TypeExpr::U64))
            ),
            B::SyntaxArenaSource => format!("String::from(({arena}).source())"),
            _ => return None,
        };
        Some(out)
    }

    fn emit_bytes_qual_call(&mut self, op: B, as_: &[Expr]) -> Option<String> {
        let out = match op {
            B::BytesEmpty => "KayoBytes(Vec::new())".to_owned(),
            B::BytesFromU8 => {
                format!(
                    "KayoBytes(vec![{}])",
                    self.emit_expr(&as_[0], Some(&TypeExpr::U8))
                )
            }
            B::BytesFromList => format!(
                "KayoBytes({})",
                self.emit_expr(&as_[0], Some(&TypeExpr::List(Box::new(TypeExpr::U8))))
            ),
            B::BytesZeros => {
                format!(
                    "__kayo_bytes_zeros({})?",
                    self.emit_expr(&as_[0], Some(&TypeExpr::U64))
                )
            }
            B::BytesLen => {
                format!(
                    "({}.0.len() as u64)",
                    self.emit_operand(&as_[0], Some(&TypeExpr::Bytes))
                )
            }
            B::BytesGet => format!(
                "__kayo_bytes_get({}, {})",
                self.emit_expr_borrow(&as_[0], Some(&TypeExpr::Bytes)),
                self.emit_expr(&as_[1], Some(&TypeExpr::U64))
            ),
            B::BytesGetOr => format!(
                "__kayo_bytes_get_or({}, {}, {})",
                self.emit_expr_borrow(&as_[0], Some(&TypeExpr::Bytes)),
                self.emit_expr(&as_[1], Some(&TypeExpr::U64)),
                self.emit_expr(&as_[2], Some(&TypeExpr::U8))
            ),
            B::BytesSlice => format!(
                "__kayo_bytes_slice({}, {}, {})",
                self.emit_expr_borrow(&as_[0], Some(&TypeExpr::Bytes)),
                self.emit_expr(&as_[1], Some(&TypeExpr::U64)),
                self.emit_expr(&as_[2], Some(&TypeExpr::U64))
            ),
            B::BytesConcat => format!(
                "__kayo_bytes_concat({}, {})?",
                self.emit_expr(&as_[0], Some(&TypeExpr::Bytes)),
                self.emit_expr(&as_[1], Some(&TypeExpr::Bytes))
            ),
            B::BytesToU256Be => format!(
                "KayoU256::from_be_bytes(&{}.0)",
                self.emit_operand(&as_[0], Some(&TypeExpr::Bytes))
            ),
            B::BytesFromU256Be => format!(
                "KayoBytes(({}).to_be_bytes().to_vec())",
                self.emit_expr(&as_[0], Some(&TypeExpr::U256))
            ),
            _ => return None,
        };
        Some(out)
    }

    fn emit_float_qual_call(&mut self, op: B, as_: &[Expr]) -> Option<String> {
        use crate::lang::core_ir::FloatWidth as FW;
        let out = match op {
            B::FloatFromBits(FW::F32) => format!(
                "KayoF32::from_bits({})",
                self.emit_expr(&as_[0], Some(&TypeExpr::U32))
            ),
            B::FloatFromBits(FW::F64) => format!(
                "KayoF64::from_bits({})",
                self.emit_expr(&as_[0], Some(&TypeExpr::U64))
            ),
            B::FloatToBits(w) => format!("({}).to_bits()", self.emit_expr(&as_[0], Some(&w.to_type_expr()))),
            B::FloatIsNaN(w) => format!("({}).is_nan()", self.emit_expr(&as_[0], Some(&w.to_type_expr()))),
            B::FloatIsInfinite(w) => {
                format!("({}).is_infinite()", self.emit_expr(&as_[0], Some(&w.to_type_expr())))
            }
            B::FloatNeg(w) => format!("({}).ieee_neg()", self.emit_expr(&as_[0], Some(&w.to_type_expr()))),
            B::FloatAbs(w) => format!("({}).abs()", self.emit_expr(&as_[0], Some(&w.to_type_expr()))),
            B::FloatSqrt(w) => format!("({}).sqrt()", self.emit_expr(&as_[0], Some(&w.to_type_expr()))),
            B::FloatAdd(w) => format!(
                "({}).ieee_add({})",
                self.emit_expr(&as_[0], Some(&w.to_type_expr())),
                self.emit_expr(&as_[1], Some(&w.to_type_expr()))
            ),
            B::FloatSub(w) => format!(
                "({}).ieee_sub({})",
                self.emit_expr(&as_[0], Some(&w.to_type_expr())),
                self.emit_expr(&as_[1], Some(&w.to_type_expr()))
            ),
            B::FloatMul(w) => format!(
                "({}).ieee_mul({})",
                self.emit_expr(&as_[0], Some(&w.to_type_expr())),
                self.emit_expr(&as_[1], Some(&w.to_type_expr()))
            ),
            B::FloatDiv(w) => format!(
                "({}).ieee_div({})",
                self.emit_expr(&as_[0], Some(&w.to_type_expr())),
                self.emit_expr(&as_[1], Some(&w.to_type_expr()))
            ),
            B::FloatRem(w) => format!(
                "({}).ieee_rem({})",
                self.emit_expr(&as_[0], Some(&w.to_type_expr())),
                self.emit_expr(&as_[1], Some(&w.to_type_expr()))
            ),
            B::FloatIeeeEq(w) => format!(
                "({}).ieee_eq({})",
                self.emit_expr(&as_[0], Some(&w.to_type_expr())),
                self.emit_expr(&as_[1], Some(&w.to_type_expr()))
            ),
            B::FloatIeeeLt(w) => format!(
                "({}).ieee_lt({})",
                self.emit_expr(&as_[0], Some(&w.to_type_expr())),
                self.emit_expr(&as_[1], Some(&w.to_type_expr()))
            ),
            B::FloatIeeeLe(w) => format!(
                "({}).ieee_le({})",
                self.emit_expr(&as_[0], Some(&w.to_type_expr())),
                self.emit_expr(&as_[1], Some(&w.to_type_expr()))
            ),
            B::FloatIeeeGt(w) => format!(
                "({}).ieee_gt({})",
                self.emit_expr(&as_[0], Some(&w.to_type_expr())),
                self.emit_expr(&as_[1], Some(&w.to_type_expr()))
            ),
            B::FloatIeeeGe(w) => format!(
                "({}).ieee_ge({})",
                self.emit_expr(&as_[0], Some(&w.to_type_expr())),
                self.emit_expr(&as_[1], Some(&w.to_type_expr()))
            ),
            B::FloatCast(FW::F32, FW::F64) => {
                format!("({}).to_f64()", self.emit_expr(&as_[0], Some(&TypeExpr::F32)))
            }
            B::FloatCast(FW::F64, FW::F32) => {
                format!("({}).to_f32()", self.emit_expr(&as_[0], Some(&TypeExpr::F64)))
            }
            _ => return None,
        };
        Some(out)
    }

    fn emit_int_cast_qual_call(&mut self, op: B, as_: &[Expr]) -> Option<String> {
        use TypeExpr as T;
        if let B::IntCast(src, dst) = op {
            let (src, dst) = (src.repr(), dst.repr());
            let value = self.emit_numeric_arg(&as_[0], Some(&src));
            return Some(match (&src, &dst) {
                (T::U256, T::Int) => format!("KayoInt::from_words(({value}).0)"),
                (T::U256, T::U64) => format!("({value}).to_u64()"),
                (T::U256, T::U8) => format!("({value}).to_u8()"),
                (T::Int, T::U256) => format!("KayoU256(({value}).words())"),
                (T::Int, T::U64) => format!("({value}).low()"),
                (T::U8, T::U256) => format!("KayoU256::from_u64(u64::from({value}))"),
                (T::U64, T::U256) => format!("KayoU256::from_u64({value})"),
                (_, T::Int) | (T::U8, T::U32) | (T::U8 | T::U16 | T::U32, T::U64) => {
                    format!("{}::from({value})", rust_type(&dst, self.types))
                }
                _ => format!("(({value}) as {})", rust_type(&dst, self.types)),
            });
        }
        match op {
            B::U256FromHex => Some(format!(
                "KayoU256::from_hex_str({})",
                self.emit_expr_borrow(&as_[0], Some(&T::Str))
            )),
            B::U256ToHex => Some(format!(
                "({}).to_hex_string()",
                self.emit_numeric_arg(&as_[0], Some(&T::U256))
            )),
            B::IntToStr(W::U256) => Some(format!(
                "({}).to_dec_string()",
                self.emit_numeric_arg(&as_[0], Some(&T::U256))
            )),
            B::IntToStr(w) => {
                let ty = w.repr();
                let value = self.emit_numeric_arg(&as_[0], Some(&ty));
                Some(format!(
                    "__kayo_to_str::<{}>({value})",
                    rust_type(&ty, self.types)
                ))
            }
            _ => None,
        }
    }

    fn emit_hook_or_ctor_qual_call(&mut self, ns: &str, op: &str, as_: &[Expr]) -> String {
        if let Some((ptys, _)) = self
            .types
            .hooks
            .get(&(ns.to_owned(), op.to_owned()))
            .cloned()
        {
            let rendered: Vec<String> = as_
                .iter()
                .enumerate()
                .map(|(i, a)| self.emit_expr(a, ptys.get(i)))
                .collect();
            return format!(
                "__kayo_hooks.{}.{}({})?",
                bare_ident(&ns.to_ascii_lowercase()),
                bare_ident(op),
                rendered.join(", ")
            );
        }
        let ptys = self
            .types
            .enum_tuples
            .get(&(ns.to_owned(), op.to_owned()))
            .cloned();
        let rendered: Vec<String> = as_
            .iter()
            .enumerate()
            .map(|(i, a)| {
                let fty = ptys.as_ref().and_then(|ts| ts.get(i));
                let mut v = self.emit_expr(a, a.ty().repr().as_ref());
                if let Some(t) = fty
                    && self.types.is_boxed_field(ns, t)
                {
                    v = format!("Box::new({v})");
                }
                v
            })
            .collect();
        let owner = if self.types.machines.contains_key(ns) {
            format!("{ns}State")
        } else {
            self.types.rust_named_type(ns)
        };
        format!("{owner}::{op}({})", rendered.join(", "))
    }

    /// Expected type of each argument of a call of `callee` declared `(ptys) -> ret`: the declared
    /// parameter type with the call's type arguments substituted, or `None` where it still names a
    /// type parameter of `callee` that the call does not determine.
    ///
    /// The type arguments are read off by matching the declared parameter types against the checked
    /// argument types, and `ret` against the checked call type `result_ty`.
    fn instantiate_params(
        &self,
        ptys: &[TypeExpr],
        ret: &TypeExpr,
        args: &[Expr],
        result_ty: &CoreTy,
    ) -> Vec<Option<TypeExpr>> {
        let mut vars = BTreeSet::new();
        for t in ptys.iter().chain([ret]) {
            collect_nullary_named(t, &mut vars);
        }
        let mut subst = BTreeMap::new();
        for (p, a) in ptys.iter().zip(args) {
            self.match_type_args(p, a.ty(), &vars, &mut subst);
        }
        self.match_type_args(ret, result_ty, &vars, &mut subst);
        ptys.iter()
            .map(|p| {
                let mut unbound = BTreeSet::new();
                collect_nullary_named(p, &mut unbound);
                unbound
                    .iter()
                    .all(|v| subst.contains_key(v))
                    .then(|| substitute_named(p, &subst))
            })
            .collect()
    }

    /// Bind each candidate type variable of `decl` (a nullary `Named` in `vars`) to the matching
    /// part of the checked type `actual`, keeping the first binding. Parts of `actual` naming a type
    /// parameter that is not in scope here carry no type argument and bind nothing.
    fn match_type_args(
        &self,
        decl: &TypeExpr,
        actual: &CoreTy,
        vars: &BTreeSet<String>,
        out: &mut BTreeMap<String, TypeExpr>,
    ) {
        match (decl.unrestricted(), actual) {
            (TypeExpr::Named(n, ps), _) if ps.is_empty() && vars.contains(n) => {
                if !out.contains_key(n)
                    && self.in_scope(actual)
                    && let Some(t) = actual.repr()
                {
                    out.insert(n.clone(), t);
                }
            }
            (TypeExpr::Option(d), CoreTy::Option(a))
            | (TypeExpr::List(d), CoreTy::List(a))
            | (TypeExpr::Set(d), CoreTy::Set(a)) => self.match_type_args(d, a, vars, out),
            (TypeExpr::Result(d1, d2), CoreTy::Result(a1, a2))
            | (TypeExpr::Map(d1, d2), CoreTy::Map(a1, a2))
            | (TypeExpr::Tuple(d1, d2, _), CoreTy::Pair(a1, a2)) => {
                self.match_type_args(d1, a1, vars, out);
                self.match_type_args(d2, a2, vars, out);
            }
            (TypeExpr::Named(n, ds), CoreTy::Struct(m, as_) | CoreTy::Enum(m, as_))
                if n == m && ds.len() == as_.len() =>
            {
                for (d, a) in ds.iter().zip(as_) {
                    self.match_type_args(d, a, vars, out);
                }
            }
            _ => {}
        }
    }

    /// Whether every type parameter `ty` names is in scope in the Rust body being emitted.
    fn in_scope(&self, ty: &CoreTy) -> bool {
        match ty {
            CoreTy::TypeParam(n) => self.scope_type_params.contains(n),
            CoreTy::Nat(e) => e.vars().all(|v| self.scope_type_params.contains(v)),
            CoreTy::List(a) | CoreTy::Option(a) | CoreTy::Set(a) => self.in_scope(a),
            CoreTy::Pair(a, b) | CoreTy::Result(a, b) | CoreTy::Map(a, b) => {
                self.in_scope(a) && self.in_scope(b)
            }
            CoreTy::Struct(_, ts) | CoreTy::Enum(_, ts) => ts.iter().all(|t| self.in_scope(t)),
            _ => true,
        }
    }

    fn emit_call(
        &mut self,
        callee: &str,
        target: &crate::lang::core_ir::CalleeTarget,
        args: &[Expr],
        result_ty: &CoreTy,
    ) -> String {
        use crate::lang::core_ir::{CalleeTarget, GrammarOp};
        match target {
            CalleeTarget::Fn(_) | CalleeTarget::Mapping { .. } => {
                if let Some((ptys, ret, has_dec)) = self.types.fns.get(callee) {
                    let has_dec = *has_dec;
                    let ptys = self.instantiate_params(ptys, ret, args, result_ty);
                    let mut rendered: Vec<String> = args
                        .iter()
                        .enumerate()
                        .map(|(i, a)| {
                            let expected = ptys.get(i).and_then(Option::as_ref);
                            if self.types.call_borrows_arg(callee, target, i) {
                                self.emit_expr_borrow(a, expected)
                            } else {
                                self.emit_arg(a, expected)
                            }
                        })
                        .collect();
                    rendered.push("__kayo_hooks".to_owned());
                    if has_dec {
                        if let Some((ref owner, ref mvar)) = self.self_decreases
                            && self.types.measure_owners.get(callee) == Some(owner)
                        {
                            rendered.push(format!("Some({mvar}.clone())"));
                        } else {
                            rendered.push("None".to_owned());
                        }
                    }
                    return format!(
                        "{}({})?",
                        prefixed_ident("__kayo_fn_", callee),
                        rendered.join(", ")
                    );
                }
                let rendered: Vec<String> = args.iter().map(|a| self.emit_expr(a, None)).collect();
                format!("{}({})", bare_ident(callee), rendered.join(", "))
            }
            CalleeTarget::Query(_) => {
                let ptys = self
                    .types
                    .queries
                    .get(callee)
                    .map(|(ps, _)| ps.clone())
                    .unwrap_or_default();
                let mut rendered: Vec<String> = args
                    .iter()
                    .enumerate()
                    .map(|(i, a)| self.emit_arg(a, ptys.get(i)))
                    .collect();
                rendered.push("__kayo_hooks".to_owned());
                format!(
                    "{}({})?",
                    prefixed_ident("__kayo_query_", callee),
                    rendered.join(", ")
                )
            }
            CalleeTarget::Law(_) => {
                let ptys = self.types.laws.get(callee).cloned().unwrap_or_default();
                let mut rendered: Vec<String> = args
                    .iter()
                    .enumerate()
                    .map(|(i, a)| self.emit_arg(a, ptys.get(i)))
                    .collect();
                rendered.push("__kayo_hooks".to_owned());
                format!(
                    "{}({})?",
                    prefixed_ident("__kayo_law_", callee),
                    rendered.join(", ")
                )
            }
            CalleeTarget::Grammar { op, .. } => match op {
                GrammarOp::Parse | GrammarOp::Highlight => {
                    let rendered: Vec<String> = args
                        .iter()
                        .map(|a| self.emit_expr(a, Some(&TypeExpr::List(Box::new(TypeExpr::Str)))))
                        .collect();
                    format!("__kayo_fn_{callee}({})?", rendered.join(", "))
                }
                GrammarOp::ParseStr
                | GrammarOp::ParseBytes
                | GrammarOp::ParseCst
                | GrammarOp::ParseArena
                | GrammarOp::Unparse
                | GrammarOp::UnparseBytes
                | GrammarOp::UnparseCst
                | GrammarOp::Lex => {
                    let rendered: Vec<String> =
                        args.iter().map(|a| self.emit_expr(a, None)).collect();
                    format!("__kayo_fn_{callee}({})?", rendered.join(", "))
                }
            },
            CalleeTarget::Builtin(_) => "return Err(\"unsupported-builtin\")".to_owned(),
        }
    }

    fn emit_arg(&mut self, arg: &Expr, expected: Option<&TypeExpr>) -> String {
        self.emit_expr(arg, expected)
    }

    fn emit_quantifier(
        &mut self,
        is_forall: bool,
        var: &VarId,
        list_id: &VarId,
        pred: &Expr,
    ) -> String {
        let local_key = var_ident(list_id);
        let (local_place, list_expr, list_ty) = if let Some(ty) = self.locals.get(&local_key).cloned() {
            (Some(var_code(list_id, &self.ref_vars)), String::new(), Some(ty))
        } else {
            let (expr, ty) = self.emit_quantified_list(list_id);
            (None, expr, ty)
        };
        let elem_ty = match list_ty.clone() {
            Some(TypeExpr::List(t)) => Some(*t),
            Some(TypeExpr::Trace(m)) => match m.unrestricted() {
                TypeExpr::Named(mn, _) => Some(TypeExpr::Named(format!("{mn}__Step"), Vec::new())),
                other => Some(other.clone()),
            },
            _ => None,
        };
        let rv = var_ident(var);
        let saved = self.locals.clone();
        if let Some(et) = elem_ty {
            self.locals.insert(rv.clone(), et);
        }
        self.ref_vars.insert(var.clone());
        let p_expr = self.emit_expr(pred, Some(&TypeExpr::Bool));
        self.ref_vars.remove(var);
        self.locals = saved;
        let lbl = self.fresh("quant");
        let stop_val = !is_forall;
        if let Some(list) = local_place {
            let list_ref = if matches!(list_ty, Some(TypeExpr::Trace(_))) {
                format!("{list}.steps()")
            } else {
                format!("&{list}")
            };
            format!(
                "'{lbl}: {{ for {rv} in {list_ref} {{ if ({p_expr}) == {stop_val} {{ break '{lbl} {stop_val}; }} }} {is_forall} }}"
            )
        } else {
            let lv = self.fresh("quant_list");
            let list_ref = if matches!(list_ty, Some(TypeExpr::Trace(_))) {
                format!("{lv}.steps()")
            } else {
                format!("&{lv}")
            };
            format!(
                "'{lbl}: {{ let {lv} = {list_expr}; for {rv} in {list_ref} {{ if ({p_expr}) == {stop_val} {{ break '{lbl} {stop_val}; }} }} {is_forall} }}"
            )
        }
    }

    fn emit_list_fold(
        &mut self,
        list: &Expr,
        init: &Expr,
        acc_var: &VarId,
        elem_var: &VarId,
        body: &Expr,
        expected: Option<&TypeExpr>,
    ) -> String {
        let lty = list.ty().repr();
        let elem_ty = match &lty {
            Some(TypeExpr::List(t)) => Some(t.as_ref().clone()),
            Some(TypeExpr::Trace(m)) => match m.unrestricted() {
                TypeExpr::Named(mn, _) => Some(TypeExpr::Named(format!("{mn}__Step"), Vec::new())),
                other => Some(other.clone()),
            },
            _ => None,
        };
        let is_trace = self.is_trace_value(list);
        let source = place(list, self.types, &self.ref_vars)
            .filter(|_| is_trace || matches!(lty, Some(TypeExpr::List(_))));
        let by_ref = source.is_some();
        let iter_src = match source {
            Some(p) if is_trace => format!("{}.steps()", p.code),
            Some(p) => format!("{}.iter()", p.code),
            None if is_trace => format!("({}).steps().to_vec()", self.emit_expr(list, None)),
            None => self.emit_expr(list, None),
        };
        let init_ty = expected.cloned().or_else(|| init.ty().repr());
        let i_expr = self.emit_expr(init, init_ty.as_ref());
        let acc_id = var_ident(acc_var);
        let el_id = var_ident(elem_var);
        let saved = self.locals.clone();
        if let Some(at) = init_ty {
            self.locals.insert(acc_id.clone(), at);
        }
        if let Some(et) = elem_ty {
            self.locals.insert(el_id.clone(), et);
        }
        self.mark_last_uses(acc_var, body);
        if by_ref {
            self.ref_vars.insert(elem_var.clone());
        } else {
            self.mark_last_uses(elem_var, body);
        }
        let b_expr = self.emit_expr(body, expected);
        self.ref_vars.remove(elem_var);
        self.locals = saved;
        let items = self.fresh("items");
        format!(
            "{{ let {items} = {iter_src}; let mut {acc_id} = {i_expr}; for {el_id} in {items} {{ __kayo_hooks.__charge_call()?; {acc_id} = {b_expr}; }} {acc_id} }}"
        )
    }

    #[expect(clippy::too_many_arguments, reason = "temporal match AST fields")]
    fn emit_temporal_match(
        &mut self,
        trace: &Expr,
        s1: &crate::lang::core_ir::VarId,
        mid: &crate::lang::core_ir::VarId,
        s2: &crate::lang::core_ir::VarId,
        clauses: &[QueryClause],
        then_br: &Expr,
        else_br: &Expr,
        expected: Option<&TypeExpr>,
    ) -> String {
        let (s1, mid, s2) = (var_ident(s1), var_ident(mid), var_ident(s2));
        let t_ty = trace.ty().repr();
        let step_ty = match &t_ty {
            Some(TypeExpr::Trace(m)) => match m.unrestricted() {
                TypeExpr::Named(mn, _) => Some(TypeExpr::Named(format!("{mn}__Step"), Vec::new())),
                other => Some(other.clone()),
            },
            Some(TypeExpr::List(t)) => Some(t.as_ref().clone()),
            _ => None,
        };
        let is_trace = self.is_trace_value(trace);
        let steps_init = match place(trace, self.types, &self.ref_vars) {
            Some(p) if is_trace => format!("{}.steps()", p.code),
            Some(p) => format!("&{}", p.code),
            None if is_trace => format!("({}).steps().to_vec()", self.emit_expr(trace, None)),
            None => self.emit_expr(trace, None),
        };
        let steps_var = self.fresh("steps");
        let lbl = self.fresh("tmatch");
        let saved = self.locals.clone();
        if let Some(ref st) = step_ty {
            self.locals.insert(s1.clone(), st.clone());
            self.locals.insert(s2.clone(), st.clone());
            self.locals
                .insert(mid.clone(), TypeExpr::List(Box::new(st.clone())));
        }
        let mut clause_code = String::new();
        for c in clauses {
            match c {
                QueryClause::Requires(e) => {
                    let ce = self.emit_expr(e, Some(&TypeExpr::Bool));
                    let _ = write!(clause_code, "if !({ce}) {{ continue; }} ");
                }
                QueryClause::RequiresForall {
                    var, list_id, pred, ..
                } => {
                    let q = self.emit_quantifier(true, var, list_id, pred);
                    let _ = write!(clause_code, "if !({q}) {{ continue; }} ");
                }
                QueryClause::Let(p, e) => {
                    let vt = e.ty().repr();
                    let (bind, access) = self.emit_subject(e, None, "qlet");
                    if let Some(ref ty) = vt {
                        self.types.bind_pat_idents(p, ty, &mut self.locals);
                    }
                    let mut pc = String::new();
                    let mut bound = BTreeSet::new();
                    self.emit_pat_check(&mut pc, &access, p, vt.as_ref(), &mut bound, "continue");
                    let _ = write!(clause_code, "{bind} {pc} ");
                }
            }
        }
        let then_e = self.emit_expr(then_br, expected);
        self.locals = saved;
        let else_e = self.emit_expr(else_br, expected);
        format!(
            "'{lbl}: {{ let {steps_var} = {steps_init}; for __i in 0..{steps_var}.len() {{ for __j in (__i + 1)..{steps_var}.len() {{ let {s1} = {steps_var}[__i].clone(); let {mid} = {steps_var}[(__i + 1)..__j].to_vec(); let {s2} = {steps_var}[__j].clone(); {clause_code} break '{lbl} ({then_e}); }} }} {else_e} }}"
        )
    }

    fn emit_machine_init(
        &mut self,
        machine: &str,
        fields: &[(String, Expr)],
        hook_binds: &[HookBind],
    ) -> String {
        let (setup, _, tapes) = self.emit_machine_setup(machine, fields, hook_binds);
        format!("({{ {setup}{machine}Trace::init({tapes}, __kayo_hooks.clone()) }})")
    }

    fn emit_machine_run(
        &mut self,
        machine: &str,
        fields: &[(String, Expr)],
        handle_arms: &[HandleArm],
        hook_binds: &[HookBind],
    ) -> String {
        let (setup, frame, tapes) = self.emit_machine_setup(machine, fields, hook_binds);
        let run_auto = format!("({{ {setup}{machine}Trace::run_auto({tapes}, {frame})? }})");
        if handle_arms.is_empty() {
            return run_auto;
        }
        let Some(m) = self.types.machines.get(machine).cloned() else {
            return run_auto;
        };
        let mut arms_code = String::new();
        for (idx, arm) in handle_arms.iter().enumerate() {
            let sname = state_pat_name(&arm.state_pat);
            let lbl = format!("__h_{idx}");
            let saved = self.locals.clone();
            let mut pat_code = String::new();
            let mut bound = BTreeSet::new();
            let state_pat = state_pat_to_pat(machine, &arm.state_pat);
            let st_ty = TypeExpr::Named(format!("{machine}State"), Vec::new());
            self.types
                .bind_pat_idents(&state_pat, &st_ty, &mut self.locals);
            // Also bind state struct fields from `m.states`
            if let Some(sv) = m.states.iter().find(|s| s.name == sname)
                && let crate::lang::core_ir::VariantKind::Struct(fs) = &sv.kind
            {
                let fm: BTreeMap<String, TypeExpr> =
                    fs.iter().map(|f| (f.name.clone(), f.ty.clone())).collect();
                if let crate::lang::core_ir::StatePat::Struct(_, fps) = &arm.state_pat {
                    for fp in fps {
                        match fp {
                            FieldPat::Shorthand(f) => {
                                if let Some(ft) = fm.get(&f.name_hint) {
                                    self.locals.insert(var_ident(f), ft.clone());
                                }
                            }
                            FieldPat::Named(f, p) => {
                                if let Some(ft) = fm.get(f) {
                                    self.types.bind_pat_idents(p, ft, &mut self.locals);
                                }
                            }
                            FieldPat::Rest => {}
                        }
                    }
                }
            }
            self.emit_pat_check(
                &mut pat_code,
                "__cur_st",
                &state_pat,
                Some(&st_ty),
                &mut bound,
                &format!("break '{lbl}"),
            );
            let arg_ty = m
                .rules
                .iter()
                .find(|r| r.name == arm.rule_name)
                .and_then(|r| r.input.as_ref().map(|(_, t)| t.clone()));
            let arg_e = self.emit_expr(&arm.arg, arg_ty.as_ref());
            self.locals = saved;
            let _ = write!(
                arms_code,
                "'{lbl}: {{ {pat_code} return {}(__tapes, __cur_st, {arg_e}, __kayo_hooks)?.map(Some).ok_or(\"input-rule-not-enabled\"); }} ",
                prefixed_ident(&format!("__kayo_input_{machine}_"), &arm.rule_name)
            );
        }
        format!(
            "({{ {setup}{machine}Trace::run_handled({tapes}, {frame}, |__tapes, __cur_st, __kayo_hooks| {{ {arms_code} Ok(None) }})? }})"
        )
    }

    fn emit_machine_tapes_lit(&mut self, machine: &str, fields: &[(String, Expr)]) -> String {
        let Some(m) = self.types.machines.get(machine).cloned() else {
            return format!("{machine}Tapes {{}}");
        };
        let mut stmts = String::new();
        let mut temps: BTreeMap<&str, String> = BTreeMap::new();
        for (name, expr) in fields {
            let Some(t) = m.tapes.iter().find(|t| &t.name == name) else {
                continue;
            };
            let val = self.emit_expr(expr, Some(&t.ty));
            let tv = self.fresh("tape");
            let _ = write!(stmts, "let {tv} = {val}; ");
            temps.insert(name.as_str(), tv);
        }
        let mut parts = Vec::new();
        for t in &m.tapes {
            let val = temps
                .get(t.name.as_str())
                .cloned()
                .unwrap_or_else(|| default_for_type(&t.ty));
            parts.push(format!("{}: alloc::sync::Arc::new({val})", bare_ident(&t.name)));
        }
        let lit = format!("{machine}Tapes {{ {} }}", parts.join(", "));
        if stmts.is_empty() {
            lit
        } else {
            format!("{{ {stmts}{lit} }}")
        }
    }

    /// Emit the local hook frame, then the tapes under it; returns `(setup, frame, tapes)`.
    ///
    /// `__kayo_hooks` always names the innermost active frame.
    fn emit_machine_setup(
        &mut self,
        machine: &str,
        fields: &[(String, Expr)],
        hook_binds: &[HookBind],
    ) -> (String, String, String) {
        let v = self.fresh("hctx");
        let mut out = format!("let mut {v} = __kayo_hooks.clone(); ");
        let mut inner_counts: BTreeMap<(&str, &str), usize> = BTreeMap::new();
        for hb in hook_binds {
            if let Some((ptys, rty)) = self
                .types
                .hooks
                .get(&(hb.hook.clone(), hb.op.clone()))
                .cloned()
            {
                let key = match hb.args.as_slice() {
                    [] => "()".to_owned(),
                    [a] => self.emit_expr(a, ptys.first()),
                    xs => format!(
                        "({})",
                        xs.iter()
                            .enumerate()
                            .map(|(i, a)| self.emit_expr(a, ptys.get(i)))
                            .collect::<Vec<_>>()
                            .join(", ")
                    ),
                };
                let r = self.emit_expr(&hb.result, Some(&rty));
                let slot = inner_counts
                    .entry((hb.hook.as_str(), hb.op.as_str()))
                    .or_insert(0);
                let _ = write!(
                    out,
                    "{v}.{}.{}_entries.insert({slot}, ({key}, {r})); ",
                    bare_ident(&hb.hook.to_ascii_lowercase()),
                    hb.op
                );
                *slot += 1;
            }
        }
        let tapes = self.fresh("tapes");
        let tapes_lit = self.emit_machine_tapes_lit(machine, fields);
        let _ = write!(out, "let {tapes} = {{ let __kayo_hooks = &{v}; {tapes_lit} }}; ");
        (out, v, tapes)
    }

    fn emit_method_call(&mut self, base: &Expr, method: &str, args: &[Expr]) -> String {
        let b_ty = base.ty().repr();
        let b = self.emit_expr(base, None);
        if method == "resume" && args.is_empty() {
            return format!("({b}).__kayo_with_hooks(__kayo_hooks).resume()?");
        }
        let param_tys: Vec<TypeExpr> = match &b_ty {
            Some(TypeExpr::Trace(m)) => match m.unrestricted() {
                TypeExpr::Named(mn, _) => self
                    .types
                    .machines
                    .get(mn)
                    .and_then(|mach| mach.rules.iter().find(|r| r.name == method))
                    .map(|r| {
                        let mut ps = Vec::new();
                        if let Some((_, t)) = &r.input {
                            ps.push(t.clone());
                        }
                        for (_, t) in &r.extra_inputs {
                            ps.push(t.clone());
                        }
                        ps
                    })
                    .unwrap_or_default(),
                _ => Vec::new(),
            },
            _ => Vec::new(),
        };
        let rendered_args: Vec<String> = args
            .iter()
            .enumerate()
            .map(|(i, e)| self.emit_expr(e, param_tys.get(i)))
            .collect();
        format!(
            "({b}).__kayo_with_hooks(__kayo_hooks).{}({})?",
            prefixed_ident("__kayo_rule_", method),
            rendered_args.join(", ")
        )
    }

    /// Emit compositional pattern-checking statements against reference/value variable `val_var`.
    #[expect(clippy::too_many_lines, reason = "exhaustive Core IR pattern matcher codegen")]
    pub fn emit_pat_check(
        &mut self,
        out: &mut String,
        val_var: &str,
        pat: &Pat,
        ty: Option<&TypeExpr>,
        bound: &mut BTreeSet<String>,
        fail_stmt: &str,
    ) {
        match pat {
            Pat::Wild => {}
            Pat::Int(n) => {
                let lit = rust_int_lit(*n, ty);
                let _ = write!(out, "if ({val_var}) != {lit} {{ {fail_stmt}; }} ");
            }
            Pat::BigZ(n) => {
                let lit = wide_literal(&n.to_string(), Some(&TypeExpr::Int));
                let _ = write!(out, "if ({val_var}) != {lit} {{ {fail_stmt}; }} ");
            }
            Pat::U256(n) => {
                let lit = format!("KayoU256({:?})", n.0);
                let _ = write!(out, "if ({val_var}) != {lit} {{ {fail_stmt}; }} ");
            }
            Pat::Float(crate::lang::core_ir::FloatWidth::F32, bits) => {
                let _ = write!(
                    out,
                    "if ({val_var}) != KayoF32::from_bits(0x{:08x}u32) {{ {fail_stmt}; }} ",
                    *bits
                );
            }
            Pat::Float(crate::lang::core_ir::FloatWidth::F64, bits) => {
                let _ = write!(
                    out,
                    "if ({val_var}) != KayoF64::from_bits(0x{:016x}u64) {{ {fail_stmt}; }} ",
                    *bits
                );
            }
            Pat::Bool(b) => {
                let _ = write!(out, "if ({val_var}) != {b} {{ {fail_stmt}; }} ");
            }
            Pat::Str(s) => {
                let _ = write!(out, "if ({val_var}).as_str() != {s:?} {{ {fail_stmt}; }} ");
            }
            Pat::Bind(x) | Pat::EqVar(x) => {
                if matches!(pat, Pat::EqVar(_)) {
                    let rx = var_code(x, &self.ref_vars);
                    let _ = write!(out, "if ({val_var}) != {rx} {{ {fail_stmt}; }} ");
                } else {
                    let rx = var_ident(x);
                    let _ = write!(out, "let {rx} = ({val_var}).clone(); ");
                    bound.insert(rx);
                }
            }
            Pat::At(x, inner) => {
                let rx = var_ident(x);
                if bound.contains(&rx) {
                    let _ = write!(out, "if ({val_var}) != {rx} {{ {fail_stmt}; }} ");
                } else {
                    let _ = write!(out, "let {rx} = ({val_var}).clone(); ");
                    bound.insert(rx);
                }
                self.emit_pat_check(out, val_var, inner, ty, bound, fail_stmt);
            }
            Pat::Or(p1, p2) => {
                self.emit_or_pat_check(out, val_var, p1, p2, ty, bound, fail_stmt);
            }
            Pat::Some(_) | Pat::None | Pat::Ok(_) | Pat::Err(_) => {
                self.emit_wrapper_pat_check(out, val_var, pat, ty, bound, fail_stmt);
            }
            Pat::Tuple(p1, p2) => {
                let (t1, t2) = match ty {
                    Some(TypeExpr::Tuple(a, b, ..)) => (Some(a.as_ref()), Some(b.as_ref())),
                    _ => (None, None),
                };
                self.emit_pat_check(out, &format!("({val_var}).0"), p1, t1, bound, fail_stmt);
                self.emit_pat_check(out, &format!("({val_var}).1"), p2, t2, bound, fail_stmt);
            }
            Pat::ListEmpty | Pat::ListSingle(_) | Pat::ListCons { .. } => {
                self.emit_list_pat_check(out, val_var, pat, ty, bound, fail_stmt);
            }
            Pat::Bits(bfs) => self.emit_bits_pat_check(out, val_var, bfs, bound, fail_stmt),
            Pat::Ctor {
                enum_name,
                variant,
                args,
                ..
            } => {
                self.emit_ctor_pat_check(
                    out, val_var, enum_name, variant, args, ty, bound, fail_stmt,
                );
            }
            Pat::CtorStruct {
                enum_name,
                variant,
                fields,
                ..
            } => {
                self.emit_ctor_struct_pat_check(
                    out, val_var, enum_name, variant, fields, ty, bound, fail_stmt,
                );
            }
            Pat::Struct { name, fields, .. } => {
                self.emit_struct_pat_check(
                    out,
                    val_var,
                    name.as_deref(),
                    fields,
                    ty,
                    bound,
                    fail_stmt,
                );
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "OR-pattern check emission context"
    )]
    fn emit_or_pat_check(
        &mut self,
        out: &mut String,
        val_var: &str,
        p1: &Pat,
        p2: &Pat,
        ty: Option<&TypeExpr>,
        bound: &mut BTreeSet<String>,
        fail_stmt: &str,
    ) {
        let mut c1 = String::new();
        let mut c2 = String::new();
        let mut b1 = bound.clone();
        let mut b2 = bound.clone();
        let l1 = self.fresh("or1");
        let l2 = self.fresh("or2");
        let mut v1 = BTreeSet::new();
        let mut v2 = BTreeSet::new();
        collect_pat_idents(p1, &mut v1);
        collect_pat_idents(p2, &mut v2);
        let new_vars: Vec<String> = v1
            .intersection(&v2)
            .filter(|v| !bound.contains(*v))
            .cloned()
            .collect();
        if new_vars.is_empty() {
            self.emit_pat_check(
                &mut c1,
                val_var,
                p1,
                ty,
                &mut b1,
                &format!("break '{l1} false"),
            );
            self.emit_pat_check(
                &mut c2,
                val_var,
                p2,
                ty,
                &mut b2,
                &format!("break '{l2} false"),
            );
            let _ = write!(
                out,
                "if !('{l1}: {{ {c1} true }} || '{l2}: {{ {c2} true }}) {{ {fail_stmt}; }} "
            );
        } else {
            self.emit_pat_check(
                &mut c1,
                val_var,
                p1,
                ty,
                &mut b1,
                &format!("break '{l1} None"),
            );
            self.emit_pat_check(
                &mut c2,
                val_var,
                p2,
                ty,
                &mut b2,
                &format!("break '{l2} None"),
            );
            let tup = format!("({},)", new_vars.join(", "));
            let ov = self.fresh("orv");
            let _ = write!(
                out,
                "let Some({tup}) = (match '{l1}: {{ {c1} Some({tup}) }} {{ Some({ov}) => Some({ov}), None => '{l2}: {{ {c2} Some({tup}) }} }}) else {{ {fail_stmt}; }}; "
            );
            for v in new_vars {
                bound.insert(v);
            }
        }
    }

    fn emit_wrapper_pat_check(
        &mut self,
        out: &mut String,
        val_var: &str,
        pat: &Pat,
        ty: Option<&TypeExpr>,
        bound: &mut BTreeSet<String>,
        fail_stmt: &str,
    ) {
        match pat {
            Pat::Some(p) => {
                let inner_ty = match ty {
                    Some(TypeExpr::Option(t)) => Some(t.as_ref()),
                    _ => None,
                };
                let v = self.fresh("some");
                let _ = write!(
                    out,
                    "let Some({v}) = &({val_var}) else {{ {fail_stmt}; }}; "
                );
                self.emit_pat_check(out, &format!("(*{v})"), p, inner_ty, bound, fail_stmt);
            }
            Pat::None => {
                let _ = write!(out, "if !matches!(&({val_var}), None) {{ {fail_stmt}; }} ");
            }
            Pat::Ok(p) => {
                let inner_ty = match ty {
                    Some(TypeExpr::Result(t, _)) => Some(t.as_ref()),
                    _ => None,
                };
                let v = self.fresh("ok");
                let _ = write!(out, "let Ok({v}) = &({val_var}) else {{ {fail_stmt}; }}; ");
                self.emit_pat_check(out, &format!("(*{v})"), p, inner_ty, bound, fail_stmt);
            }
            Pat::Err(p) => {
                let inner_ty = match ty {
                    Some(TypeExpr::Result(_, e)) => Some(e.as_ref()),
                    _ => None,
                };
                let v = self.fresh("err");
                let _ = write!(out, "let Err({v}) = &({val_var}) else {{ {fail_stmt}; }}; ");
                self.emit_pat_check(out, &format!("(*{v})"), p, inner_ty, bound, fail_stmt);
            }
            _ => unreachable!(),
        }
    }

    fn emit_list_pat_check(
        &mut self,
        out: &mut String,
        val_var: &str,
        pat: &Pat,
        ty: Option<&TypeExpr>,
        bound: &mut BTreeSet<String>,
        fail_stmt: &str,
    ) {
        let elem_ty = match ty {
            Some(TypeExpr::List(t)) => Some(t.as_ref()),
            _ => None,
        };
        match pat {
            Pat::ListEmpty => {
                let _ = write!(out, "if !({val_var}).is_empty() {{ {fail_stmt}; }} ");
            }
            Pat::ListSingle(p) => {
                let _ = write!(out, "if ({val_var}).len() != 1 {{ {fail_stmt}; }} ");
                self.emit_pat_check(
                    out,
                    &format!("({val_var})[0]"),
                    p,
                    elem_ty,
                    bound,
                    fail_stmt,
                );
            }
            Pat::ListCons { head, tail, .. } => {
                let _ = write!(out, "if ({val_var}).is_empty() {{ {fail_stmt}; }} ");
                self.emit_pat_check(
                    out,
                    &format!("({val_var})[0]"),
                    head,
                    elem_ty,
                    bound,
                    fail_stmt,
                );
                if !matches!(tail.as_ref(), Pat::Wild) {
                    let tail_v = self.fresh("tail");
                    let _ = write!(out, "let {tail_v} = ({val_var})[1..].to_vec(); ");
                    self.emit_pat_check(out, &tail_v, tail, ty, bound, fail_stmt);
                }
            }
            _ => unreachable!(),
        }
    }

    #[expect(clippy::too_many_arguments, reason = "pattern check emission context")]
    fn emit_ctor_pat_check(
        &mut self,
        out: &mut String,
        val_var: &str,
        enum_name: &str,
        variant: &str,
        args: &[Pat],
        ty: Option<&TypeExpr>,
        bound: &mut BTreeSet<String>,
        fail_stmt: &str,
    ) {
        let owner = if self.types.machines.contains_key(enum_name) {
            format!("{enum_name}State")
        } else {
            self.types.rust_named_type(enum_name)
        };
        if args.is_empty() {
            let _ = write!(
                out,
                "if !matches!(&({val_var}), {owner}::{variant}) {{ {fail_stmt}; }} "
            );
            return;
        }
        let arg_tys = self
            .types
            .enum_tuples
            .get(&(enum_name.to_owned(), variant.to_owned()))
            .cloned()
            .or_else(|| self.machine_state_tuple_types(enum_name, variant));
        let names: Vec<String> = (0..args.len()).map(|_| self.fresh("ca")).collect();
        let _ = write!(
            out,
            "let {owner}::{variant}({}) = &({val_var}) else {{ {fail_stmt}; }}; ",
            names.join(", ")
        );
        for (i, (sub_p, nm)) in args.iter().zip(&names).enumerate() {
            let sub_ty = arg_tys.as_ref().and_then(|ts| ts.get(i));
            let expr_s = if let Some(st) = sub_ty
                && self.types.is_boxed_field(enum_name, st)
            {
                format!("(**{nm})")
            } else {
                format!("(*{nm})")
            };
            let sub_ty = sub_ty.map(|t| self.types.member_type(ty, t));
            self.emit_pat_check(out, &expr_s, sub_p, sub_ty.as_ref(), bound, fail_stmt);
        }
    }

    #[expect(clippy::too_many_arguments, reason = "pattern check emission context")]
    fn emit_ctor_struct_pat_check(
        &mut self,
        out: &mut String,
        val_var: &str,
        enum_name: &str,
        variant: &str,
        fields: &[FieldPat],
        ty: Option<&TypeExpr>,
        bound: &mut BTreeSet<String>,
        fail_stmt: &str,
    ) {
        let owner = if self.types.machines.contains_key(enum_name) {
            format!("{}State", self.types.state_owner(enum_name))
        } else {
            self.types.rust_named_type(enum_name)
        };
        let ftypes = self
            .types
            .enum_structs
            .get(&(enum_name.to_owned(), variant.to_owned()))
            .cloned()
            .or_else(|| self.machine_state_struct_fields(enum_name, variant));
        let mut bindings = Vec::new();
        let mut checks = Vec::new();
        for fp in fields {
            match fp {
                FieldPat::Rest => {}
                FieldPat::Shorthand(f) => {
                    let fv = self.fresh("sf");
                    bindings.push(format!("{}: {fv}", bare_ident(f)));
                    checks.push((f.name_hint.clone(), fv, Pat::Bind(f.clone())));
                }
                FieldPat::Named(f, p) => {
                    let fv = self.fresh("sf");
                    bindings.push(format!("{}: {fv}", bare_ident(f)));
                    checks.push((f.clone(), fv, p.clone()));
                }
            }
        }
        let pat_inner = if bindings.is_empty() {
            "..".to_owned()
        } else {
            format!("{}, ..", bindings.join(", "))
        };
        let _ = write!(
            out,
            "let {owner}::{variant} {{ {pat_inner} }} = &({val_var}) else {{ {fail_stmt}; }}; "
        );
        for (fname, fv, sub_p) in checks {
            let fty = ftypes.as_ref().and_then(|m| m.get(&fname));
            let expr_s = if let Some(st) = fty
                && self.types.is_boxed_field(enum_name, st)
            {
                format!("(**{fv})")
            } else {
                format!("(*{fv})")
            };
            let fty = fty.map(|t| self.types.member_type(ty, t));
            self.emit_pat_check(out, &expr_s, &sub_p, fty.as_ref(), bound, fail_stmt);
        }
    }

    #[expect(clippy::too_many_arguments, reason = "pattern check emission context")]
    fn emit_struct_pat_check(
        &mut self,
        out: &mut String,
        val_var: &str,
        name: Option<&str>,
        fields: &[FieldPat],
        ty: Option<&TypeExpr>,
        bound: &mut BTreeSet<String>,
        fail_stmt: &str,
    ) {
        let types = self.types;
        let owner = name.or(match ty.map(TypeExpr::unrestricted) {
            Some(TypeExpr::Named(n, _)) => Some(n.as_str()),
            _ => None,
        });
        let is_tapes = owner
            .filter(|n| !types.is_user_type(n))
            .and_then(|n| n.strip_suffix("Tapes"))
            .is_some_and(|m| types.machines.contains_key(m));
        let access = |field: &str| {
            let id = bare_ident(field);
            if is_tapes || owner.is_some_and(|o| types.is_boxed_struct_field(o, field)) {
                format!("(*({val_var}).{id})")
            } else {
                format!("({val_var}).{id}")
            }
        };
        for fp in fields {
            match fp {
                FieldPat::Rest => {}
                FieldPat::Shorthand(f) => {
                    let fty = self.types.struct_field_type(name, ty, &f.name_hint);
                    self.emit_pat_check(
                        out,
                        &access(&f.name_hint),
                        &Pat::Bind(f.clone()),
                        fty.as_ref(),
                        bound,
                        fail_stmt,
                    );
                }
                FieldPat::Named(f, p) => {
                    let fty = self.types.struct_field_type(name, ty, f);
                    self.emit_pat_check(
                        out,
                        &access(f),
                        p,
                        fty.as_ref(),
                        bound,
                        fail_stmt,
                    );
                }
            }
        }
    }

    fn emit_bits_pat_check(
        &mut self,
        out: &mut String,
        val_var: &str,
        bfs: &[BitField],
        bound: &mut BTreeSet<String>,
        fail_stmt: &str,
    ) {
        let total: u32 = bfs
            .iter()
            .map(|b| match b {
                BitField::Lit { width, .. } | BitField::Var { width, .. } => *width,
            })
            .sum();
        let raw_v = self.fresh("bits");
        let _ = write!(
            out,
            "let Some({raw_v}) = KayoBitsCarrier::k_bits(&({val_var})) else {{ {fail_stmt}; }}; "
        );
        let mut rem = total;
        for bf in bfs {
            match bf {
                BitField::Lit { value, width, .. } => {
                    rem = rem.saturating_sub(*width);
                    if let Some(lit) = crate::lang::u256::KayoU256::from_i128(*value) {
                        let _ = write!(
                            out,
                            "if {raw_v}.extract_bits({rem}, {width}) != KayoU256({:?}) {{ {fail_stmt}; }} ",
                            lit.0
                        );
                    } else {
                        let _ = write!(out, "if true {{ {fail_stmt}; }} ");
                    }
                }
                BitField::Var { name, width, .. } => {
                    rem = rem.saturating_sub(*width);
                    let ext = self.fresh("bf");
                    let bits = format!("{raw_v}.extract_bits({rem}, {width})");
                    let (rty, conv) = match W::for_bit_width(*width) {
                        W::U8 => ("u8", format!("{bits}.to_u8()")),
                        W::U16 => ("u16", format!("{bits}.to_u16()")),
                        W::U32 => ("u32", format!("{bits}.to_u32()")),
                        W::U64 => ("u64", format!("{bits}.to_u64()")),
                        W::U256 => ("KayoU256", bits),
                        W::I64 => ("i64", format!("{bits}.to_u64() as i64")),
                        W::Int => ("KayoInt", format!("KayoInt::from_words({bits}.0)")),
                    };
                    let _ = write!(out, "let {ext}: {rty} = {conv}; ");
                    let rn = var_ident(name);
                    if bound.contains(&rn) {
                        let _ = write!(out, "if {ext} != {rn} {{ {fail_stmt}; }} ");
                    } else {
                        let _ = write!(out, "let {rn}: {rty} = {ext}; ");
                        bound.insert(rn);
                    }
                }
            }
        }
    }

    fn machine_state_tuple_types(&self, machine: &str, variant: &str) -> Option<Vec<TypeExpr>> {
        let m = self.types.machines.get(machine)?;
        let sv = m.states.iter().find(|s| s.name == variant)?;
        if let crate::lang::core_ir::VariantKind::Tuple(ts) = &sv.kind {
            Some(ts.clone())
        } else {
            None
        }
    }

    fn machine_state_struct_fields(
        &self,
        machine: &str,
        variant: &str,
    ) -> Option<BTreeMap<String, TypeExpr>> {
        let m = self.types.machines.get(machine)?;
        let sv = m.states.iter().find(|s| s.name == variant)?;
        if let crate::lang::core_ir::VariantKind::Struct(fs) = &sv.kind {
            Some(fs.iter().map(|f| (f.name.clone(), f.ty.clone())).collect())
        } else {
            None
        }
    }
}

/// Hygienic spellings ([`var_ident`]) of every variable `pat` binds.
pub fn collect_pat_idents(pat: &Pat, out: &mut BTreeSet<String>) {
    match pat {
        Pat::Bind(x) | Pat::EqVar(x) => {
            out.insert(var_ident(x));
        }
        Pat::At(x, inner) => {
            out.insert(var_ident(x));
            collect_pat_idents(inner, out);
        }
        Pat::Or(a, b) | Pat::Tuple(a, b) => {
            collect_pat_idents(a, out);
            collect_pat_idents(b, out);
        }
        Pat::Some(p) | Pat::Ok(p) | Pat::Err(p) | Pat::ListSingle(p) => {
            collect_pat_idents(p, out);
        }
        Pat::ListCons { head, tail, .. } => {
            collect_pat_idents(head, out);
            collect_pat_idents(tail, out);
        }
        Pat::Bits(bfs) => {
            for bf in bfs {
                if let BitField::Var { name, .. } = bf {
                    out.insert(var_ident(name));
                }
            }
        }
        Pat::Ctor { args, .. } => {
            for a in args {
                collect_pat_idents(a, out);
            }
        }
        Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => {
            for fp in fields {
                match fp {
                    FieldPat::Shorthand(f) => {
                        out.insert(var_ident(f));
                    }
                    FieldPat::Named(_, p) => collect_pat_idents(p, out),
                    FieldPat::Rest => {}
                }
            }
        }
        _ => {}
    }
}

/// Convert a [`crate::lang::core_ir::StatePat`] into a [`Pat`] matching `<Machine>State::<Variant>`.
#[must_use]
pub fn state_pat_to_pat(machine: &str, sp: &crate::lang::core_ir::StatePat) -> Pat {
    match sp {
        crate::lang::core_ir::StatePat::Unit(v) => Pat::Ctor {
            enum_name: machine.to_owned(),
            variant: v.clone(),
            args: Vec::new(),
            owner: crate::lang::core_ir::CtorOwner::MachineState,
        },
        crate::lang::core_ir::StatePat::Tuple(v, ps) => Pat::Ctor {
            enum_name: machine.to_owned(),
            variant: v.clone(),
            args: ps.clone(),
            owner: crate::lang::core_ir::CtorOwner::MachineState,
        },
        crate::lang::core_ir::StatePat::Struct(v, fs) => Pat::CtorStruct {
            enum_name: machine.to_owned(),
            variant: v.clone(),
            fields: fs.clone(),
            owner: crate::lang::core_ir::CtorOwner::MachineState,
        },
    }
}

/// Emit a zero/empty default initializer for an omitted tape field.
#[must_use]
pub fn default_for_type(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Unit => "()".to_owned(),
        TypeExpr::Bool => "false".to_owned(),
        TypeExpr::U8 => "0u8".to_owned(),
        TypeExpr::U16 => "0u16".to_owned(),
        TypeExpr::U32 => "0u32".to_owned(),
        TypeExpr::U64 => "0u64".to_owned(),
        TypeExpr::I64 => "0i64".to_owned(),
        TypeExpr::U256 => "KayoU256::ZERO".to_owned(),
        TypeExpr::F32 => "KayoF32::from_bits(0u32)".to_owned(),
        TypeExpr::F64 => "KayoF64::from_bits(0u64)".to_owned(),
        TypeExpr::Int => "KayoInt::from_i128(0)".to_owned(),
        TypeExpr::Str => "String::new()".to_owned(),
        TypeExpr::Bytes => "KayoBytes(Vec::new())".to_owned(),
        TypeExpr::List(_) => "Vec::new()".to_owned(),
        TypeExpr::Option(_) => "None".to_owned(),
        TypeExpr::Map(_, _) => "BTreeMap::new()".to_owned(),
        TypeExpr::Set(_) => "BTreeSet::new()".to_owned(),
        TypeExpr::Tuple(a, b, ..) => format!("({}, {})", default_for_type(a), default_for_type(b)),
        _ => "Default::default()".to_owned(),
    }
}

const fn is_int_type(ty: &TypeExpr) -> bool {
    matches!(
        ty,
        TypeExpr::U8
            | TypeExpr::U16
            | TypeExpr::U32
            | TypeExpr::U64
            | TypeExpr::I64
            | TypeExpr::U256
            | TypeExpr::Int
    )
}
