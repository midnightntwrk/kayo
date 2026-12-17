#![forbid(unsafe_code)]
//! KORE expression, pattern, `bits!`, `match`, `let`, `if`, `List::fold`, and temporal-match
//! compiler for `SymbolicLayer` (`A2`).

use crate::lang::ast::{
    BinOp, BitField, Expr, FieldPat, HandleArm, HookBind, Pat, QueryClause, TypeExpr, UnOp,
    VariantKind,
};
use crate::lang::backend::native::types::{TypeCtx, width_ns_type};
use crate::lang::backend::symbolic::{escape_kore_str, repeat_sort, sanitize_id};
use crate::lang::core_ir::{CoreProgram, IntWidth};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// How `?` behaves in the current KORE function context.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KoreTryMode {
    /// Normal expression (no `?` propagation).
    None,
    /// Inside `Option`-returning `fn` or `where` block.
    OptionFn,
    /// Inside `Result`-returning `fn`.
    ResultFn,
}

/// Snapshot of local KORE bindings for lexical scoping.
#[derive(Clone)]
pub struct ScopeSnapshot {
    vars: BTreeMap<String, String>,
    locals: BTreeMap<String, TypeExpr>,
    try_mode: KoreTryMode,
    self_decreases: Option<(String, String)>,
}

/// Stateful KORE lowering context emitting auxiliary symbols and axioms cleanly.
pub struct KoreEmitCtx<'a> {
    /// Static type lookup table.
    pub types: &'a TypeCtx,
    /// Sealed program being lowered.
    pub core: &'a CoreProgram,
    /// Map from `kayo-lang` variable name -> KORE term/variable (`VarX:SortVal{}`).
    pub vars: BTreeMap<String, String>,
    /// Local variable types for width & struct-field resolution.
    pub locals: BTreeMap<String, TypeExpr>,
    /// Pre-lowered `const` values.
    pub const_terms: BTreeMap<String, String>,
    /// Current `?` mode.
    pub try_mode: KoreTryMode,
    /// Current `#[decreases]` `(fn_name, cur_measure_term)`.
    pub self_decreases: Option<(String, String)>,
    /// Auxiliary symbol declarations emitted on demand.
    pub extra_decls: String,
    /// Auxiliary axioms emitted on demand.
    pub extra_axioms: String,
    next_id: usize,
}

impl<'a> KoreEmitCtx<'a> {
    /// Create a fresh KORE lowering context.
    #[must_use]
    pub fn new(types: &'a TypeCtx, core: &'a CoreProgram) -> Self {
        Self {
            types,
            core,
            vars: BTreeMap::new(),
            locals: BTreeMap::new(),
            const_terms: BTreeMap::new(),
            try_mode: KoreTryMode::None,
            self_decreases: None,
            extra_decls: String::new(),
            extra_axioms: String::new(),
            next_id: 0,
        }
    }

    /// Generate a fresh KORE symbol identifier.
    pub fn fresh_sym(&mut self, prefix: &str) -> String {
        let id = self.next_id;
        self.next_id += 1;
        format!("LblAux{prefix}{id}")
    }

    /// Generate a fresh KORE element variable name (`Var...`).
    pub fn fresh_var(&mut self, prefix: &str, sort: &str) -> String {
        let id = self.next_id;
        self.next_id += 1;
        format!("Var{prefix}{id}:{sort}")
    }

    /// Save lexical scope state.
    #[must_use]
    pub fn snapshot(&self) -> ScopeSnapshot {
        ScopeSnapshot {
            vars: self.vars.clone(),
            locals: self.locals.clone(),
            try_mode: self.try_mode,
            self_decreases: self.self_decreases.clone(),
        }
    }

    /// Restore lexical scope state.
    pub fn restore(&mut self, snap: ScopeSnapshot) {
        self.vars = snap.vars;
        self.locals = snap.locals;
        self.try_mode = snap.try_mode;
        self.self_decreases = snap.self_decreases;
    }

    /// Bind a local variable in both KORE var map and type map.
    pub fn bind_var(&mut self, name: &str, kore_term: String, ty: TypeExpr) {
        self.vars.insert(name.to_owned(), kore_term);
        self.locals.insert(name.to_owned(), ty);
    }

    /// Return the deterministic list of currently captured `(name, kore_var, type)` plus hooks.
    fn captured_env(&self) -> Vec<(String, String, Option<TypeExpr>)> {
        let mut out: Vec<(String, String, Option<TypeExpr>)> = self
            .vars
            .iter()
            .filter(|(_, term)| term.starts_with("Var"))
            .map(|(k, v)| (k.clone(), v.clone(), self.locals.get(k).cloned()))
            .collect();
        out.push((
            "__hooks__".to_owned(),
            "VarKayoHooks:SortVal{}".to_owned(),
            None,
        ));
        out
    }

    /// Lower an expression into a KORE term of sort `SortVal{}`.
    pub fn lower_expr(&mut self, expr: &Expr, expected: Option<&TypeExpr>) -> String {
        match expr {
            Expr::Int(n, _) => format!("LblValInt{{}}(\\dv{{SortInt{{}}}}(\"{n}\"))"),
            Expr::BigInt(u, _) => {
                format!("LblValInt{{}}(\\dv{{SortInt{{}}}}(\"{}\"))", u.to_dec_string())
            }
            Expr::Bool(b, _) => format!("LblValBool{{}}(\\dv{{SortBool{{}}}}(\"{b}\"))"),
            Expr::Str(s, _) => format!("LblValStr{{}}(\\dv{{SortString{{}}}}(\"{}\"))", escape_kore_str(s)),
            Expr::Var(x, _) => self
                .vars
                .get(x)
                .or_else(|| self.const_terms.get(x))
                .cloned()
                .unwrap_or_else(|| format!("LblRefused{{}}(\\dv{{SortString{{}}}}(\"unbound-{x}\"))")),
            Expr::Some(e, _) => format!("LblWrapSome{{}}({})", self.lower_expr(e, None)),
            Expr::None(_) => "LblOptNone{}()".to_owned(),
            Expr::Ok(e, _) => format!("LblWrapOk{{}}({})", self.lower_expr(e, None)),
            Expr::Err(e, _) => format!("LblWrapErr{{}}({})", self.lower_expr(e, None)),
            Expr::Tuple(a, b, _) => {
                let (ea, eb) = match expected {
                    Some(TypeExpr::Tuple(ta, tb)) => (Some(ta.as_ref()), Some(tb.as_ref())),
                    _ => (None, None),
                };
                format!(
                    "LblWrapTuple{{}}({}, {})",
                    self.lower_expr(a, ea),
                    self.lower_expr(b, eb)
                )
            }
            Expr::List(es, _) => self.lower_list_lit(es, expected),
            Expr::ListCons { head, tail, .. } => format!(
                "LblWrapListCons{{}}({}, {})",
                self.lower_expr(head, None),
                self.lower_expr(tail, expected)
            ),
            Expr::Unary { op, expr, .. } => self.lower_unary(*op, expr, expected),
            Expr::Binary { op, lhs, rhs, .. } => self.lower_binary(*op, lhs, rhs, expected),
            Expr::Field { base, field, .. } => format!(
                "LblField{{}}({}, \\dv{{SortString{{}}}}(\"{field}\"))",
                self.lower_expr(base, None)
            ),
            Expr::Try(e, _) => {
                let v = self.lower_expr(e, None);
                match self.try_mode {
                    KoreTryMode::ResultFn => format!("LblUnwrapRes{{}}({v})"),
                    KoreTryMode::OptionFn | KoreTryMode::None => format!("LblUnwrapOpt{{}}({v})"),
                }
            }
            Expr::Assert { cond, rest, .. } => {
                let c = self.lower_expr(cond, Some(&TypeExpr::Bool));
                let r = rest.as_deref().map_or_else(
                    || "LblValBool{}(\\dv{SortBool{}}(\"true\"))".to_owned(),
                    |e| self.lower_expr(e, expected),
                );
                format!("LblAssert{{}}({c}, {r})")
            }
            Expr::If { cond, then_br, else_br, .. } => self.lower_if(cond, then_br, else_br, expected),
            Expr::Let { pat, ty, value, body, .. } => {
                self.lower_let(pat, ty.as_deref(), value, body, expected)
            }
            Expr::Match { scrutinee, arms, .. } => self.lower_match(scrutinee, arms, expected),
            Expr::IsPat { expr, pat, .. } => self.lower_is_pat(expr, pat),
            Expr::StructLit { name, base, fields, .. } => self.lower_struct_lit(name, base.as_deref(), fields),
            Expr::CtorStruct { enum_name, variant, fields, .. } => self.lower_ctor_struct(enum_name, variant, fields),
            Expr::QualCall { ns, op, args, .. } => self.lower_qual_call(ns, op, args.as_deref(), expected),
            Expr::Call { callee, args, .. } => self.lower_call(callee, args),
            Expr::Forall { var, list_id, pred, .. } => self.lower_quantifier(true, var, list_id, pred),
            Expr::Exists { var, list_id, pred, .. } => self.lower_quantifier(false, var, list_id, pred),
            Expr::ListFold { list, init, acc_var, elem_var, body, .. } => {
                self.lower_list_fold(list, init, acc_var, elem_var, body, expected)
            }
            Expr::TemporalMatch { trace, s1, mid, s2, clauses, then_br, else_br, .. } => {
                self.lower_temporal_match(trace, s1, mid, s2, clauses, then_br, else_br, expected)
            }
            Expr::MachineInit { machine, fields, hook_binds, .. } => self.lower_machine_init(machine, fields, hook_binds),
            Expr::MachineRun { machine, fields, handle_arms, hook_binds, .. } => {
                self.lower_machine_run(machine, fields, handle_arms, hook_binds)
            }
            Expr::MethodCall { base, method, args, .. } => self.lower_method_call(base, method, args),
            Expr::Discard(inner, _) => self.lower_expr(inner, expected),
            Expr::Unit(_) | Expr::Lambda { .. } | Expr::MethodHandle { .. } => "LblValUnit{}()".to_owned(),
        }
    }

    fn lower_list_lit(&mut self, es: &[Expr], expected: Option<&TypeExpr>) -> String {
        let elem_ty = match expected {
            Some(TypeExpr::List(t)) => Some(t.as_ref()),
            _ => None,
        };
        let mut acc = "LblListNil{}()".to_owned();
        for e in es.iter().rev() {
            let v = self.lower_expr(e, elem_ty);
            acc = format!("LblWrapListCons{{}}({v}, {acc})");
        }
        acc
    }

    fn lower_unary(&mut self, op: UnOp, expr: &Expr, expected: Option<&TypeExpr>) -> String {
        let v = self.lower_expr(expr, expected);
        match op {
            UnOp::Not => format!("LblValNot{{}}({v})"),
            UnOp::Neg => {
                let (lo, hi) = self.pick_bounds(expr, expr, expected);
                format!(
                    "LblCNeg{{}}(\\dv{{SortInt{{}}}}(\"{lo}\"), \\dv{{SortInt{{}}}}(\"{hi}\"), {v})"
                )
            }
        }
    }

    fn lower_binary(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        expected: Option<&TypeExpr>,
    ) -> String {
        // Short-circuit boolean operators via lazy helper symbols!
        if matches!(op, BinOp::And | BinOp::Or | BinOp::Implies) {
            return self.lower_short_circuit_bool(op, lhs, rhs);
        }
        let l = self.lower_expr(lhs, expected);
        let r = self.lower_expr(rhs, expected);
        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul => {
                let (lo, hi) = self.pick_bounds(lhs, rhs, expected);
                let sym = match op {
                    BinOp::Add => "LblCAdd",
                    BinOp::Sub => "LblCSub",
                    BinOp::Mul => "LblCMul",
                    _ => unreachable!(),
                };
                format!(
                    "{sym}{{}}(\\dv{{SortInt{{}}}}(\"{lo}\"), \\dv{{SortInt{{}}}}(\"{hi}\"), {l}, {r})"
                )
            }
            BinOp::Div => format!("LblTDiv{{}}({l}, {r})"),
            BinOp::Rem => format!("LblTRem{{}}({l}, {r})"),
            BinOp::BitAnd => format!("LblValBitAnd{{}}({l}, {r})"),
            BinOp::BitOr => format!("LblValBitOr{{}}({l}, {r})"),
            BinOp::BitXor => format!("LblValBitXor{{}}({l}, {r})"),
            BinOp::Shl => {
                if let Some((bits, modu)) = self.pick_shift_width(lhs, expected) {
                    format!(
                        "LblValShlW{{}}(\\dv{{SortInt{{}}}}(\"{bits}\"), \\dv{{SortInt{{}}}}(\"{modu}\"), {l}, {r})"
                    )
                } else {
                    format!("LblValShl{{}}({l}, {r})")
                }
            }
            BinOp::Shr => {
                if let Some((bits, modu)) = self.pick_shift_width(lhs, expected) {
                    format!(
                        "LblValShrW{{}}(\\dv{{SortInt{{}}}}(\"{bits}\"), \\dv{{SortInt{{}}}}(\"{modu}\"), {l}, {r})"
                    )
                } else {
                    format!("LblValShr{{}}({l}, {r})")
                }
            }
            BinOp::Eq => format!("LblValEq{{}}({l}, {r})"),
            BinOp::Ne => format!("LblValNe{{}}({l}, {r})"),
            BinOp::Lt => format!("LblValLt{{}}({l}, {r})"),
            BinOp::Le => format!("LblValLe{{}}({l}, {r})"),
            BinOp::Gt => format!("LblValGt{{}}({l}, {r})"),
            BinOp::Ge => format!("LblValGe{{}}({l}, {r})"),
            BinOp::Concat => format!("LblConcat{{}}({l}, {r})"),
            BinOp::And | BinOp::Or | BinOp::Implies => unreachable!(),
        }
    }

    fn lower_short_circuit_bool(&mut self, op: BinOp, lhs: &Expr, rhs: &Expr) -> String {
        let l = self.lower_expr(lhs, Some(&TypeExpr::Bool));
        let cap = self.captured_env();
        let sym = self.fresh_sym("BoolSC");
        let sorts = repeat_sort("SortVal{}", 1 + cap.len());
        let _ = writeln!(
            self.extra_decls,
            "  symbol {sym}{{}}({sorts}) : SortVal{{}} [function{{}}()]"
        );

        let cap_vars: Vec<String> = cap.iter().map(|(_, v, _)| v.clone()).collect();
        let mut call_args = vec![l];
        call_args.extend(cap_vars.iter().cloned());

        let r_term = self.lower_expr(rhs, Some(&TypeExpr::Bool));
        let mut ref_lhs = vec!["LblRefused{}(VarRC:SortString{})".to_owned()];
        ref_lhs.extend(cap_vars.iter().cloned());
        let _ = writeln!(
            self.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), LblRefused{{}}(VarRC:SortString{{}}))) [priority{{}}(\"10\")]",
            ref_lhs.join(", ")
        );

        let (short_in, short_out, cont_in) = match op {
            BinOp::And => ("false", "false", "true"),
            BinOp::Or => ("true", "true", "false"),
            BinOp::Implies => ("false", "true", "true"),
            _ => unreachable!(),
        };
        let mut sc_lhs = vec![format!("LblValBool{{}}(\\dv{{SortBool{{}}}}(\"{short_in}\"))")];
        sc_lhs.extend(cap_vars.iter().cloned());
        let _ = writeln!(
            self.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), LblValBool{{}}(\\dv{{SortBool{{}}}}(\"{short_out}\")))) [priority{{}}(\"40\")]",
            sc_lhs.join(", ")
        );
        let mut ct_lhs = vec![format!("LblValBool{{}}(\\dv{{SortBool{{}}}}(\"{cont_in}\"))")];
        ct_lhs.extend(cap_vars);
        let _ = writeln!(
            self.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), {r_term})) [priority{{}}(\"45\")]",
            ct_lhs.join(", ")
        );
        format!("{sym}{{}}({})", call_args.join(", "))
    }

    fn lower_if(
        &mut self,
        cond: &Expr,
        then_br: &Expr,
        else_br: &Expr,
        expected: Option<&TypeExpr>,
    ) -> String {
        let c = self.lower_expr(cond, Some(&TypeExpr::Bool));
        let cap = self.captured_env();
        let sym = self.fresh_sym("If");
        let sorts = repeat_sort("SortVal{}", 1 + cap.len());
        let _ = writeln!(
            self.extra_decls,
            "  symbol {sym}{{}}({sorts}) : SortVal{{}} [function{{}}()]"
        );

        let cap_vars: Vec<String> = cap.iter().map(|(_, v, _)| v.clone()).collect();
        let mut call_args = vec![c];
        call_args.extend(cap_vars.iter().cloned());

        let t_term = self.lower_expr(then_br, expected);
        let e_term = self.lower_expr(else_br, expected);

        self.emit_prop_axioms(&sym, &cap_vars);
        let mut t_lhs = vec!["LblValBool{}(\\dv{SortBool{}}(\"true\"))".to_owned()];
        t_lhs.extend(cap_vars.iter().cloned());
        let _ = writeln!(
            self.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), {t_term})) [priority{{}}(\"40\")]",
            t_lhs.join(", ")
        );
        let mut e_lhs = vec!["LblValBool{}(\\dv{SortBool{}}(\"false\"))".to_owned()];
        e_lhs.extend(cap_vars);
        let _ = writeln!(
            self.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), {e_term})) [priority{{}}(\"45\")]",
            e_lhs.join(", ")
        );
        format!("{sym}{{}}({})", call_args.join(", "))
    }

    fn lower_let(
        &mut self,
        pat: &Pat,
        ann_ty: Option<&TypeExpr>,
        value: &Expr,
        body: &Expr,
        expected: Option<&TypeExpr>,
    ) -> String {
        let vt = ann_ty
            .cloned()
            .or_else(|| self.types.infer_expr(value, &self.locals));
        let v_term = self.lower_expr(value, ann_ty);
        let cap = self.captured_env();
        let sym = self.fresh_sym("Let");
        let sorts = repeat_sort("SortVal{}", 1 + cap.len());
        let _ = writeln!(
            self.extra_decls,
            "  symbol {sym}{{}}({sorts}) : SortVal{{}} [function{{}}()]"
        );
        let cap_vars: Vec<String> = cap.iter().map(|(_, v, _)| v.clone()).collect();
        let mut call_args = vec![v_term];
        call_args.extend(cap_vars.iter().cloned());

        self.emit_prop_axioms(&sym, &cap_vars);
        self.emit_pat_arm(&sym, pat, vt.as_ref(), body, expected, &cap_vars, 40);

        let mut fail_lhs = vec!["VarUnmatched:SortVal{}".to_owned()];
        fail_lhs.extend(cap_vars);
        let _ = writeln!(
            self.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), LblRefused{{}}(\\dv{{SortString{{}}}}(\"let-pattern-mismatch\")))) [owise{{}}()]",
            fail_lhs.join(", ")
        );
        format!("{sym}{{}}({})", call_args.join(", "))
    }

    fn lower_match(
        &mut self,
        scrutinee: &Expr,
        arms: &[(Pat, Expr)],
        expected: Option<&TypeExpr>,
    ) -> String {
        let st = self.types.infer_expr(scrutinee, &self.locals);
        let s_term = self.lower_expr(scrutinee, None);
        let cap = self.captured_env();
        let sym = self.fresh_sym("Match");
        let sorts = repeat_sort("SortVal{}", 1 + cap.len());
        let _ = writeln!(
            self.extra_decls,
            "  symbol {sym}{{}}({sorts}) : SortVal{{}} [function{{}}()]"
        );
        let cap_vars: Vec<String> = cap.iter().map(|(_, v, _)| v.clone()).collect();
        let mut call_args = vec![s_term];
        call_args.extend(cap_vars.iter().cloned());

        self.emit_prop_axioms(&sym, &cap_vars);
        for (i, (pat, body)) in arms.iter().enumerate() {
            self.emit_pat_arm(&sym, pat, st.as_ref(), body, expected, &cap_vars, 40 + i);
        }

        let mut fail_lhs = vec!["VarUnmatched:SortVal{}".to_owned()];
        fail_lhs.extend(cap_vars);
        let _ = writeln!(
            self.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), LblRefused{{}}(\\dv{{SortString{{}}}}(\"non-exhaustive-match\")))) [owise{{}}()]",
            fail_lhs.join(", ")
        );
        format!("{sym}{{}}({})", call_args.join(", "))
    }

    fn lower_is_pat(&mut self, expr: &Expr, pat: &Pat) -> String {
        let ty = self.types.infer_expr(expr, &self.locals);
        let v_term = self.lower_expr(expr, None);
        let cap = self.captured_env();
        let sym = self.fresh_sym("IsPat");
        let sorts = repeat_sort("SortVal{}", 1 + cap.len());
        let _ = writeln!(
            self.extra_decls,
            "  symbol {sym}{{}}({sorts}) : SortVal{{}} [function{{}}()]"
        );
        let cap_vars: Vec<String> = cap.iter().map(|(_, v, _)| v.clone()).collect();
        let mut call_args = vec![v_term];
        call_args.extend(cap_vars.iter().cloned());

        self.emit_prop_axioms(&sym, &cap_vars);
        let true_e = Expr::Bool(true, crate::lang::span::Span::default());
        self.emit_pat_arm(&sym, pat, ty.as_ref(), &true_e, Some(&TypeExpr::Bool), &cap_vars, 40);

        let mut fail_lhs = vec!["VarUnmatched:SortVal{}".to_owned()];
        fail_lhs.extend(cap_vars);
        let _ = writeln!(
            self.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), LblValBool{{}}(\\dv{{SortBool{{}}}}(\"false\")))) [owise{{}}()]",
            fail_lhs.join(", ")
        );
        format!("{sym}{{}}({})", call_args.join(", "))
    }

    fn emit_prop_axioms(&mut self, sym: &str, cap_vars: &[String]) {
        for (prio, pat, rhs) in [
            ("10", "LblRefused{}(VarRC:SortString{})", "LblRefused{}(VarRC:SortString{})"),
            ("11", "LblPropNone{}()", "LblPropNone{}()"),
            ("12", "LblPropErr{}(VarRE:SortVal{})", "LblPropErr{}(VarRE:SortVal{})"),
        ] {
            let mut lhs = vec![pat.to_owned()];
            lhs.extend(cap_vars.iter().cloned());
            let _ = writeln!(
                self.extra_axioms,
                "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), {rhs})) [priority{{}}(\"{prio}\")]",
                lhs.join(", ")
            );
        }
    }

    #[expect(clippy::too_many_arguments, reason = "KORE pattern arm emission parameters")]
    fn emit_pat_arm(
        &mut self,
        sym: &str,
        pat: &Pat,
        ty: Option<&TypeExpr>,
        body: &Expr,
        expected: Option<&TypeExpr>,
        cap_vars: &[String],
        prio: usize,
    ) {
        for sub_pat in flatten_or_pat(pat) {
            let saved = self.snapshot();
            let mut guards = Vec::new();
            let mut seen_vars = BTreeSet::new();
            let lhs_pat = self.lower_pat(&sub_pat, ty, &mut seen_vars, &mut guards);
            if let Some(t) = ty {
                self.types.bind_pat_types(&sub_pat, t, &mut self.locals);
            }
            let rhs = self.lower_expr(body, expected);
            let mut lhs_args = vec![lhs_pat];
            lhs_args.extend(cap_vars.iter().cloned());
            let ante = join_bool_guards(&guards);
            let _ = writeln!(
                self.extra_axioms,
                "  axiom{{R}} \\implies{{R}}({ante}, \\equals{{SortVal{{}}, R}}({sym}{{}}({}), {rhs})) [priority{{}}(\"{prio}\")]",
                lhs_args.join(", ")
            );
            self.restore(saved);
        }
    }

    /// Lower a pattern into a KORE LHS term + optional boolean guard conditions (`SortBool{}`),
    /// binding all pattern variables into `self.vars`.
    pub fn lower_pat(
        &mut self,
        pat: &Pat,
        ty: Option<&TypeExpr>,
        seen: &mut BTreeSet<String>,
        guards: &mut Vec<String>,
    ) -> String {
        match pat {
            Pat::Wild(_) => self.fresh_var("W", "SortVal{}"),
            Pat::Int(n, _) => format!("LblValInt{{}}(\\dv{{SortInt{{}}}}(\"{n}\"))"),
            Pat::BigInt(u, _) => {
                format!("LblValInt{{}}(\\dv{{SortInt{{}}}}(\"{}\"))", u.to_dec_string())
            }
            Pat::Bool(b, _) => format!("LblValBool{{}}(\\dv{{SortBool{{}}}}(\"{b}\"))"),
            Pat::Str(s, _) => format!("LblValStr{{}}(\\dv{{SortString{{}}}}(\"{}\"))", escape_kore_str(s)),
            Pat::Var(x, _) => self.bind_pat_var(x, "Pat", ty, seen, guards),
            Pat::At(x, inner, _) => {
                let inner_k = self.lower_pat(inner, ty, seen, guards);
                self.bind_existing_pat_term(x, &inner_k, ty, seen, guards);
                inner_k
            }
            Pat::Or(p1, _, _) => self.lower_pat(p1, ty, seen, guards),
            Pat::Some(p, _) => {
                let inner_ty = match ty {
                    Some(TypeExpr::Option(t)) => Some(t.as_ref()),
                    _ => None,
                };
                format!("LblOptSome{{}}({})", self.lower_pat(p, inner_ty, seen, guards))
            }
            Pat::None(_) => "LblOptNone{}()".to_owned(),
            Pat::Ok(p, _) => {
                let inner_ty = match ty {
                    Some(TypeExpr::Result(t, _)) => Some(t.as_ref()),
                    _ => None,
                };
                format!("LblResOk{{}}({})", self.lower_pat(p, inner_ty, seen, guards))
            }
            Pat::Err(p, _) => {
                let inner_ty = match ty {
                    Some(TypeExpr::Result(_, e)) => Some(e.as_ref()),
                    _ => None,
                };
                format!("LblResErr{{}}({})", self.lower_pat(p, inner_ty, seen, guards))
            }
            Pat::Tuple(p1, p2, _) => {
                let (t1, t2) = match ty {
                    Some(TypeExpr::Tuple(a, b)) => (Some(a.as_ref()), Some(b.as_ref())),
                    _ => (None, None),
                };
                format!("LblTuple{{}}({}, {})", self.lower_pat(p1, t1, seen, guards), self.lower_pat(p2, t2, seen, guards))
            }
            Pat::ListEmpty(_) => "LblListNil{}()".to_owned(),
            Pat::ListSingle(p, _) => {
                let et = match ty {
                    Some(TypeExpr::List(t)) => Some(t.as_ref()),
                    _ => None,
                };
                format!("LblListCons{{}}({}, LblListNil{{}}())", self.lower_pat(p, et, seen, guards))
            }
            Pat::ListCons { head, tail, .. } => {
                let et = match ty {
                    Some(TypeExpr::List(t)) => Some(t.as_ref()),
                    _ => None,
                };
                let h = self.lower_pat(head, et, seen, guards);
                let tl = self.lower_pat(tail, ty, seen, guards);
                format!("LblListCons{{}}({h}, {tl})")
            }
            Pat::Bits(bfs, _) => self.lower_bits_pat(bfs, seen, guards),
            Pat::Ctor { enum_name, variant, args, .. } => {
                self.lower_ctor_pat(enum_name, variant, args, seen, guards)
            }
            Pat::CtorStruct { enum_name, variant, fields, .. } => {
                self.lower_ctor_struct_pat(enum_name, variant, fields, seen, guards)
            }
            Pat::Struct { name, fields, .. } => {
                self.lower_struct_pat(name.as_deref(), ty, fields, seen, guards)
            }
        }
    }

    fn bind_pat_var(
        &mut self,
        name: &str,
        prefix: &str,
        ty: Option<&TypeExpr>,
        seen: &mut BTreeSet<String>,
        guards: &mut Vec<String>,
    ) -> String {
        let kv = self.fresh_var(&format!("{prefix}{}", sanitize_id(name)), "SortVal{}");
        self.bind_existing_pat_term(name, &kv, ty, seen, guards);
        kv
    }

    fn bind_existing_pat_term(
        &mut self,
        name: &str,
        term: &str,
        ty: Option<&TypeExpr>,
        seen: &mut BTreeSet<String>,
        guards: &mut Vec<String>,
    ) {
        if seen.contains(name) {
            if let Some(prev) = self.vars.get(name) {
                guards.push(format!("LblKeq{{}}({prev}, {term})"));
            }
        } else {
            seen.insert(name.to_owned());
            self.vars.insert(name.to_owned(), term.to_owned());
            if let Some(t) = ty {
                self.locals.insert(name.to_owned(), t.clone());
            }
        }
    }

    fn lower_ctor_pat(
        &mut self,
        enum_name: &str,
        variant: &str,
        args: &[Pat],
        seen: &mut BTreeSet<String>,
        guards: &mut Vec<String>,
    ) -> String {
        let sym = if self.types.machines.contains_key(enum_name) {
            format!("LblState{}V{}", sanitize_id(enum_name), sanitize_id(variant))
        } else {
            format!("LblEnum{}V{}", sanitize_id(enum_name), sanitize_id(variant))
        };
        let ptys = self
            .types
            .enum_tuples
            .get(&(enum_name.to_owned(), variant.to_owned()))
            .cloned();
        let ks: Vec<String> = args
            .iter()
            .enumerate()
            .map(|(i, p)| self.lower_pat(p, ptys.as_ref().and_then(|v| v.get(i)), seen, guards))
            .collect();
        format!("{sym}{{}}({})", ks.join(", "))
    }

    fn lower_bits_pat(
        &mut self,
        bfs: &[BitField],
        seen: &mut BTreeSet<String>,
        guards: &mut Vec<String>,
    ) -> String {
        let total: u32 = bfs
            .iter()
            .map(|b| match b {
                BitField::Lit { width, .. } | BitField::Var { width, .. } => *width,
            })
            .sum();
        let raw_v = self.fresh_var("RawBits", "SortInt{}");
        let mut rem = total;
        for bf in bfs {
            match bf {
                BitField::Lit { value, width, .. } => {
                    rem = rem.saturating_sub(*width);
                    let mask = (1i128 << *width) - 1;
                    let ext = format!(
                        "LblIntAnd{{}}(LblIntShr{{}}({raw_v}, \\dv{{SortInt{{}}}}(\"{rem}\")), \\dv{{SortInt{{}}}}(\"{mask}\"))"
                    );
                    guards.push(format!(
                        "LblKeq{{}}(LblValInt{{}}({ext}), LblValInt{{}}(\\dv{{SortInt{{}}}}(\"{value}\")))"
                    ));
                }
                BitField::Var { name, width, .. } => {
                    rem = rem.saturating_sub(*width);
                    let mask = (1i128 << *width) - 1;
                    let ext_val = format!(
                        "LblValInt{{}}(LblIntAnd{{}}(LblIntShr{{}}({raw_v}, \\dv{{SortInt{{}}}}(\"{rem}\")), \\dv{{SortInt{{}}}}(\"{mask}\")))"
                    );
                    if seen.contains(name) {
                        if let Some(prev) = self.vars.get(name) {
                            guards.push(format!("LblKeq{{}}({prev}, {ext_val})"));
                        }
                    } else {
                        seen.insert(name.clone());
                        self.vars.insert(name.clone(), ext_val);
                        self.locals.insert(name.clone(), TypeExpr::U8);
                    }
                }
            }
        }
        format!("LblValInt{{}}({raw_v})")
    }

    fn lower_ctor_struct_pat(
        &mut self,
        enum_name: &str,
        variant: &str,
        fields: &[FieldPat],
        seen: &mut BTreeSet<String>,
        guards: &mut Vec<String>,
    ) -> String {
        let is_state = self.types.machines.contains_key(enum_name);
        let decl_fields: Vec<(String, TypeExpr)> = if is_state {
            self.types
                .machines
                .get(enum_name)
                .and_then(|m| m.states.iter().find(|s| s.name == variant))
                .and_then(|sv| match &sv.kind {
                    VariantKind::Struct(fs) => Some(fs.iter().map(|f| (f.name.clone(), f.ty.clone())).collect()),
                    _ => None,
                })
                .unwrap_or_default()
        } else {
            self.core
                .enums
                .iter()
                .find(|e| e.name == enum_name)
                .and_then(|e| e.variants.iter().find(|v| v.name == variant))
                .and_then(|v| match &v.kind {
                    VariantKind::Struct(fs) => Some(fs.iter().map(|f| (f.name.clone(), f.ty.clone())).collect()),
                    _ => None,
                })
                .unwrap_or_default()
        };
        let sym = if is_state {
            format!("LblState{}V{}", sanitize_id(enum_name), sanitize_id(variant))
        } else {
            format!("LblEnumS{}V{}", sanitize_id(enum_name), sanitize_id(variant))
        };
        let ks = self.lower_field_pats_positional(&decl_fields, fields, seen, guards);
        format!("{sym}{{}}({})", ks.join(", "))
    }

    fn lower_struct_pat(
        &mut self,
        opt_name: Option<&str>,
        ty: Option<&TypeExpr>,
        fields: &[FieldPat],
        seen: &mut BTreeSet<String>,
        guards: &mut Vec<String>,
    ) -> String {
        let sname = opt_name.or(match ty {
            Some(TypeExpr::Named(n, _)) => Some(n.as_str()),
            _ => None,
        });
        if let Some(sn) = sname {
            if let Some(s) = self.core.structs.iter().find(|s| s.name == sn) {
                let decl_fields: Vec<(String, TypeExpr)> =
                    s.fields.iter().map(|f| (f.name.clone(), f.ty.clone())).collect();
                let ks = self.lower_field_pats_positional(&decl_fields, fields, seen, guards);
                return format!("LblStruct{}{{}}({})", sanitize_id(&s.name), ks.join(", "));
            }
            if let Some(mn) = sn.strip_suffix("Tapes")
                && let Some(m) = self.core.machines.iter().find(|m| m.name == mn)
            {
                let decl_fields: Vec<(String, TypeExpr)> =
                    m.tapes.iter().map(|t| (t.name.clone(), t.ty.clone())).collect();
                let ks = self.lower_field_pats_positional(&decl_fields, fields, seen, guards);
                return format!("LblTapes{}{{}}({})", sanitize_id(&m.name), ks.join(", "));
            }
        }
        self.fresh_var("StructW", "SortVal{}")
    }

    fn lower_field_pats_positional(
        &mut self,
        decl_fields: &[(String, TypeExpr)],
        fields: &[FieldPat],
        seen: &mut BTreeSet<String>,
        guards: &mut Vec<String>,
    ) -> Vec<String> {
        let mut out = Vec::with_capacity(decl_fields.len());
        for (fname, fty) in decl_fields {
            if let Some(fp) = fields.iter().find(|fp| match fp {
                FieldPat::Named(k, _) | FieldPat::Shorthand(k) => k == fname,
                FieldPat::Rest => false,
            }) {
                let p = match fp {
                    FieldPat::Named(_, p) => p.clone(),
                    FieldPat::Shorthand(k) => Pat::Var(k.clone(), crate::lang::span::Span::default()),
                    FieldPat::Rest => unreachable!(),
                };
                out.push(self.lower_pat(&p, Some(fty), seen, guards));
            } else {
                out.push(self.fresh_var("FW", "SortVal{}"));
            }
        }
        out
    }

    fn lower_struct_lit(
        &mut self,
        name: &str,
        base: Option<&Expr>,
        fields: &[(String, Expr)],
    ) -> String {
        let Some(s) = self.core.structs.iter().find(|s| s.name == name).cloned() else {
            return format!("LblStruct{}{{}}()", sanitize_id(name));
        };
        if let Some(b) = base {
            // Bind `base` once via an auxiliary struct-update function symbol so updating a
            // large struct (`new Schedule { ..schedule(prev), ... }`) evaluates `base` O(1)
            // instead of duplicating it once per untouched field!
            let base_k = self.lower_expr(b, None);
            let mut ov_names: Vec<&str> = Vec::with_capacity(fields.len());
            let mut ov_terms: Vec<String> = Vec::with_capacity(fields.len());
            for (k, e) in fields {
                let fty = s.fields.iter().find(|f| f.name == *k).map(|f| &f.ty);
                ov_names.push(k.as_str());
                ov_terms.push(self.lower_expr(e, fty));
            }
            let sym = self.fresh_sym(&format!("Upd{}", sanitize_id(&s.name)));
            let arity = 1 + ov_terms.len();
            let sorts = repeat_sort("SortVal{}", arity);
            let _ = writeln!(
                self.extra_decls,
                "  symbol {sym}{{}}({sorts}) : SortVal{{}} [function{{}}()]"
            );
            let struct_sym = format!("LblStruct{}", sanitize_id(&s.name));
            let base_vars: Vec<String> = (0..s.fields.len())
                .map(|i| format!("VarBF{i}:SortVal{{}}"))
                .collect();
            let ov_vars: Vec<String> = (0..ov_terms.len())
                .map(|i| format!("VarOV{i}:SortVal{{}}"))
                .collect();
            let mut lhs_args = vec![format!("{struct_sym}{{}}({})", base_vars.join(", "))];
            lhs_args.extend(ov_vars.iter().cloned());
            let mut rhs_fields = Vec::with_capacity(s.fields.len());
            for (idx, f) in s.fields.iter().enumerate() {
                if let Some(ov_pos) = ov_names.iter().position(|&k| k == f.name) {
                    rhs_fields.push(ov_vars[ov_pos].clone());
                } else {
                    rhs_fields.push(base_vars[idx].clone());
                }
            }
            let mut ref_lhs = vec!["LblRefused{}(VarC:SortString{})".to_owned()];
            ref_lhs.extend(ov_vars.iter().cloned());
            let _ = writeln!(
                self.extra_axioms,
                "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), LblRefused{{}}(VarC:SortString{{}}))) [priority{{}}(\"10\")]",
                ref_lhs.join(", ")
            );
            let _ = writeln!(
                self.extra_axioms,
                "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), {struct_sym}{{}}({}))) [priority{{}}(\"50\")]",
                lhs_args.join(", "),
                rhs_fields.join(", ")
            );
            let mut call_args = vec![base_k];
            call_args.extend(ov_terms);
            return format!("{sym}{{}}({})", call_args.join(", "));
        }
        let mut args = Vec::with_capacity(s.fields.len());
        for f in &s.fields {
            if let Some((_, e)) = fields.iter().find(|(k, _)| k == &f.name) {
                args.push(self.lower_expr(e, Some(&f.ty)));
            } else {
                args.push("LblValUnit{}()".to_owned());
            }
        }
        format!("LblStruct{}{{}}({})", sanitize_id(&s.name), args.join(", "))
    }

    fn lower_ctor_struct(
        &mut self,
        enum_name: &str,
        variant: &str,
        fields: &[(String, Expr)],
    ) -> String {
        let decl_fields: Vec<(String, TypeExpr)> = self
            .core
            .enums
            .iter()
            .find(|e| e.name == enum_name)
            .and_then(|e| e.variants.iter().find(|v| v.name == variant))
            .and_then(|v| match &v.kind {
                VariantKind::Struct(fs) => Some(fs.iter().map(|f| (f.name.clone(), f.ty.clone())).collect()),
                _ => None,
            })
            .unwrap_or_default();
        let mut args = Vec::with_capacity(decl_fields.len());
        for (fname, fty) in &decl_fields {
            if let Some((_, e)) = fields.iter().find(|(k, _)| k == fname) {
                args.push(self.lower_expr(e, Some(fty)));
            } else {
                args.push("LblValUnit{}()".to_owned());
            }
        }
        format!(
            "LblEnumS{}V{}{{}}({})",
            sanitize_id(enum_name),
            sanitize_id(variant),
            args.join(", ")
        )
    }

    fn lower_qual_call(
        &mut self,
        ns: &str,
        op: &str,
        args: Option<&[Expr]>,
        expected: Option<&TypeExpr>,
    ) -> String {
        let _ = expected;
        let Some(as_) = args else {
            if self.types.machines.contains_key(ns) {
                return format!("LblState{}V{}{{}}()", sanitize_id(ns), sanitize_id(op));
            }
            return format!("LblEnum{}V{}{{}}()", sanitize_id(ns), sanitize_id(op));
        };
        if let Some(res) = self.lower_int_cast_qual(ns, op, as_) {
            return res;
        }
        if let Some(wty) = width_ns_type(ns)
            && as_.len() == 2
        {
            return self.lower_width_op_qual(&wty, op, as_);
        }
        if let Some(res) = self.lower_collection_qual(ns, op, as_) {
            return res;
        }
        if self.types.hooks.contains_key(&(ns.to_owned(), op.to_owned())) {
            let arg = self.lower_hook_args_list(as_);
            return format!(
                "LblHookLookup{{}}(VarKayoHooks:SortVal{{}}, \\dv{{SortString{{}}}}(\"{ns}\"), \\dv{{SortString{{}}}}(\"{op}\"), {arg})"
            );
        }
        let lowered: Vec<String> = as_.iter().map(|a| self.lower_expr(a, None)).collect();
        let prefix = if self.types.machines.contains_key(ns) {
            "LblState"
        } else {
            "LblEnum"
        };
        format!(
            "{prefix}{}V{}{{}}({})",
            sanitize_id(ns),
            sanitize_id(op),
            lowered.join(", ")
        )
    }

    fn lower_int_cast_qual(&mut self, ns: &str, op: &str, as_: &[Expr]) -> Option<String> {
        let out = match (ns, op) {
            ("U8", "to_u32" | "to_u64" | "to_u256" | "to_int")
            | ("U16" | "U32", "to_u64" | "to_int")
            | ("U64", "to_u256" | "to_int")
            | ("I64", "to_int")
            | ("U256", "from_u64" | "to_int") => self.lower_expr(&as_[0], None),
            ("U32" | "U64" | "U256", "to_u8") => {
                format!("LblMaskMod{{}}(\\dv{{SortInt{{}}}}(\"256\"), {})", self.lower_expr(&as_[0], None))
            }
            ("U64", "to_u32") => {
                format!("LblMaskMod{{}}(\\dv{{SortInt{{}}}}(\"4294967296\"), {})", self.lower_expr(&as_[0], None))
            }
            ("I64" | "U256" | "Int", "to_u64") => {
                format!("LblMaskMod{{}}(\\dv{{SortInt{{}}}}(\"18446744073709551616\"), {})", self.lower_expr(&as_[0], None))
            }
            ("U64", "to_i64") => format!("LblMaskI64{{}}({})", self.lower_expr(&as_[0], None)),
            ("Int", "to_u256") | ("U256", "from_int") => {
                format!("LblMaskMod{{}}(\\dv{{SortInt{{}}}}(\"{U256_MOD}\"), {})", self.lower_expr(&as_[0], None))
            }
            ("Int" | "U8" | "U16" | "U32" | "U64" | "I64" | "U256", "to_str") => {
                format!("LblIntValToStr{{}}({})", self.lower_expr(&as_[0], None))
            }
            ("U256", "to_hex") => {
                format!("LblU256ToHex{{}}({})", self.lower_expr(&as_[0], None))
            }
            ("U256", "from_hex") => {
                format!("LblU256FromHex{{}}({})", self.lower_expr(&as_[0], Some(&TypeExpr::Str)))
            }
            _ => return None,
        };
        Some(out)
    }

    fn lower_width_op_qual(&mut self, wty: &TypeExpr, op: &str, as_: &[Expr]) -> String {
        let a0 = self.lower_expr(&as_[0], Some(wty));
        let a1 = self.lower_expr(&as_[1], Some(wty));
        let w = IntWidth::from_type(wty);
        let (lo, hi, modu) = width_bounds_and_mod(w);
        match op {
            "wrapping_add" => format!("LblWrapAdd{{}}(\\dv{{SortInt{{}}}}(\"{modu}\"), {a0}, {a1})"),
            "wrapping_sub" => format!("LblWrapSub{{}}(\\dv{{SortInt{{}}}}(\"{modu}\"), {a0}, {a1})"),
            "wrapping_mul" => format!("LblWrapMul{{}}(\\dv{{SortInt{{}}}}(\"{modu}\"), {a0}, {a1})"),
            "checked_add" => format!(
                "LblCheckedAddOpt{{}}(\\dv{{SortInt{{}}}}(\"{lo}\"), \\dv{{SortInt{{}}}}(\"{hi}\"), {a0}, {a1})"
            ),
            "checked_sub" => format!(
                "LblCheckedSubOpt{{}}(\\dv{{SortInt{{}}}}(\"{lo}\"), \\dv{{SortInt{{}}}}(\"{hi}\"), {a0}, {a1})"
            ),
            "checked_mul" => format!(
                "LblCheckedMulOpt{{}}(\\dv{{SortInt{{}}}}(\"{lo}\"), \\dv{{SortInt{{}}}}(\"{hi}\"), {a0}, {a1})"
            ),
            "saturating_add" => format!(
                "LblSatAdd{{}}(\\dv{{SortInt{{}}}}(\"{lo}\"), \\dv{{SortInt{{}}}}(\"{hi}\"), {a0}, {a1})"
            ),
            "saturating_sub" => format!(
                "LblSatSub{{}}(\\dv{{SortInt{{}}}}(\"{lo}\"), \\dv{{SortInt{{}}}}(\"{hi}\"), {a0}, {a1})"
            ),
            "saturating_mul" => format!(
                "LblSatMul{{}}(\\dv{{SortInt{{}}}}(\"{lo}\"), \\dv{{SortInt{{}}}}(\"{hi}\"), {a0}, {a1})"
            ),
            _ => "LblRefused{}(\\dv{SortString{}}(\"unknown-width-op\"))".to_owned(),
        }
    }

    fn lower_collection_qual(&mut self, ns: &str, op: &str, as_: &[Expr]) -> Option<String> {
        if ns == "Bytes" {
            return self.lower_bytes_qual(op, as_);
        }
        if ns == "Str" {
            return self.lower_str_qual(op, as_);
        }
        let out = match (ns, op) {
            ("Map", "empty") => "LblMapEmpty{}()".to_owned(),
            ("Map", "insert") => format!(
                "LblMapInsert{{}}({}, {}, {})",
                self.lower_expr(&as_[0], None),
                self.lower_expr(&as_[1], None),
                self.lower_expr(&as_[2], None)
            ),
            ("Map", "get") => format!(
                "LblMapGet{{}}({}, {})",
                self.lower_expr(&as_[0], None),
                self.lower_expr(&as_[1], None)
            ),
            ("Map", "get_or") => format!(
                "LblMapGetOr{{}}({}, {}, {})",
                self.lower_expr(&as_[0], None),
                self.lower_expr(&as_[1], None),
                self.lower_expr(&as_[2], None)
            ),
            ("Map", "remove") => format!(
                "LblMapRemove{{}}({}, {})",
                self.lower_expr(&as_[0], None),
                self.lower_expr(&as_[1], None)
            ),
            ("Map", "contains") => format!(
                "LblMapContains{{}}({}, {})",
                self.lower_expr(&as_[0], None),
                self.lower_expr(&as_[1], None)
            ),
            ("Map", "entries") => format!(
                "LblMapEntries{{}}({})",
                self.lower_expr(&as_[0], None)
            ),
            ("Set", "empty") => "LblSetEmpty{}()".to_owned(),
            ("Set", "insert") => format!(
                "LblSetInsert{{}}({}, {})",
                self.lower_expr(&as_[0], None),
                self.lower_expr(&as_[1], None)
            ),
            ("Set", "contains") => format!(
                "LblSetContains{{}}({}, {})",
                self.lower_expr(&as_[0], None),
                self.lower_expr(&as_[1], None)
            ),
            ("List", "push") => format!(
                "LblListPush{{}}({}, {})",
                self.lower_expr(&as_[0], None),
                self.lower_expr(&as_[1], None)
            ),
            ("List", "get") => format!(
                "LblListGet{{}}({}, {})",
                self.lower_expr(&as_[0], None),
                self.lower_expr(&as_[1], None)
            ),
            ("List", "get_or") => format!(
                "LblListGetOr{{}}({}, {}, {})",
                self.lower_expr(&as_[0], None),
                self.lower_expr(&as_[1], None),
                self.lower_expr(&as_[2], None)
            ),
            ("List", "set") => format!(
                "LblListSet{{}}({}, {}, {})",
                self.lower_expr(&as_[0], None),
                self.lower_expr(&as_[1], None),
                self.lower_expr(&as_[2], None)
            ),
            ("List", "take") => format!(
                "LblListTake{{}}({}, {})",
                self.lower_expr(&as_[0], None),
                self.lower_expr(&as_[1], None)
            ),
            ("List", "drop") => format!(
                "LblListDrop{{}}({}, {})",
                self.lower_expr(&as_[0], None),
                self.lower_expr(&as_[1], None)
            ),
            ("List", "reverse") => format!("LblListReverse{{}}({})", self.lower_expr(&as_[0], None)),
            ("List", "concat") => format!(
                "LblConcat{{}}({}, {})",
                self.lower_expr(&as_[0], None),
                self.lower_expr(&as_[1], None)
            ),
            ("List", "len") => format!("LblListLen{{}}({})", self.lower_expr(&as_[0], None)),
            ("List", "head") => format!("LblListHead{{}}({})", self.lower_expr(&as_[0], None)),
            ("List", "tail") => format!("LblListTail{{}}({})", self.lower_expr(&as_[0], None)),
            ("List", "is_empty") => {
                format!("LblListIsEmpty{{}}({})", self.lower_expr(&as_[0], None))
            }
            _ => return None,
        };
        Some(out)
    }

    fn lower_str_qual(&mut self, op: &str, as_: &[Expr]) -> Option<String> {
        let out = match op {
            "len" => format!(
                "LblStrValLen{{}}({})",
                self.lower_expr(&as_[0], Some(&TypeExpr::Str))
            ),
            "concat" => format!(
                "LblConcat{{}}({}, {})",
                self.lower_expr(&as_[0], Some(&TypeExpr::Str)),
                self.lower_expr(&as_[1], Some(&TypeExpr::Str))
            ),
            "starts_with" => format!(
                "LblStrStartsWith{{}}({}, {})",
                self.lower_expr(&as_[0], Some(&TypeExpr::Str)),
                self.lower_expr(&as_[1], Some(&TypeExpr::Str))
            ),
            "ends_with" => format!(
                "LblStrEndsWith{{}}({}, {})",
                self.lower_expr(&as_[0], Some(&TypeExpr::Str)),
                self.lower_expr(&as_[1], Some(&TypeExpr::Str))
            ),
            "strip_prefix" => format!(
                "LblStrStripPrefix{{}}({}, {})",
                self.lower_expr(&as_[0], Some(&TypeExpr::Str)),
                self.lower_expr(&as_[1], Some(&TypeExpr::Str))
            ),
            "strip_suffix" => format!(
                "LblStrStripSuffix{{}}({}, {})",
                self.lower_expr(&as_[0], Some(&TypeExpr::Str)),
                self.lower_expr(&as_[1], Some(&TypeExpr::Str))
            ),
            "slice" => format!(
                "LblStrSlice{{}}({}, {}, {})",
                self.lower_expr(&as_[0], Some(&TypeExpr::Str)),
                self.lower_expr(&as_[1], None),
                self.lower_expr(&as_[2], None)
            ),
            "byte_at" => format!(
                "LblStrByteAt{{}}({}, {})",
                self.lower_expr(&as_[0], Some(&TypeExpr::Str)),
                self.lower_expr(&as_[1], None)
            ),
            "unescape_lit" => format!(
                "LblStrUnescapeLit{{}}({})",
                self.lower_expr(&as_[0], Some(&TypeExpr::Str))
            ),
            _ => return None,
        };
        Some(out)
    }

    fn lower_bytes_qual(&mut self, op: &str, as_: &[Expr]) -> Option<String> {
        let out = match op {
            "empty" => "LblBytes{}(LblListNil{}())".to_owned(),
            "from_u8" => format!(
                "LblBytes{{}}(LblListCons{{}}(LblMaskMod{{}}(\\dv{{SortInt{{}}}}(\"256\"), {}), LblListNil{{}}()))",
                self.lower_expr(&as_[0], None)
            ),
            "from_list" => format!("LblBytes{{}}({})", self.lower_expr(&as_[0], None)),
            "zeros" => format!("LblBytesZeros{{}}({})", self.lower_expr(&as_[0], None)),
            "len" => format!("LblBytesLen{{}}({})", self.lower_expr(&as_[0], None)),
            "get" => format!(
                "LblBytesGet{{}}({}, {})",
                self.lower_expr(&as_[0], None),
                self.lower_expr(&as_[1], None)
            ),
            "get_or" => format!(
                "LblBytesGetOr{{}}({}, {}, {})",
                self.lower_expr(&as_[0], None),
                self.lower_expr(&as_[1], None),
                self.lower_expr(&as_[2], None)
            ),
            "slice" => format!(
                "LblBytesSlice{{}}({}, {}, {})",
                self.lower_expr(&as_[0], None),
                self.lower_expr(&as_[1], None),
                self.lower_expr(&as_[2], None)
            ),
            "concat" => format!(
                "LblConcat{{}}({}, {})",
                self.lower_expr(&as_[0], None),
                self.lower_expr(&as_[1], None)
            ),
            "to_u256_be" => format!("LblBytesToU256Be{{}}({})", self.lower_expr(&as_[0], None)),
            "from_u256_be" => format!("LblBytesFromU256Be{{}}({})", self.lower_expr(&as_[0], None)),
            _ => return None,
        };
        Some(out)
    }

    fn lower_call(&mut self, callee: &str, args: &[Expr]) -> String {
        if let Some((ptys, _, has_dec)) = self.types.fns.get(callee).cloned() {
            let mut lowered: Vec<String> = args
                .iter()
                .enumerate()
                .map(|(i, a)| self.lower_expr(a, ptys.get(i)))
                .collect();
            lowered.push("VarKayoHooks:SortVal{}".to_owned());
            if has_dec {
                if let Some((ref self_fn, ref mterm)) = self.self_decreases
                    && self_fn == callee
                {
                    lowered.push(mterm.clone());
                } else {
                    lowered.push("LblDecNone{}()".to_owned());
                }
            }
            return format!("LblFn{}{{}}({})", sanitize_id(callee), lowered.join(", "));
        }
        if let Some((ptys, _)) = self.types.queries.get(callee).cloned() {
            let mut lowered: Vec<String> = args
                .iter()
                .enumerate()
                .map(|(i, a)| self.lower_expr(a, ptys.get(i)))
                .collect();
            lowered.push("VarKayoHooks:SortVal{}".to_owned());
            return format!("LblQuery{}{{}}({})", sanitize_id(callee), lowered.join(", "));
        }
        if let Some(ptys) = self.types.laws.get(callee).cloned() {
            let mut lowered: Vec<String> = args
                .iter()
                .enumerate()
                .map(|(i, a)| self.lower_expr(a, ptys.get(i)))
                .collect();
            lowered.push("VarKayoHooks:SortVal{}".to_owned());
            return format!("LblLaw{}{{}}({})", sanitize_id(callee), lowered.join(", "));
        }
        if let Some(g) = callee.strip_suffix("_parse")
            && self.types.grammars.contains_key(g)
        {
            let a = args
                .first()
                .map_or_else(|| "LblListNil{}()".to_owned(), |e| self.lower_expr(e, None));
            return format!("LblGParse{}{{}}({a})", sanitize_id(g));
        }
        if let Some(g) = callee.strip_suffix("_highlight")
            && self.types.grammars.contains_key(g)
        {
            let a = args
                .first()
                .map_or_else(|| "LblListNil{}()".to_owned(), |e| self.lower_expr(e, None));
            return format!("LblGHighlight{}{{}}({a})", sanitize_id(g));
        }
        format!("LblRefused{{}}(\\dv{{SortString{{}}}}(\"unknown-fn-{callee}\"))")
    }

    fn lower_quantifier(&mut self, is_forall: bool, var: &str, list_id: &str, pred: &Expr) -> String {
        let list_k = self
            .vars
            .get(list_id)
            .cloned()
            .unwrap_or_else(|| "LblListNil{}()".to_owned());
        let elem_ty = match self.locals.get(list_id).cloned() {
            Some(TypeExpr::List(t)) => Some(*t),
            Some(TypeExpr::Trace(m)) => match *m {
                TypeExpr::Named(mn, _) => Some(TypeExpr::Named(format!("{mn}__Step"), Vec::new())),
                other => Some(other),
            },
            _ => None,
        };
        let cap = self.captured_env();
        let sym = self.fresh_sym(if is_forall { "Forall" } else { "Exists" });
        let sorts = repeat_sort("SortVal{}", 1 + cap.len());
        let _ = writeln!(
            self.extra_decls,
            "  symbol {sym}{{}}({sorts}) : SortVal{{}} [function{{}}()]"
        );
        let cap_vars: Vec<String> = cap.iter().map(|(_, v, _)| v.clone()).collect();
        let mut call_args = vec![list_k];
        call_args.extend(cap_vars.iter().cloned());

        let base_bool = if is_forall { "true" } else { "false" };
        let mut nil_lhs = vec!["LblListNil{}()".to_owned()];
        nil_lhs.extend(cap_vars.iter().cloned());
        let _ = writeln!(
            self.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), LblValBool{{}}(\\dv{{SortBool{{}}}}(\"{base_bool}\")))) [priority{{}}(\"40\")]",
            nil_lhs.join(", ")
        );

        let saved = self.snapshot();
        let ev = self.fresh_var(&format!("Q{}", sanitize_id(var)), "SortVal{}");
        self.vars.insert(var.to_owned(), ev.clone());
        if let Some(et) = elem_ty {
            self.locals.insert(var.to_owned(), et);
        }
        let pred_k = self.lower_expr(pred, Some(&TypeExpr::Bool));
        self.restore(saved);

        let mut rec_args = vec!["VarQTl:SortVal{}".to_owned()];
        rec_args.extend(cap_vars.iter().cloned());
        let rec_call = format!("{sym}{{}}({})", rec_args.join(", "));
        let comb_sym = self.fresh_sym("QStep");
        let _ = writeln!(
            self.extra_decls,
            "  symbol {comb_sym}{{}}(SortVal{{}}, SortVal{{}}) : SortVal{{}} [function{{}}()]"
        );
        if is_forall {
            let _ = writeln!(
                self.extra_axioms,
                "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({comb_sym}{{}}(LblValBool{{}}(\\dv{{SortBool{{}}}}(\"false\")), VarRest:SortVal{{}}), LblValBool{{}}(\\dv{{SortBool{{}}}}(\"false\")))) [priority{{}}(\"40\")]"
            );
            let _ = writeln!(
                self.extra_axioms,
                "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({comb_sym}{{}}(LblValBool{{}}(\\dv{{SortBool{{}}}}(\"true\")), VarRest:SortVal{{}}), VarRest:SortVal{{}})) [priority{{}}(\"45\")]"
            );
        } else {
            let _ = writeln!(
                self.extra_axioms,
                "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({comb_sym}{{}}(LblValBool{{}}(\\dv{{SortBool{{}}}}(\"true\")), VarRest:SortVal{{}}), LblValBool{{}}(\\dv{{SortBool{{}}}}(\"true\")))) [priority{{}}(\"40\")]"
            );
            let _ = writeln!(
                self.extra_axioms,
                "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({comb_sym}{{}}(LblValBool{{}}(\\dv{{SortBool{{}}}}(\"false\")), VarRest:SortVal{{}}), VarRest:SortVal{{}})) [priority{{}}(\"45\")]"
            );
        }
        let mut cons_lhs = vec![format!("LblListCons{{}}({ev}, VarQTl:SortVal{{}})")];
        cons_lhs.extend(cap_vars);
        let _ = writeln!(
            self.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), {comb_sym}{{}}({pred_k}, {rec_call}))) [priority{{}}(\"50\")]",
            cons_lhs.join(", ")
        );
        format!("{sym}{{}}({})", call_args.join(", "))
    }

    fn lower_list_fold(
        &mut self,
        list: &Expr,
        init: &Expr,
        acc_var: &str,
        elem_var: &str,
        body: &Expr,
        expected: Option<&TypeExpr>,
    ) -> String {
        let lty = self.types.infer_expr(list, &self.locals);
        let elem_ty = match &lty {
            Some(TypeExpr::List(t)) => Some(t.as_ref().clone()),
            Some(TypeExpr::Trace(m)) => match m.as_ref() {
                TypeExpr::Named(mn, _) => Some(TypeExpr::Named(format!("{mn}__Step"), Vec::new())),
                other => Some(other.clone()),
            },
            _ => None,
        };
        let l_k = self.lower_expr(list, None);
        let i_k = self.lower_expr(init, expected);
        let cap = self.captured_env();
        let sym = self.fresh_sym("Fold");
        let sorts = repeat_sort("SortVal{}", 2 + cap.len());
        let _ = writeln!(
            self.extra_decls,
            "  symbol {sym}{{}}({sorts}) : SortVal{{}} [function{{}}()]"
        );
        let cap_vars: Vec<String> = cap.iter().map(|(_, v, _)| v.clone()).collect();
        let mut call_args = vec![l_k, i_k];
        call_args.extend(cap_vars.iter().cloned());

        let mut nil_lhs = vec!["LblListNil{}()".to_owned(), "VarFAcc:SortVal{}".to_owned()];
        nil_lhs.extend(cap_vars.iter().cloned());
        let _ = writeln!(
            self.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), VarFAcc:SortVal{{}})) [priority{{}}(\"40\")]",
            nil_lhs.join(", ")
        );

        let saved = self.snapshot();
        let av = self.fresh_var(&format!("FA{}", sanitize_id(acc_var)), "SortVal{}");
        let ev = self.fresh_var(&format!("FE{}", sanitize_id(elem_var)), "SortVal{}");
        self.vars.insert(acc_var.to_owned(), av.clone());
        self.vars.insert(elem_var.to_owned(), ev.clone());
        if let Some(et) = elem_ty {
            self.locals.insert(elem_var.to_owned(), et);
        }
        if let Some(exp) = expected {
            self.locals.insert(acc_var.to_owned(), exp.clone());
        }
        let next_acc = self.lower_expr(body, expected);
        self.restore(saved);

        let mut cons_lhs = vec![format!("LblListCons{{}}({ev}, VarFTl:SortVal{{}})"), av];
        cons_lhs.extend(cap_vars.iter().cloned());
        let mut rec_args = vec!["VarFTl:SortVal{}".to_owned(), next_acc];
        rec_args.extend(cap_vars);
        let _ = writeln!(
            self.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), {sym}{{}}({}))) [priority{{}}(\"50\")]",
            cons_lhs.join(", "),
            rec_args.join(", ")
        );
        format!("{sym}{{}}({})", call_args.join(", "))
    }

    #[expect(clippy::too_many_arguments, reason = "temporal match AST fields")]
    fn lower_temporal_match(
        &mut self,
        trace: &Expr,
        s1: &str,
        mid: &str,
        s2: &str,
        clauses: &[QueryClause],
        then_br: &Expr,
        else_br: &Expr,
        expected: Option<&TypeExpr>,
    ) -> String {
        let t_ty = self.types.infer_expr(trace, &self.locals);
        let step_ty = match &t_ty {
            Some(TypeExpr::Trace(m)) => match m.as_ref() {
                TypeExpr::Named(mn, _) => Some(TypeExpr::Named(format!("{mn}__Step"), Vec::new())),
                other => Some(other.clone()),
            },
            _ => None,
        };
        let t_k = self.lower_expr(trace, None);
        let cap = self.captured_env();
        let cap_vars: Vec<String> = cap.iter().map(|(_, v, _)| v.clone()).collect();

        // Outer scan `LblTOuter(steps, cap...)` + inner scan `LblTInner(s1, mid_rev, rest, cap...)`
        let outer = self.fresh_sym("TOuter");
        let inner = self.fresh_sym("TInner");
        let chk = self.fresh_sym("TChk");
        let outer_sorts = repeat_sort("SortVal{}", 1 + cap.len());
        let inner_sorts = repeat_sort("SortVal{}", 3 + cap.len());
        let chk_sorts = repeat_sort("SortVal{}", 4 + cap.len());
        let _ = writeln!(self.extra_decls, "  symbol {outer}{{}}({outer_sorts}) : SortVal{{}} [function{{}}()]");
        let _ = writeln!(self.extra_decls, "  symbol {inner}{{}}({inner_sorts}) : SortVal{{}} [function{{}}()]");
        let _ = writeln!(self.extra_decls, "  symbol {chk}{{}}({chk_sorts}) : SortVal{{}} [function{{}}()]");

        let else_k = self.lower_expr(else_br, expected);
        // Outer nil -> else_k
        let mut o_nil = vec!["LblListNil{}()".to_owned()];
        o_nil.extend(cap_vars.iter().cloned());
        let _ = writeln!(
            self.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({outer}{{}}({}), {else_k})) [priority{{}}(\"40\")]",
            o_nil.join(", ")
        );
        // Outer cons(s1, rest) -> inner(s1, [], rest, cap...)
        let mut o_cons = vec!["LblListCons{}(VarTS1:SortVal{}, VarTRest:SortVal{})".to_owned()];
        o_cons.extend(cap_vars.iter().cloned());
        let mut o_call = vec![
            "VarTS1:SortVal{}".to_owned(),
            "LblListNil{}()".to_owned(),
            "VarTRest:SortVal{}".to_owned(),
        ];
        o_call.extend(cap_vars.iter().cloned());
        let _ = writeln!(
            self.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({outer}{{}}({}), {inner}{{}}({}))) [priority{{}}(\"50\")]",
            o_cons.join(", "),
            o_call.join(", ")
        );

        // Inner nil -> fallback to outer(mid ++ rest)? Wait: `mid` is built forward via `LblListPush`!
        // When `rest` is nil, recurse `outer(mid, cap...)`!
        let mut i_nil = vec![
            "VarTS1:SortVal{}".to_owned(),
            "VarTMid:SortVal{}".to_owned(),
            "LblListNil{}()".to_owned(),
        ];
        i_nil.extend(cap_vars.iter().cloned());
        let mut i_nil_rec = vec!["VarTMid:SortVal{}".to_owned()];
        i_nil_rec.extend(cap_vars.iter().cloned());
        let _ = writeln!(
            self.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({inner}{{}}({}), {outer}{{}}({}))) [priority{{}}(\"40\")]",
            i_nil.join(", "),
            i_nil_rec.join(", ")
        );

        // Evaluate `clauses` against `(s1, mid, s2)` -> `LblOptSome(then_br)` or `LblOptNone()`
        let saved = self.snapshot();
        let vs1 = self.fresh_var("TS1", "SortVal{}");
        let vmid = self.fresh_var("TMid", "SortVal{}");
        let vs2 = self.fresh_var("TS2", "SortVal{}");
        self.vars.insert(s1.to_owned(), vs1.clone());
        self.vars.insert(mid.to_owned(), vmid.clone());
        self.vars.insert(s2.to_owned(), vs2.clone());
        if let Some(ref st) = step_ty {
            self.locals.insert(s1.to_owned(), st.clone());
            self.locals.insert(s2.to_owned(), st.clone());
            self.locals
                .insert(mid.to_owned(), TypeExpr::List(Box::new(st.clone())));
        }
        let opt_res = self.lower_query_clauses_to_opt(clauses, then_br, expected);
        self.restore(saved);

        // Inner cons(s2, rest) -> chk(opt_res, s1, LblListPush(mid, s2), rest, cap...)
        let mut i_cons = vec![
            vs1.clone(),
            vmid.clone(),
            format!("LblListCons{{}}({vs2}, VarTRest2:SortVal{{}})"),
        ];
        i_cons.extend(cap_vars.iter().cloned());
        let mut chk_call = vec![
            opt_res,
            vs1,
            format!("LblListPush{{}}({vmid}, {vs2})"),
            "VarTRest2:SortVal{}".to_owned(),
        ];
        chk_call.extend(cap_vars.iter().cloned());
        let _ = writeln!(
            self.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({inner}{{}}({}), {chk}{{}}({}))) [priority{{}}(\"50\")]",
            i_cons.join(", "),
            chk_call.join(", ")
        );

        // chk(Some(v), ...) -> v; chk(None, s1, mid', rest, cap...) -> inner(s1, mid', rest, cap...)
        self.emit_temporal_chk_axioms(&chk, &inner, &cap_vars);

        let mut top_args = vec![t_k];
        top_args.extend(cap_vars);
        format!("{outer}{{}}({})", top_args.join(", "))
    }

    fn emit_temporal_chk_axioms(&mut self, chk: &str, inner: &str, cap_vars: &[String]) {
        let mut c_hit = vec![
            "LblOptSome{}(VarHit:SortVal{})".to_owned(),
            "VarCS1:SortVal{}".to_owned(),
            "VarCMid:SortVal{}".to_owned(),
            "VarCRest:SortVal{}".to_owned(),
        ];
        c_hit.extend(cap_vars.iter().cloned());
        let _ = writeln!(
            self.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({chk}{{}}({}), VarHit:SortVal{{}})) [priority{{}}(\"40\")]",
            c_hit.join(", ")
        );
        let mut c_miss = vec![
            "VarMiss:SortVal{}".to_owned(),
            "VarCS1:SortVal{}".to_owned(),
            "VarCMid:SortVal{}".to_owned(),
            "VarCRest:SortVal{}".to_owned(),
        ];
        c_miss.extend(cap_vars.iter().cloned());
        let mut c_rec = vec![
            "VarCS1:SortVal{}".to_owned(),
            "VarCMid:SortVal{}".to_owned(),
            "VarCRest:SortVal{}".to_owned(),
        ];
        c_rec.extend(cap_vars.iter().cloned());
        let _ = writeln!(
            self.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({chk}{{}}({}), {inner}{{}}({}))) [owise{{}}()]",
            c_miss.join(", "),
            c_rec.join(", ")
        );
    }

    fn lower_query_clauses_to_opt(
        &mut self,
        clauses: &[QueryClause],
        then_br: &Expr,
        expected: Option<&TypeExpr>,
    ) -> String {
        let Some((first, rest)) = clauses.split_first() else {
            return format!("LblOptSome{{}}({})", self.lower_expr(then_br, expected));
        };
        match first {
            QueryClause::Requires(cond, _) => {
                let c = self.lower_expr(cond, Some(&TypeExpr::Bool));
                self.lower_query_bool_guard("QReq", c, rest, then_br, expected)
            }
            QueryClause::RequiresForall { var, list_id, pred, .. } => {
                let c = self.lower_quantifier(true, var, list_id, pred);
                self.lower_query_bool_guard("QReqF", c, rest, then_br, expected)
            }
            QueryClause::Let(pat, expr, _) => {
                let vt = self.types.infer_expr(expr, &self.locals);
                let v_k = self.lower_expr(expr, None);
                let cap = self.captured_env();
                let cap_vars: Vec<String> = cap.iter().map(|(_, v, _)| v.clone()).collect();
                let sym = self.fresh_sym("QLet");
                let sorts = repeat_sort("SortVal{}", 1 + cap.len());
                let _ = writeln!(self.extra_decls, "  symbol {sym}{{}}({sorts}) : SortVal{{}} [function{{}}()]");

                let saved = self.snapshot();
                let mut seen = BTreeSet::new();
                let mut guards = Vec::new();
                let pat_k = self.lower_pat(pat, vt.as_ref(), &mut seen, &mut guards);
                if let Some(ref ty) = vt {
                    self.types.bind_pat_types(pat, ty, &mut self.locals);
                }
                let next_k = self.lower_query_clauses_to_opt(rest, then_br, expected);
                self.restore(saved);

                let mut hit_lhs = vec![pat_k];
                hit_lhs.extend(cap_vars.iter().cloned());
                let ante = join_bool_guards(&guards);
                let _ = writeln!(
                    self.extra_axioms,
                    "  axiom{{R}} \\implies{{R}}({ante}, \\equals{{SortVal{{}}, R}}({sym}{{}}({}), {next_k})) [priority{{}}(\"40\")]",
                    hit_lhs.join(", ")
                );
                let mut miss_lhs = vec!["VarMiss:SortVal{}".to_owned()];
                miss_lhs.extend(cap_vars.iter().cloned());
                let _ = writeln!(
                    self.extra_axioms,
                    "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), LblOptNone{{}}())) [owise{{}}()]",
                    miss_lhs.join(", ")
                );
                let mut call = vec![v_k];
                call.extend(cap_vars);
                format!("{sym}{{}}({})", call.join(", "))
            }
        }
    }

    fn lower_query_bool_guard(
        &mut self,
        prefix: &str,
        cond_k: String,
        rest: &[QueryClause],
        then_br: &Expr,
        expected: Option<&TypeExpr>,
    ) -> String {
        let cap = self.captured_env();
        let cap_vars: Vec<String> = cap.iter().map(|(_, v, _)| v.clone()).collect();
        let sym = self.fresh_sym(prefix);
        let sorts = repeat_sort("SortVal{}", 1 + cap.len());
        let _ = writeln!(self.extra_decls, "  symbol {sym}{{}}({sorts}) : SortVal{{}} [function{{}}()]");
        let next_k = self.lower_query_clauses_to_opt(rest, then_br, expected);
        let mut t_lhs = vec!["LblValBool{}(\\dv{SortBool{}}(\"true\"))".to_owned()];
        t_lhs.extend(cap_vars.iter().cloned());
        let _ = writeln!(
            self.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), {next_k})) [priority{{}}(\"40\")]",
            t_lhs.join(", ")
        );
        let mut f_lhs = vec!["VarF:SortVal{}".to_owned()];
        f_lhs.extend(cap_vars.iter().cloned());
        let _ = writeln!(
            self.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), LblOptNone{{}}())) [owise{{}}()]",
            f_lhs.join(", ")
        );
        let mut call = vec![cond_k];
        call.extend(cap_vars);
        format!("{sym}{{}}({})", call.join(", "))
    }

    fn lower_machine_init(
        &mut self,
        machine: &str,
        fields: &[(String, Expr)],
        hook_binds: &[HookBind],
    ) -> String {
        let m_id = sanitize_id(machine);
        let tapes_k = self.lower_init_tapes(machine, fields);
        let st_k = self.init_state_kore(machine);
        let _ = hook_binds;
        format!(
            "LblListCons{{}}(LblStepVal{{}}(\\dv{{SortString{{}}}}(\"{machine}\"), {tapes_k}, {st_k}, LblOptNone{{}}()), LblListNil{{}}())"
        )
        .replace("LblTapes__", &format!("LblTapes{m_id}"))
    }

    fn lower_machine_run(
        &mut self,
        machine: &str,
        fields: &[(String, Expr)],
        handle_arms: &[HandleArm],
        hook_binds: &[HookBind],
    ) -> String {
        let m_id = sanitize_id(machine);
        let tapes_k = self.lower_init_tapes(machine, fields);
        let st_k = self.init_state_kore(machine);
        let mut hooks_k = "VarKayoHooks:SortVal{}".to_owned();
        for hb in hook_binds {
            let a = self.lower_hook_args_list(&hb.args);
            let r = self.lower_expr(&hb.result, None);
            hooks_k = format!(
                "LblHookBind{{}}(\\dv{{SortString{{}}}}(\"{}\"), \\dv{{SortString{{}}}}(\"{}\"), {a}, {r}, {hooks_k})",
                hb.hook, hb.op
            );
        }
        let init_trace = format!(
            "LblListCons{{}}(LblStepVal{{}}(\\dv{{SortString{{}}}}(\"{machine}\"), {tapes_k}, {st_k}, LblOptNone{{}}()), LblListNil{{}}())"
        );
        if handle_arms.is_empty() {
            return format!(
                "LblRun{m_id}{{}}({tapes_k}, {st_k}, {init_trace}, \\dv{{SortInt{{}}}}(\"200000\"), {hooks_k})"
            );
        }
        // Emit a specialized handler dispatcher + run loop for `handle { ... }`!
        let hsym = self.fresh_sym(&format!("Handle{m_id}"));
        let rsym = self.fresh_sym(&format!("RunH{m_id}"));
        let step_sym = format!("LblStep{m_id}");
        let _ = writeln!(
            self.extra_decls,
            "  symbol {hsym}{{}}(SortVal{{}}, SortVal{{}}, SortVal{{}}) : SortVal{{}} [function{{}}()]"
        );
        let _ = writeln!(
            self.extra_decls,
            "  symbol {rsym}{{}}(SortVal{{}}, SortVal{{}}, SortVal{{}}, SortInt{{}}, SortVal{{}}) : SortVal{{}} [function{{}}()]"
        );
        let step_chk = self.fresh_sym(&format!("RunHChk{m_id}"));
        let h_chk = self.fresh_sym(&format!("RunHHChk{m_id}"));
        let _ = writeln!(
            self.extra_decls,
            "  symbol {step_chk}{{}}(SortVal{{}}, SortVal{{}}, SortVal{{}}, SortVal{{}}, SortInt{{}}, SortVal{{}}) : SortVal{{}} [function{{}}()]"
        );
        let _ = writeln!(
            self.extra_decls,
            "  symbol {h_chk}{{}}(SortVal{{}}, SortVal{{}}, SortInt{{}}, SortVal{{}}) : SortVal{{}} [function{{}}()]"
        );

        for (i, arm) in handle_arms.iter().enumerate() {
            let saved = self.snapshot();
            let mut seen = BTreeSet::new();
            let mut guards = Vec::new();
            let sp = crate::lang::backend::native::expr::state_pat_to_pat(machine, &arm.state_pat);
            let st_pat_k = self.lower_pat(&sp, None, &mut seen, &mut guards);
            let arg_k = self.lower_expr(&arm.arg, None);
            self.restore(saved);
            let in_sym = format!("LblInput{m_id}R{}", sanitize_id(&arm.rule_name));
            let ante = join_bool_guards(&guards);
            let _ = writeln!(
                self.extra_axioms,
                "  axiom{{R}} \\implies{{R}}({ante}, \\equals{{SortVal{{}}, R}}({hsym}{{}}(VarHT:SortVal{{}}, {st_pat_k}, VarKayoHooks:SortVal{{}}), {in_sym}{{}}(VarHT:SortVal{{}}, {st_pat_k}, {arg_k}, VarKayoHooks:SortVal{{}}))) [priority{{}}(\"{}\")]",
                40 + i
            );
        }
        let _ = writeln!(
            self.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({hsym}{{}}(VarHT:SortVal{{}}, VarHS:SortVal{{}}, VarKayoHooks:SortVal{{}}), LblStepStuck{{}}())) [owise{{}}()]"
        );
        // Loop axioms
        let _ = writeln!(
            self.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({rsym}{{}}(VarT:SortVal{{}}, VarS:SortVal{{}}, VarTr:SortVal{{}}, \\dv{{SortInt{{}}}}(\"0\"), VarH:SortVal{{}}), VarTr:SortVal{{}})) [priority{{}}(\"40\")]"
        );
        let _ = writeln!(
            self.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({rsym}{{}}(VarT:SortVal{{}}, VarS:SortVal{{}}, VarTr:SortVal{{}}, VarFuel:SortInt{{}}, VarH:SortVal{{}}), {step_chk}{{}}({step_sym}{{}}(VarT:SortVal{{}}, VarS:SortVal{{}}, VarH:SortVal{{}}), VarT:SortVal{{}}, VarS:SortVal{{}}, VarTr:SortVal{{}}, VarFuel:SortInt{{}}, VarH:SortVal{{}}))) [priority{{}}(\"50\")]"
        );
        let _ = writeln!(
            self.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({step_chk}{{}}(LblRefused{{}}(VarC:SortString{{}}), VarT:SortVal{{}}, VarS:SortVal{{}}, VarTr:SortVal{{}}, VarFuel:SortInt{{}}, VarH:SortVal{{}}), LblRefused{{}}(VarC:SortString{{}}))) [priority{{}}(\"10\")]"
        );
        let _ = writeln!(
            self.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({step_chk}{{}}(LblStepOk{{}}(VarNT:SortVal{{}}, VarNS:SortVal{{}}, VarEv:SortVal{{}}), VarT:SortVal{{}}, VarS:SortVal{{}}, VarTr:SortVal{{}}, VarFuel:SortInt{{}}, VarH:SortVal{{}}), {rsym}{{}}(VarNT:SortVal{{}}, VarNS:SortVal{{}}, LblListPush{{}}(VarTr:SortVal{{}}, LblStepVal{{}}(\\dv{{SortString{{}}}}(\"{machine}\"), VarNT:SortVal{{}}, VarNS:SortVal{{}}, VarEv:SortVal{{}})), LblIntSub{{}}(VarFuel:SortInt{{}}, \\dv{{SortInt{{}}}}(\"1\")), VarH:SortVal{{}}))) [priority{{}}(\"40\")]"
        );
        let _ = writeln!(
            self.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({step_chk}{{}}(LblStepStuck{{}}(), VarT:SortVal{{}}, VarS:SortVal{{}}, VarTr:SortVal{{}}, VarFuel:SortInt{{}}, VarH:SortVal{{}}), {h_chk}{{}}({hsym}{{}}(VarT:SortVal{{}}, VarS:SortVal{{}}, VarH:SortVal{{}}), VarTr:SortVal{{}}, VarFuel:SortInt{{}}, VarH:SortVal{{}}))) [priority{{}}(\"45\")]"
        );
        let _ = writeln!(
            self.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({h_chk}{{}}(LblRefused{{}}(VarC:SortString{{}}), VarTr:SortVal{{}}, VarFuel:SortInt{{}}, VarH:SortVal{{}}), LblRefused{{}}(VarC:SortString{{}}))) [priority{{}}(\"10\")]"
        );
        let _ = writeln!(
            self.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({h_chk}{{}}(LblStepOk{{}}(VarNT:SortVal{{}}, VarNS:SortVal{{}}, VarEv:SortVal{{}}), VarTr:SortVal{{}}, VarFuel:SortInt{{}}, VarH:SortVal{{}}), {rsym}{{}}(VarNT:SortVal{{}}, VarNS:SortVal{{}}, LblListPush{{}}(VarTr:SortVal{{}}, LblStepVal{{}}(\\dv{{SortString{{}}}}(\"{machine}\"), VarNT:SortVal{{}}, VarNS:SortVal{{}}, VarEv:SortVal{{}})), LblIntSub{{}}(VarFuel:SortInt{{}}, \\dv{{SortInt{{}}}}(\"1\")), VarH:SortVal{{}}))) [priority{{}}(\"40\")]"
        );
        let _ = writeln!(
            self.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({h_chk}{{}}(LblStepStuck{{}}(), VarTr:SortVal{{}}, VarFuel:SortInt{{}}, VarH:SortVal{{}}), VarTr:SortVal{{}})) [priority{{}}(\"45\")]"
        );

        format!("{rsym}{{}}({tapes_k}, {st_k}, {init_trace}, \\dv{{SortInt{{}}}}(\"200000\"), {hooks_k})")
    }

    fn lower_method_call(&mut self, base: &Expr, method: &str, args: &[Expr]) -> String {
        let bt = self.types.infer_expr(base, &self.locals);
        let b_k = self.lower_expr(base, None);
        let mname = match &bt {
            Some(TypeExpr::Trace(inner)) => match inner.as_ref() {
                TypeExpr::Named(mn, _) => mn.clone(),
                _ => String::new(),
            },
            _ => String::new(),
        };
        let m_id = sanitize_id(&mname);
        if method == "resume" && args.is_empty() {
            return format!("LblResume{m_id}{{}}({b_k}, VarKayoHooks:SortVal{{}})");
        }
        let mut call_args = vec![b_k];
        for a in args {
            call_args.push(self.lower_expr(a, None));
        }
        call_args.push("VarKayoHooks:SortVal{}".to_owned());
        format!(
            "LblTraceInput{m_id}R{}{{}}({})",
            sanitize_id(method),
            call_args.join(", ")
        )
    }

    fn lower_init_tapes(&mut self, machine: &str, fields: &[(String, Expr)]) -> String {
        let Some(m) = self.core.machines.iter().find(|m| m.name == machine).cloned() else {
            return format!("LblTapes{}{{}}()", sanitize_id(machine));
        };
        let mut args = Vec::with_capacity(m.tapes.len());
        for t in &m.tapes {
            if let Some((_, e)) = fields.iter().find(|(k, _)| k == &t.name) {
                args.push(self.lower_expr(e, Some(&t.ty)));
            } else {
                args.push(default_kore_val(&t.ty));
            }
        }
        format!("LblTapes{}{{}}({})", sanitize_id(&m.name), args.join(", "))
    }

    fn init_state_kore(&self, machine: &str) -> String {
        self.core
            .machines
            .iter()
            .find(|m| m.name == machine)
            .and_then(|m| m.states.first())
            .map_or_else(
                || "LblValUnit{}()".to_owned(),
                |first| format!("LblState{}V{}{{}}()", sanitize_id(machine), sanitize_id(&first.name)),
            )
    }

    /// Pack zero or more hook call arguments into a canonical KORE list term.
    pub fn lower_hook_args_list(&mut self, args: &[Expr]) -> String {
        let mut acc = "LblListNil{}()".to_owned();
        for a in args.iter().rev() {
            let v = self.lower_expr(a, None);
            acc = format!("LblListCons{{}}({v}, {acc})");
        }
        acc
    }

    fn pick_bounds(
        &self,
        lhs: &Expr,
        rhs: &Expr,
        expected: Option<&TypeExpr>,
    ) -> (&'static str, &'static str) {
        if let Some(t) = expected {
            let w = IntWidth::from_type(t);
            if w != IntWidth::Int {
                let (lo, hi, _) = width_bounds_and_mod(w);
                return (lo, hi);
            }
        }
        for t in [
            self.types.infer_expr(lhs, &self.locals),
            self.types.infer_expr(rhs, &self.locals),
        ]
        .into_iter()
        .flatten()
        {
            let w = IntWidth::from_type(&t);
            if w != IntWidth::Int {
                let (lo, hi, _) = width_bounds_and_mod(w);
                return (lo, hi);
            }
        }
        // Unbounded `Int` sentinel: `lo > hi` (`0, -1`) disables bounds check in `LblCheckBounds`!
        ("0", "-1")
    }

    fn pick_shift_width(
        &self,
        lhs: &Expr,
        expected: Option<&TypeExpr>,
    ) -> Option<(u32, &'static str)> {
        let w = expected
            .map(IntWidth::from_type)
            .filter(|w| *w != IntWidth::Int)
            .or_else(|| {
                self.types
                    .infer_expr(lhs, &self.locals)
                    .map(|t| IntWidth::from_type(&t))
                    .filter(|w| *w != IntWidth::Int)
            })?;
        let bits = w.bit_width()?;
        let (_, _, modu) = width_bounds_and_mod(w);
        Some((bits, modu))
    }
}

const U256_MAX: &str =
    "115792089237316195423570985008687907853269984665640564039457584007913129639935";
const U256_MOD: &str =
    "115792089237316195423570985008687907853269984665640564039457584007913129639936";

fn width_bounds_and_mod(w: IntWidth) -> (&'static str, &'static str, &'static str) {
    match w {
        IntWidth::U8 => ("0", "255", "256"),
        IntWidth::U16 => ("0", "65535", "65536"),
        IntWidth::U32 => ("0", "4294967295", "4294967296"),
        IntWidth::U64 => ("0", "18446744073709551615", "18446744073709551616"),
        IntWidth::I64 => (
            "-9223372036854775808",
            "9223372036854775807",
            "18446744073709551616",
        ),
        IntWidth::U256 => ("0", U256_MAX, U256_MOD),
        IntWidth::Int => ("0", "-1", "1"),
    }
}

fn default_kore_val(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Bool => "LblValBool{}(\\dv{SortBool{}}(\"false\"))".to_owned(),
        TypeExpr::U8
        | TypeExpr::U16
        | TypeExpr::U32
        | TypeExpr::U64
        | TypeExpr::I64
        | TypeExpr::U256
        | TypeExpr::Int => "LblValInt{}(\\dv{SortInt{}}(\"0\"))".to_owned(),
        TypeExpr::Str => "LblValStr{}(\\dv{SortString{}}(\"\"))".to_owned(),
        TypeExpr::Bytes => "LblBytes{}(LblListNil{}())".to_owned(),
        TypeExpr::List(_) | TypeExpr::Trace(_) => "LblListNil{}()".to_owned(),
        TypeExpr::Option(_) => "LblOptNone{}()".to_owned(),
        TypeExpr::Map(_, _) => "LblMapEmpty{}()".to_owned(),
        TypeExpr::Set(_) => "LblSetEmpty{}()".to_owned(),
        _ => "LblValUnit{}()".to_owned(),
    }
}

fn flatten_or_pat(pat: &Pat) -> Vec<Pat> {
    match pat {
        Pat::Or(a, b, _) => {
            let mut v = flatten_or_pat(a);
            v.extend(flatten_or_pat(b));
            v
        }
        other => vec![other.clone()],
    }
}

/// Join zero or more `SortBool{}` guard expressions into a KORE `\implies{R}` antecedent.
#[must_use]
pub fn join_bool_guards(guards: &[String]) -> String {
    if guards.is_empty() {
        return "\\top{R}()".to_owned();
    }
    let mut combined = guards[0].clone();
    for g in &guards[1..] {
        combined = format!("LblBoolAnd{{}}({combined}, {g})");
    }
    format!("\\equals{{SortBool{{}}, R}}({combined}, \\dv{{SortBool{{}}}}(\"true\"))")
}
