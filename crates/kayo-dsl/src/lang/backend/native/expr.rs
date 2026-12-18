#![forbid(unsafe_code)]
//! Compositional expression and labeled-block pattern compiler for `NativeLayer` (`A3`).

use crate::lang::ast::{
    BinOp, BitField, Expr, FieldPat, HandleArm, HookBind, Pat, QueryClause, TypeExpr, UnOp,
};
use crate::lang::backend::native::types::{TypeCtx, rust_ident, rust_int_lit, rust_type, width_ns_type};
use crate::lang::check::state_pat_name;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// How `?` behaves in the current compilation scope.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TryMode {
    /// Inside a non-Option/non-Result function or `test` block.
    None,
    /// Inside a `fn` returning `Option<T>`: `None` early-returns `Ok(None)`.
    OptionFn,
    /// Inside a `fn` returning `Result<T, E>`: `Err(e)` early-returns `Ok(Err(e))`.
    ResultFn,
    /// Inside a machine rule `where` block: `None` breaks out of the rule label.
    RuleWhere(usize),
}

/// Mutable state threaded through expression & pattern lowering.
pub struct EmitCtx<'a> {
    /// Program type lookup table.
    pub types: &'a TypeCtx,
    /// Current local variable types.
    pub locals: BTreeMap<String, TypeExpr>,
    /// Current `?` propagation mode.
    pub try_mode: TryMode,
    /// If compiling inside a recursive function with `#[decreases]`, its `(fn_name, measure_var)`.
    pub self_decreases: Option<(String, String)>,
    /// Current machine hook context variable name (when inside a machine rule).
    pub hook_ctx_var: Option<String>,
    /// Fresh identifier counter.
    pub next_id: usize,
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
            hook_ctx_var: None,
            next_id: 0,
        }
    }

    /// Generate a fresh hygiene identifier with `prefix`.
    pub fn fresh(&mut self, prefix: &str) -> String {
        let id = self.next_id;
        self.next_id += 1;
        format!("__{prefix}_{id}")
    }

    /// Emit a Rust expression evaluating `expr` with optional expected type `expected`.
    pub fn emit_expr(&mut self, expr: &Expr, expected: Option<&TypeExpr>) -> String {
        match expr {
            Expr::Int(n, _) => rust_int_lit(*n, expected),
            Expr::BigInt(u, _) => format!(
                "KayoU256([{}u64, {}u64, {}u64, {}u64])",
                u.0[0], u.0[1], u.0[2], u.0[3]
            ),
            Expr::Bool(b, _) => b.to_string(),
            Expr::Str(s, _) => format!("String::from({s:?})"),
            Expr::Var(x, _) => self.emit_var(x),
            Expr::Some(e, _) => {
                let inner = match expected {
                    Some(TypeExpr::Option(t)) => Some(t.as_ref()),
                    _ => None,
                };
                format!("Some({})", self.emit_expr(e, inner))
            }
            Expr::None(_) => match expected {
                Some(TypeExpr::Option(t)) => format!("None::<{}>", rust_type(t)),
                _ => "None".to_owned(),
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
            Expr::Binary { op, lhs, rhs, .. } => self
                .emit_mixed_int(*op, lhs, rhs, expected)
                .unwrap_or_else(|| self.emit_binary(*op, lhs, rhs, expected)),
            Expr::Field { base, field, .. } => self.emit_field(base, field),
            Expr::Try(e, _) => self.emit_try(e),
            Expr::Let { pat, ty, value, body, .. } => {
                self.emit_let(pat, ty.as_deref(), value, body, expected)
            }
            Expr::If { cond, then_br, else_br, .. } => {
                self.emit_if(cond, then_br, else_br, expected)
            }
            Expr::Match { scrutinee, arms, .. } => self.emit_match(scrutinee, arms, expected),
            Expr::IsPat { expr, pat, .. } => self.emit_is_pat(expr, pat),
            Expr::Assert { cond, rest, .. } => self.emit_assert(cond, rest.as_deref(), expected),
            Expr::StructLit { name, base, fields, .. } => {
                self.emit_struct_lit(name, base.as_deref(), fields)
            }
            Expr::CtorStruct { enum_name, variant, fields, .. } => {
                self.emit_ctor_struct(enum_name, variant, fields)
            }
            Expr::QualCall { ns, op, args, .. } => {
                self.emit_qual_call(ns, op, args.as_deref(), expected)
            }
            Expr::Call { callee, args, .. } => self.emit_call(callee, args),
            Expr::Forall { var, list_id, pred, .. } => self.emit_quantifier(true, var, list_id, pred),
            Expr::Exists { var, list_id, pred, .. } => {
                self.emit_quantifier(false, var, list_id, pred)
            }
            Expr::ListFold { list, init, acc_var, elem_var, body, .. } => {
                self.emit_list_fold(list, init, acc_var, elem_var, body, expected)
            }
            Expr::TemporalMatch { trace, s1, mid, s2, clauses, then_br, else_br, .. } => {
                self.emit_temporal_match(trace, s1, mid, s2, clauses, then_br, else_br, expected)
            }
            Expr::MachineInit { machine, fields, hook_binds, .. } => {
                self.emit_machine_init(machine, fields, hook_binds)
            }
            Expr::MachineRun { machine, fields, handle_arms, hook_binds, .. } => {
                self.emit_machine_run(machine, fields, handle_arms, hook_binds)
            }
            Expr::MethodCall { base, method, args, .. } => {
                self.emit_method_call(base, method, args)
            }
            Expr::Discard(inner, _) => self.emit_expr(inner, expected),
            Expr::Unit(_) | Expr::Lambda { .. } | Expr::HandleEffect { .. } => "()".to_owned(),
        }
    }

    fn emit_var(&self, name: &str) -> String {
        let _ = self;
        format!("({}).clone()", rust_ident(name))
    }

    fn emit_if(
        &mut self,
        cond: &Expr,
        then_br: &Expr,
        else_br: &Expr,
        expected: Option<&TypeExpr>,
    ) -> String {
        let br_ty = expected
            .cloned()
            .or_else(|| {
                self.types
                    .infer_expr(then_br, &self.locals)
                    .filter(|t| *t != TypeExpr::Int)
            })
            .or_else(|| {
                self.types
                    .infer_expr(else_br, &self.locals)
                    .filter(|t| *t != TypeExpr::Int)
            });
        let eff = br_ty.as_ref().or(expected);
        let c = self.emit_expr(cond, Some(&TypeExpr::Bool));
        let t = self.emit_expr(then_br, eff);
        let e = self.emit_expr(else_br, eff);
        format!("if {c} {{ {t} }} else {{ {e} }}")
    }

    fn emit_list(&mut self, es: &[Expr], expected: Option<&TypeExpr>) -> String {
        let inferred_et = match expected {
            Some(TypeExpr::List(t)) => Some(t.as_ref().clone()),
            _ => es
                .iter()
                .find_map(|e| self.types.infer_expr(e, &self.locals).filter(|t| *t != TypeExpr::Int)),
        };
        let elem_ty = inferred_et.as_ref();
        if es.is_empty() {
            return match elem_ty {
                Some(t) => format!("Vec::<{}>::new()", rust_type(t)),
                None => "Vec::new()".to_owned(),
            };
        }
        let items: Vec<String> = es.iter().map(|e| self.emit_expr(e, elem_ty)).collect();
        format!("vec![{}]", items.join(", "))
    }

    fn emit_list_cons(
        &mut self,
        head: &Expr,
        tail: &Expr,
        expected: Option<&TypeExpr>,
    ) -> String {
        let inferred_elem = match expected {
            Some(TypeExpr::List(t)) => Some(t.as_ref().clone()),
            _ => self
                .types
                .infer_expr(tail, &self.locals)
                .and_then(|t| match t {
                    TypeExpr::List(inner) => Some(*inner),
                    _ => None,
                }),
        };
        let h = self.emit_expr(head, inferred_elem.as_ref());
        let t = self.emit_expr(tail, expected);
        let v = self.fresh("cons");
        format!("{{ let mut {v} = {t}; {v}.insert(0, {h}); {v} }}")
    }

    fn emit_unary(&mut self, op: UnOp, expr: &Expr, expected: Option<&TypeExpr>) -> String {
        match op {
            UnOp::Not => format!("(!({}))", self.emit_expr(expr, Some(&TypeExpr::Bool))),
            UnOp::Neg => {
                let ty = self.pick_concrete_int(expr, expr, expected);
                let e = self.emit_expr(expr, ty.as_ref());
                format!("__kayo_neg({e})?")
            }
        }
    }

    fn emit_binary(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        expected: Option<&TypeExpr>,
    ) -> String {
        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul => {
                let ty = self.pick_concrete_int(lhs, rhs, expected);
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
                let ty = self.pick_concrete_int(lhs, rhs, expected);
                let l = self.emit_expr(lhs, ty.as_ref());
                let r = self.emit_expr(rhs, ty.as_ref());
                if op == BinOp::Div {
                    format!("__kayo_div({l}, {r})?")
                } else {
                    format!("__kayo_rem({l}, {r})?")
                }
            }
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                let ty = self.pick_concrete_int(lhs, rhs, expected);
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
                let ty = self.pick_concrete_int(lhs, lhs, expected);
                let l = self.emit_expr(lhs, ty.as_ref());
                let r_ty = self.types.infer_expr(rhs, &self.locals);
                let r_exp = match r_ty {
                    Some(t) if is_int_type(&t) => Some(t),
                    _ => Some(TypeExpr::U32),
                };
                let mut r = self.emit_expr(rhs, r_exp.as_ref());
                if r_exp == Some(TypeExpr::Int) {
                    r = format!("{{ let __kayo_sh: i128 = {r}; __kayo_sh }}");
                }
                let fname = if op == BinOp::Shl {
                    "__kayo_shl"
                } else {
                    "__kayo_shr"
                };
                format!("{fname}({l}, {r})")
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                if matches!(op, BinOp::Eq | BinOp::Ne)
                    && let Some(eq) = self.emit_u256_int_eq(lhs, rhs)
                {
                    return if op == BinOp::Eq {
                        eq
                    } else {
                        format!("(!{eq})")
                    };
                }
                let widen = self.computed_int_vs_fixed(lhs, rhs);
                let ty = if widen { Some(TypeExpr::Int) } else { self.pick_cmp_type(lhs, rhs) };
                let mut l = self.emit_expr(lhs, ty.as_ref());
                let mut r = self.emit_expr(rhs, ty.as_ref());
                if widen {
                    l = format!("i128::from({l})");
                    r = format!("i128::from({r})");
                }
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

    fn emit_concat(&mut self, lhs: &Expr, rhs: &Expr, expected: Option<&TypeExpr>) -> String {
        let lt = self.types.infer_expr(lhs, &self.locals);
        let rt = self.types.infer_expr(rhs, &self.locals);
        if matches!(lt, Some(TypeExpr::List(_)))
            || matches!(rt, Some(TypeExpr::List(_)))
            || matches!(expected, Some(TypeExpr::List(_)))
        {
            let l = self.emit_expr(lhs, expected);
            let r = self.emit_expr(rhs, expected);
            format!("__kayo_list_concat({l}, {r})")
        } else if matches!(lt, Some(TypeExpr::Bytes))
            || matches!(rt, Some(TypeExpr::Bytes))
            || matches!(expected, Some(TypeExpr::Bytes))
        {
            let l = self.emit_expr(lhs, Some(&TypeExpr::Bytes));
            let r = self.emit_expr(rhs, Some(&TypeExpr::Bytes));
            format!("__kayo_bytes_concat({l}, {r})")
        } else {
            let l = self.emit_expr(lhs, Some(&TypeExpr::Str));
            let r = self.emit_expr(rhs, Some(&TypeExpr::Str));
            format!("__kayo_str_concat({l}, {r})")
        }
    }

    fn emit_mixed_int(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        expected: Option<&TypeExpr>,
    ) -> Option<String> {
        if matches!(
            op,
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem
        ) && let Some(ty) = self.mixed_width(lhs, rhs)
        {
            let op = match op {
                BinOp::Add => "__kayo_add",
                BinOp::Sub => "__kayo_sub",
                BinOp::Mul => "__kayo_mul",
                BinOp::Div => "__kayo_div",
                BinOp::Rem => "__kayo_rem",
                _ => unreachable!(),
            };
            let l = self.emit_expr(lhs, self.types.infer_expr(lhs, &self.locals).as_ref());
            let r = self.emit_expr(rhs, self.types.infer_expr(rhs, &self.locals).as_ref());
            let width = rust_type(&ty);
            let result = rust_type(
                expected
                    .filter(|t| is_int_type(t) && **t != TypeExpr::U256)
                    .unwrap_or(&ty),
            );
            return Some(format!(
                r#"{{ let value = {op}(({l}) as i128, ({r}) as i128)?; {width}::try_from(value).map_err(|_| if value < 0 {{ "int-underflow" }} else {{ "int-overflow" }})? as {result} }}"#
            ));
        }
        None
    }

    fn mixed_width(&self, lhs: &Expr, rhs: &Expr) -> Option<TypeExpr> {
        match (
            self.types.infer_expr(lhs, &self.locals)?,
            self.types.infer_expr(rhs, &self.locals)?,
        ) {
            (TypeExpr::Int, t) | (t, TypeExpr::Int)
                if matches!(
                    t,
                    TypeExpr::U8 | TypeExpr::U16 | TypeExpr::U32 | TypeExpr::U64 | TypeExpr::I64
                ) =>
            {
                Some(t)
            }
            _ => None,
        }
    }

    fn pick_concrete_int(
        &self,
        lhs: &Expr,
        rhs: &Expr,
        expected: Option<&TypeExpr>,
    ) -> Option<TypeExpr> {
        if let Some(e) = expected
            && is_int_type(e)
            && *e != TypeExpr::Int
        {
            return Some(e.clone());
        }
        for cand in [
            self.types.infer_expr(lhs, &self.locals),
            self.types.infer_expr(rhs, &self.locals),
        ] {
            if let Some(t) = cand
                && is_int_type(&t)
                && t != TypeExpr::Int
            {
                return Some(t);
            }
        }
        None
    }

    /// `U256 == Int` for a computed `Int`: a negative `Int` never equals a `U256`.
    fn emit_u256_int_eq(&mut self, lhs: &Expr, rhs: &Expr) -> Option<String> {
        let lt = self.types.infer_expr(lhs, &self.locals);
        let rt = self.types.infer_expr(rhs, &self.locals);
        let computed = |e: &Expr| !matches!(e, Expr::Int(..) | Expr::BigInt(..));
        let (u, i) = match (lt, rt) {
            (Some(TypeExpr::U256), Some(TypeExpr::Int)) if computed(rhs) => (lhs, rhs),
            (Some(TypeExpr::Int), Some(TypeExpr::U256)) if computed(lhs) => (rhs, lhs),
            _ => return None,
        };
        let u = self.emit_expr(u, Some(&TypeExpr::U256));
        let i = self.emit_expr(i, Some(&TypeExpr::Int));
        Some(format!(
            "({{ let __kayo_i: i128 = {i}; __kayo_i >= 0 && ({u}) == KayoU256::from_i128(__kayo_i) }})"
        ))
    }

    /// A computed `Int` compared with a fixed-width integer compares numerically in `i128`.
    fn computed_int_vs_fixed(&self, lhs: &Expr, rhs: &Expr) -> bool {
        let fixed = |t: &Option<TypeExpr>| {
            matches!(
                t,
                Some(TypeExpr::U8 | TypeExpr::U16 | TypeExpr::U32 | TypeExpr::U64 | TypeExpr::I64)
            )
        };
        let computed = |e: &Expr| !matches!(e, Expr::Int(..) | Expr::BigInt(..));
        let lt = self.types.infer_expr(lhs, &self.locals);
        let rt = self.types.infer_expr(rhs, &self.locals);
        (lt == Some(TypeExpr::Int) && computed(lhs) && fixed(&rt))
            || (rt == Some(TypeExpr::Int) && computed(rhs) && fixed(&lt))
    }

    fn pick_cmp_type(&self, lhs: &Expr, rhs: &Expr) -> Option<TypeExpr> {
        let lt = self.types.infer_expr(lhs, &self.locals);
        let rt = self.types.infer_expr(rhs, &self.locals);
        match (lt, rt) {
            (Some(TypeExpr::Int), Some(r)) => Some(r),
            (Some(l), _) => Some(l),
            (None, r) => r,
        }
    }

    fn emit_field(&mut self, base: &Expr, field: &str) -> String {
        let bt = self.types.infer_expr(base, &self.locals);
        let b = self.emit_expr(base, None);
        if matches!(field, "0" | "1") {
            return format!("({b}).{field}.clone()");
        }
        if matches!(bt, Some(TypeExpr::Trace(_))) {
            return match field {
                "last" => format!("({b}).last_step()?.clone()"),
                "first" => format!("({b}).first_step()?.clone()"),
                _ => format!("({b}).{}.clone()", rust_ident(field)),
            };
        }
        if matches!(bt, Some(TypeExpr::List(_))) {
            return match field {
                "last" => format!("({b}).last().cloned().ok_or(\"missing-field\")?"),
                "first" => format!("({b}).first().cloned().ok_or(\"missing-field\")?"),
                _ => format!("({b}).{}.clone()", rust_ident(field)),
            };
        }
        format!("({b}).{}.clone()", rust_ident(field))
    }

    fn emit_try(&mut self, e: &Expr) -> String {
        let inner = self.emit_expr(e, None);
        match self.try_mode {
            TryMode::OptionFn => format!("match ({inner}) {{ Some(__v) => __v, None => return Ok(None) }}"),
            TryMode::ResultFn => {
                format!("match ({inner}) {{ Ok(__v) => __v, Err(__e) => return Ok(Err(__e)) }}")
            }
            TryMode::RuleWhere(lbl) => {
                format!("match ({inner}) {{ Some(__v) => __v, None => break '__rule_{lbl} }}")
            }
            TryMode::None => {
                format!("match ({inner}) {{ Some(__v) => __v, None => return Err(\"try-none\") }}")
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
    ) -> String {
        let vt = ann_ty
            .cloned()
            .or_else(|| self.types.infer_expr(value, &self.locals));
        let v_expr = self.emit_expr(value, ann_ty);
        let v_var = self.fresh("letv");
        let saved_locals = self.locals.clone();
        if let Some(ref ty) = vt {
            self.types.bind_pat_types(pat, ty, &mut self.locals);
        }
        let mut pat_code = String::new();
        let mut bound = BTreeSet::new();
        self.emit_pat_check(
            &mut pat_code,
            &v_var,
            pat,
            vt.as_ref(),
            &mut bound,
            "return Err(\"let-pattern-mismatch\")",
        );
        let b_expr = self.emit_expr(body, expected);
        self.locals = saved_locals;
        if let Some(t) = ann_ty {
            format!("{{ let {v_var}: {} = {v_expr}; {pat_code} {b_expr} }}", rust_type(t))
        } else {
            format!("{{ let {v_var} = {v_expr}; {pat_code} {b_expr} }}")
        }
    }

    fn emit_match(
        &mut self,
        scrutinee: &Expr,
        arms: &[(Pat, Expr)],
        expected: Option<&TypeExpr>,
    ) -> String {
        let st = self.types.infer_expr(scrutinee, &self.locals);
        let arm_ty = expected.cloned().or_else(|| {
            arms.iter().find_map(|(pat, body)| {
                let mut l2 = self.locals.clone();
                if let Some(ref ty) = st {
                    self.types.bind_pat_types(pat, ty, &mut l2);
                }
                self.types.infer_expr(body, &l2).filter(|t| *t != TypeExpr::Int)
            })
        });
        let eff = arm_ty.as_ref().or(expected);
        let s_expr = self.emit_expr(scrutinee, None);
        let s_var = self.fresh("scrut");
        let m_lbl = self.fresh("match");
        let mut out = format!("'{m_lbl}: {{ let {s_var} = {s_expr}; ");
        for (i, (pat, body)) in arms.iter().enumerate() {
            let a_lbl = format!("{m_lbl}_a{i}");
            let saved = self.locals.clone();
            if let Some(ref ty) = st {
                self.types.bind_pat_types(pat, ty, &mut self.locals);
            }
            let mut pat_code = String::new();
            let mut bound = BTreeSet::new();
            self.emit_pat_check(
                &mut pat_code,
                &s_var,
                pat,
                st.as_ref(),
                &mut bound,
                &format!("break '{a_lbl}"),
            );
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
        let ty = self.types.infer_expr(expr, &self.locals);
        let e = self.emit_expr(expr, None);
        let v = self.fresh("isv");
        let lbl = self.fresh("is");
        let mut pat_code = String::new();
        let mut bound = BTreeSet::new();
        self.emit_pat_check(
            &mut pat_code,
            &v,
            pat,
            ty.as_ref(),
            &mut bound,
            &format!("break '{lbl} false"),
        );
        format!("'{lbl}: {{ let {v} = {e}; {pat_code} true }}")
    }

    fn emit_assert(
        &mut self,
        cond: &Expr,
        rest: Option<&Expr>,
        expected: Option<&TypeExpr>,
    ) -> String {
        let c = self.emit_expr(cond, Some(&TypeExpr::Bool));
        let tail = rest.map_or_else(|| "true".to_owned(), |r| self.emit_expr(r, expected));
        format!("{{ if !({c}) {{ return Err(\"assertion-failed\"); }} {tail} }}")
    }

    fn emit_struct_lit(
        &mut self,
        name: &str,
        base: Option<&Expr>,
        fields: &[(String, Expr)],
    ) -> String {
        let ftypes = self.types.structs.get(name).cloned();
        let mut parts = Vec::new();
        for (fname, fexpr) in fields {
            let fty = ftypes.as_ref().and_then(|m| m.get(fname));
            let val = self.emit_expr(fexpr, fty);
            parts.push(format!("{}: {val}", rust_ident(fname)));
        }
        if let Some(b) = base {
            let b_expr = self.emit_expr(b, Some(&TypeExpr::Named(name.to_owned(), Vec::new())));
            parts.push(format!("..({b_expr})"));
        }
        format!("{name} {{ {} }}", parts.join(", "))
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
            let mut val = self.emit_expr(fexpr, fty);
            if let Some(t) = fty
                && self.types.is_boxed_field(enum_name, t)
            {
                val = format!("Box::new({val})");
            }
            parts.push(format!("{}: {val}", rust_ident(fname)));
        }
        format!("{enum_name}::{variant} {{ {} }}", parts.join(", "))
    }

    fn emit_qual_call(
        &mut self,
        ns: &str,
        op: &str,
        args: Option<&[Expr]>,
        expected: Option<&TypeExpr>,
    ) -> String {
        let Some(as_) = args else {
            if self.types.machines.contains_key(ns) {
                return format!("{ns}State::{op}");
            }
            return format!("{ns}::{op}");
        };
        if let Some(builtin) = self.emit_builtin_qual_call(ns, op, as_, expected) {
            return builtin;
        }
        let width_or_int = width_ns_type(ns).or_else(|| (ns == "Int").then_some(TypeExpr::Int));
        if let Some(wty) = width_or_int
            && as_.len() == 2
        {
            let a0 = self.emit_expr(&as_[0], Some(&wty));
            let a1 = self.emit_expr(&as_[1], Some(&wty));
            let rty = rust_type(&wty);
            match op {
                "checked_div" => return format!("__kayo_checked_div::<{rty}>({a0}, {a1})"),
                "checked_rem" => return format!("__kayo_checked_rem::<{rty}>({a0}, {a1})"),
                "trunc_div" => return format!("__kayo_trunc_div::<{rty}>({a0}, {a1})?"),
                "trunc_rem" => return format!("__kayo_trunc_rem::<{rty}>({a0}, {a1})?"),
                _ if ns != "Int" => return format!("({a0}).{}({a1})", rust_ident(op)),
                _ => {}
            }
        }
        self.emit_hook_or_ctor_qual_call(ns, op, as_)
    }

    fn emit_builtin_qual_call(
        &mut self,
        ns: &str,
        op: &str,
        as_: &[Expr],
        expected: Option<&TypeExpr>,
    ) -> Option<String> {
        match ns {
            "Map" | "Set" => self.emit_map_set_qual_call(ns, op, as_, expected),
            "List" | "Str" => self.emit_list_str_qual_call(ns, op, as_, expected),
            "Bytes" => self.emit_bytes_qual_call(op, as_),
            _ => self.emit_int_cast_qual_call(ns, op, as_),
        }
    }

    fn emit_map_set_qual_call(
        &mut self,
        ns: &str,
        op: &str,
        as_: &[Expr],
        expected: Option<&TypeExpr>,
    ) -> Option<String> {
        let out = match (ns, op) {
            ("Map", "empty") => match expected {
                Some(TypeExpr::Map(k, v)) => {
                    format!("BTreeMap::<{}, {}>::new()", rust_type(k), rust_type(v))
                }
                _ => "BTreeMap::new()".to_owned(),
            },
            ("Map", "insert") => {
                let mty = expected
                    .cloned()
                    .or_else(|| self.types.infer_expr(&as_[0], &self.locals));
                let (kt, vt) = match &mty {
                    Some(TypeExpr::Map(k, v)) => (Some(k.as_ref()), Some(v.as_ref())),
                    _ => (None, None),
                };
                let m = self.emit_expr(&as_[0], mty.as_ref());
                let k = self.emit_expr(&as_[1], kt);
                let v = self.emit_expr(&as_[2], vt);
                format!("__kayo_map_insert({m}, {k}, {v})")
            }
            ("Map", "entries") => {
                let m = self.emit_expr(&as_[0], None);
                format!("({m}).iter().map(|(k, v)| (k.clone(), v.clone())).collect::<Vec<_>>()")
            }
            ("Map", "get" | "remove" | "contains") => {
                let mty = self.types.infer_expr(&as_[0], &self.locals);
                let kt = match &mty {
                    Some(TypeExpr::Map(k, _)) => Some(k.as_ref()),
                    _ => None,
                };
                let m_exp = if op == "remove" { expected } else { None };
                let m = self.emit_expr(&as_[0], m_exp);
                let k = self.emit_expr(&as_[1], kt);
                match op {
                    "get" => format!("__kayo_map_get(&({m}), &({k}))"),
                    "remove" => format!("__kayo_map_remove({m}, &({k}))"),
                    _ => format!("({m}).contains_key(&({k}))"),
                }
            }
            ("Map", "get_or") => {
                let mty = self.types.infer_expr(&as_[0], &self.locals);
                let (kt, vt) = match &mty {
                    Some(TypeExpr::Map(k, v)) => (Some(k.as_ref()), Some(v.as_ref())),
                    _ => (None, expected),
                };
                let m = self.emit_expr(&as_[0], None);
                let k = self.emit_expr(&as_[1], kt);
                let def = self.emit_expr(&as_[2], vt.or(expected));
                format!("__kayo_map_get_or(&({m}), &({k}), {def})")
            }
            ("Map" | "Set", "len") => {
                format!("(({}).len() as u64)", self.emit_expr(&as_[0], None))
            }
            ("Set", "empty") => match expected {
                Some(TypeExpr::Set(t)) => format!("BTreeSet::<{}>::new()", rust_type(t)),
                _ => "BTreeSet::new()".to_owned(),
            },
            ("Set", "insert") => {
                let et = match expected {
                    Some(TypeExpr::Set(t)) => Some(t.as_ref()),
                    _ => None,
                };
                format!("__kayo_set_insert({}, {})", self.emit_expr(&as_[0], expected), self.emit_expr(&as_[1], et))
            }
            ("Set", "contains") => {
                let sty = self.types.infer_expr(&as_[0], &self.locals);
                let et = match &sty {
                    Some(TypeExpr::Set(t)) => Some(t.as_ref()),
                    _ => None,
                };
                format!("({}).contains(&({}))", self.emit_expr(&as_[0], None), self.emit_expr(&as_[1], et))
            }
            _ => return None,
        };
        Some(out)
    }

    fn emit_list_str_qual_call(
        &mut self,
        ns: &str,
        op: &str,
        as_: &[Expr],
        expected: Option<&TypeExpr>,
    ) -> Option<String> {
        let out = match (ns, op) {
            ("List" | "Str", "len") => {
                format!("(({}).len() as u64)", self.emit_expr(&as_[0], None))
            }
            ("List", "is_empty") => format!("({}).is_empty()", self.emit_expr(&as_[0], None)),
            ("List", "head") => format!("({}).first().cloned()", self.emit_expr(&as_[0], None)),
            ("List", "tail") => format!("__kayo_list_tail({})", self.emit_expr(&as_[0], expected)),
            ("List", "push") => {
                let et = match expected {
                    Some(TypeExpr::List(t)) => Some(t.as_ref()),
                    _ => None,
                };
                format!("__kayo_list_push({}, {})", self.emit_expr(&as_[0], expected), self.emit_expr(&as_[1], et))
            }
            ("List", "get") => {
                let l = self.emit_expr(&as_[0], None);
                let idx = self.emit_expr(&as_[1], Some(&TypeExpr::U64));
                format!("__kayo_list_get(&({l}), {idx})")
            }
            ("List", "get_or") => {
                let lty = self.types.infer_expr(&as_[0], &self.locals);
                let et = match &lty {
                    Some(TypeExpr::List(t)) => Some(t.as_ref()),
                    _ => expected,
                };
                let l = self.emit_expr(&as_[0], None);
                let idx = self.emit_expr(&as_[1], Some(&TypeExpr::U64));
                let def = self.emit_expr(&as_[2], et.or(expected));
                format!("__kayo_list_get_or(&({l}), {idx}, {def})")
            }
            ("List", "set") => {
                let lty = expected
                    .cloned()
                    .or_else(|| self.types.infer_expr(&as_[0], &self.locals));
                let et = match &lty {
                    Some(TypeExpr::List(t)) => Some(t.as_ref()),
                    _ => None,
                };
                let l = self.emit_expr(&as_[0], lty.as_ref());
                let idx = self.emit_expr(&as_[1], Some(&TypeExpr::U64));
                let val = self.emit_expr(&as_[2], et);
                format!("__kayo_list_set({l}, {idx}, {val})")
            }
            ("List", "take" | "drop") => {
                let l = self.emit_expr(&as_[0], expected);
                let n = self.emit_expr(&as_[1], Some(&TypeExpr::U64));
                format!("__kayo_list_{op}({l}, {n})")
            }
            ("List", "reverse") => {
                format!("__kayo_list_reverse({})", self.emit_expr(&as_[0], expected))
            }
            ("List", "concat") => format!(
                "__kayo_list_concat({}, {})",
                self.emit_expr(&as_[0], expected),
                self.emit_expr(&as_[1], expected)
            ),
            ("Str", "concat") => format!(
                "__kayo_str_concat({}, {})",
                self.emit_expr(&as_[0], Some(&TypeExpr::Str)),
                self.emit_expr(&as_[1], Some(&TypeExpr::Str))
            ),
            ("Str", "starts_with") => format!(
                "__kayo_str_starts_with(&({}), &({}))",
                self.emit_expr(&as_[0], Some(&TypeExpr::Str)),
                self.emit_expr(&as_[1], Some(&TypeExpr::Str))
            ),
            ("Str", "ends_with") => format!(
                "__kayo_str_ends_with(&({}), &({}))",
                self.emit_expr(&as_[0], Some(&TypeExpr::Str)),
                self.emit_expr(&as_[1], Some(&TypeExpr::Str))
            ),
            ("Str", "strip_prefix") => format!(
                "__kayo_str_strip_prefix(&({}), &({}))",
                self.emit_expr(&as_[0], Some(&TypeExpr::Str)),
                self.emit_expr(&as_[1], Some(&TypeExpr::Str))
            ),
            ("Str", "strip_suffix") => format!(
                "__kayo_str_strip_suffix(&({}), &({}))",
                self.emit_expr(&as_[0], Some(&TypeExpr::Str)),
                self.emit_expr(&as_[1], Some(&TypeExpr::Str))
            ),
            ("Str", "slice") => format!(
                "__kayo_str_slice(&({}), {}, {})",
                self.emit_expr(&as_[0], Some(&TypeExpr::Str)),
                self.emit_expr(&as_[1], Some(&TypeExpr::U64)),
                self.emit_expr(&as_[2], Some(&TypeExpr::U64))
            ),
            ("Str", "byte_at") => format!(
                "__kayo_str_byte_at(&({}), {})",
                self.emit_expr(&as_[0], Some(&TypeExpr::Str)),
                self.emit_expr(&as_[1], Some(&TypeExpr::U64))
            ),
            ("Str", "unescape_lit") => format!(
                "__kayo_str_unescape_lit(&({}))",
                self.emit_expr(&as_[0], Some(&TypeExpr::Str))
            ),
            _ => return None,
        };
        Some(out)
    }

    fn emit_bytes_qual_call(&mut self, op: &str, as_: &[Expr]) -> Option<String> {
        let out = match op {
            "empty" => "KayoBytes(Vec::new())".to_owned(),
            "from_u8" => {
                format!("KayoBytes(vec![{}])", self.emit_expr(&as_[0], Some(&TypeExpr::U8)))
            }
            "from_list" => format!(
                "KayoBytes({})",
                self.emit_expr(&as_[0], Some(&TypeExpr::List(Box::new(TypeExpr::U8))))
            ),
            "zeros" => {
                format!("__kayo_bytes_zeros({})", self.emit_expr(&as_[0], Some(&TypeExpr::U64)))
            }
            "len" => {
                format!("(({}).0.len() as u64)", self.emit_expr(&as_[0], Some(&TypeExpr::Bytes)))
            }
            "get" => format!(
                "__kayo_bytes_get(&({}), {})",
                self.emit_expr(&as_[0], Some(&TypeExpr::Bytes)),
                self.emit_expr(&as_[1], Some(&TypeExpr::U64))
            ),
            "get_or" => format!(
                "__kayo_bytes_get_or(&({}), {}, {})",
                self.emit_expr(&as_[0], Some(&TypeExpr::Bytes)),
                self.emit_expr(&as_[1], Some(&TypeExpr::U64)),
                self.emit_expr(&as_[2], Some(&TypeExpr::U8))
            ),
            "slice" => format!(
                "__kayo_bytes_slice(&({}), {}, {})",
                self.emit_expr(&as_[0], Some(&TypeExpr::Bytes)),
                self.emit_expr(&as_[1], Some(&TypeExpr::U64)),
                self.emit_expr(&as_[2], Some(&TypeExpr::U64))
            ),
            "concat" => format!(
                "__kayo_bytes_concat({}, {})",
                self.emit_expr(&as_[0], Some(&TypeExpr::Bytes)),
                self.emit_expr(&as_[1], Some(&TypeExpr::Bytes))
            ),
            "to_u256_be" => format!(
                "KayoU256::from_be_bytes(&({}).0)",
                self.emit_expr(&as_[0], Some(&TypeExpr::Bytes))
            ),
            "from_u256_be" => format!(
                "KayoBytes(({}).to_be_bytes())",
                self.emit_expr(&as_[0], Some(&TypeExpr::U256))
            ),
            _ => return None,
        };
        Some(out)
    }

    fn emit_int_cast_qual_call(&mut self, ns: &str, op: &str, as_: &[Expr]) -> Option<String> {
        let out = match (ns, op) {
            ("U8", "to_u32") => format!("u32::from({})", self.emit_expr(&as_[0], Some(&TypeExpr::U8))),
            ("U8", "to_u64") => format!("u64::from({})", self.emit_expr(&as_[0], Some(&TypeExpr::U8))),
            ("U8", "to_u256") => format!("KayoU256::from_u64(u64::from({}))", self.emit_expr(&as_[0], Some(&TypeExpr::U8))),
            ("U8", "to_int") => format!("i128::from({})", self.emit_expr(&as_[0], Some(&TypeExpr::U8))),
            ("U16", "to_u64") => format!("u64::from({})", self.emit_expr(&as_[0], Some(&TypeExpr::U16))),
            ("U16", "to_int") => format!("i128::from({})", self.emit_expr(&as_[0], Some(&TypeExpr::U16))),
            ("U32", "to_u8") => format!("(({}) as u8)", self.emit_expr(&as_[0], Some(&TypeExpr::U32))),
            ("U32", "to_u64") => format!("u64::from({})", self.emit_expr(&as_[0], Some(&TypeExpr::U32))),
            ("U32", "to_int") => format!("i128::from({})", self.emit_expr(&as_[0], Some(&TypeExpr::U32))),
            ("U64", "to_u8") => format!("(({}) as u8)", self.emit_expr(&as_[0], Some(&TypeExpr::U64))),
            ("U64", "to_u32") => format!("(({}) as u32)", self.emit_expr(&as_[0], Some(&TypeExpr::U64))),
            ("U64", "to_i64") => format!("(({}) as i64)", self.emit_expr(&as_[0], Some(&TypeExpr::U64))),
            ("U64", "to_u256") | ("U256", "from_u64") => {
                format!("KayoU256::from_u64({})", self.emit_expr(&as_[0], Some(&TypeExpr::U64)))
            }
            ("U64", "to_int") => format!("i128::from({})", self.emit_expr(&as_[0], Some(&TypeExpr::U64))),
            ("I64", "to_u64") => format!("(({}) as u64)", self.emit_expr(&as_[0], Some(&TypeExpr::I64))),
            ("I64", "to_int") => format!("i128::from({})", self.emit_expr(&as_[0], Some(&TypeExpr::I64))),
            ("U256", "from_int") | ("Int", "to_u256") => {
                format!("KayoU256::from_i128({})", self.emit_expr(&as_[0], Some(&TypeExpr::Int)))
            }
            ("U256", "to_u8") => format!("({}).to_u8()", self.emit_expr(&as_[0], Some(&TypeExpr::U256))),
            ("U256", "to_u64") => format!("({}).to_u64()", self.emit_expr(&as_[0], Some(&TypeExpr::U256))),
            ("U256", "to_int") => format!("({}).to_i128()", self.emit_expr(&as_[0], Some(&TypeExpr::U256))),
            ("U256", "to_str") => format!("({}).to_dec_string()", self.emit_expr(&as_[0], Some(&TypeExpr::U256))),
            ("U256", "to_hex") => format!("({}).to_hex_string()", self.emit_expr(&as_[0], Some(&TypeExpr::U256))),
            ("U256", "from_hex") => format!("KayoU256::from_hex_str(&({}))", self.emit_expr(&as_[0], Some(&TypeExpr::Str))),
            ("Int", "to_u64") => format!("(({}) as u64)", self.emit_expr(&as_[0], Some(&TypeExpr::Int))),
            ("Int", "to_str") => format!("__kayo_to_str::<i128>({})", self.emit_expr(&as_[0], Some(&TypeExpr::Int))),
            ("U8", "to_str") => format!("__kayo_to_str::<u8>({})", self.emit_expr(&as_[0], Some(&TypeExpr::U8))),
            ("U16", "to_str") => format!("__kayo_to_str::<u16>({})", self.emit_expr(&as_[0], Some(&TypeExpr::U16))),
            ("U32", "to_str") => format!("__kayo_to_str::<u32>({})", self.emit_expr(&as_[0], Some(&TypeExpr::U32))),
            ("U64", "to_str") => format!("__kayo_to_str::<u64>({})", self.emit_expr(&as_[0], Some(&TypeExpr::U64))),
            ("I64", "to_str") => format!("__kayo_to_str::<i64>({})", self.emit_expr(&as_[0], Some(&TypeExpr::I64))),
            _ => return None,
        };
        Some(out)
    }

    fn emit_hook_or_ctor_qual_call(&mut self, ns: &str, op: &str, as_: &[Expr]) -> String {
        if let Some((ptys, _)) = self.types.hooks.get(&(ns.to_owned(), op.to_owned())).cloned() {
            let rendered: Vec<String> = as_
                .iter()
                .enumerate()
                .map(|(i, a)| self.emit_expr(a, ptys.get(i)))
                .collect();
            let hvar = self.hook_ctx_var.as_deref().unwrap_or("__kayo_hooks");
            return format!(
                "{hvar}.{}.{}({})?",
                rust_ident(&ns.to_ascii_lowercase()),
                rust_ident(op),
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
                let mut v = self.emit_expr(a, fty);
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
            ns.to_owned()
        };
        format!("{owner}::{op}({})", rendered.join(", "))
    }

    fn emit_call(&mut self, callee: &str, args: &[Expr]) -> String {
        if let Some((ptys, _, has_dec)) = self.types.fns.get(callee).cloned() {
            let mut rendered: Vec<String> = args
                .iter()
                .enumerate()
                .map(|(i, a)| self.emit_arg_coerced(a, ptys.get(i)))
                .collect();
            rendered.push("__kayo_hooks".to_owned());
            if has_dec {
                if let Some((ref self_fn, ref mvar)) = self.self_decreases
                    && self_fn == callee
                {
                    rendered.push(format!("Some({mvar})"));
                } else {
                    rendered.push("None".to_owned());
                }
            }
            return format!("__kayo_fn_{}({})?", rust_ident(callee), rendered.join(", "));
        }
        if let Some((ptys, _)) = self.types.queries.get(callee).cloned() {
            let mut rendered: Vec<String> = args
                .iter()
                .enumerate()
                .map(|(i, a)| self.emit_arg_coerced(a, ptys.get(i)))
                .collect();
            rendered.push("__kayo_hooks".to_owned());
            return format!("__kayo_query_{}({})?", rust_ident(callee), rendered.join(", "));
        }
        if let Some(ptys) = self.types.laws.get(callee).cloned() {
            let mut rendered: Vec<String> = args
                .iter()
                .enumerate()
                .map(|(i, a)| self.emit_arg_coerced(a, ptys.get(i)))
                .collect();
            rendered.push("__kayo_hooks".to_owned());
            return format!("__kayo_law_{}({})?", rust_ident(callee), rendered.join(", "));
        }
        if callee.ends_with("_parse") || callee.ends_with("_highlight") {
            let rendered: Vec<String> = args
                .iter()
                .map(|a| self.emit_expr(a, Some(&TypeExpr::List(Box::new(TypeExpr::Str)))))
                .collect();
            return format!("__kayo_fn_{callee}({})?", rendered.join(", "));
        }
        let rendered: Vec<String> = args.iter().map(|a| self.emit_expr(a, None)).collect();
        format!("{}({})", rust_ident(callee), rendered.join(", "))
    }

    fn emit_arg_coerced(&mut self, arg: &Expr, expected: Option<&TypeExpr>) -> String {
        let actual_ty = self.types.infer_expr(arg, &self.locals);
        let rendered = self.emit_expr(arg, expected);
        // Project refined machine traces (`Trace<Child> -> Trace<Base>`) cleanly!
        if let (Some(TypeExpr::Trace(exp_m)), Some(TypeExpr::Trace(act_m))) = (expected, &actual_ty)
            && let (TypeExpr::Named(base_name, _), TypeExpr::Named(child_name, _)) =
                (exp_m.as_ref(), act_m.as_ref())
            && base_name != child_name
            && self
                .types
                .machines
                .get(child_name)
                .and_then(|m| m.refines.as_ref())
                .is_some_and(|(b, _)| b == base_name)
        {
            return format!("({rendered}).into_base()");
        }
        if matches!(expected, Some(TypeExpr::Int))
            && matches!(
                actual_ty,
                Some(TypeExpr::U8 | TypeExpr::U16 | TypeExpr::U32 | TypeExpr::U64 | TypeExpr::I64)
            )
        {
            return format!("i128::from({rendered})");
        }
        if matches!(actual_ty, Some(TypeExpr::U256)) {
            let narrow = match expected {
                Some(TypeExpr::U8) => Some("u8"),
                Some(TypeExpr::U16) => Some("u16"),
                Some(TypeExpr::U32) => Some("u32"),
                Some(TypeExpr::U64) => Some("u64"),
                Some(TypeExpr::I64) => Some("i64"),
                _ => None,
            };
            if let Some(rt) = narrow {
                return format!("(({rendered}).to_u64() as {rt})");
            }
        }
        rendered
    }

    fn emit_quantifier(
        &mut self,
        is_forall: bool,
        var: &str,
        list_id: &str,
        pred: &Expr,
    ) -> String {
        let elem_ty = match self.locals.get(list_id).cloned() {
            Some(TypeExpr::List(t)) => Some(*t),
            Some(TypeExpr::Trace(m)) => match *m {
                TypeExpr::Named(mn, _) => Some(TypeExpr::Named(format!("{mn}__Step"), Vec::new())),
                other => Some(other),
            },
            _ => None,
        };
        let saved = self.locals.clone();
        if let Some(et) = elem_ty {
            self.locals.insert(var.to_owned(), et);
        }
        let p_expr = self.emit_expr(pred, Some(&TypeExpr::Bool));
        self.locals = saved;
        let lbl = self.fresh("quant");
        let list_ref = if matches!(self.locals.get(list_id), Some(TypeExpr::Trace(_))) {
            format!("&({}).steps", rust_ident(list_id))
        } else {
            format!("&({})", rust_ident(list_id))
        };
        let stop_val = !is_forall;
        format!(
            "'{lbl}: {{ for {} in {list_ref} {{ let {} = ({}).clone(); if ({p_expr}) == {stop_val} {{ break '{lbl} {stop_val}; }} }} {is_forall} }}",
            rust_ident(var),
            rust_ident(var),
            rust_ident(var),
        )
    }

    fn emit_list_fold(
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
        let l_expr = self.emit_expr(list, None);
        let init_ty = expected
            .cloned()
            .or_else(|| self.types.infer_expr(init, &self.locals));
        let i_expr = self.emit_expr(init, init_ty.as_ref());
        let saved = self.locals.clone();
        if let Some(at) = init_ty {
            self.locals.insert(acc_var.to_owned(), at);
        }
        if let Some(et) = elem_ty {
            self.locals.insert(elem_var.to_owned(), et);
        }
        let b_expr = self.emit_expr(body, expected);
        self.locals = saved;
        let iter_src = if matches!(lty, Some(TypeExpr::Trace(_))) {
            format!("({l_expr}).steps")
        } else {
            l_expr
        };
        let acc_id = rust_ident(acc_var);
        let el_id = rust_ident(elem_var);
        format!(
            "{{ let mut {acc_id} = {i_expr}; for {el_id} in {iter_src} {{ {acc_id} = {b_expr}; }} {acc_id} }}"
        )
    }

    #[expect(clippy::too_many_arguments, reason = "temporal match AST fields")]
    fn emit_temporal_match(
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
            Some(TypeExpr::List(t)) => Some(t.as_ref().clone()),
            _ => None,
        };
        let t_expr = self.emit_expr(trace, None);
        let steps_var = self.fresh("steps");
        let lbl = self.fresh("tmatch");
        let saved = self.locals.clone();
        if let Some(ref st) = step_ty {
            self.locals.insert(s1.to_owned(), st.clone());
            self.locals.insert(s2.to_owned(), st.clone());
            self.locals
                .insert(mid.to_owned(), TypeExpr::List(Box::new(st.clone())));
        }
        let mut clause_code = String::new();
        for c in clauses {
            match c {
                QueryClause::Requires(e, _) => {
                    let ce = self.emit_expr(e, Some(&TypeExpr::Bool));
                    let _ = write!(clause_code, "if !({ce}) {{ continue; }} ");
                }
                QueryClause::RequiresForall { var, list_id, pred, .. } => {
                    let q = self.emit_quantifier(true, var, list_id, pred);
                    let _ = write!(clause_code, "if !({q}) {{ continue; }} ");
                }
                QueryClause::Let(p, e, _) => {
                    let vt = self.types.infer_expr(e, &self.locals);
                    let ve = self.emit_expr(e, None);
                    let lv = self.fresh("qlet");
                    if let Some(ref ty) = vt {
                        self.types.bind_pat_types(p, ty, &mut self.locals);
                    }
                    let mut pc = String::new();
                    let mut bound = BTreeSet::new();
                    self.emit_pat_check(&mut pc, &lv, p, vt.as_ref(), &mut bound, "continue");
                    let _ = write!(clause_code, "let {lv} = {ve}; {pc} ");
                }
            }
        }
        let then_e = self.emit_expr(then_br, expected);
        self.locals = saved;
        let else_e = self.emit_expr(else_br, expected);
        let steps_init = if matches!(t_ty, Some(TypeExpr::Trace(_))) {
            format!("({t_expr}).steps")
        } else {
            t_expr
        };
        format!(
            "'{lbl}: {{ let {steps_var} = {steps_init}; for __i in 0..{steps_var}.len() {{ for __j in (__i + 1)..{steps_var}.len() {{ let {} = {steps_var}[__i].clone(); let {} = {steps_var}[(__i + 1)..__j].to_vec(); let {} = {steps_var}[__j].clone(); {clause_code} break '{lbl} ({then_e}); }} }} {else_e} }}",
            rust_ident(s1),
            rust_ident(mid),
            rust_ident(s2),
        )
    }

    fn emit_machine_init(
        &mut self,
        machine: &str,
        fields: &[(String, Expr)],
        hook_binds: &[HookBind],
    ) -> String {
        let tapes_expr = self.emit_machine_tapes_lit(machine, fields);
        let hooks_expr = self.emit_hook_binds_struct(machine, hook_binds);
        format!("{machine}Trace::init({tapes_expr}, {hooks_expr})")
    }

    fn emit_machine_run(
        &mut self,
        machine: &str,
        fields: &[(String, Expr)],
        handle_arms: &[HandleArm],
        hook_binds: &[HookBind],
    ) -> String {
        let tapes_expr = self.emit_machine_tapes_lit(machine, fields);
        let hooks_expr = self.emit_hook_binds_struct(machine, hook_binds);
        if handle_arms.is_empty() {
            return format!("{machine}Trace::run_auto({tapes_expr}, {hooks_expr})?");
        }
        let Some(m) = self.types.machines.get(machine).cloned() else {
            return format!("{machine}Trace::run_auto({tapes_expr}, {hooks_expr})?");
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
            self.types.bind_pat_types(&state_pat, &st_ty, &mut self.locals);
            // Also bind state struct fields from `m.states`
            if let Some(sv) = m.states.iter().find(|s| s.name == sname)
                && let crate::lang::ast::VariantKind::Struct(fs) = &sv.kind
            {
                let fm: BTreeMap<String, TypeExpr> =
                    fs.iter().map(|f| (f.name.clone(), f.ty.clone())).collect();
                if let crate::lang::ast::StatePat::Struct(_, fps) = &arm.state_pat {
                    for fp in fps {
                        match fp {
                            FieldPat::Shorthand(f) => {
                                if let Some(ft) = fm.get(f) {
                                    self.locals.insert(f.clone(), ft.clone());
                                }
                            }
                            FieldPat::Named(f, p) => {
                                if let Some(ft) = fm.get(f) {
                                    self.types.bind_pat_types(p, ft, &mut self.locals);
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
                "'{lbl}: {{ {pat_code} return __kayo_input_{machine}_{}(__tapes, __cur_st, {arg_e}, __hooks); }} ",
                rust_ident(&arm.rule_name)
            );
        }
        format!(
            "{machine}Trace::run_handled({tapes_expr}, {hooks_expr}, |__tapes, __cur_st, __hooks| {{ {arms_code} Ok(None) }})?"
        )
    }

    fn emit_machine_tapes_lit(&mut self, machine: &str, fields: &[(String, Expr)]) -> String {
        let Some(m) = self.types.machines.get(machine).cloned() else {
            return format!("{machine}Tapes {{}}");
        };
        let mut parts = Vec::new();
        for t in &m.tapes {
            if let Some((_, expr)) = fields.iter().find(|(k, _)| k == &t.name) {
                let val = self.emit_expr(expr, Some(&t.ty));
                parts.push(format!("{}: {val}", rust_ident(&t.name)));
            } else {
                parts.push(format!("{}: {}", rust_ident(&t.name), default_for_type(&t.ty)));
            }
        }
        format!("{machine}Tapes {{ {} }}", parts.join(", "))
    }

    fn emit_hook_binds_struct(&mut self, _machine: &str, hook_binds: &[HookBind]) -> String {
        let v = self.fresh("hctx");
        let mut out = format!("{{ let mut {v} = __kayo_hooks.clone(); ");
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
                let _ = write!(
                    out,
                    "{v}.{}.{}_entries.push(({key}, {r})); ",
                    rust_ident(&hb.hook.to_ascii_lowercase()),
                    rust_ident(&hb.op)
                );
            }
        }
        let _ = write!(out, "{v} }}");
        out
    }

    fn emit_method_call(&mut self, base: &Expr, method: &str, args: &[Expr]) -> String {
        let b_ty = self.types.infer_expr(base, &self.locals);
        let b = self.emit_expr(base, None);
        if method == "resume" && args.is_empty() {
            return format!("({b}).resume()?");
        }
        let param_tys: Vec<TypeExpr> = match &b_ty {
            Some(TypeExpr::Trace(m)) => match m.as_ref() {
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
        format!("({b}).{}({})?", rust_ident(method), rendered_args.join(", "))
    }

    /// Emit compositional pattern-checking statements against reference/value variable `val_var`.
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
            Pat::Wild(_) => {}
            Pat::Int(n, _) => {
                let lit = rust_int_lit(*n, ty);
                let _ = write!(out, "if ({val_var}) != {lit} {{ {fail_stmt}; }} ");
            }
            Pat::BigInt(u, _) => {
                let lit = format!(
                    "KayoU256([{}u64, {}u64, {}u64, {}u64])",
                    u.0[0], u.0[1], u.0[2], u.0[3]
                );
                let _ = write!(out, "if ({val_var}) != {lit} {{ {fail_stmt}; }} ");
            }
            Pat::Bool(b, _) => {
                let _ = write!(out, "if ({val_var}) != {b} {{ {fail_stmt}; }} ");
            }
            Pat::Str(s, _) => {
                let _ = write!(out, "if ({val_var}).as_str() != {s:?} {{ {fail_stmt}; }} ");
            }
            Pat::Var(x, _) => {
                let rx = rust_ident(x);
                if bound.contains(x) {
                    let _ = write!(out, "if ({val_var}) != {rx} {{ {fail_stmt}; }} ");
                } else {
                    bound.insert(x.clone());
                    let _ = write!(out, "let {rx} = ({val_var}).clone(); ");
                }
            }
            Pat::At(x, inner, _) => {
                let rx = rust_ident(x);
                if bound.contains(x) {
                    let _ = write!(out, "if ({val_var}) != {rx} {{ {fail_stmt}; }} ");
                } else {
                    bound.insert(x.clone());
                    let _ = write!(out, "let {rx} = ({val_var}).clone(); ");
                }
                self.emit_pat_check(out, val_var, inner, ty, bound, fail_stmt);
            }
            Pat::Or(p1, p2, _) => {
                self.emit_or_pat_check(out, val_var, p1, p2, ty, bound, fail_stmt);
            }
            Pat::Some(_, _) | Pat::None(_) | Pat::Ok(_, _) | Pat::Err(_, _) => {
                self.emit_wrapper_pat_check(out, val_var, pat, ty, bound, fail_stmt);
            }
            Pat::Tuple(p1, p2, _) => {
                let (t1, t2) = match ty {
                    Some(TypeExpr::Tuple(a, b, ..)) => (Some(a.as_ref()), Some(b.as_ref())),
                    _ => (None, None),
                };
                self.emit_pat_check(out, &format!("({val_var}).0"), p1, t1, bound, fail_stmt);
                self.emit_pat_check(out, &format!("({val_var}).1"), p2, t2, bound, fail_stmt);
            }
            Pat::ListEmpty(_) | Pat::ListSingle(_, _) | Pat::ListCons { .. } => {
                self.emit_list_pat_check(out, val_var, pat, ty, bound, fail_stmt);
            }
            Pat::Bits(bfs, _) => self.emit_bits_pat_check(out, val_var, bfs, bound, fail_stmt),
            Pat::Ctor { enum_name, variant, args, .. } => {
                self.emit_ctor_pat_check(out, val_var, enum_name, variant, args, bound, fail_stmt);
            }
            Pat::CtorStruct { enum_name, variant, fields, .. } => {
                self.emit_ctor_struct_pat_check(out, val_var, enum_name, variant, fields, bound, fail_stmt);
            }
            Pat::Struct { name, fields, .. } => {
                self.emit_struct_pat_check(out, val_var, name.as_deref(), fields, ty, bound, fail_stmt);
            }
        }
    }

    #[expect(clippy::too_many_arguments, reason = "OR-pattern check emission context")]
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
        collect_pat_vars(p1, &mut v1);
        collect_pat_vars(p2, &mut v2);
        let new_vars: Vec<String> = v1
            .intersection(&v2)
            .filter(|v| !bound.contains(*v))
            .cloned()
            .collect();
        if new_vars.is_empty() {
            self.emit_pat_check(&mut c1, val_var, p1, ty, &mut b1, &format!("break '{l1} false"));
            self.emit_pat_check(&mut c2, val_var, p2, ty, &mut b2, &format!("break '{l2} false"));
            let _ = write!(
                out,
                "if !('{l1}: {{ {c1} true }} || '{l2}: {{ {c2} true }}) {{ {fail_stmt}; }} "
            );
        } else {
            self.emit_pat_check(&mut c1, val_var, p1, ty, &mut b1, &format!("break '{l1} None"));
            self.emit_pat_check(&mut c2, val_var, p2, ty, &mut b2, &format!("break '{l2} None"));
            let rnames: Vec<String> = new_vars.iter().map(|v| rust_ident(v)).collect();
            let tup = format!("({},)", rnames.join(", "));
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
            Pat::Some(p, _) => {
                let inner_ty = match ty {
                    Some(TypeExpr::Option(t)) => Some(t.as_ref()),
                    _ => None,
                };
                let v = self.fresh("some");
                let _ = write!(out, "let Some({v}) = &({val_var}) else {{ {fail_stmt}; }}; ");
                self.emit_pat_check(out, &format!("(*{v})"), p, inner_ty, bound, fail_stmt);
            }
            Pat::None(_) => {
                let _ = write!(out, "if !matches!(&({val_var}), None) {{ {fail_stmt}; }} ");
            }
            Pat::Ok(p, _) => {
                let inner_ty = match ty {
                    Some(TypeExpr::Result(t, _)) => Some(t.as_ref()),
                    _ => None,
                };
                let v = self.fresh("ok");
                let _ = write!(out, "let Ok({v}) = &({val_var}) else {{ {fail_stmt}; }}; ");
                self.emit_pat_check(out, &format!("(*{v})"), p, inner_ty, bound, fail_stmt);
            }
            Pat::Err(p, _) => {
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
            Pat::ListEmpty(_) => {
                let _ = write!(out, "if !({val_var}).is_empty() {{ {fail_stmt}; }} ");
            }
            Pat::ListSingle(p, _) => {
                let _ = write!(out, "if ({val_var}).len() != 1 {{ {fail_stmt}; }} ");
                self.emit_pat_check(out, &format!("({val_var})[0]"), p, elem_ty, bound, fail_stmt);
            }
            Pat::ListCons { head, tail, .. } => {
                let _ = write!(out, "if ({val_var}).is_empty() {{ {fail_stmt}; }} ");
                self.emit_pat_check(out, &format!("({val_var})[0]"), head, elem_ty, bound, fail_stmt);
                if !matches!(tail.as_ref(), Pat::Wild(_)) {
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
        bound: &mut BTreeSet<String>,
        fail_stmt: &str,
    ) {
        let owner = if self.types.machines.contains_key(enum_name) {
            format!("{enum_name}State")
        } else {
            enum_name.to_owned()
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
            .cloned();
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
            self.emit_pat_check(out, &expr_s, sub_p, sub_ty, bound, fail_stmt);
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
        bound: &mut BTreeSet<String>,
        fail_stmt: &str,
    ) {
        let owner = if self.types.machines.contains_key(enum_name) {
            format!("{enum_name}State")
        } else {
            enum_name.to_owned()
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
                    bindings.push(format!("{}: {fv}", rust_ident(f)));
                    checks.push((f.clone(), fv, Pat::Var(f.clone(), crate::lang::span::Span::new(0, 0, 0, 0))));
                }
                FieldPat::Named(f, p) => {
                    let fv = self.fresh("sf");
                    bindings.push(format!("{}: {fv}", rust_ident(f)));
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
            self.emit_pat_check(out, &expr_s, &sub_p, fty, bound, fail_stmt);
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
        let sname = name.or(match ty {
            Some(TypeExpr::Named(n, _)) => Some(n.as_str()),
            _ => None,
        });
        let ftypes = sname.and_then(|sn| self.types.structs.get(sn)).cloned();
        for fp in fields {
            match fp {
                FieldPat::Rest => {}
                FieldPat::Shorthand(f) => {
                    let fty = ftypes.as_ref().and_then(|m| m.get(f));
                    self.emit_pat_check(
                        out,
                        &format!("({val_var}).{}", rust_ident(f)),
                        &Pat::Var(f.clone(), crate::lang::span::Span::new(0, 0, 0, 0)),
                        fty,
                        bound,
                        fail_stmt,
                    );
                }
                FieldPat::Named(f, p) => {
                    let fty = ftypes.as_ref().and_then(|m| m.get(f));
                    self.emit_pat_check(
                        out,
                        &format!("({val_var}).{}", rust_ident(f)),
                        p,
                        fty,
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
        let _ = write!(out, "let {raw_v}: u128 = ({val_var}) as u128; ");
        let mut rem = total;
        for bf in bfs {
            match bf {
                BitField::Lit { value, width, .. } => {
                    rem = rem.saturating_sub(*width);
                    let mask = (1u128 << *width) - 1;
                    let _ = write!(
                        out,
                        "if (({raw_v} >> {rem}) & {mask}u128) != {value}u128 {{ {fail_stmt}; }} "
                    );
                }
                BitField::Var { name, width, .. } => {
                    rem = rem.saturating_sub(*width);
                    let mask = (1u128 << *width) - 1;
                    let ext = self.fresh("bf");
                    let _ = write!(out, "let {ext}: u8 = (({raw_v} >> {rem}) & {mask}u128) as u8; ");
                    let rn = rust_ident(name);
                    if bound.contains(name) {
                        let _ = write!(out, "if {ext} != {rn} {{ {fail_stmt}; }} ");
                    } else {
                        bound.insert(name.clone());
                        let _ = write!(out, "let {rn}: u8 = {ext}; ");
                    }
                }
            }
        }
    }

    fn machine_state_struct_fields(
        &self,
        machine: &str,
        variant: &str,
    ) -> Option<BTreeMap<String, TypeExpr>> {
        let m = self.types.machines.get(machine)?;
        let sv = m.states.iter().find(|s| s.name == variant)?;
        if let crate::lang::ast::VariantKind::Struct(fs) = &sv.kind {
            Some(fs.iter().map(|f| (f.name.clone(), f.ty.clone())).collect())
        } else {
            None
        }
    }
}

/// Convert a [`crate::lang::ast::StatePat`] into a [`Pat`] matching `<Machine>State::<Variant>`.
#[must_use]
pub fn state_pat_to_pat(machine: &str, sp: &crate::lang::ast::StatePat) -> Pat {
    let z = crate::lang::span::Span::new(0, 0, 0, 0);
    match sp {
        crate::lang::ast::StatePat::Unit(v) => Pat::Ctor {
            enum_name: machine.to_owned(),
            variant: v.clone(),
            args: Vec::new(),
            span: z,
        },
        crate::lang::ast::StatePat::Tuple(v, ps) => Pat::Ctor {
            enum_name: machine.to_owned(),
            variant: v.clone(),
            args: ps.clone(),
            span: z,
        },
        crate::lang::ast::StatePat::Struct(v, fs) => Pat::CtorStruct {
            enum_name: machine.to_owned(),
            variant: v.clone(),
            fields: fs.clone(),
            span: z,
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
        TypeExpr::Int => "0i128".to_owned(),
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

fn collect_pat_vars(pat: &Pat, out: &mut BTreeSet<String>) {
    match pat {
        Pat::Var(x, _) => {
            out.insert(x.clone());
        }
        Pat::At(x, inner, _) => {
            out.insert(x.clone());
            collect_pat_vars(inner, out);
        }
        Pat::Or(p1, p2, _) | Pat::Tuple(p1, p2, _) => {
            collect_pat_vars(p1, out);
            collect_pat_vars(p2, out);
        }
        Pat::Some(p, _) | Pat::Ok(p, _) | Pat::Err(p, _) | Pat::ListSingle(p, _) => {
            collect_pat_vars(p, out);
        }
        Pat::ListCons { head, tail, .. } => {
            collect_pat_vars(head, out);
            collect_pat_vars(tail, out);
        }
        Pat::Bits(bfs, _) => {
            for bf in bfs {
                if let crate::lang::ast::BitField::Var { name, .. } = bf {
                    out.insert(name.clone());
                }
            }
        }
        Pat::Ctor { args, .. } => {
            for a in args {
                collect_pat_vars(a, out);
            }
        }
        Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => {
            for f in fields {
                match f {
                    FieldPat::Shorthand(n) => {
                        out.insert(n.clone());
                    }
                    FieldPat::Named(_, p) => collect_pat_vars(p, out),
                    FieldPat::Rest => {}
                }
            }
        }
        Pat::Wild(_)
        | Pat::Int(_, _)
        | Pat::BigInt(_, _)
        | Pat::Bool(_, _)
        | Pat::Str(_, _)
        | Pat::None(_)
        | Pat::ListEmpty(_) => {}
    }
}
