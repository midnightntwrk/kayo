#![forbid(unsafe_code)]
//! Monadic Lean 4 expression and compositional pattern compiler for `LeanLayer` (`A4`).

use super::TypeCtx;
use crate::lang::ast::{
    BinOp, BitField, Expr, FieldPat, HandleArm, HookBind, Pat, QueryClause, StateExpr, StatePat,
    TypeExpr, UnOp, VariantKind,
};
use crate::lang::backend::lean::{lean_ident, lean_type};
use crate::lang::backend::native::types::width_ns_type;
use crate::lang::core_ir::CoreProgram;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// Active monad context for Lean 4 expression lowering.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum LeanMonad {
    /// `KayoRes T` (normal `fn`, `query`, `law`, `test`).
    Res,
    /// `KayoOpt T` (`Option`-returning `fn` or machine rule `where`/`after`).
    Opt,
    /// `KayoErr E T` (`Result`-returning `fn`).
    Err,
}

/// Stateful Lean 4 expression emission context.
pub(super) struct LeanEmitCtx<'a> {
    pub core: &'a CoreProgram,
    pub types: &'a TypeCtx,
    pub monad: LeanMonad,
    pub locals: BTreeMap<String, TypeExpr>,
    /// Additional refusal paths resolved while lowering typed operations and patterns.
    pub needs_res: bool,
    pub needs_coercion: bool,
    pub function: Option<&'a str>,
    pub next_id: usize,
}

fn signed_int(v: &str) -> String {
    format!("(((Int.ofNat {v}.val + 2^127) % 2^128) - 2^127)")
}

impl<'a> LeanEmitCtx<'a> {
    pub fn new(core: &'a CoreProgram, types: &'a TypeCtx, monad: LeanMonad) -> Self {
        Self {
            core,
            types,
            monad,
            locals: BTreeMap::new(),
            function: None,
            needs_res: false,
            needs_coercion: false,
            next_id: 0,
        }
    }

    pub fn fresh(&mut self, prefix: &str) -> String {
        let id = self.next_id;
        self.next_id += 1;
        format!("__k_{prefix}_{id}")
    }

    fn needs_conversion(actual: &TypeExpr, target: &TypeExpr) -> bool {
        match actual {
            TypeExpr::U256 => is_int_type(target) && target != actual,
            TypeExpr::U8 | TypeExpr::U16 | TypeExpr::U32 | TypeExpr::U64 => {
                target == &TypeExpr::Int
            }
            _ => false,
        }
    }

    /// Emit a monadic Lean 4 term of type `M <T>` (`KayoRes`, `KayoOpt`, or `KayoErr`).
    pub fn emit_expr(&mut self, expr: &Expr, expected: Option<&TypeExpr>) -> String {
        if let Some(target) = expected
            && is_int_type(target)
            && let Some(actual) = self.types.infer_expr(expr, &self.locals)
            && Self::needs_conversion(&actual, target)
        {
            self.needs_coercion = true;
            let v = self.fresh("wide");
            let wide = self.emit_typed(expr, Some(&actual));
            let narrow = match target {
                TypeExpr::I64 => format!("kayoU64ToI64 (UInt64.ofNat {v}.val)"),
                TypeExpr::Int if actual == TypeExpr::U256 => signed_int(&v),
                TypeExpr::Int => format!("Int.ofNat (KayoInt.kToNat {v})"),
                _ => format!("{}.ofNat {v}.val", lean_type(target)),
            };
            return format!("(do let {v} ← {wide}; pure ({narrow}))");
        }
        self.emit_typed(expr, expected)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive lowering of related syntax forms"
    )]
    fn emit_typed(&mut self, expr: &Expr, expected: Option<&TypeExpr>) -> String {
        match expr {
            Expr::Int(n, _) => format!("(pure {})", lean_int_lit(*n, expected)),
            Expr::BigInt(u, _) => format!("(pure (({} : KayoU256)))", u.to_dec_string()),
            Expr::Bool(b, _) => format!("(pure {b})"),
            Expr::Str(s, _) => format!("(pure {})", lean_str_lit(s)),
            Expr::Var(name, _) => format!("(pure {})", lean_ident(name)),
            Expr::Some(e, _) => {
                let inner_ty = match expected {
                    Some(TypeExpr::Option(t)) => Some(t.as_ref()),
                    _ => None,
                };
                let v = self.fresh("s");
                format!(
                    "(do let {v} ← {}; pure (Option.some {v}))",
                    self.emit_expr(e, inner_ty)
                )
            }
            Expr::None(_) => "(pure Option.none)".to_owned(),
            Expr::Ok(e, _) => {
                let inner_ty = match expected {
                    Some(TypeExpr::Result(t, _)) => Some(t.as_ref()),
                    _ => None,
                };
                let v = self.fresh("ok");
                format!(
                    "(do let {v} ← {}; pure (Except.ok {v}))",
                    self.emit_expr(e, inner_ty)
                )
            }
            Expr::Err(e, _) => {
                let inner_ty = match expected {
                    Some(TypeExpr::Result(_, et)) => Some(et.as_ref()),
                    _ => None,
                };
                let v = self.fresh("er");
                format!(
                    "(do let {v} ← {}; pure (Except.error {v}))",
                    self.emit_expr(e, inner_ty)
                )
            }
            Expr::Tuple(a, b, _) => self.emit_tuple(a, b, expected),
            Expr::List(es, _) => self.emit_list(es, expected),
            Expr::ListCons { head, tail, .. } => self.emit_list_cons(head, tail, expected),
            Expr::Unary { op, expr, .. } => self.emit_unary(*op, expr, expected),
            Expr::Binary { op, lhs, rhs, .. } => self.emit_binary(*op, lhs, rhs, expected),
            Expr::Field { base, field, .. } => self.emit_field(base, field),
            Expr::Try(e, _) => self.emit_try(e),
            Expr::Assert { cond, rest, .. } => self.emit_assert(cond, rest.as_deref(), expected),
            Expr::If {
                cond,
                then_br,
                else_br,
                ..
            } => self.emit_if(cond, then_br, else_br, expected),
            Expr::Let {
                pat,
                ty,
                value,
                body,
                ..
            } => self.emit_let(pat, ty.as_deref(), value, body, expected),
            Expr::Match {
                scrutinee, arms, ..
            } => self.emit_match(scrutinee, arms, expected),
            Expr::IsPat { expr, pat, .. } => self.emit_is_pat(expr, pat),
            Expr::StructLit {
                name, base, fields, ..
            } => self.emit_struct_lit(name, base.as_deref(), fields),
            Expr::CtorStruct {
                enum_name,
                variant,
                fields,
                ..
            } => self.emit_ctor_struct(enum_name, variant, fields),
            Expr::QualCall { ns, op, args, .. } => {
                let promoted = self.types.promoted_map(expr, &self.locals);
                self.emit_qual_call(ns, op, args.as_deref(), promoted.as_ref().or(expected))
            }
            Expr::Call { callee, args, .. } => self.emit_call(callee, args),
            Expr::Forall {
                var, list_id, pred, ..
            } => self.emit_quantifier(true, var, list_id, pred),
            Expr::Exists {
                var, list_id, pred, ..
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
            Expr::Discard(inner, _) => self.emit_expr(inner, expected),
            Expr::Unit(_) | Expr::Lambda { .. } | Expr::HandleEffect { .. } => {
                "(pure ())".to_owned()
            }
        }
    }

    fn emit_tuple(&mut self, a: &Expr, b: &Expr, expected: Option<&TypeExpr>) -> String {
        let (ta, tb) = match expected {
            Some(TypeExpr::Tuple(x, y, ..)) => (Some(x.as_ref()), Some(y.as_ref())),
            _ => (None, None),
        };
        let va = self.fresh("t1");
        let vb = self.fresh("t2");
        let ea = self.emit_expr(a, ta);
        let eb = self.emit_expr(b, tb);
        format!("(do let {va} ← {ea}; let {vb} ← {eb}; pure ({va}, {vb}))")
    }

    fn emit_list(&mut self, es: &[Expr], expected: Option<&TypeExpr>) -> String {
        let et = match expected {
            Some(TypeExpr::List(t)) => Some(t.as_ref()),
            _ => None,
        };
        if es.is_empty() {
            return match et {
                Some(t) => format!("(pure ([] : List {}))", lean_type(t)),
                None => "(pure [])".to_owned(),
            };
        }
        let mut lets = Vec::with_capacity(es.len());
        let mut vars = Vec::with_capacity(es.len());
        for e in es {
            let v = self.fresh("el");
            let rhs = self.emit_expr(e, et);
            lets.push(format!("let {v} ← {rhs}"));
            vars.push(v);
        }
        format!("(do {}; pure [{}])", lets.join("; "), vars.join(", "))
    }

    fn emit_list_cons(&mut self, head: &Expr, tail: &Expr, expected: Option<&TypeExpr>) -> String {
        let et = match expected {
            Some(TypeExpr::List(t)) => Some(t.as_ref()),
            _ => None,
        };
        let vh = self.fresh("hd");
        let vt = self.fresh("tl");
        let eh = self.emit_expr(head, et);
        let etl = self.emit_expr(tail, expected);
        format!("(do let {vh} ← {eh}; let {vt} ← {etl}; pure ({vh} :: {vt}))")
    }

    fn emit_unary(&mut self, op: UnOp, expr: &Expr, expected: Option<&TypeExpr>) -> String {
        match op {
            UnOp::Not => {
                let v = self.fresh("nb");
                format!(
                    "(do let {v} ← {}; pure (!{v}))",
                    self.emit_expr(expr, Some(&TypeExpr::Bool))
                )
            }
            UnOp::Neg => {
                let ty = self
                    .pick_arith_type(expr, expr, expected)
                    .or(Some(TypeExpr::Int));
                let v = self.fresh("ng");
                let e = self.emit_expr(expr, ty.as_ref());
                if self.types.mathematical && matches!(ty, Some(TypeExpr::Int)) {
                    return format!("(do let {v} ← {e}; pure (-({v} : Int)))");
                }
                self.needs_res = true;
                if ty == Some(TypeExpr::U256) {
                    return format!(
                        r#"(do let _ ← {e}; (KayoLift.kRefuse "neg-non-int" : {} KayoU256))"#,
                        self.monad_type()
                    );
                }
                let func = if matches!(ty, Some(TypeExpr::I64)) {
                    "kayoI64Neg"
                } else {
                    "KayoInt.kNeg"
                };
                format!("(do let {v} ← {e}; KayoLift.kLift ({func} {v}))")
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
        if !self.types.mathematical
            && matches!(
                op,
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem
            )
            && let Some(term) = self.mixed_int(op, lhs, rhs)
        {
            return term;
        }
        match op {
            BinOp::And | BinOp::Or | BinOp::Implies => self.emit_short_circuit(op, lhs, rhs),
            BinOp::Add | BinOp::Sub | BinOp::Mul => {
                let ty = self.pick_arith_type(lhs, rhs, expected);
                let vl = self.fresh("a");
                let vr = self.fresh("b");
                let el = self.emit_expr(lhs, ty.as_ref());
                let er = self.emit_expr(rhs, ty.as_ref());
                if self.types.mathematical && matches!(ty, Some(TypeExpr::Int)) {
                    let oper = match op {
                        BinOp::Add => "+",
                        BinOp::Sub => "-",
                        _ => "*",
                    };
                    return format!(
                        "(do let {vl} ← {el}; let {vr} ← {er}; pure (({vl} : Int) {oper} {vr}))"
                    );
                }
                self.needs_res = true;
                let is_i64 = matches!(ty, Some(TypeExpr::I64));
                let func = match (op, is_i64) {
                    (BinOp::Add, true) => "kayoI64Add",
                    (BinOp::Sub, true) => "kayoI64Sub",
                    (BinOp::Mul, true) => "kayoI64Mul",
                    (BinOp::Add, false) => "KayoInt.kAdd",
                    (BinOp::Sub, false) => "KayoInt.kSub",
                    (BinOp::Mul, false) => "KayoInt.kMul",
                    _ => unreachable!(),
                };
                format!("(do let {vl} ← {el}; let {vr} ← {er}; KayoLift.kLift ({func} {vl} {vr}))")
            }
            BinOp::Div | BinOp::Rem => self.emit_checked_div_rem(op, lhs, rhs, expected),
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                let ty = self.pick_arith_type(lhs, rhs, expected);
                let vl = self.fresh("a");
                let vr = self.fresh("b");
                let el = self.emit_expr(lhs, ty.as_ref());
                let er = self.emit_expr(rhs, ty.as_ref());
                let func = match op {
                    BinOp::BitAnd => "KayoInt.kBitAnd",
                    BinOp::BitOr => "KayoInt.kBitOr",
                    BinOp::BitXor => "KayoInt.kBitXor",
                    _ => unreachable!(),
                };
                format!("(do let {vl} ← {el}; let {vr} ← {er}; pure ({func} {vl} {vr}))")
            }
            BinOp::Shl | BinOp::Shr => self.emit_shift(op, lhs, rhs, expected),
            BinOp::Concat => {
                let vl = self.fresh("c1");
                let vr = self.fresh("c2");
                let el = self.emit_expr(lhs, expected);
                let er = self.emit_expr(rhs, expected);
                format!(
                    "(do let {vl} ← {el}; let {vr} ← {er}; pure (KayoConcat.kConcat {vl} {vr}))"
                )
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                self.emit_comparison(op, lhs, rhs)
            }
        }
    }

    fn emit_comparison(&mut self, op: BinOp, lhs: &Expr, rhs: &Expr) -> String {
        let ty = self.pick_cmp_type(lhs, rhs);
        let vl = self.fresh("l");
        let vr = self.fresh("r");
        let mixed_wide = ty == Some(TypeExpr::Int)
            && [lhs, rhs]
                .iter()
                .any(|x| self.types.infer_expr(x, &self.locals) == Some(TypeExpr::U256));
        self.needs_coercion |= mixed_wide;
        let mut operand = |e: &Expr, var: String| {
            if mixed_wide {
                if self.types.infer_expr(e, &self.locals) == Some(TypeExpr::U256) {
                    return (
                        self.emit_expr(e, Some(&TypeExpr::U256)),
                        format!("(Int.ofNat {var}.val)"),
                    );
                }
                if !matches!(op, BinOp::Eq | BinOp::Ne) {
                    return (
                        self.emit_expr(e, ty.as_ref()),
                        format!("({var} % (2^256 : Int))"),
                    );
                }
            }
            if matches!(e, Expr::Int(..)) && ty == Some(TypeExpr::Int) {
                return (self.emit_typed(e, ty.as_ref()), var);
            }
            (self.emit_expr(e, ty.as_ref()), var)
        };
        let (el, left) = operand(lhs, vl.clone());
        let (er, right) = operand(rhs, vr.clone());
        let cmp = match op {
            BinOp::Eq => format!("({left} == {right})"),
            BinOp::Ne => format!("({left} != {right})"),
            BinOp::Lt => format!("(decide ({left} < {right}))"),
            BinOp::Le => format!("(decide ({left} <= {right}))"),
            BinOp::Gt => format!("(decide ({left} > {right}))"),
            BinOp::Ge => format!("(decide ({left} >= {right}))"),
            _ => unreachable!(),
        };
        format!("(do let {vl} ← {el}; let {vr} ← {er}; pure {cmp})")
    }

    fn emit_checked_div_rem(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        expected: Option<&TypeExpr>,
    ) -> String {
        let ty = self.pick_arith_type(lhs, rhs, expected);
        let vl = self.fresh("a");
        let vr = self.fresh("b");
        let el = self.emit_expr(lhs, ty.as_ref());
        let er = self.emit_expr(rhs, ty.as_ref());
        if self.types.mathematical && matches!(ty, Some(TypeExpr::Int)) {
            let oper = if op == BinOp::Div { "/" } else { "%" };
            return format!(
                "(do let {vl} ← {el}; let {vr} ← {er}; pure (({vl} : Int) {oper} {vr}))"
            );
        }
        self.needs_res = true;
        let is_i64 = matches!(ty, Some(TypeExpr::I64));
        let func = match (op, is_i64) {
            (BinOp::Div, true) => "kayoI64Div",
            (BinOp::Rem, true) => "kayoI64Rem",
            (BinOp::Div, false) => "KayoInt.kDiv",
            _ => "KayoInt.kRem",
        };
        format!("(do let {vl} ← {el}; let {vr} ← {er}; KayoLift.kLift ({func} {vl} {vr}))")
    }

    fn emit_shift(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        expected: Option<&TypeExpr>,
    ) -> String {
        let ty = self.pick_arith_type(lhs, lhs, expected);
        let count = self
            .types
            .infer_expr(rhs, &self.locals)
            .filter(is_int_type)
            .unwrap_or(TypeExpr::U64);
        let vl = self.fresh("a");
        let vr = self.fresh("b");
        let el = self.emit_expr(lhs, ty.as_ref());
        let er = self.emit_expr(rhs, Some(&count));
        let func = if op == BinOp::Shl {
            "KayoInt.kShl"
        } else {
            "KayoInt.kShr"
        };
        let shift = if ty == Some(TypeExpr::U256) && matches!(count, TypeExpr::Int | TypeExpr::I64)
        {
            format!("if {vr} < 0 then 256 else {vr}.toNat")
        } else {
            format!("KayoInt.kToNat {vr}")
        };
        let result = if ty == Some(TypeExpr::I64) && op == BinOp::Shl {
            format!("(BitVec.ofInt 64 {vl} <<< kayoHostShift ({shift})).toInt")
        } else {
            format!("({func} {vl} ({shift}))")
        };
        format!("(do let {vl} ← {el}; let {vr} ← {er}; pure {result})")
    }

    fn emit_short_circuit(&mut self, op: BinOp, lhs: &Expr, rhs: &Expr) -> String {
        let vl = self.fresh("sc");
        let el = self.emit_expr(lhs, Some(&TypeExpr::Bool));
        let er = self.emit_expr(rhs, Some(&TypeExpr::Bool));
        match op {
            BinOp::And => format!("(do let {vl} ← {el}; if {vl} then {er} else pure false)"),
            BinOp::Or => format!("(do let {vl} ← {el}; if {vl} then pure true else {er})"),
            BinOp::Implies => format!("(do let {vl} ← {el}; if {vl} then {er} else pure true)"),
            _ => unreachable!(),
        }
    }

    fn emit_field(&mut self, base: &Expr, field: &str) -> String {
        let bt = self.types.infer_expr(base, &self.locals);
        let vb = self.fresh("fb");
        let eb = self.emit_expr(base, None);
        if matches!(field, "0" | "1") {
            let proj = if field == "0" { "fst" } else { "snd" };
            return format!("(do let {vb} ← {eb}; pure ({vb}).{proj})");
        }
        if matches!(bt, Some(TypeExpr::Trace(_) | TypeExpr::List(_)))
            || field == "last"
            || field == "first"
        {
            return match field {
                "last" => format!("(do let {vb} ← {eb}; KayoLift.kLift (kayoListLast {vb}))"),
                "first" => format!("(do let {vb} ← {eb}; KayoLift.kLift (kayoListFirst {vb}))"),
                _ => format!("(do let {vb} ← {eb}; pure ({vb}).{})", lean_ident(field)),
            };
        }
        format!("(do let {vb} ← {eb}; pure ({vb}).{})", lean_ident(field))
    }

    fn emit_try(&mut self, e: &Expr) -> String {
        self.needs_res = true;
        let v = self.fresh("tr");
        let ev = self.emit_expr(e, None);
        if self.function.is_none() && self.monad == LeanMonad::Opt {
            return format!("(do let {v} ← {ev}; KayoRule.unwrap {v})");
        }
        if self
            .function
            .is_some_and(|n| self.types.timeout.contains(n))
        {
            let op = if self.monad == LeanMonad::Opt {
                "opt"
            } else {
                "err"
            };
            return format!("(do let {v} ← {ev}; KayoBody.{op} {v})");
        }
        match self.monad {
            LeanMonad::Opt => format!("(do let {v} ← {ev}; kayoUnwrapOpt {v})"),
            LeanMonad::Err => format!("(do let {v} ← {ev}; kayoUnwrapErr {v})"),
            LeanMonad::Res => format!(
                "(do let {v} ← {ev}; match {v} with | Option.some x => pure x | Option.none => KayoLift.kRefuse \"try-none\")"
            ),
        }
    }

    fn emit_assert(
        &mut self,
        cond: &Expr,
        rest: Option<&Expr>,
        expected: Option<&TypeExpr>,
    ) -> String {
        let vc = self.fresh("as");
        let ec = self.emit_expr(cond, Some(&TypeExpr::Bool));
        let next = rest.map_or_else(|| "(pure true)".to_owned(), |r| self.emit_expr(r, expected));
        format!(
            "(do let {vc} ← {ec}; if {vc} then {next} else KayoLift.kRefuse \"assertion-failed\")"
        )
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
                    .filter(|t| !type_has_placeholder_int(t))
            })
            .or_else(|| {
                self.types
                    .infer_expr(else_br, &self.locals)
                    .filter(|t| !type_has_placeholder_int(t))
            })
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
        let eff = expected.or_else(|| {
            br_ty
                .as_ref()
                .filter(|t| !matches!(t, TypeExpr::Result(_, _)))
        });
        let vc = self.fresh("if");
        let ec = self.emit_expr(cond, Some(&TypeExpr::Bool));
        let et = self.emit_expr(then_br, eff);
        let ee = self.emit_expr(else_br, eff);
        format!("(do let {vc} ← {ec}; if {vc} then {et} else {ee})")
    }

    fn emit_let(
        &mut self,
        pat: &Pat,
        ann_ty: Option<&TypeExpr>,
        value: &Expr,
        body: &Expr,
        expected: Option<&TypeExpr>,
    ) -> String {
        let vty = ann_ty.cloned().or_else(|| {
            // An untyped seed/default literal is polymorphic. Lean infers its width
            // from the fold body or map values, so it cannot establish a mixed Int op.
            let inferred = self.types.infer_expr(value, &self.locals)?;
            let default_literal = match value {
                Expr::ListFold { init, .. } => matches!(init.as_ref(), Expr::Int(..)),
                Expr::QualCall {
                    ns,
                    op,
                    args: Some(args),
                    ..
                } if matches!(ns.as_str(), "Map" | "List") && op == "get_or" => {
                    matches!(args.last(), Some(Expr::Int(..)))
                        && args
                            .first()
                            .and_then(|e| self.types.infer_expr(e, &self.locals))
                            .is_none()
                }
                _ => false,
            };
            (inferred != TypeExpr::Int || !default_literal).then_some(inferred)
        });
        let ev = self.emit_expr(value, ann_ty);
        let vv = self.fresh("lv");
        let saved = self.locals.clone();
        if let Some(ref ty) = vty {
            self.types.bind_pat_types(pat, ty, &mut self.locals);
        }
        let eb = self.emit_expr(body, expected);
        self.locals = saved;
        let mut bound = BTreeSet::new();
        let fail = "(KayoLift.kRefuse \"let-pattern-mismatch\")";
        let matched = self.emit_pat_cps(&vv, pat, vty.as_ref(), &mut bound, &eb, fail);
        self.needs_res |= matched.contains(fail);
        if let Some(t) = ann_ty {
            format!("(do let {vv} : {} ← {ev}; {matched})", lean_type(t))
        } else {
            format!("(do let {vv} ← {ev}; {matched})")
        }
    }

    fn monad_type(&self) -> &'static str {
        if let Some(n) = self.function {
            if self.types.pure.contains(n) {
                "Id"
            } else if self.types.timeout.contains(n) {
                "KayoBody _ _ _"
            } else {
                match self.monad {
                    LeanMonad::Res => "KayoRes",
                    LeanMonad::Opt => "KayoOpt",
                    LeanMonad::Err => "KayoErr _",
                }
            }
        } else if self.monad == LeanMonad::Opt {
            "KayoRule"
        } else {
            "Outcome"
        }
    }

    fn match_type(&self, arms: &[(Pat, Expr)], sty: Option<&TypeExpr>) -> Option<TypeExpr> {
        for strict in [true, false] {
            for (pat, body) in arms {
                let mut locals = self.locals.clone();
                if let Some(ty) = sty {
                    self.types.bind_pat_types(pat, ty, &mut locals);
                }
                if let Some(ty) = self.types.infer_expr(body, &locals)
                    && ty != TypeExpr::Int
                    && (!strict || !type_has_placeholder_int(&ty))
                {
                    return Some(ty);
                }
            }
        }
        None
    }

    fn emit_match(
        &mut self,
        scrutinee: &Expr,
        arms: &[(Pat, Expr)],
        expected: Option<&TypeExpr>,
    ) -> String {
        let cov = crate::lang::usefulness::analyze_match(arms, &self.types.enums);
        let sty = self.types.infer_expr(scrutinee, &self.locals);
        let arm_ty = expected
            .cloned()
            .or_else(|| self.match_type(arms, sty.as_ref()));
        let eff = expected.or_else(|| {
            arm_ty
                .as_ref()
                .filter(|t| !matches!(t, TypeExpr::Result(_, _)))
        });
        let es = self.emit_expr(scrutinee, None);
        let (v, bind) = if let Expr::Var(n, _) = scrutinee {
            (lean_ident(n), false)
        } else {
            (self.fresh("scrut"), true)
        };
        let mut branches = Vec::new();
        let mut guarded = false;
        for (pat, arm) in arms {
            let saved = self.locals.clone();
            if let Some(ty) = &sty {
                self.types.bind_pat_types(pat, ty, &mut self.locals);
            }
            let body = self.emit_expr(arm, eff);
            self.locals = saved;
            let pattern = crate::lang::usefulness::expand_or(pat)
                .iter()
                .map(|alt| Self::native_pat(self.types, alt, &mut BTreeSet::new()))
                .collect::<Option<Vec<_>>>()
                .map(|ps| ps.join(" | "));
            guarded |= pattern.is_none();
            branches.push((pat, pattern, body));
        }
        let fail = "(KayoLift.kRefuse \"non-exhaustive-match\")";
        let term = if guarded {
            let mut tail = fail.to_owned();
            for (p, pattern, body) in branches.into_iter().rev() {
                if let Some(pat) = pattern {
                    tail = if matches!(p, Pat::Wild(_) | Pat::Var(..)) {
                        format!("(match {v} with | {pat} => {body})")
                    } else {
                        format!("(match {v} with | {pat} => {body} | _ => {tail})")
                    };
                } else {
                    let next = self.fresh("next");
                    let mut bound = BTreeSet::new();
                    let step = self.emit_pat_cps(
                        &v,
                        p,
                        sty.as_ref(),
                        &mut bound,
                        &body,
                        &format!("({next} ())"),
                    );
                    if step.contains(&next) {
                        let m = self.monad_type();
                        tail = format!("(let {next} : Unit → {m} _ := fun _ => {tail}; {step})");
                    } else {
                        tail = step;
                    }
                }
            }
            self.needs_res |= tail.contains(fail);
            tail
        } else {
            let mut result = format!("(match {v} with");
            for (_, p, body) in branches {
                let _ = write!(result, " | {} => {body}", p.unwrap_or_default());
            }
            if cov.needs_fallback {
                self.needs_res = true;
                let _ = write!(result, " | _ => {fail}");
            }
            result.push(')');
            result
        };
        if bind {
            format!("(do let {v} ← {es}; {term})")
        } else {
            term
        }
    }

    pub(super) fn native_pat(
        types: &TypeCtx,
        p: &Pat,
        bound: &mut BTreeSet<String>,
    ) -> Option<String> {
        Some(match p {
            Pat::Wild(_) => "_".to_owned(),
            Pat::Var(n, _) if bound.insert(n.clone()) => lean_ident(n),
            Pat::At(n, p, _) if bound.insert(n.clone()) => {
                format!("({}@{})", lean_ident(n), Self::native_pat(types, p, bound)?)
            }
            Pat::Bool(b, _) => b.to_string(),
            Pat::Str(s, _) => lean_str_lit(s),
            Pat::Int(n, _) if *n >= 0 => n.to_string(),
            Pat::Int(n, _) => format!("({n})"),
            Pat::BigInt(n, _) => format!("(KayoU256.mk {})", n.to_dec_string()),
            Pat::None(_) => "Option.none".to_owned(),
            Pat::Some(p, _) => format!("(Option.some {})", Self::native_pat(types, p, bound)?),
            Pat::Ok(p, _) => format!("(Except.ok {})", Self::native_pat(types, p, bound)?),
            Pat::Err(p, _) => format!("(Except.error {})", Self::native_pat(types, p, bound)?),
            Pat::ListEmpty(_) => "[]".to_owned(),
            Pat::ListSingle(p, _) => format!("[{}]", Self::native_pat(types, p, bound)?),
            Pat::ListCons { head, tail, .. } => format!(
                "({} :: {})",
                Self::native_pat(types, head, bound)?,
                Self::native_pat(types, tail, bound)?
            ),
            Pat::Tuple(a, b, _) => format!(
                "({}, {})",
                Self::native_pat(types, a, bound)?,
                Self::native_pat(types, b, bound)?
            ),
            Pat::Ctor {
                enum_name,
                variant,
                args,
                ..
            } => {
                let ps = args
                    .iter()
                    .map(|p| Self::native_pat(types, p, bound))
                    .collect::<Option<Vec<_>>>()?;
                let state = if types.machines.contains_key(enum_name) {
                    "State"
                } else {
                    ""
                };
                format!("({enum_name}{state}.{variant} {})", ps.join(" "))
            }
            Pat::CtorStruct {
                enum_name,
                variant,
                fields,
                ..
            } => {
                let state = if types.machines.contains_key(enum_name) {
                    "State"
                } else {
                    ""
                };
                let mut pat = format!("({enum_name}{state}.{variant}");
                for field in fields {
                    let (name, sub) = match field {
                        FieldPat::Named(n, p) => (n, Self::native_pat(types, p, bound)?),
                        FieldPat::Shorthand(n) if bound.insert(n.clone()) => (n, lean_ident(n)),
                        FieldPat::Shorthand(_) => return None,
                        FieldPat::Rest => continue,
                    };
                    let _ = write!(pat, " ({} := {sub})", lean_ident(name));
                }
                format!("{pat} ..)")
            }
            Pat::Struct { fields, .. } => {
                let mut ps = vec![];
                for field in fields {
                    match field {
                        FieldPat::Named(n, pat) => ps.push(format!(
                            "{} := {}",
                            lean_ident(n),
                            Self::native_pat(types, pat, bound)?
                        )),
                        FieldPat::Shorthand(n) if bound.insert(n.clone()) => ps.push(lean_ident(n)),
                        FieldPat::Rest => (),
                        FieldPat::Shorthand(_) => return None,
                    }
                }
                ps.push("..".to_owned());
                format!("{{ {} }}", ps.join(", "))
            }
            _ => return None,
        })
    }

    fn emit_is_pat(&mut self, expr: &Expr, pat: &Pat) -> String {
        let sty = self.types.infer_expr(expr, &self.locals);
        let es = self.emit_expr(expr, None);
        let sv = self.fresh("is");
        let mut bound = BTreeSet::new();
        let check = self.emit_pat_cps(
            &sv,
            pat,
            sty.as_ref(),
            &mut bound,
            "(pure true)",
            "(pure false)",
        );
        format!("(do let {sv} ← {es}; {check})")
    }

    fn emit_struct_lit(
        &mut self,
        name: &str,
        base: Option<&Expr>,
        fields: &[(String, Expr)],
    ) -> String {
        let ftypes = self.types.structs.get(name).cloned();
        let tparams: Vec<String> = self
            .core
            .structs
            .iter()
            .find(|s| s.name == name)
            .map(|s| s.type_params.clone())
            .unwrap_or_default();
        let ty_annot = if tparams.is_empty() {
            name.to_owned()
        } else {
            format!("{name}{}", " _".repeat(tparams.len()))
        };
        let mut lets = Vec::new();
        let base_var = base.map(|b| {
            let bv = self.fresh("sb");
            let eb = self.emit_expr(b, Some(&TypeExpr::Named(name.to_owned(), Vec::new())));
            lets.push(format!("let {bv} ← {eb}"));
            bv
        });
        let mut assigns = Vec::with_capacity(fields.len());
        for (k, e) in fields {
            let fty = ftypes.as_ref().and_then(|m| m.get(k)).filter(
                |ty| !matches!(ty, TypeExpr::Named(n, _) if tparams.iter().any(|tp| tp == n)),
            );
            let fv = self.fresh("sf");
            let ef = self.emit_expr(e, fty);
            lets.push(format!("let {fv} ← {ef}"));
            assigns.push(format!("{} := {fv}", lean_ident(k)));
        }
        let ctor = match base_var {
            Some(bv) => format!("({{ {bv} with {} }} : {ty_annot})", assigns.join(", ")),
            None => format!("({{ {} }} : {ty_annot})", assigns.join(", ")),
        };
        if lets.is_empty() {
            format!("(pure {ctor})")
        } else {
            format!("(do {}; pure {ctor})", lets.join("; "))
        }
    }

    fn emit_ctor_struct(
        &mut self,
        enum_name: &str,
        variant: &str,
        fields: &[(String, Expr)],
    ) -> String {
        let ordered = self.ctor_struct_field_order(enum_name, variant);
        let owner = if self.types.machines.contains_key(enum_name) {
            format!("{enum_name}State")
        } else {
            enum_name.to_owned()
        };
        let mut lets = Vec::new();
        let mut args = Vec::new();
        for (fname, fty) in &ordered {
            let expr = fields.iter().find(|(k, _)| k == fname).map(|(_, e)| e);
            if let Some(e) = expr {
                let fv = self.fresh("cf");
                let ef = self.emit_expr(e, Some(fty));
                lets.push(format!("let {fv} ← {ef}"));
                args.push(fv);
            }
        }
        let app = if args.is_empty() {
            format!("{owner}.{variant}")
        } else {
            format!("({owner}.{variant} {})", args.join(" "))
        };
        if lets.is_empty() {
            format!("(pure {app})")
        } else {
            format!("(do {}; pure {app})", lets.join("; "))
        }
    }

    fn emit_qual_call(
        &mut self,
        ns: &str,
        op: &str,
        args: Option<&[Expr]>,
        expected: Option<&TypeExpr>,
    ) -> String {
        let Some(as_) = args else {
            let owner = if self.types.machines.contains_key(ns) {
                format!("{ns}State")
            } else {
                ns.to_owned()
            };
            return format!("(pure {owner}.{op})");
        };
        if let Some(wty) = width_ns_type(ns) {
            return self.emit_width_call(ns, op, &wty, as_);
        }
        if let Some(builtin) = self.emit_builtin_qual(ns, op, as_, expected) {
            return builtin;
        }
        self.emit_hook_or_ctor_qual(ns, op, as_)
    }

    fn emit_width_unary_call(&mut self, ns: &str, op: &str, wty: &TypeExpr, arg: &Expr) -> String {
        let v0 = self.fresh("w0");
        let arg_ty = match (ns, op) {
            ("U256", "from_u64") => TypeExpr::U64,
            ("U256", "from_int") => TypeExpr::Int,
            ("U256", "from_hex") => TypeExpr::Str,
            _ => wty.clone(),
        };
        let e0 = self.emit_numeric_arg(arg, Some(&arg_ty));
        let conv = match (ns, op) {
            ("U8" | "U64", "to_u32") => format!("(UInt32.ofNat {v0}.toNat)"),
            ("U8" | "U16" | "U32", "to_u64") => format!("(UInt64.ofNat {v0}.toNat)"),
            ("U8" | "U64", "to_u256") | ("U256", "from_u64") => {
                format!("(⟨{v0}.toNat⟩ : KayoU256)")
            }
            ("U8" | "U16" | "U32" | "U64", "to_int") => format!("(Int.ofNat {v0}.toNat)"),
            ("U32" | "U64", "to_u8") => format!("(UInt8.ofNat {v0}.toNat)"),
            ("U64", "to_i64") => format!("(kayoU64ToI64 {v0})"),
            ("I64", "to_u64") => format!("(kayoI64ToU64 {v0})"),
            ("U8" | "U16" | "U32" | "U64" | "I64", "to_str") => {
                format!("(toString ({v0} : {}))", lean_type(wty))
            }
            ("U256", "from_int") => format!("(kayoIntToU256 {v0})"),
            ("U256", "to_u8") => format!("(UInt8.ofNat {v0}.val)"),
            ("U256", "to_u64") => format!("(UInt64.ofNat {v0}.val)"),
            ("U256", "to_int") => signed_int(&v0),
            ("U256", "to_str") => format!("(KayoU256.toStr {v0})"),
            ("U256", "to_hex") => format!("(KayoU256.toHex {v0})"),
            ("U256", "from_hex") => format!("(KayoU256.fromHex {v0})"),
            _ => v0.clone(),
        };
        format!("(do let {v0} ← {e0}; pure {conv})")
    }

    fn emit_width_call(&mut self, ns: &str, op: &str, wty: &TypeExpr, as_: &[Expr]) -> String {
        if let [arg] = as_ {
            return self.emit_width_unary_call(ns, op, wty, arg);
        }
        let [a, b] = as_ else {
            self.needs_res = true;
            return r#"(KayoLift.kRefuse "unknown-width-op")"#.to_owned();
        };
        let v0 = self.fresh("w0");
        let v1 = self.fresh("w1");
        let mut operand = |arg: &Expr| {
            if matches!(op, "wrapping_add" | "wrapping_sub" | "wrapping_mul")
                && matches!(
                    wty,
                    TypeExpr::U8 | TypeExpr::U16 | TypeExpr::U32 | TypeExpr::U64
                )
                && matches!(
                    self.types.infer_expr(arg, &self.locals),
                    Some(TypeExpr::Int | TypeExpr::I64)
                )
                && !matches!(arg, Expr::Int(0.., _))
            {
                self.needs_coercion = true;
                let value = self.fresh("int");
                let term = self.emit_expr(arg, Some(&TypeExpr::Int));
                format!(
                    "(do let {value} ← {term}; pure ({}.ofInt {value}))",
                    lean_type(wty)
                )
            } else {
                self.emit_expr(arg, Some(wty))
            }
        };
        let e0 = operand(a);
        let e1 = operand(b);
        let expr = match op {
            "wrapping_add" => format!("(kayoWrapAdd{ns} {v0} {v1})"),
            "wrapping_sub" => format!("(kayoWrapSub{ns} {v0} {v1})"),
            "wrapping_mul" => format!("(kayoWrapMul{ns} {v0} {v1})"),
            "checked_add" if ns == "I64" => format!("(kayoI64CheckedAdd {v0} {v1})"),
            "checked_sub" if ns == "I64" => format!("(kayoI64CheckedSub {v0} {v1})"),
            "checked_mul" if ns == "I64" => format!("(kayoI64CheckedMul {v0} {v1})"),
            "checked_div" if ns == "I64" => format!("(kayoI64CheckedDiv {v0} {v1})"),
            "checked_rem" if ns == "I64" => format!("(kayoI64CheckedRem {v0} {v1})"),
            "saturating_add" if ns == "I64" => format!("(kayoI64SaturatingAdd {v0} {v1})"),
            "saturating_sub" if ns == "I64" => format!("(kayoI64SaturatingSub {v0} {v1})"),
            "saturating_mul" if ns == "I64" => format!("(kayoI64SaturatingMul {v0} {v1})"),
            "checked_add" => format!("(kayoCheckedAdd {v0} {v1})"),
            "checked_sub" => format!("(kayoCheckedSub {v0} {v1})"),
            "checked_mul" => format!("(kayoCheckedMul {v0} {v1})"),
            "checked_div" => format!("(kayoCheckedDiv {v0} {v1})"),
            "checked_rem" => format!("(kayoCheckedRem {v0} {v1})"),
            "trunc_div" | "trunc_rem" => {
                self.needs_res = true;
                let func = match (op, ns == "I64") {
                    ("trunc_div", true) => "kayoI64TruncDiv",
                    ("trunc_rem", true) => "kayoI64TruncRem",
                    ("trunc_div", false) => "KayoInt.kTruncDiv",
                    _ => "KayoInt.kTruncRem",
                };
                return format!(
                    "(do let {v0} ← {e0}; let {v1} ← {e1}; KayoLift.kLift ({func} {v0} {v1}))"
                );
            }
            "saturating_add" => format!("(kayoSatAdd{ns} {v0} {v1})"),
            "saturating_sub" => format!("(kayoSatSub {v0} {v1})"),
            "saturating_mul" => format!("(kayoSatMul{ns} {v0} {v1})"),
            _ => {
                self.needs_res = true;
                return format!(
                    r#"(do let _ ← {e0}; let _ ← {e1}; let bad : {} ← KayoLift.kRefuse "unknown-width-op"; pure bad)"#,
                    lean_type(wty)
                );
            }
        };
        format!("(do let {v0} ← {e0}; let {v1} ← {e1}; pure {expr})")
    }

    fn emit_builtin_qual(
        &mut self,
        ns: &str,
        op: &str,
        as_: &[Expr],
        expected: Option<&TypeExpr>,
    ) -> Option<String> {
        match ns {
            "Map" => self.emit_map_builtin_qual(op, as_, expected),
            "Set" if matches!(op, "empty" | "insert" | "contains" | "len") => {
                Some(self.emit_set_builtin_qual(op, as_, expected))
            }
            "List" | "Str" => self.emit_list_str_builtin_qual(ns, op, as_, expected),
            "Bytes" | "Int" => self.emit_bytes_int_builtin_qual(ns, op, as_),
            _ => None,
        }
    }

    fn emit_numeric_arg(&mut self, arg: &Expr, expected: Option<&TypeExpr>) -> String {
        if let Some(ty) = expected
            && is_int_type(ty)
            && *ty != TypeExpr::Int
            && !matches!(arg, Expr::Int(..))
            && self.types.infer_expr(arg, &self.locals) == Some(TypeExpr::Int)
        {
            let raw = self.emit_expr(arg, Some(&TypeExpr::Int));
            let v = self.fresh("arg");
            let cast = match ty {
                TypeExpr::U256 => format!("kayoIntToU256 {v}"),
                TypeExpr::I64 => format!("kayoU64ToI64 (kayoI64ToU64 {v})"),
                _ => format!("{}.ofNat (kayoI64ToU64 {v}).toNat", lean_type(ty)),
            };
            return format!("(do let {v} ← {raw}; pure ({cast}))");
        }
        self.emit_expr(arg, expected)
    }

    fn emit_checked_probe(&mut self, op: &str, args: &[Expr], key: &TypeExpr) -> String {
        let m = self.emit_expr(&args[0], None);
        let k = self.emit_expr(&args[1], Some(&TypeExpr::Int));
        let vm = self.fresh("map");
        let vk = self.fresh("key");
        let (probe, valid) = if *key == TypeExpr::I64 {
            (vk.clone(), format!("-(2^63) ≤ {vk} ∧ {vk} < 2^63"))
        } else {
            let p = format!("({}.ofNat {vk}.toNat)", lean_type(key));
            let valid = format!("Int.ofNat {p}.toNat = {vk}");
            (p, valid)
        };
        let action = if op == "get_or" {
            let ty = self.types.infer_expr(&args[0], &self.locals);
            let vt = match &ty {
                Some(TypeExpr::Map(_, v)) => Some(v.as_ref()),
                _ => None,
            };
            let d = self.emit_expr(&args[2], vt);
            format!("let d ← {d}; pure (if {valid} then KayoMap.getOr {vm} {probe} d else d)")
        } else {
            let miss = match op {
                "remove" => &vm,
                "contains" => "false",
                _ => "none",
            };
            format!("pure (if {valid} then KayoMap.{op} {vm} {probe} else {miss})")
        };
        format!("(do let {vm} ← {m}; let {vk} ← {k}; {action})")
    }

    fn emit_map_builtin_qual(
        &mut self,
        op: &str,
        as_: &[Expr],
        expected: Option<&TypeExpr>,
    ) -> Option<String> {
        if matches!(op, "get" | "get_or" | "remove" | "contains")
            && let Some(key) = self.types.checked_map_probe(as_, &self.locals)
        {
            return Some(self.emit_checked_probe(op, as_, &key));
        }
        let out = match op {
            "empty" => match expected {
                Some(TypeExpr::Map(k, v)) => {
                    format!(
                        "(pure (KayoMap.empty : KayoMap {} {}))",
                        lean_type(k),
                        lean_type(v)
                    )
                }
                _ => "(pure KayoMap.empty)".to_owned(),
            },
            "insert" => {
                let mty = expected
                    .cloned()
                    .or_else(|| self.types.infer_expr(&as_[0], &self.locals));
                let (kt, vt) = match &mty {
                    Some(TypeExpr::Map(k, v)) => (Some(k.as_ref()), Some(v.as_ref())),
                    _ => (None, None),
                };
                let (vm, vk, vv) = (self.fresh("m"), self.fresh("k"), self.fresh("v"));
                let em = if self.types.widens_keys(&as_[0], mty.as_ref(), &self.locals) {
                    let raw = self.emit_expr(&as_[0], None);
                    if matches!(self.types.infer_expr(&as_[0], &self.locals), Some(TypeExpr::Map(k, _)) if *k == TypeExpr::I64)
                    {
                        raw
                    } else {
                        format!(
                            "(do let m ← {raw}; pure (KayoMap.mk (m.entries.map fun p => (Int.ofNat (KayoInt.kToNat p.1), p.2))))"
                        )
                    }
                } else {
                    self.emit_expr(&as_[0], mty.as_ref())
                };
                let (ek, ev) = (
                    self.emit_numeric_arg(&as_[1], kt),
                    self.emit_expr(&as_[2], vt),
                );
                format!(
                    "(do let {vm} ← {em}; let {vk} ← {ek}; let {vv} ← {ev}; pure (KayoMap.insert {vm} {vk} {vv}))"
                )
            }
            "entries" => {
                let vm = self.fresh("m");
                format!(
                    "(do let {vm} ← {}; pure {vm}.entries)",
                    self.emit_expr(&as_[0], None)
                )
            }
            "get" | "remove" | "contains" => {
                let mty = self.types.infer_expr(&as_[0], &self.locals);
                let kt = match &mty {
                    Some(TypeExpr::Map(k, _)) => Some(k.as_ref()),
                    _ => None,
                };
                let (vm, vk) = (self.fresh("m"), self.fresh("k"));
                let em = self.emit_expr(&as_[0], if op == "remove" { expected } else { None });
                let ek = self.emit_numeric_arg(&as_[1], kt);
                format!("(do let {vm} ← {em}; let {vk} ← {ek}; pure (KayoMap.{op} {vm} {vk}))")
            }
            "get_or" => {
                let mty = self.types.infer_expr(&as_[0], &self.locals);
                let (kt, vt) = match &mty {
                    Some(TypeExpr::Map(k, v)) => (Some(k.as_ref()), Some(v.as_ref())),
                    _ => (None, expected),
                };
                let (vm, vk, vd) = (self.fresh("m"), self.fresh("k"), self.fresh("d"));
                let em = self.emit_expr(&as_[0], None);
                let ek = self.emit_numeric_arg(&as_[1], kt);
                let ed = self.emit_expr(&as_[2], vt.or(expected));
                format!(
                    "(do let {vm} ← {em}; let {vk} ← {ek}; let {vd} ← {ed}; pure (KayoMap.getOr {vm} {vk} {vd}))"
                )
            }
            "len" => {
                let vm = self.fresh("m");
                format!(
                    "(do let {vm} ← {}; pure (KayoMap.len {vm}))",
                    self.emit_expr(&as_[0], None)
                )
            }
            _ => return None,
        };
        Some(out)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive lowering of related syntax forms"
    )]
    fn emit_list_str_builtin_qual(
        &mut self,
        ns: &str,
        op: &str,
        as_: &[Expr],
        expected: Option<&TypeExpr>,
    ) -> Option<String> {
        if ns == "Str" {
            return self.emit_str_builtin_qual(op, as_, expected);
        }
        let out = match (ns, op) {
            ("List", "len") => {
                let v = self.fresh("l");
                format!(
                    "(do let {v} ← {}; pure (UInt64.ofNat {v}.length))",
                    self.emit_expr(&as_[0], None)
                )
            }
            ("List", "is_empty") => {
                let vl = self.fresh("l");
                format!(
                    "(do let {vl} ← {}; pure {vl}.isEmpty)",
                    self.emit_expr(&as_[0], None)
                )
            }
            ("List", "head") => {
                let vl = self.fresh("l");
                format!(
                    "(do let {vl} ← {}; pure {vl}.head?)",
                    self.emit_expr(&as_[0], None)
                )
            }
            ("List", "tail") => {
                let vl = self.fresh("l");
                format!(
                    "(do let {vl} ← {}; pure {vl}.tail)",
                    self.emit_expr(&as_[0], expected)
                )
            }
            ("List", "push") => {
                let et = match expected {
                    Some(TypeExpr::List(t)) => Some(t.as_ref()),
                    _ => None,
                };
                let (vl, ve) = (self.fresh("l"), self.fresh("e"));
                format!(
                    "(do let {vl} ← {}; let {ve} ← {}; pure ({vl} ++ [{ve}]))",
                    self.emit_expr(&as_[0], expected),
                    self.emit_expr(&as_[1], et)
                )
            }
            ("List", "get") => {
                let (vl, vi) = (self.fresh("l"), self.fresh("i"));
                format!(
                    "(do let {vl} ← {}; let {vi} ← {}; pure (kayoListGet {vl} {vi}))",
                    self.emit_expr(&as_[0], None),
                    self.emit_expr(&as_[1], Some(&TypeExpr::U64))
                )
            }
            ("List", "get_or") => {
                let lty = self.types.infer_expr(&as_[0], &self.locals);
                let et = match &lty {
                    Some(TypeExpr::List(t)) => Some(t.as_ref()),
                    _ => expected,
                };
                let (vl, vi, vd) = (self.fresh("l"), self.fresh("i"), self.fresh("d"));
                format!(
                    "(do let {vl} ← {}; let {vi} ← {}; let {vd} ← {}; pure (kayoListGetOr {vl} {vi} {vd}))",
                    self.emit_expr(&as_[0], None),
                    self.emit_expr(&as_[1], Some(&TypeExpr::U64)),
                    self.emit_expr(&as_[2], et.or(expected))
                )
            }
            ("List", "set") => {
                let lty = expected
                    .cloned()
                    .or_else(|| self.types.infer_expr(&as_[0], &self.locals));
                let et = match &lty {
                    Some(TypeExpr::List(t)) => Some(t.as_ref()),
                    _ => None,
                };
                let (vl, vi, vv) = (self.fresh("l"), self.fresh("i"), self.fresh("v"));
                format!(
                    "(do let {vl} ← {}; let {vi} ← {}; let {vv} ← {}; pure (kayoListSet {vl} {vi} {vv}))",
                    self.emit_expr(&as_[0], lty.as_ref()),
                    self.emit_expr(&as_[1], Some(&TypeExpr::U64)),
                    self.emit_expr(&as_[2], et)
                )
            }
            ("List", "take" | "drop") => {
                let (vl, vn) = (self.fresh("l"), self.fresh("n"));
                let helper = if op == "take" {
                    "kayoListTake"
                } else {
                    "kayoListDrop"
                };
                format!(
                    "(do let {vl} ← {}; let {vn} ← {}; pure ({helper} {vl} {vn}))",
                    self.emit_expr(&as_[0], expected),
                    self.emit_expr(&as_[1], Some(&TypeExpr::U64))
                )
            }
            ("List", "reverse") => {
                let vl = self.fresh("l");
                format!(
                    "(do let {vl} ← {}; pure {vl}.reverse)",
                    self.emit_expr(&as_[0], expected)
                )
            }
            ("List", "concat") => {
                let (va, vb) = (self.fresh("a"), self.fresh("b"));
                format!(
                    "(do let {va} ← {}; let {vb} ← {}; pure ({va} ++ {vb}))",
                    self.emit_expr(&as_[0], expected),
                    self.emit_expr(&as_[1], expected)
                )
            }
            _ => return None,
        };
        Some(out)
    }

    fn emit_str_builtin_qual(
        &mut self,
        op: &str,
        as_: &[Expr],
        expected: Option<&TypeExpr>,
    ) -> Option<String> {
        let out = match op {
            "len" => {
                let v = self.fresh("s");
                format!(
                    "(do let {v} ← {}; pure (UInt64.ofNat {v}.utf8ByteSize))",
                    self.emit_expr(&as_[0], Some(&TypeExpr::Str))
                )
            }
            "concat" => {
                let (va, vb) = (self.fresh("a"), self.fresh("b"));
                format!(
                    "(do let {va} ← {}; let {vb} ← {}; pure ({va} ++ {vb}))",
                    self.emit_expr(&as_[0], expected.or(Some(&TypeExpr::Str))),
                    self.emit_expr(&as_[1], expected.or(Some(&TypeExpr::Str)))
                )
            }
            "starts_with" | "ends_with" | "strip_prefix" | "strip_suffix" => {
                let (va, vb) = (self.fresh("sa"), self.fresh("sb"));
                let helper = match op {
                    "starts_with" => "kayoStrStartsWith",
                    "ends_with" => "kayoStrEndsWith",
                    "strip_prefix" => "kayoStrStripPrefix",
                    _ => "kayoStrStripSuffix",
                };
                format!(
                    "(do let {va} ← {}; let {vb} ← {}; pure ({helper} {va} {vb}))",
                    self.emit_expr(&as_[0], Some(&TypeExpr::Str)),
                    self.emit_expr(&as_[1], Some(&TypeExpr::Str))
                )
            }
            "slice" => {
                let (vs, va, vb) = (self.fresh("s"), self.fresh("a"), self.fresh("b"));
                format!(
                    "(do let {vs} ← {}; let {va} ← {}; let {vb} ← {}; pure (kayoStrSlice {vs} {va} {vb}))",
                    self.emit_expr(&as_[0], Some(&TypeExpr::Str)),
                    self.emit_expr(&as_[1], Some(&TypeExpr::U64)),
                    self.emit_expr(&as_[2], Some(&TypeExpr::U64))
                )
            }
            "byte_at" => {
                let (vs, vi) = (self.fresh("s"), self.fresh("i"));
                format!(
                    "(do let {vs} ← {}; let {vi} ← {}; pure (kayoStrByteAt {vs} {vi}))",
                    self.emit_expr(&as_[0], Some(&TypeExpr::Str)),
                    self.emit_expr(&as_[1], Some(&TypeExpr::U64))
                )
            }
            "unescape_lit" => {
                let vs = self.fresh("s");
                format!(
                    "(do let {vs} ← {}; pure (kayoStrUnescapeLit {vs}))",
                    self.emit_expr(&as_[0], Some(&TypeExpr::Str))
                )
            }
            _ => return None,
        };
        Some(out)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive lowering of related syntax forms"
    )]
    fn emit_bytes_int_builtin_qual(&mut self, ns: &str, op: &str, as_: &[Expr]) -> Option<String> {
        let out = match (ns, op) {
            ("Bytes", "empty") => "(pure KayoBytes.empty)".to_owned(),
            ("Bytes", "from_u8") => {
                let vb = self.fresh("b");
                format!(
                    "(do let {vb} ← {}; pure (KayoBytes.fromU8 {vb}))",
                    self.emit_expr(&as_[0], Some(&TypeExpr::U8))
                )
            }
            ("Bytes", "from_list") => {
                let vl = self.fresh("bl");
                format!(
                    "(do let {vl} ← {}; pure (KayoBytes.fromList {vl}))",
                    self.emit_expr(&as_[0], Some(&TypeExpr::List(Box::new(TypeExpr::U8))))
                )
            }
            ("Bytes", "zeros") => {
                let vn = self.fresh("bn");
                format!(
                    "(do let {vn} ← {}; pure (KayoBytes.zeros {vn}))",
                    self.emit_expr(&as_[0], Some(&TypeExpr::U64))
                )
            }
            ("Bytes", "len") => {
                let vb = self.fresh("b");
                format!(
                    "(do let {vb} ← {}; pure (KayoBytes.len {vb}))",
                    self.emit_expr(&as_[0], Some(&TypeExpr::Bytes))
                )
            }
            ("Bytes", "get") => {
                let (vb, vi) = (self.fresh("b"), self.fresh("i"));
                format!(
                    "(do let {vb} ← {}; let {vi} ← {}; pure (KayoBytes.get {vb} {vi}))",
                    self.emit_expr(&as_[0], Some(&TypeExpr::Bytes)),
                    self.emit_expr(&as_[1], Some(&TypeExpr::U64))
                )
            }
            ("Bytes", "get_or") => {
                let (vb, vi, vd) = (self.fresh("b"), self.fresh("i"), self.fresh("d"));
                format!(
                    "(do let {vb} ← {}; let {vi} ← {}; let {vd} ← {}; pure (KayoBytes.getOr {vb} {vi} {vd}))",
                    self.emit_expr(&as_[0], Some(&TypeExpr::Bytes)),
                    self.emit_expr(&as_[1], Some(&TypeExpr::U64)),
                    self.emit_expr(&as_[2], Some(&TypeExpr::U8))
                )
            }
            ("Bytes", "slice") => {
                let (vb, vo, vl) = (self.fresh("b"), self.fresh("o"), self.fresh("l"));
                format!(
                    "(do let {vb} ← {}; let {vo} ← {}; let {vl} ← {}; pure (KayoBytes.slice {vb} {vo} {vl}))",
                    self.emit_expr(&as_[0], Some(&TypeExpr::Bytes)),
                    self.emit_expr(&as_[1], Some(&TypeExpr::U64)),
                    self.emit_expr(&as_[2], Some(&TypeExpr::U64))
                )
            }
            ("Bytes", "concat") => {
                let (va, vb) = (self.fresh("ba"), self.fresh("bb"));
                format!(
                    "(do let {va} ← {}; let {vb} ← {}; pure (KayoBytes.concat {va} {vb}))",
                    self.emit_expr(&as_[0], Some(&TypeExpr::Bytes)),
                    self.emit_expr(&as_[1], Some(&TypeExpr::Bytes))
                )
            }
            ("Bytes", "to_u256_be") => {
                let vb = self.fresh("b");
                format!(
                    "(do let {vb} ← {}; pure (KayoBytes.toU256Be {vb}))",
                    self.emit_expr(&as_[0], Some(&TypeExpr::Bytes))
                )
            }
            ("Bytes", "from_u256_be") => {
                let vw = self.fresh("w");
                format!(
                    "(do let {vw} ← {}; pure (KayoBytes.fromU256Be {vw}))",
                    self.emit_expr(&as_[0], Some(&TypeExpr::U256))
                )
            }
            ("Int", "to_u64") => {
                let vi = self.fresh("iv");
                format!(
                    "(do let {vi} ← {}; pure (kayoI64ToU64 {vi}))",
                    self.emit_expr(&as_[0], Some(&TypeExpr::Int))
                )
            }
            ("Int", "to_u256") => {
                let vi = self.fresh("iv");
                format!(
                    "(do let {vi} ← {}; pure (kayoIntToU256 {vi}))",
                    self.emit_expr(&as_[0], Some(&TypeExpr::Int))
                )
            }
            ("Int", "to_str") => {
                let vi = self.fresh("iv");
                format!(
                    "(do let {vi} ← {}; pure (toString ({vi} : Int)))",
                    self.emit_expr(&as_[0], Some(&TypeExpr::Int))
                )
            }
            ("Int", "checked_div" | "checked_rem") => {
                let (v0, v1) = (self.fresh("w0"), self.fresh("w1"));
                let e0 = self.emit_expr(&as_[0], Some(&TypeExpr::Int));
                let e1 = self.emit_expr(&as_[1], Some(&TypeExpr::Int));
                if self.types.mathematical {
                    let oper = if op == "checked_div" { "/" } else { "%" };
                    format!(
                        "(do let {v0} ← {e0}; let {v1} ← {e1}; pure (if {v1} == 0 then Option.none else Option.some (({v0} : Int) {oper} {v1})))"
                    )
                } else {
                    let func = if op == "checked_div" {
                        "kayoCheckedDiv"
                    } else {
                        "kayoCheckedRem"
                    };
                    format!("(do let {v0} ← {e0}; let {v1} ← {e1}; pure ({func} {v0} {v1}))")
                }
            }
            ("Int", "trunc_div" | "trunc_rem") => {
                let (v0, v1) = (self.fresh("w0"), self.fresh("w1"));
                let e0 = self.emit_expr(&as_[0], Some(&TypeExpr::Int));
                let e1 = self.emit_expr(&as_[1], Some(&TypeExpr::Int));
                if self.types.mathematical {
                    let func = if op == "trunc_div" {
                        "Int.tdiv"
                    } else {
                        "Int.tmod"
                    };
                    format!("(do let {v0} ← {e0}; let {v1} ← {e1}; pure ({func} ({v0} : Int) {v1}))")
                } else {
                    self.needs_res = true;
                    let func = if op == "trunc_div" {
                        "KayoInt.kTruncDiv"
                    } else {
                        "KayoInt.kTruncRem"
                    };
                    format!(
                        "(do let {v0} ← {e0}; let {v1} ← {e1}; KayoLift.kLift ({func} {v0} {v1}))"
                    )
                }
            }
            _ => return None,
        };
        Some(out)
    }

    fn emit_set_builtin_qual(
        &mut self,
        op: &str,
        as_: &[Expr],
        expected: Option<&TypeExpr>,
    ) -> String {
        match op {
            "empty" => match expected {
                Some(TypeExpr::Set(t)) => {
                    format!("(pure (KayoSet.empty : KayoSet {}))", lean_type(t))
                }
                _ => "(pure KayoSet.empty)".to_owned(),
            },
            "insert" => {
                let et = match expected {
                    Some(TypeExpr::Set(t)) => Some(t.as_ref()),
                    _ => None,
                };
                let (vs, ve) = (self.fresh("s"), self.fresh("e"));
                format!(
                    "(do let {vs} ← {}; let {ve} ← {}; pure (KayoSet.insert {vs} {ve}))",
                    self.emit_expr(&as_[0], expected),
                    self.emit_expr(&as_[1], et)
                )
            }
            "contains" => {
                let sty = self.types.infer_expr(&as_[0], &self.locals);
                let et = match &sty {
                    Some(TypeExpr::Set(t)) => Some(t.as_ref()),
                    _ => None,
                };
                let (vs, ve) = (self.fresh("s"), self.fresh("e"));
                format!(
                    "(do let {vs} ← {}; let {ve} ← {}; pure (KayoSet.contains {vs} {ve}))",
                    self.emit_expr(&as_[0], None),
                    self.emit_expr(&as_[1], et)
                )
            }
            _ => {
                let vs = self.fresh("s");
                format!(
                    "(do let {vs} ← {}; pure (KayoSet.len {vs}))",
                    self.emit_expr(&as_[0], None)
                )
            }
        }
    }

    fn emit_hook_or_ctor_qual(&mut self, ns: &str, op: &str, as_: &[Expr]) -> String {
        if let Some((ptys, _)) = self
            .types
            .hooks
            .get(&(ns.to_owned(), op.to_owned()))
            .cloned()
        {
            let mut lets = Vec::new();
            let mut vars = Vec::new();
            for (i, a) in as_.iter().enumerate() {
                let av = self.fresh("ha");
                let ea = self.emit_expr(a, ptys.get(i));
                lets.push(format!("let {av} ← {ea}"));
                vars.push(av);
            }
            let field = format!("{}_{}", ns.to_ascii_lowercase(), op);
            let lookup = format!("__kayo_hook_{field} __kayo_hooks {}", vars.join(" "));
            return if lets.is_empty() {
                format!("(KayoLift.kLift ({lookup}))")
            } else {
                format!("(do {}; KayoLift.kLift ({lookup}))", lets.join("; "))
            };
        }
        let ptys = self
            .types
            .enum_tuples
            .get(&(ns.to_owned(), op.to_owned()))
            .cloned();
        let owner = if self.types.machines.contains_key(ns) {
            format!("{ns}State")
        } else {
            ns.to_owned()
        };
        let mut lets = Vec::new();
        let mut vars = Vec::new();
        for (i, a) in as_.iter().enumerate() {
            let av = self.fresh("ca");
            let ea = self.emit_expr(a, ptys.as_ref().and_then(|ts| ts.get(i)));
            lets.push(format!("let {av} ← {ea}"));
            vars.push(av);
        }
        let app = format!("({owner}.{op} {})", vars.join(" "));
        format!("(do {}; pure {app})", lets.join("; "))
    }

    fn emit_call(&mut self, callee: &str, args: &[Expr]) -> String {
        if let Some((ptys, _, has_dec)) = self.types.fns.get(callee).cloned() {
            let (lets, mut vars) = self.emit_call_args(args, &ptys);
            let hooks = if self.types.hook_fns.contains(callee) {
                " __kayo_hooks"
            } else {
                ""
            };
            let args = vars.join(" ");
            let call = format!("{}{hooks} {args}", self.types.fn_ident(callee));
            let here = self.function.unwrap_or_default();
            let mut tail = if self.types.pure.contains(callee) {
                format!("pure ({call})")
            } else if self.types.fuel.contains_key(here)
                && self.types.fuel.get(here) == self.types.fuel.get(callee)
            {
                if has_dec {
                    vars.push(if here == callee {
                        "(some __dec)".into()
                    } else {
                        "none".into()
                    });
                }
                format!(
                    "(do let __ans ← KayoBody.request (.call_{callee}{hooks} {}); match __ans with | .ret_{callee} v => pure v | _ => KayoLift.kRefuse \"invalid-dispatch\")",
                    vars.join(" ")
                )
            } else if self.types.timeout.contains(callee) {
                if self.types.timeout.contains(here) {
                    format!("KayoBody.lift ({call})")
                } else if self.monad == LeanMonad::Opt {
                    format!("KayoRule.lift ({call})")
                } else {
                    call
                }
            } else {
                self.needs_res = true;
                format!("KayoLift.kLift ({call})")
            };
            if here == callee
                && let Some(&i) = self.types.measured.get(here)
            {
                let f = self
                    .core
                    .fns
                    .iter()
                    .find(|f| f.name == here)
                    .expect("known recursive function");
                let old = lean_ident(&f.params[i].name);
                tail = format!(
                    "(if __lt : 0 ≤ KayoMeasure.kMeasure {0} ∧ KayoMeasure.kMeasure {0} < KayoMeasure.kMeasure {old} then {tail} else KayoLift.kRefuse \"decreases-not-decreasing\")",
                    vars[i]
                );
            }
            return wrap_call_lets(&lets, &tail);
        }
        if let Some((ptys, _)) = self.types.queries.get(callee).cloned() {
            let (lets, vars) = self.emit_call_args(args, &ptys);
            let call = format!(
                "__kayo_query_{} __kayo_hooks {}",
                lean_ident(callee),
                vars.join(" ")
            );
            return wrap_call_lets(&lets, &call);
        }
        if let Some(ptys) = self.types.laws.get(callee).cloned() {
            let (lets, vars) = self.emit_call_args(args, &ptys);
            let call = format!(
                "__kayo_law_{} __kayo_hooks {}",
                lean_ident(callee),
                vars.join(" ")
            );
            return wrap_call_lets(&lets, &call);
        }
        if callee.ends_with("_parse") || callee.ends_with("_highlight") {
            let ptys = vec![TypeExpr::List(Box::new(TypeExpr::Str)); args.len()];
            let (lets, vars) = self.emit_call_args(args, &ptys);
            let call = format!("__kayo_fn_{callee} {}", vars.join(" "));
            return wrap_call_lets(&lets, &format!("pure ({call})"));
        }
        if callee.ends_with("_parse_str") || callee.ends_with("_lex") {
            let ptys = vec![TypeExpr::Str; args.len()];
            let (lets, vars) = self.emit_call_args(args, &ptys);
            let call = format!("__kayo_fn_{callee} {}", vars.join(" "));
            return wrap_call_lets(&lets, &format!("pure ({call})"));
        }
        let (lets, vars) = self.emit_call_args(args, &[]);
        wrap_call_lets(
            &lets,
            &format!("pure ({} {})", lean_ident(callee), vars.join(" ")),
        )
    }

    fn emit_call_args(&mut self, args: &[Expr], ptys: &[TypeExpr]) -> (Vec<String>, Vec<String>) {
        let mut lets = Vec::with_capacity(args.len());
        let mut vars = Vec::with_capacity(args.len());
        for (i, a) in args.iter().enumerate() {
            let expected = ptys.get(i);
            let actual_ty = self.types.infer_expr(a, &self.locals);
            let av = self.fresh("arg");
            let ea = self.emit_expr(a, expected);
            if let Expr::Var(n, _) = a
                && !actual_ty
                    .as_ref()
                    .zip(expected)
                    .is_some_and(|(a, t)| Self::needs_conversion(a, t))
            {
                vars.push(self.maybe_project_refined_trace(
                    &lean_ident(n),
                    expected,
                    actual_ty.as_ref(),
                ));
                continue;
            }
            lets.push(format!("let {av} ← {ea}"));
            let projected = self.maybe_project_refined_trace(&av, expected, actual_ty.as_ref());
            vars.push(projected);
        }
        (lets, vars)
    }

    fn maybe_project_refined_trace(
        &self,
        var: &str,
        expected: Option<&TypeExpr>,
        actual: Option<&TypeExpr>,
    ) -> String {
        if let (Some(TypeExpr::Trace(exp_m)), Some(TypeExpr::Trace(act_m))) = (expected, actual)
            && let (TypeExpr::Named(base_name, _), TypeExpr::Named(child_name, _)) =
                (exp_m.as_ref(), act_m.as_ref())
            && base_name != child_name
            && self
                .types
                .machines
                .get(child_name)
                .and_then(|m| m.refines.as_ref())
                .is_some_and(|b| b == base_name)
        {
            return format!("({child_name}_into_base {var})");
        }
        var.to_owned()
    }

    fn emit_quantifier(
        &mut self,
        is_forall: bool,
        var: &str,
        list_id: &str,
        pred: &Expr,
    ) -> String {
        let saved = self.locals.clone();
        if let Some(TypeExpr::List(et)) = self.locals.get(list_id).cloned() {
            self.locals.insert(var.to_owned(), *et);
        }
        let ep = self.emit_expr(pred, Some(&TypeExpr::Bool));
        self.locals = saved;
        let rvar = lean_ident(var);
        let rlist = lean_ident(list_id);
        let acc = self.fresh("qacc");
        let b = self.fresh("qb");
        if is_forall {
            format!(
                "({rlist}.foldlM (fun {acc} {rvar} => if !{acc} then pure false else do let {b} ← {ep}; pure {b}) true)"
            )
        } else {
            format!(
                "({rlist}.foldlM (fun {acc} {rvar} => if {acc} then pure true else do let {b} ← {ep}; pure {b}) false)"
            )
        }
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
        let ety = match &lty {
            Some(TypeExpr::List(t)) => Some((**t).clone()),
            Some(TypeExpr::Trace(m)) => match m.as_ref() {
                TypeExpr::Named(mn, _) => Some(TypeExpr::Named(format!("{mn}__Step"), Vec::new())),
                other => Some(other.clone()),
            },
            _ => None,
        };
        let init_ty = expected
            .cloned()
            .or_else(|| {
                self.types
                    .infer_expr(init, &self.locals)
                    .filter(|t| !matches!(t, TypeExpr::Int))
            })
            .or_else(|| {
                let mut probe = self.locals.clone();
                if let Some(ref et) = ety {
                    probe.insert(elem_var.to_owned(), et.clone());
                }
                self.types
                    .infer_expr(body, &probe)
                    .filter(|t| !matches!(t, TypeExpr::Int))
            });
        let vl = self.fresh("fl");
        let vi = self.fresh("fi");
        let el = self.emit_expr(list, None);
        let ei = self.emit_expr(init, init_ty.as_ref());
        let saved = self.locals.clone();
        if let Some(ref at) = init_ty {
            self.locals.insert(acc_var.to_owned(), at.clone());
        }
        if let Some(et) = ety {
            self.locals.insert(elem_var.to_owned(), et);
        }
        let eb = self.emit_expr(body, init_ty.as_ref());
        self.locals = saved;
        format!(
            "(do let {vl} ← {el}; let {vi} ← {ei}; {vl}.foldlM (fun {} {} => {eb}) {vi})",
            lean_ident(acc_var),
            lean_ident(elem_var)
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
            _ => None,
        };
        self.needs_res = true;
        let vt = self.fresh("tm");
        let et = self.emit_expr(trace, None);
        let saved = self.locals.clone();
        if let Some(ref st) = step_ty {
            self.locals.insert(s1.to_owned(), st.clone());
            self.locals.insert(s2.to_owned(), st.clone());
            self.locals
                .insert(mid.to_owned(), TypeExpr::List(Box::new(st.clone())));
        }
        let saved_monad = self.monad;
        self.monad = LeanMonad::Res;
        let inner = self.emit_query_clauses_opt(clauses, then_br, expected);
        self.monad = saved_monad;
        self.locals = saved;
        let ee = self.emit_expr(else_br, expected);
        let rs1 = lean_ident(s1);
        let rmid = lean_ident(mid);
        let rs2 = lean_ident(s2);
        let res = self.fresh("tmres");
        format!(
            "(do let {vt} ← {et}; let {res} ← KayoLift.kLift (kayoTemporalScan {vt} (fun {rs1} {rmid} {rs2} => {inner})); match {res} with | Option.some v => pure v | Option.none => {ee})"
        )
    }

    fn emit_query_clauses_opt(
        &mut self,
        clauses: &[QueryClause],
        then_br: &Expr,
        expected: Option<&TypeExpr>,
    ) -> String {
        let Some((first, rest)) = clauses.split_first() else {
            let v = self.fresh("qv");
            let et = self.emit_expr(then_br, expected);
            return format!("(do let {v} ← {et}; pure (Option.some {v}))");
        };
        match first {
            QueryClause::Requires(cond, _) => {
                let vc = self.fresh("qc");
                let ec = self.emit_expr(cond, Some(&TypeExpr::Bool));
                let next = self.emit_query_clauses_opt(rest, then_br, expected);
                format!("(do let {vc} ← {ec}; if {vc} then {next} else pure Option.none)")
            }
            QueryClause::RequiresForall {
                var, list_id, pred, ..
            } => {
                let vc = self.fresh("qcf");
                let ec = self.emit_quantifier(true, var, list_id, pred);
                let next = self.emit_query_clauses_opt(rest, then_br, expected);
                format!("(do let {vc} ← {ec}; if {vc} then {next} else pure Option.none)")
            }
            QueryClause::Let(pat, expr, _) => {
                let vt = self.types.infer_expr(expr, &self.locals);
                let ev = self.emit_expr(expr, None);
                let vv = self.fresh("ql");
                let saved = self.locals.clone();
                if let Some(ref ty) = vt {
                    self.types.bind_pat_types(pat, ty, &mut self.locals);
                }
                let next = self.emit_query_clauses_opt(rest, then_br, expected);
                self.locals = saved;
                let mut bound = BTreeSet::new();
                let matched = self.emit_pat_cps(
                    &vv,
                    pat,
                    vt.as_ref(),
                    &mut bound,
                    &next,
                    "(pure Option.none)",
                );
                format!("(do let {vv} ← {ev}; {matched})")
            }
        }
    }

    fn emit_machine_init(
        &mut self,
        machine: &str,
        fields: &[(String, Expr)],
        hook_binds: &[HookBind],
    ) -> String {
        let (lets, tapes_expr) = self.emit_machine_tapes_lit(machine, fields);
        let hooks_expr = self.emit_hooks_override(hook_binds);
        let hv = self.fresh("hk");
        let tv = self.fresh("tp");
        format!(
            "(do {}; let {hv} ← {hooks_expr}; let {tv} := {tapes_expr}; pure ({machine}_init_trace {tv}))",
            if lets.is_empty() {
                "let __k_nop := ()".to_owned()
            } else {
                lets.join("; ")
            }
        )
    }

    fn emit_machine_run(
        &mut self,
        machine: &str,
        fields: &[(String, Expr)],
        handle_arms: &[HandleArm],
        hook_binds: &[HookBind],
    ) -> String {
        let (lets, tapes_expr) = self.emit_machine_tapes_lit(machine, fields);
        let hooks_expr = self.emit_hooks_override(hook_binds);
        let hv = self.fresh("hk");
        let tv = self.fresh("tp");
        let handler = self.emit_handle_closure(machine, handle_arms, &hv);
        let prefix = if lets.is_empty() {
            String::new()
        } else {
            format!("{}; ", lets.join("; "))
        };
        format!(
            "(do {prefix}let {hv} ← {hooks_expr}; let {tv} := {tapes_expr}; ({machine}_run_with {hv} {tv} {handler}))"
        )
    }

    fn emit_machine_tapes_lit(
        &mut self,
        machine: &str,
        fields: &[(String, Expr)],
    ) -> (Vec<String>, String) {
        let mut lets = Vec::new();
        let mut assigns = Vec::new();
        if let Some(m) = self.types.machines.get(machine).cloned() {
            for t in &m.tapes {
                if let Some((_, e)) = fields.iter().find(|(k, _)| k == &t.name) {
                    let fv = self.fresh("mt");
                    let ef = self.emit_expr(e, Some(&t.ty));
                    lets.push(format!("let {fv} ← {ef}"));
                    assigns.push(format!("{} := {fv}", lean_ident(&t.name)));
                }
            }
        }
        (
            lets,
            format!("({{ {} }} : {machine}Tapes)", assigns.join(", ")),
        )
    }

    fn emit_handle_closure(&mut self, machine: &str, arms: &[HandleArm], hvar: &str) -> String {
        if arms.is_empty() {
            return "(fun _ => pure Option.none)".to_owned();
        }
        let cfg_v = self.fresh("hcfg");
        let st_v = self.fresh("hst");
        let saved_monad = self.monad;
        self.monad = LeanMonad::Res;
        let mut chain = "(pure Option.none)".to_owned();
        for arm in arms.iter().rev() {
            let pat = state_pat_to_pat(machine, &arm.state_pat);
            let saved_locals = self.locals.clone();
            if let Some(m) = self.types.machines.get(machine).cloned() {
                bind_state_pat_types(&arm.state_pat, &m, self.types, &mut self.locals);
            }
            let arg_ty = self
                .types
                .machines
                .get(machine)
                .and_then(|m| m.rules.iter().find(|r| r.name == arm.rule_name))
                .and_then(|r| r.input.as_ref().map(|(_, t)| t.clone()));
            let av = self.fresh("harg");
            let ea = self.emit_expr(&arm.arg, arg_ty.as_ref());
            self.locals = saved_locals;
            let invoke = format!(
                "(do let {av} ← {ea}; {machine}_input_step_{} {hvar} {cfg_v} {av})",
                lean_ident(&arm.rule_name)
            );
            let mut bound = BTreeSet::new();
            chain = self.emit_pat_cps(&st_v, &pat, None, &mut bound, &invoke, &chain);
        }
        self.monad = saved_monad;
        format!("(fun ({cfg_v} : {machine}Cfg) => let {st_v} := {cfg_v}.state; {chain})")
    }

    pub fn emit_hooks_override(&mut self, binds: &[HookBind]) -> String {
        if binds.is_empty() {
            return "(pure __kayo_hooks)".to_owned();
        }
        let mut lets = Vec::new();
        let mut by_field: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
        for b in binds {
            let sig = self
                .types
                .hooks
                .get(&(b.hook.clone(), b.op.clone()))
                .cloned();
            let ptys = sig.as_ref().map_or(&[][..], |(ps, _)| ps.as_slice());
            let ret_ty = sig.as_ref().map(|(_, r)| r);
            let mut arg_vars = Vec::new();
            for (i, a) in b.args.iter().enumerate() {
                let av = self.fresh("hba");
                let ea = self.emit_expr(a, ptys.get(i));
                lets.push(format!("let {av} ← {ea}"));
                arg_vars.push(av);
            }
            let key_expr = match arg_vars.as_slice() {
                [] => "()".to_owned(),
                [v] => v.clone(),
                vs => {
                    let mut acc = vs[vs.len() - 1].clone();
                    for v in vs[..vs.len() - 1].iter().rev() {
                        acc = format!("({v}, {acc})");
                    }
                    acc
                }
            };
            let rv = self.fresh("hbr");
            let er = self.emit_expr(&b.result, ret_ty);
            lets.push(format!("let {rv} ← {er}"));
            let field = format!("{}_{}", b.hook.to_ascii_lowercase(), b.op);
            by_field.entry(field).or_default().push((key_expr, rv));
        }
        let mut updates = Vec::new();
        for (field, pairs) in by_field {
            let items: Vec<String> = pairs.iter().map(|(a, r)| format!("({a}, {r})")).collect();
            updates.push(format!(
                "{field} := [{}] ++ __kayo_hooks.{field}",
                items.join(", ")
            ));
        }
        format!(
            "(do {}; pure {{ __kayo_hooks with {} }})",
            lets.join("; "),
            updates.join(", ")
        )
    }

    fn emit_method_call(&mut self, base: &Expr, method: &str, args: &[Expr]) -> String {
        let bty = self.types.infer_expr(base, &self.locals);
        let mn = match &bty {
            Some(TypeExpr::Trace(m)) => match m.as_ref() {
                TypeExpr::Named(n, _) => n.clone(),
                _ => String::new(),
            },
            _ => String::new(),
        };
        let vb = self.fresh("tr");
        let eb = self.emit_expr(base, None);
        if method == "resume" && args.is_empty() {
            return format!("(do let {vb} ← {eb}; ({mn}_resume __kayo_hooks {vb}))");
        }
        let param_tys: Vec<TypeExpr> = self
            .types
            .machines
            .get(&mn)
            .and_then(|m| m.rules.iter().find(|r| r.name == method))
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
            .unwrap_or_default();
        let mut lets = vec![format!("let {vb} ← {eb}")];
        let mut vars = Vec::with_capacity(args.len());
        for (i, a) in args.iter().enumerate() {
            let va = self.fresh("ma");
            let ea = self.emit_expr(a, param_tys.get(i));
            lets.push(format!("let {va} ← {ea}"));
            vars.push(va);
        }
        let extra = if vars.is_empty() {
            String::new()
        } else {
            format!(" {}", vars.join(" "))
        };
        format!(
            "(do {}; ({mn}_input_{} __kayo_hooks {vb}{extra}))",
            lets.join("; "),
            lean_ident(method)
        )
    }

    /// Compile any [`Pat`] into a pure continuation-passing Lean 4 expression.
    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive lowering of related syntax forms"
    )]
    pub fn emit_pat_cps(
        &mut self,
        val_var: &str,
        pat: &Pat,
        ty: Option<&TypeExpr>,
        bound: &mut BTreeSet<String>,
        ok_k: &str,
        fail_k: &str,
    ) -> String {
        match pat {
            Pat::Wild(_) => ok_k.to_owned(),
            Pat::Int(n, _) => format!(
                "(if {val_var} == {} then {ok_k} else {fail_k})",
                lean_int_lit(*n, ty)
            ),
            Pat::BigInt(u, _) => format!(
                "(if {val_var} == ({} : KayoU256) then {ok_k} else {fail_k})",
                u.to_dec_string()
            ),
            Pat::Bool(b, _) => format!("(if {val_var} == {b} then {ok_k} else {fail_k})"),
            Pat::Str(s, _) => format!(
                "(if {val_var} == {} then {ok_k} else {fail_k})",
                lean_str_lit(s)
            ),
            Pat::Var(x, _) => {
                let rx = lean_ident(x);
                if bound.contains(x) {
                    format!("(if {val_var} == {rx} then {ok_k} else {fail_k})")
                } else {
                    bound.insert(x.clone());
                    format!("(let {rx} := {val_var}; {ok_k})")
                }
            }
            Pat::At(x, inner, _) => {
                let rx = lean_ident(x);
                if bound.contains(x) {
                    let inner_k = self.emit_pat_cps(val_var, inner, ty, bound, ok_k, fail_k);
                    format!("(if {val_var} == {rx} then {inner_k} else {fail_k})")
                } else {
                    bound.insert(x.clone());
                    let inner_k = self.emit_pat_cps(val_var, inner, ty, bound, ok_k, fail_k);
                    format!("(let {rx} := {val_var}; {inner_k})")
                }
            }
            Pat::Or(p1, p2, _) => {
                let mut b2 = bound.clone();
                let alt2 = self.emit_pat_cps(val_var, p2, ty, &mut b2, ok_k, fail_k);
                self.emit_pat_cps(val_var, p1, ty, bound, ok_k, &alt2)
            }
            Pat::Some(p, _) => {
                let inner_ty = match ty {
                    Some(TypeExpr::Option(t)) => Some(t.as_ref()),
                    _ => None,
                };
                let v = self.fresh("ps");
                let inner = self.emit_pat_cps(&v, p, inner_ty, bound, ok_k, fail_k);
                format!(
                    "(match {val_var} with | Option.some {v} => {inner} | Option.none => {fail_k})"
                )
            }
            Pat::None(_) => format!(
                "(match {val_var} with | Option.none => {ok_k} | Option.some _ => {fail_k})"
            ),
            Pat::Ok(p, _) => {
                let inner_ty = match ty {
                    Some(TypeExpr::Result(t, _)) => Some(t.as_ref()),
                    _ => None,
                };
                let v = self.fresh("po");
                let inner = self.emit_pat_cps(&v, p, inner_ty, bound, ok_k, fail_k);
                format!(
                    "(match {val_var} with | Except.ok {v} => {inner} | Except.error _ => {fail_k})"
                )
            }
            Pat::Err(p, _) => {
                let inner_ty = match ty {
                    Some(TypeExpr::Result(_, e)) => Some(e.as_ref()),
                    _ => None,
                };
                let v = self.fresh("pe");
                let inner = self.emit_pat_cps(&v, p, inner_ty, bound, ok_k, fail_k);
                format!(
                    "(match {val_var} with | Except.error {v} => {inner} | Except.ok _ => {fail_k})"
                )
            }
            Pat::Tuple(p1, p2, _) => {
                let (t1, t2) = match ty {
                    Some(TypeExpr::Tuple(a, b, ..)) => (Some(a.as_ref()), Some(b.as_ref())),
                    _ => (None, None),
                };
                let v1 = self.fresh("p1");
                let v2 = self.fresh("p2");
                let mut b_after_1 = bound.clone();
                collect_pat_vars_into(p1, &mut b_after_1);
                let k2 = self.emit_pat_cps(&v2, p2, t2, &mut b_after_1, ok_k, fail_k);
                let k1 = self.emit_pat_cps(&v1, p1, t1, bound, &k2, fail_k);
                *bound = b_after_1;
                format!("(let {v1} := ({val_var}).1; let {v2} := ({val_var}).2; {k1})")
            }
            Pat::ListEmpty(_) => format!("(match {val_var} with | [] => {ok_k} | _ => {fail_k})"),
            Pat::ListSingle(p, _) => {
                let et = match ty {
                    Some(TypeExpr::List(t)) => Some(t.as_ref()),
                    _ => None,
                };
                let v = self.fresh("pl");
                let inner = self.emit_pat_cps(&v, p, et, bound, ok_k, fail_k);
                format!("(match {val_var} with | [{v}] => {inner} | _ => {fail_k})")
            }
            Pat::ListCons { head, tail, .. } => {
                self.emit_list_cons_pat_cps(val_var, head, tail, ty, bound, ok_k, fail_k)
            }
            Pat::Bits(bfs, _) => Self::emit_bits_pat_cps(val_var, bfs, bound, ok_k, fail_k),
            Pat::Ctor {
                enum_name,
                variant,
                args,
                ..
            } => self.emit_ctor_pat_cps(val_var, enum_name, variant, args, bound, ok_k, fail_k),
            Pat::CtorStruct {
                enum_name,
                variant,
                fields,
                ..
            } => self
                .emit_ctor_struct_pat_cps(val_var, enum_name, variant, fields, bound, ok_k, fail_k),
            Pat::Struct { name, fields, .. } => {
                self.emit_struct_pat_cps(val_var, name.as_deref(), fields, ty, bound, ok_k, fail_k)
            }
        }
    }

    #[expect(clippy::too_many_arguments, reason = "list cons pattern continuation")]
    fn emit_list_cons_pat_cps(
        &mut self,
        val_var: &str,
        head: &Pat,
        tail: &Pat,
        ty: Option<&TypeExpr>,
        bound: &mut BTreeSet<String>,
        ok_k: &str,
        fail_k: &str,
    ) -> String {
        let et = match ty {
            Some(TypeExpr::List(t)) => Some(t.as_ref()),
            _ => None,
        };
        let vh = self.fresh("lh");
        let vt = self.fresh("lt");
        let mut b_after_head = bound.clone();
        collect_pat_vars_into(head, &mut b_after_head);
        let tail_ok = self.emit_pat_cps(&vt, tail, ty, &mut b_after_head, ok_k, fail_k);
        let inner = self.emit_pat_cps(&vh, head, et, bound, &tail_ok, fail_k);
        *bound = b_after_head;
        format!("(match {val_var} with | {vh} :: {vt} => {inner} | [] => {fail_k})")
    }

    fn emit_bits_pat_cps(
        val_var: &str,
        bfs: &[BitField],
        bound: &mut BTreeSet<String>,
        ok_k: &str,
        fail_k: &str,
    ) -> String {
        let total: u32 = bfs
            .iter()
            .map(|b| match b {
                BitField::Lit { width, .. } | BitField::Var { width, .. } => *width,
            })
            .sum();
        let mut shift = total;
        let mut ops = Vec::new();
        for bf in bfs {
            let w = match bf {
                BitField::Lit { width, .. } | BitField::Var { width, .. } => *width,
            };
            shift = shift.saturating_sub(w);
            let fresh = matches!(bf, BitField::Var { name, .. } if bound.insert(name.clone()));
            ops.push((bf, shift, w, fresh));
        }
        let mut acc = ok_k.to_owned();
        for (bf, sh, width, fresh) in ops.into_iter().rev() {
            let extract = format!(
                "(Nat.land (Nat.shiftRight (KayoInt.kToNat {val_var}) {sh}) (2^{width} - 1))"
            );
            match bf {
                BitField::Lit { value, .. } => {
                    acc = format!("(if {extract} == {value} then {acc} else {fail_k})");
                }
                BitField::Var { name, .. } => {
                    let rx = lean_ident(name);
                    let fv = format!("(UInt8.ofNat {extract})");
                    if fresh {
                        acc = format!("(let {rx} := {fv}; {acc})");
                    } else {
                        acc = format!("(if {fv} == {rx} then {acc} else {fail_k})");
                    }
                }
            }
        }
        acc
    }

    #[expect(clippy::too_many_arguments, reason = "ctor pattern continuation")]
    fn emit_ctor_pat_cps(
        &mut self,
        val_var: &str,
        enum_name: &str,
        variant: &str,
        args: &[Pat],
        bound: &mut BTreeSet<String>,
        ok_k: &str,
        fail_k: &str,
    ) -> String {
        let owner = if self.types.machines.contains_key(enum_name) {
            format!("{enum_name}State")
        } else {
            enum_name.to_owned()
        };
        let is_singleton = self.variant_count(enum_name) <= 1;
        let fallback = if is_singleton {
            String::new()
        } else {
            format!(" | _ => {fail_k}")
        };
        if args.is_empty() {
            return format!("(match {val_var} with | {owner}.{variant} => {ok_k}{fallback})");
        }
        let arg_tys = self
            .types
            .enum_tuples
            .get(&(enum_name.to_owned(), variant.to_owned()))
            .cloned();
        let vars: Vec<String> = (0..args.len()).map(|_| self.fresh("cv")).collect();
        let mut bound_stages: Vec<BTreeSet<String>> = Vec::with_capacity(args.len() + 1);
        let mut cur_b = bound.clone();
        for sub_p in args {
            bound_stages.push(cur_b.clone());
            collect_pat_vars_into(sub_p, &mut cur_b);
        }
        let mut acc = ok_k.to_owned();
        for (i, (sub_p, v)) in args.iter().zip(&vars).enumerate().rev() {
            let sub_ty = arg_tys.as_ref().and_then(|ts| ts.get(i));
            let mut stage_b = bound_stages[i].clone();
            acc = self.emit_pat_cps(v, sub_p, sub_ty, &mut stage_b, &acc, fail_k);
        }
        *bound = cur_b;
        format!(
            "(match {val_var} with | {owner}.{variant} {} => {acc}{fallback})",
            vars.join(" ")
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "struct-variant pattern continuation"
    )]
    fn emit_ctor_struct_pat_cps(
        &mut self,
        val_var: &str,
        enum_name: &str,
        variant: &str,
        fields: &[FieldPat],
        bound: &mut BTreeSet<String>,
        ok_k: &str,
        fail_k: &str,
    ) -> String {
        let owner = if self.types.machines.contains_key(enum_name) {
            format!("{enum_name}State")
        } else {
            enum_name.to_owned()
        };
        let ordered = self.ctor_struct_field_order(enum_name, variant);
        let vars: Vec<String> = ordered.iter().map(|_| self.fresh("sv")).collect();
        let mut acc = ok_k.to_owned();
        for fp in fields.iter().rev() {
            match fp {
                FieldPat::Rest => {}
                FieldPat::Shorthand(f) => {
                    if let Some(pos) = ordered.iter().position(|(k, _)| k == f) {
                        let sub = Pat::Var(f.clone(), crate::lang::span::Span::new(0, 0, 0, 0));
                        acc = self.emit_pat_cps(
                            &vars[pos],
                            &sub,
                            Some(&ordered[pos].1),
                            bound,
                            &acc,
                            fail_k,
                        );
                    }
                }
                FieldPat::Named(f, p) => {
                    if let Some(pos) = ordered.iter().position(|(k, _)| k == f) {
                        acc = self.emit_pat_cps(
                            &vars[pos],
                            p,
                            Some(&ordered[pos].1),
                            bound,
                            &acc,
                            fail_k,
                        );
                    }
                }
            }
        }
        let is_singleton = self.variant_count(enum_name) <= 1;
        let fallback = if is_singleton {
            String::new()
        } else {
            format!(" | _ => {fail_k}")
        };
        let pat_args = if vars.is_empty() {
            String::new()
        } else {
            format!(" {}", vars.join(" "))
        };
        format!("(match {val_var} with | {owner}.{variant}{pat_args} => {acc}{fallback})")
    }

    #[expect(clippy::too_many_arguments, reason = "struct pattern continuation")]
    fn emit_struct_pat_cps(
        &mut self,
        val_var: &str,
        name: Option<&str>,
        fields: &[FieldPat],
        ty: Option<&TypeExpr>,
        bound: &mut BTreeSet<String>,
        ok_k: &str,
        fail_k: &str,
    ) -> String {
        let sname = name.or(match ty {
            Some(TypeExpr::Named(n, _)) => Some(n.as_str()),
            _ => None,
        });
        let ftypes = sname.and_then(|sn| self.types.structs.get(sn)).cloned();
        let mut acc = ok_k.to_owned();
        for fp in fields.iter().rev() {
            match fp {
                FieldPat::Rest => {}
                FieldPat::Shorthand(f) => {
                    let fty = ftypes.as_ref().and_then(|m| m.get(f));
                    let sub = Pat::Var(f.clone(), crate::lang::span::Span::new(0, 0, 0, 0));
                    let fv = format!("({val_var}).{}", lean_ident(f));
                    acc = self.emit_pat_cps(&fv, &sub, fty, bound, &acc, fail_k);
                }
                FieldPat::Named(f, p) => {
                    let fty = ftypes.as_ref().and_then(|m| m.get(f));
                    let fv = format!("({val_var}).{}", lean_ident(f));
                    acc = self.emit_pat_cps(&fv, p, fty, bound, &acc, fail_k);
                }
            }
        }
        acc
    }

    fn variant_count(&self, enum_name: &str) -> usize {
        if let Some(m) = self.types.machines.get(enum_name) {
            return m.states.len();
        }
        self.core
            .enums
            .iter()
            .find(|e| e.name == enum_name)
            .map_or(2, |e| e.variants.len())
    }

    fn ctor_struct_field_order(&self, enum_name: &str, variant: &str) -> Vec<(String, TypeExpr)> {
        if let Some(m) = self.types.machines.get(enum_name)
            && let Some(sv) = m.states.iter().find(|s| s.name == variant)
            && let VariantKind::Struct(fs) = &sv.kind
        {
            return fs.iter().map(|f| (f.name.clone(), f.ty.clone())).collect();
        }
        if let Some(e) = self.core.enums.iter().find(|e| e.name == enum_name)
            && let Some(v) = e.variants.iter().find(|v| v.name == variant)
            && let VariantKind::Struct(fs) = &v.kind
        {
            return fs.iter().map(|f| (f.name.clone(), f.ty.clone())).collect();
        }
        Vec::new()
    }

    fn mixed_int(&mut self, op: BinOp, lhs: &Expr, rhs: &Expr) -> Option<String> {
        let (width, int) = match (
            self.types.infer_expr(lhs, &self.locals)?,
            self.types.infer_expr(rhs, &self.locals)?,
        ) {
            (TypeExpr::Int, t) => (t, lhs),
            (t, TypeExpr::Int) => (t, rhs),
            _ => return None,
        };
        let max = match width {
            TypeExpr::U8 => u64::from(u8::MAX),
            TypeExpr::U16 => u64::from(u16::MAX),
            TypeExpr::U32 => u64::from(u32::MAX),
            TypeExpr::U64 => u64::MAX,
            TypeExpr::I64 => i64::MAX.cast_unsigned(),
            _ => return None,
        };
        if let Expr::Int(n, _) = int
            && (0..=i128::from(max)).contains(n)
        {
            return None;
        }
        self.needs_res = true;
        let left = self.fresh("left");
        let right = self.fresh("right");
        let checked = self.fresh("checked");
        let left_expr = self.emit_expr(lhs, Some(&TypeExpr::Int));
        let right_expr = self.emit_expr(rhs, Some(&TypeExpr::Int));
        let val = match op {
            BinOp::Add => format!("{left} + {right}"),
            BinOp::Sub => format!("{left} - {right}"),
            BinOp::Mul => format!("{left} * {right}"),
            BinOp::Div => format!("({left} / {right})"),
            BinOp::Rem => format!("({left} % {right})"),
            _ => return None,
        };
        let div_guard = matches!(op, BinOp::Div | BinOp::Rem);
        // Int and I64 share Lean's Int representation. Narrow only the result:
        // coercing a nested Int operand to I64 early can reverse a refusal.
        if width == TypeExpr::I64 {
            let body = if div_guard {
                format!(
                    "if {right} == 0 then KayoLift.kRefuse \"div-by-zero\" else KayoLift.kLift (kayoCheckI64 ({val}))"
                )
            } else {
                format!("KayoLift.kLift (kayoCheckI64 ({val}))")
            };
            return Some(format!(
                "(do let {left} ← {left_expr}; let {right} ← {right_expr}; {body})"
            ));
        }
        let ty = lean_type(&width);
        let body = if div_guard {
            format!(
                "if {right} == 0 then KayoLift.kRefuse \"div-by-zero\" else (do let {checked} ← KayoLift.kLift (kayoCheckUnsigned ({val}) {max}); pure ({ty}.ofNat {checked}.toNat))"
            )
        } else {
            format!(
                "let {checked} ← KayoLift.kLift (kayoCheckUnsigned ({val}) {max}); pure ({ty}.ofNat {checked}.toNat)"
            )
        };
        Some(format!(
            "(do let {left} ← {left_expr}; let {right} ← {right_expr}; {body})"
        ))
    }

    fn pick_arith_type(
        &self,
        lhs: &Expr,
        rhs: &Expr,
        expected: Option<&TypeExpr>,
    ) -> Option<TypeExpr> {
        if let Some(t) = expected
            && is_int_type(t)
            && !matches!(t, TypeExpr::Int)
        {
            return Some(t.clone());
        }
        for t in [
            self.types.infer_expr(lhs, &self.locals),
            self.types.infer_expr(rhs, &self.locals),
        ]
        .into_iter()
        .flatten()
        {
            if is_int_type(&t) && !matches!(t, TypeExpr::Int) {
                return Some(t);
            }
        }
        // Nested arithmetic can lack an expected type (e.g. an unannotated
        // let). In a candidate pure function, resolve known Int operands
        // before selecting checked fixed-width arithmetic.
        if matches!(expected, Some(TypeExpr::Int))
            || (!self.types.mathematical
                || self.function.is_some_and(|n| self.types.pure.contains(n)))
                && ([lhs, rhs]
                    .iter()
                    .all(|e| self.types.infer_expr(e, &self.locals) == Some(TypeExpr::Int))
                    && (!self.types.mathematical
                        || !matches!((lhs, rhs), (Expr::Int(..), Expr::Int(..)))))
        {
            return Some(TypeExpr::Int);
        }
        None
    }

    fn pick_cmp_type(&self, lhs: &Expr, rhs: &Expr) -> Option<TypeExpr> {
        let (lt, rt) = self.types.comparison_types(lhs, rhs, &self.locals);
        match (lt, rt) {
            (Some(ref l), Some(ref r)) if l != r && is_int_type(l) && is_int_type(r) => {
                Some(TypeExpr::Int)
            }
            (Some(TypeExpr::Int), Some(r)) if !matches!(r, TypeExpr::Int) => Some(r),
            (Some(l), _) if !matches!(l, TypeExpr::Int) => Some(l),
            (_, Some(r)) if !matches!(r, TypeExpr::Int) => Some(r),
            _ => None,
        }
    }
}

pub(super) fn lean_int_lit(n: i128, ty: Option<&TypeExpr>) -> String {
    let n = ty.map_or(n, |ty| {
        crate::lang::core_eval::mask_width(crate::lang::core_ir::IntWidth::from_type(ty), n)
    });
    match ty {
        Some(t) if !matches!(t, TypeExpr::Int) => {
            if n < 0 {
                format!("(({n}) : {})", lean_type(t))
            } else {
                format!("({n} : {})", lean_type(t))
            }
        }
        Some(TypeExpr::Int) => {
            if n < 0 {
                format!("(({n}) : Int)")
            } else {
                format!("({n} : Int)")
            }
        }
        _ => {
            if n < 0 {
                format!("(({n}) : Int)")
            } else {
                format!("{n}")
            }
        }
    }
}

fn collect_pat_vars_into(pat: &Pat, out: &mut BTreeSet<String>) {
    match pat {
        Pat::Var(x, _) => {
            out.insert(x.clone());
        }
        Pat::At(x, inner, _) => {
            out.insert(x.clone());
            collect_pat_vars_into(inner, out);
        }
        Pat::Or(a, b, _) | Pat::Tuple(a, b, _) => {
            collect_pat_vars_into(a, out);
            collect_pat_vars_into(b, out);
        }
        Pat::Some(p, _) | Pat::Ok(p, _) | Pat::Err(p, _) | Pat::ListSingle(p, _) => {
            collect_pat_vars_into(p, out);
        }
        Pat::ListCons { head, tail, .. } => {
            collect_pat_vars_into(head, out);
            collect_pat_vars_into(tail, out);
        }
        Pat::Bits(bfs, _) => {
            for bf in bfs {
                if let BitField::Var { name, .. } = bf {
                    out.insert(name.clone());
                }
            }
        }
        Pat::Ctor { args, .. } => {
            for a in args {
                collect_pat_vars_into(a, out);
            }
        }
        Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => {
            for fp in fields {
                match fp {
                    FieldPat::Shorthand(f) => {
                        out.insert(f.clone());
                    }
                    FieldPat::Named(_, p) => collect_pat_vars_into(p, out),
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

pub(super) fn lean_str_lit(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn type_has_placeholder_int(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Int => true,
        TypeExpr::Option(a) | TypeExpr::List(a) | TypeExpr::Set(a) => type_has_placeholder_int(a),
        TypeExpr::Tuple(a, b, ..) | TypeExpr::Result(a, b) | TypeExpr::Map(a, b) => {
            type_has_placeholder_int(a) || type_has_placeholder_int(b)
        }
        _ => false,
    }
}

const fn is_int_type(ty: &TypeExpr) -> bool {
    matches!(
        ty,
        TypeExpr::U8
            | TypeExpr::U16
            | TypeExpr::U32
            | TypeExpr::U64
            | TypeExpr::U256
            | TypeExpr::I64
            | TypeExpr::Int
    )
}

fn wrap_call_lets(lets: &[String], tail: &str) -> String {
    if lets.is_empty() {
        format!("({tail})")
    } else {
        format!("(do {}; {tail})", lets.join("; "))
    }
}

pub(super) fn state_pat_to_pat(mn: &str, sp: &StatePat) -> Pat {
    let z = crate::lang::span::Span::new(0, 0, 0, 0);
    match sp {
        StatePat::Unit(v) => Pat::Ctor {
            enum_name: mn.to_owned(),
            variant: v.clone(),
            args: Vec::new(),
            span: z,
        },
        StatePat::Tuple(v, ps) => Pat::Ctor {
            enum_name: mn.to_owned(),
            variant: v.clone(),
            args: ps.clone(),
            span: z,
        },
        StatePat::Struct(v, fps) => Pat::CtorStruct {
            enum_name: mn.to_owned(),
            variant: v.clone(),
            fields: fps.clone(),
            span: z,
        },
    }
}

pub(super) fn bind_state_pat_types(
    sp: &StatePat,
    m: &crate::lang::core_ir::CoreMachine,
    types: &TypeCtx,
    locals: &mut BTreeMap<String, TypeExpr>,
) {
    let sname = crate::lang::check::state_pat_name(sp);
    let Some(sv) = m.states.iter().find(|s| s.name == sname) else {
        return;
    };
    match (sp, &sv.kind) {
        (StatePat::Tuple(_, ps), VariantKind::Tuple(ts)) => {
            for (p, ty) in ps.iter().zip(ts) {
                types.bind_pat_types(p, ty, locals);
            }
        }
        (StatePat::Struct(_, fps), VariantKind::Struct(fs)) => {
            for fp in fps {
                match fp {
                    FieldPat::Shorthand(f) => {
                        if let Some(fd) = fs.iter().find(|d| d.name == *f) {
                            locals.insert(f.clone(), fd.ty.clone());
                        }
                    }
                    FieldPat::Named(f, p) => {
                        if let Some(fd) = fs.iter().find(|d| d.name == *f) {
                            types.bind_pat_types(p, &fd.ty, locals);
                        }
                    }
                    FieldPat::Rest => {}
                }
            }
        }
        _ => {}
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "lowers unit, tuple, struct, if, and match target state expressions to Lean 4"
)]
pub(super) fn emit_state_expr_lean(
    ectx: &mut LeanEmitCtx<'_>,
    m: &crate::lang::core_ir::CoreMachine,
    se: &StateExpr,
) -> String {
    let mn = &m.name;
    match se {
        StateExpr::Unit(v) => format!("(pure {mn}State.{v})"),
        StateExpr::Tuple(v, es) => {
            let tys = m.state_tuple(v);
            let mut lets = Vec::new();
            let mut vars = Vec::new();
            for (i, e) in es.iter().enumerate() {
                let sv = ectx.fresh("st");
                let ee = ectx.emit_expr(e, tys.get(i));
                lets.push(format!("let {sv} ← {ee}"));
                vars.push(sv);
            }
            format!(
                "(do {}; pure ({mn}State.{v} {}))",
                lets.join("; "),
                vars.join(" ")
            )
        }
        StateExpr::Struct(v, fs) => {
            let ordered = m.state_fields(v);
            let mut lets = Vec::new();
            let mut vars = Vec::new();
            for fd in ordered {
                if let Some((_, e)) = fs.iter().find(|(k, _)| k == &fd.name) {
                    let sv = ectx.fresh("st");
                    let ee = ectx.emit_expr(e, Some(&fd.ty));
                    lets.push(format!("let {sv} ← {ee}"));
                    vars.push(sv);
                }
            }
            format!(
                "(do {}; pure ({mn}State.{v} {}))",
                lets.join("; "),
                vars.join(" ")
            )
        }
        StateExpr::If {
            cond,
            then_st,
            else_st,
        } => {
            let vc = ectx.fresh("stc");
            let ec = ectx.emit_expr(cond, Some(&TypeExpr::Bool));
            let et = emit_state_expr_lean(ectx, m, then_st);
            let ee = emit_state_expr_lean(ectx, m, else_st);
            format!("(do let {vc} ← {ec}; if {vc} then {et} else {ee})")
        }
        StateExpr::Match { scrutinee, arms } => {
            let sty = ectx.types.infer_expr(scrutinee, &ectx.locals);
            let es = ectx.emit_expr(scrutinee, None);
            let (v, bind) = if let Expr::Var(n, _) = scrutinee.as_ref() {
                (lean_ident(n), false)
            } else {
                (ectx.fresh("st_scrut"), true)
            };
            let dummy_arms: Vec<(Pat, Expr)> = arms
                .iter()
                .map(|(p, _)| (p.clone(), Expr::Unit(crate::Span::default())))
                .collect();
            let cov = crate::lang::usefulness::analyze_match(&dummy_arms, &ectx.types.enums);
            let mut branches = Vec::new();
            let mut guarded = false;
            for (pat, arm_st) in arms {
                let saved = ectx.locals.clone();
                if let Some(ty) = &sty {
                    ectx.types.bind_pat_types(pat, ty, &mut ectx.locals);
                }
                let body = emit_state_expr_lean(ectx, m, arm_st);
                ectx.locals = saved;
                let pattern = crate::lang::usefulness::expand_or(pat)
                    .iter()
                    .map(|alt| LeanEmitCtx::native_pat(ectx.types, alt, &mut BTreeSet::new()))
                    .collect::<Option<Vec<_>>>()
                    .map(|ps| ps.join(" | "));
                guarded |= pattern.is_none();
                branches.push((pat, pattern, body));
            }
            let fail = "(KayoLift.kRefuse \"non-exhaustive-match\")";
            let term = if guarded {
                let mut tail = fail.to_owned();
                for (p, pattern, body) in branches.into_iter().rev() {
                    if let Some(pat) = pattern {
                        tail = if matches!(p, Pat::Wild(_) | Pat::Var(..)) {
                            format!("(match {v} with | {pat} => {body})")
                        } else {
                            format!("(match {v} with | {pat} => {body} | _ => {tail})")
                        };
                    } else {
                        let next = ectx.fresh("next");
                        let mut bound = BTreeSet::new();
                        let step = ectx.emit_pat_cps(
                            &v,
                            p,
                            sty.as_ref(),
                            &mut bound,
                            &body,
                            &format!("({next} ())"),
                        );
                        if step.contains(&next) {
                            let mt = ectx.monad_type();
                            tail =
                                format!("(let {next} : Unit → {mt} _ := fun _ => {tail}; {step})");
                        } else {
                            tail = step;
                        }
                    }
                }
                ectx.needs_res |= tail.contains(fail);
                tail
            } else {
                let mut result = format!("(match {v} with");
                for (_, p, body) in branches {
                    let _ = write!(result, " | {} => {body}", p.unwrap_or_default());
                }
                if cov.needs_fallback {
                    ectx.needs_res = true;
                    let _ = write!(result, " | _ => {fail}");
                }
                result.push(')');
                result
            };
            if bind {
                format!("(do let {v} ← {es}; {term})")
            } else {
                term
            }
        }
    }
}
