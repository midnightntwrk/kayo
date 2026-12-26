#![forbid(unsafe_code)]
//! Monadic Lean 4 expression and compositional pattern compiler for `LeanLayer` (`A4`).

use super::TypeCtx;
use crate::lang::backend::lean::{
    NatAtoms, data_generics, lean_const_nat, lean_ident, lean_index_cast, lean_type_subst,
    match_nat_type, match_type_params,
};
use crate::lang::core_ir::{
    BinOp, BitField, Expr, FieldPat, HandleArm, HookBind, Pat, QueryClause, StatePat, TypeExpr,
    UnOp, VarId, VariantKind,
};
use crate::lang::core_ir::{BuiltinOp as B, IntWidth as W};

use crate::lang::core_ir::{CoreFn, CoreGenericArg, CoreGenericParam, CoreProgram, StructDecl};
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
#[expect(clippy::struct_excessive_bools, reason = "independent emitter mode flags")]
pub(super) struct LeanEmitCtx<'a> {
    pub core: &'a CoreProgram,
    pub types: &'a TypeCtx,
    pub monad: LeanMonad,
    pub locals: BTreeMap<String, TypeExpr>,
    /// Additional refusal paths resolved while lowering typed operations and patterns.
    pub needs_res: bool,
    pub needs_coercion: bool,
    pub function: Option<&'a str>,
    pub law_fuel_param: bool,
    pub in_contract: bool,
    pub measured_old: Option<String>,
    pub next_id: usize,
    renamed: BTreeSet<u32>,
}

enum Term {
    Value(String),
    Action(String),
}

enum Gather<'a> {
    Map(&'a Expr),
    Filter(&'a Expr),
    FilterMap(&'a Expr),
}

fn is_var(expr: &Expr, var: &VarId) -> bool {
    matches!(expr, Expr::Var(v, _) if v.id == var.id)
}

fn pushed<'a>(expr: &'a Expr, acc: &VarId) -> Option<&'a Expr> {
    let Expr::QualCall {
        builtin: Some(B::ListPush),
        args: Some(args),
        ..
    } = expr
    else {
        return None;
    };
    let [base, item] = args.as_slice() else {
        return None;
    };
    is_var(base, acc).then_some(item)
}

fn gather_step<'a>(step: &'a Expr, acc: &VarId, elem: &VarId) -> Option<Gather<'a>> {
    match step {
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } if is_var(else_br, acc)
            && is_var(pushed(then_br, acc)?, elem)
            && !reads_var(acc.id, cond) =>
        {
            Some(Gather::Filter(cond))
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            let [(Pat::Some(p), yes), (Pat::None, no)] = arms.as_slice() else {
                return None;
            };
            let Pat::Bind(item) = p.as_ref() else {
                return None;
            };
            (item.id != acc.id
                && is_var(pushed(yes, acc)?, item)
                && is_var(no, acc)
                && !reads_var(acc.id, scrutinee))
            .then_some(Gather::FilterMap(scrutinee))
        }
        _ => {
            let value = pushed(step, acc)?;
            (!reads_var(acc.id, value)).then_some(Gather::Map(value))
        }
    }
}

/// Generic arguments of one use of a generic declaration: an instance of a data type or a call
/// to a function.
#[derive(Default)]
struct Instance {
    /// Parameters with a known argument.
    params: Vec<String>,
    /// Argument of every parameter of `params`, with every const `Nat` index in normal form.
    args: Vec<TypeExpr>,
    /// Lean term that the declaration receives for every parameter of `params`.
    atoms: NatAtoms,
    /// Parameters without a known argument.
    open: Vec<String>,
}

impl Instance {
    fn bind(&mut self, param: &str, arg: TypeExpr, lean: String) {
        self.params.push(param.to_owned());
        self.args.push(arg);
        self.atoms.insert(param.to_owned(), lean);
    }

    /// `declared` at the arguments, with every const `Nat` index in normal form. `None` when
    /// `declared` mentions a parameter without a known argument.
    fn normal(&self, declared: &TypeExpr) -> Option<TypeExpr> {
        (!type_mentions_any_param(declared, &self.open))
            .then(|| crate::lang::resolve::member_type(declared, &self.params, &self.args))
    }
}

/// Generic arguments of one call to a const-generic function.
struct NatCall {
    /// Explicit `Nat` arguments and bound proofs, each preceded by a space.
    explicit: String,
    /// Argument of every generic parameter that is solved.
    inst: Instance,
    /// Whether every const `Nat` parameter is solved.
    solved: bool,
}

impl Term {
    fn finish(lets: &[String], value: String) -> Self {
        if lets.is_empty() {
            Self::Value(value)
        } else {
            Self::Action(format!("(do {}; pure {value})", lets.join("; ")))
        }
    }

    fn action(self) -> String {
        match self {
            Self::Value(v) => format!("(pure {v})"),
            Self::Action(a) => a,
        }
    }
}

/// Atomic names that a Lean pattern resolves to a constant instead of binding.
const LEAN_PATTERN_NAMES: [&str; 5] = ["none", "some", "rfl", "isTrue", "isFalse"];

pub(super) fn is_lean_pattern_name_str(name: &str) -> bool {
    LEAN_PATTERN_NAMES.contains(&name)
}

fn is_lean_pattern_name(v: &VarId) -> bool {
    is_lean_pattern_name_str(&v.name_hint)
}

pub(super) fn binds_lean_pattern_name(p: &Pat) -> bool {
    let mut found = false;
    for_each_pat_var(p, &mut |v| found |= is_lean_pattern_name(v));
    found
}

fn renamed_ident(v: &VarId) -> String {
    lean_ident(&format!("{}__{}", v.name_hint, v.id))
}

fn pattern_ident(v: &VarId) -> String {
    if is_lean_pattern_name(v) {
        renamed_ident(v)
    } else {
        lean_ident(v)
    }
}

fn signed_int(v: &str) -> String {
    format!("(Int.ofNat {v}.val)")
}

impl<'a> LeanEmitCtx<'a> {
    pub fn new(core: &'a CoreProgram, types: &'a TypeCtx, monad: LeanMonad) -> Self {
        Self {
            core,
            types,
            monad,
            locals: BTreeMap::new(),
            function: None,
            law_fuel_param: false,
            in_contract: false,
            measured_old: None,
            needs_res: false,
            needs_coercion: false,
            next_id: 0,
            renamed: BTreeSet::new(),
        }
    }

    fn var_name(&self, v: &crate::lang::core_ir::VarId) -> String {
        if self.renamed.contains(&v.id) {
            renamed_ident(v)
        } else {
            lean_ident(v)
        }
    }

    fn rename_pattern_names(&mut self, pat: &Pat) {
        for_each_pat_var(pat, &mut |v| {
            if is_lean_pattern_name(v) {
                self.renamed.insert(v.id);
            }
        });
    }

    fn reference(&self, e: &Expr) -> Option<String> {
        match e {
            Expr::Var(v, _) => Some(self.var_name(v)),
            Expr::Const(n, _) => Some(lean_ident(n)),
            _ => None,
        }
    }

    pub fn fresh(&mut self, prefix: &str) -> String {
        let id = self.next_id;
        self.next_id += 1;
        format!("__k_{prefix}_{id}")
    }

    fn type_scope(&self) -> super::WithTypeParams<'_, CoreProgram> {
        let params = self
            .function
            .and_then(|fname| self.core.fns.iter().find(|f| f.name == fname))
            .map_or(&[][..], |f| f.generic_params.as_slice());
        super::WithTypeParams {
            scope: self.core,
            params,
        }
    }

    fn lean_type(&self, ty: &TypeExpr) -> String {
        self.lean_type_subst(ty, &NatAtoms::new())
    }

    fn lean_type_subst(&self, ty: &TypeExpr, atoms: &NatAtoms) -> String {
        lean_type_subst(&self.type_scope(), ty, atoms)
    }

    fn needs_conversion(actual: &TypeExpr, target: &TypeExpr) -> bool {
        match actual {
            TypeExpr::U256 => is_int_type(target) && target != actual,
            TypeExpr::U8 | TypeExpr::U16 | TypeExpr::U32 | TypeExpr::U64 | TypeExpr::I64 => {
                target == &TypeExpr::Int
            }
            _ => false,
        }
    }

    /// Emit a monadic Lean 4 term of type `M <T>` (`KayoRes`, `KayoOpt`, or `KayoErr`).
    pub fn emit_expr(&mut self, expr: &Expr, expected: Option<&TypeExpr>) -> String {
        self.term(expr, expected).action()
    }

    fn operand(
        &mut self,
        lets: &mut Vec<String>,
        prefix: &str,
        expr: &Expr,
        ty: Option<&TypeExpr>,
    ) -> String {
        let term = self.term(expr, ty);
        self.bind(lets, prefix, term)
    }

    fn bind(&mut self, lets: &mut Vec<String>, prefix: &str, term: Term) -> String {
        if let Term::Value(v) = term {
            return v;
        }
        let name = self.fresh(prefix);
        lets.push(format!("let {name} ← {}", term.action()));
        name
    }

    fn term(&mut self, expr: &Expr, expected: Option<&TypeExpr>) -> Term {
        if let Some(target) = expected
            && is_int_type(target)
            && let Some(actual) = expr.ty().repr()
            && Self::needs_conversion(&actual, target)
        {
            self.needs_coercion = true;
            let mut lets = Vec::new();
            let wide_term = self.emit_typed(expr, Some(&actual));
            let v = self.bind(&mut lets, "wide", wide_term);
            let narrow = match target {
                TypeExpr::I64 if actual == TypeExpr::U256 => {
                    format!("(kayoU64ToI64 (UInt64.ofNat {v}.val))")
                }
                TypeExpr::I64 => format!("(Int64.ofInt {v})"),
                TypeExpr::Int if actual == TypeExpr::U256 => signed_int(&v),
                TypeExpr::Int if actual == TypeExpr::I64 => format!("({v}.toInt)"),
                TypeExpr::Int => format!("(Int.ofNat (KayoInt.kToNat {v}))"),
                _ => format!("({}.ofNat {v}.val)", self.lean_type(target)),
            };
            return Term::finish(&lets, narrow);
        }
        self.emit_typed(expr, expected)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive lowering of related syntax forms"
    )]
    fn emit_typed(&mut self, expr: &Expr, expected: Option<&TypeExpr>) -> Term {
        Term::Action(match expr {
            Expr::Unit(_) => return Term::Value("()".into()),
            Expr::Int(n, ty) => {
                return Term::Value(lean_int_lit(*n, expected.or(ty.repr().as_ref())));
            }
            Expr::BigInt(u, ty) => {
                return Term::Value(format!(
                    "(({u} : {}))",
                    self.lean_type(expected.or(ty.repr().as_ref()).unwrap_or(&TypeExpr::Int))
                ));
            }
            Expr::Float(crate::lang::core_ir::FloatWidth::F32, bits, _) => {
                return Term::Value(format!("(KayoF32.fromBits 0x{:08x})", *bits));
            }
            Expr::Float(crate::lang::core_ir::FloatWidth::F64, bits, _) => {
                return Term::Value(format!("(KayoF64.fromBits 0x{:016x})", *bits));
            }
            Expr::Bool(b, _) => return Term::Value(b.to_string()),
            Expr::Str(s, _) => return Term::Value(lean_str_lit(s)),
            Expr::Var(name, _) => return Term::Value(self.var_name(name)),
            Expr::Const(name, _) => return Term::Value(lean_ident(name)),
            Expr::ConstParam { name, .. } => {
                return Term::Value(format!("(({} : Int))", lean_ident(name)));
            }
            Expr::None(_) => return Term::Value("Option.none".into()),
            Expr::Some(e, _) | Expr::Ok(e, _) | Expr::Err(e, _) => {
                let (ctor, ty) = match expr {
                    Expr::Some(..) => (
                        "Option.some",
                        match expected {
                            Some(TypeExpr::Option(t)) => Some(t.as_ref()),
                            _ => None,
                        },
                    ),
                    Expr::Ok(..) => (
                        "Except.ok",
                        match expected {
                            Some(TypeExpr::Result(t, _)) => Some(t.as_ref()),
                            _ => None,
                        },
                    ),
                    _ => (
                        "Except.error",
                        match expected {
                            Some(TypeExpr::Result(_, t)) => Some(t.as_ref()),
                            _ => None,
                        },
                    ),
                };
                let mut lets = vec![];
                let v = self.operand(&mut lets, "arg", e, ty);
                return Term::finish(&lets, format!("({ctor} {v})"));
            }
            Expr::Tuple(a, b, _) => return self.emit_tuple(a, b, expected),
            Expr::List(es, _) => return self.emit_list(es, expected),
            Expr::ListCons { head, tail, .. } => return self.emit_list_cons(head, tail, expected),
            Expr::Unary { op, expr, .. } => return self.emit_unary(*op, expr, expected),
            Expr::Binary { op, lhs, rhs, .. } => return self.emit_binary(*op, lhs, rhs, expected),
            Expr::Field { base, field, .. } => return self.emit_field(base, field),
            Expr::Try(e, _, _) => self.emit_try(e),
            Expr::Assert { cond, rest, .. } => self.emit_assert(cond, rest.as_deref(), expected),
            Expr::If {
                cond,
                then_br,
                else_br,
                ..
            } => self.emit_if(cond, then_br, else_br, expected),
            Expr::Let {
                pat: Pat::Bind(v),
                ty: Some(ty),
                value,
                body,
                ..
            } if matches!(value.as_ref(), Expr::Int(..))
                && matches!(body.as_ref(), Expr::Var(x, _) if x.id == v.id) =>
            {
                return self.term(value, Some(ty));
            }
            Expr::Let {
                pat,
                ty,
                value,
                body,
                ..
            } => self.emit_let(pat, ty.as_deref(), value, body, |ctx| {
                ctx.emit_expr(body, expected)
            }),
            Expr::Match {
                scrutinee, arms, ..
            } => self.emit_match(scrutinee, arms, expected),
            Expr::IsPat { expr, pat, .. } => self.emit_is_pat(expr, pat),
            Expr::StructLit {
                name, base, fields, ..
            } => return self.emit_struct_lit(name, base.as_deref(), fields, expr.ty().repr().as_ref()),
            Expr::CtorStruct {
                enum_name,
                variant,
                fields,
                ..
            } => return self.emit_ctor_struct(enum_name, variant, fields, expr.ty().repr().as_ref()),
            Expr::Coerce {
                value,
                src,
                result_ty,
                ..
            } => {
                let crate::lang::core_ir::CoreTy::Int(dst) = result_ty else {
                    unreachable!("verified integer conversion")
                };
                return self.emit_builtin(
                    B::IntCast(*src, *dst),
                    std::slice::from_ref(value.as_ref()),
                    expected,
                );
            }
            Expr::QualCall {
                builtin: Some(code),
                args: Some(args),
                ..
            } => return self.emit_builtin(*code, args, expected),
            Expr::QualCall {
                target, result_ty, ..
            } if let Some(code) = crate::lang::resolve::undef_refusal(target) => {
                let result = result_ty
                    .repr()
                    .as_ref()
                    .or(expected)
                    .map_or_else(|| "_".to_owned(), |t| self.lean_type(t));
                format!(
                    "(KayoLift.kRefuse (α := {result}) {})",
                    lean_str_lit(&code)
                )
            }
            Expr::QualCall { ns, op, args, .. } => {
                return self.emit_hook_or_ctor_qual(
                    ns,
                    op,
                    args.as_deref().unwrap_or_default(),
                    expr.ty().repr().as_ref(),
                );
            }
            Expr::Call {
                callee,
                target,
                generic_args,
                args,
                ..
            } => return self.emit_call(callee, target, generic_args, args),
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
        })
    }

    fn emit_tuple(&mut self, a: &Expr, b: &Expr, expected: Option<&TypeExpr>) -> Term {
        let (ta, tb) = match expected {
            Some(TypeExpr::Tuple(x, y, ..)) => (Some(x.as_ref()), Some(y.as_ref())),
            _ => (None, None),
        };
        let mut lets = vec![];
        let va = self.operand(&mut lets, "t1", a, ta);
        let vb = self.operand(&mut lets, "t2", b, tb);
        Term::finish(&lets, format!("({va}, {vb})"))
    }

    fn emit_list(&mut self, es: &[Expr], expected: Option<&TypeExpr>) -> Term {
        let et = match expected {
            Some(TypeExpr::List(t)) => Some(t.as_ref()),
            _ => None,
        };
        if es.is_empty() {
            return Term::Value(et.map_or_else(
                || "[]".into(),
                |t| format!("([] : List {})", self.lean_type(t)),
            ));
        }
        let mut lets = Vec::with_capacity(es.len());
        let vars = es
            .iter()
            .map(|e| self.operand(&mut lets, "el", e, et))
            .collect::<Vec<_>>();
        Term::finish(&lets, format!("[{}]", vars.join(", ")))
    }

    fn emit_list_cons(&mut self, head: &Expr, tail: &Expr, expected: Option<&TypeExpr>) -> Term {
        let et = match expected {
            Some(TypeExpr::List(t)) => Some(t.as_ref()),
            _ => None,
        };
        let mut lets = vec![];
        let vh = self.operand(&mut lets, "hd", head, et);
        let vt = self.operand(&mut lets, "tl", tail, expected);
        Term::finish(&lets, format!("({vh} :: {vt})"))
    }

    fn emit_unary(&mut self, op: UnOp, expr: &Expr, expected: Option<&TypeExpr>) -> Term {
        let mut lets = vec![];
        match op {
            UnOp::Not => {
                let v = self.operand(&mut lets, "nb", expr, Some(&TypeExpr::Bool));
                Term::finish(&lets, format!("(!{v})"))
            }
            UnOp::Neg => {
                if let crate::lang::core_ir::CoreTy::Float(fw) = expr.ty() {
                    let fty = fw.to_type_expr();
                    let v = self.operand(&mut lets, "ng", expr, Some(&fty));
                    let ns = match fw {
                        crate::lang::core_ir::FloatWidth::F32 => "KayoF32",
                        crate::lang::core_ir::FloatWidth::F64 => "KayoF64",
                    };
                    return Term::finish(&lets, format!("({ns}.neg {v})"));
                }
                let ty = self
                    .pick_arith_type(expr, expr, expected)
                    .or(Some(TypeExpr::Int));
                let v = self.operand(&mut lets, "ng", expr, ty.as_ref());
                if self.types.mathematical && matches!(ty, Some(TypeExpr::Int)) {
                    return Term::finish(&lets, format!("(-({v} : Int))"));
                }
                self.needs_res = true;
                if ty == Some(TypeExpr::U256) {
                    return Term::Action(wrap_call_lets(
                        &lets,
                        &format!(
                            r#"(KayoLift.kRefuse "neg-non-int" : {} KayoU256)"#,
                            self.monad_type()
                        ),
                    ));
                }
                Term::Action(wrap_call_lets(
                    &lets,
                    &format!("KayoLift.kLift (KayoInt.kNeg {v})"),
                ))
            }
        }
    }

    fn emit_binary(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        expected: Option<&TypeExpr>,
    ) -> Term {
        let mut lets = vec![];
        match op {
            BinOp::And | BinOp::Or | BinOp::Implies => {
                Term::Action(self.emit_short_circuit(op, lhs, rhs))
            }
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                if let crate::lang::core_ir::CoreTy::Float(fw) = lhs.ty() {
                    let fty = fw.to_type_expr();
                    let l = self.operand(&mut lets, "a", lhs, Some(&fty));
                    let r = self.operand(&mut lets, "b", rhs, Some(&fty));
                    let ns = match fw {
                        crate::lang::core_ir::FloatWidth::F32 => "KayoF32",
                        crate::lang::core_ir::FloatWidth::F64 => "KayoF64",
                    };
                    let func = match op {
                        BinOp::Add => "add",
                        BinOp::Sub => "sub",
                        BinOp::Mul => "mul",
                        BinOp::Div => "div",
                        _ => "rem",
                    };
                    return Term::finish(&lets, format!("({ns}.{func} {l} {r})"));
                }
                let ty = self.pick_arith_type(lhs, rhs, expected);
                let l = self.operand(&mut lets, "a", lhs, ty.as_ref());
                let r = self.operand(&mut lets, "b", rhs, ty.as_ref());
                let (oper, name) = match op {
                    BinOp::Add => ("+", "Add"),
                    BinOp::Sub => ("-", "Sub"),
                    BinOp::Mul => ("*", "Mul"),
                    BinOp::Div => ("/", "Div"),
                    _ => ("%", "Rem"),
                };
                if self.types.mathematical && ty == Some(TypeExpr::Int) {
                    return Term::finish(&lets, format!("(({l} : Int) {oper} {r})"));
                }
                self.needs_res = true;
                Term::Action(wrap_call_lets(
                    &lets,
                    &format!("KayoLift.kLift (KayoInt.k{name} {l} {r})"),
                ))
            }
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Concat => {
                let ty = if op == BinOp::Concat {
                    expected.cloned()
                } else {
                    self.pick_arith_type(lhs, rhs, expected)
                };
                let l = self.operand(&mut lets, "a", lhs, ty.as_ref());
                let r = self.operand(&mut lets, "b", rhs, ty.as_ref());
                let func = match op {
                    BinOp::BitAnd => "KayoInt.kBitAnd",
                    BinOp::BitOr => "KayoInt.kBitOr",
                    BinOp::BitXor => "KayoInt.kBitXor",
                    _ => "KayoConcat.kConcat",
                };
                Term::finish(&lets, format!("({func} {l} {r})"))
            }
            BinOp::Shl | BinOp::Shr => self.emit_shift(op, lhs, rhs, expected),
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                self.emit_comparison(op, lhs, rhs)
            }
        }
    }

    fn emit_comparison(&mut self, op: BinOp, lhs: &Expr, rhs: &Expr) -> Term {
        let ty = Self::pick_cmp_type(lhs, rhs);
        let mut lets = vec![];
        let mixed_wide = ty == Some(TypeExpr::Int)
            && [lhs, rhs]
                .iter()
                .any(|x| x.ty().repr() == Some(TypeExpr::U256));
        self.needs_coercion |= mixed_wide;
        let mut operand = |e: &Expr| {
            if mixed_wide && e.ty().repr() == Some(TypeExpr::U256) {
                let v = self.operand(&mut lets, "wide", e, Some(&TypeExpr::U256));
                return format!("(Int.ofNat {v}.val)");
            }
            if matches!(e, Expr::Int(..))
                && ty == Some(TypeExpr::Int)
                && (!mixed_wide || matches!(op, BinOp::Eq | BinOp::Ne))
            {
                let value = self.emit_typed(e, ty.as_ref());
                return self.bind(&mut lets, "cmp", value);
            }
            let v = self.operand(&mut lets, "cmp", e, ty.as_ref());
            if mixed_wide && !matches!(op, BinOp::Eq | BinOp::Ne) {
                format!("({v} % (2^256 : Int))")
            } else {
                v
            }
        };
        let left = operand(lhs);
        let right = operand(rhs);
        let cmp = match op {
            BinOp::Eq => format!("({left} == {right})"),
            BinOp::Ne => format!("({left} != {right})"),
            BinOp::Lt => format!("(decide ({left} < {right}))"),
            BinOp::Le => format!("(decide ({left} <= {right}))"),
            BinOp::Gt => format!("(decide ({left} > {right}))"),
            BinOp::Ge => format!("(decide ({left} >= {right}))"),
            _ => unreachable!(),
        };
        Term::finish(&lets, cmp)
    }

    fn emit_shift(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        expected: Option<&TypeExpr>,
    ) -> Term {
        let ty = self.pick_arith_type(lhs, lhs, expected);
        let count = rhs.ty().repr().filter(is_int_type).unwrap_or(TypeExpr::U64);
        let mut lets = vec![];
        let vl = self.operand(&mut lets, "a", lhs, ty.as_ref());
        let vr = self.operand(&mut lets, "b", rhs, Some(&count));
        let func = if op == BinOp::Shl {
            "KayoInt.kShl"
        } else {
            "KayoInt.kShr"
        };
        let shift = if ty == Some(TypeExpr::U256) && count == TypeExpr::Int {
            format!("if {vr} < 0 then 256 else {vr}.toNat")
        } else if ty == Some(TypeExpr::U256) && count == TypeExpr::I64 {
            format!("if {vr}.toInt < 0 then 256 else {vr}.toInt.toNat")
        } else {
            format!("KayoInt.kToNat {vr}")
        };
        let result = format!("({func} {vl} ({shift}))");
        Term::finish(&lets, result)
    }

    fn emit_short_circuit(&mut self, op: BinOp, lhs: &Expr, rhs: &Expr) -> String {
        let mut lets = vec![];
        let l = self.operand(&mut lets, "sc", lhs, Some(&TypeExpr::Bool));
        let r = self.emit_expr(rhs, Some(&TypeExpr::Bool));
        let branch = match op {
            BinOp::And => format!("if {l} then {r} else pure false"),
            BinOp::Or => format!("if {l} then pure true else {r}"),
            BinOp::Implies => format!("if {l} then {r} else pure true"),
            _ => unreachable!(),
        };
        wrap_call_lets(&lets, &branch)
    }

    fn emit_field(&mut self, base: &Expr, field: &str) -> Term {
        let mut lets = vec![];
        let value = self.operand(&mut lets, "fb", base, None);
        let proj = match field {
            "0" => "fst".to_owned(),
            "1" => "snd".to_owned(),
            "last" | "first"
                if matches!(
                    base.ty(),
                    crate::lang::core_ir::CoreTy::Trace(_) | crate::lang::core_ir::CoreTy::List(_)
                ) =>
            {
                let f = if field == "last" {
                    "kayoFieldLast"
                } else {
                    "kayoFieldFirst"
                };
                return Term::Action(wrap_call_lets(
                    &lets,
                    &format!("KayoLift.kLift ({f} {value})"),
                ));
            }
            _ => lean_ident(field),
        };
        let value = format!("({value}).{proj}");
        let value = match self.indexed_field(base, field) {
            Some((declared, inst)) => self.at_normal(&inst, &value, &declared),
            None => value,
        };
        Term::finish(&lets, value)
    }

    /// Generic arguments of the data type instance that `lean` renders to, whose normal form is
    /// `normal`.
    fn instance(&self, lean: (&TypeExpr, &NatAtoms), normal: &TypeExpr) -> Option<Instance> {
        let (TypeExpr::Named(name, lean_args), TypeExpr::Named(normal_name, args)) =
            (lean.0, normal)
        else {
            return None;
        };
        let generics = data_generics(self.core, name);
        if name != normal_name
            || generics.is_empty()
            || generics.len() != args.len()
            || generics.len() != lean_args.len()
        {
            return None;
        }
        let mut inst = Instance::default();
        for ((g, arg), lean_arg) in generics.iter().zip(args).zip(lean_args) {
            inst.bind(
                g.name(),
                arg.clone(),
                self.lean_type_subst(lean_arg, lean.1),
            );
        }
        Some(inst)
    }

    /// Generic arguments of the data type of a value of type `ty`, which is in normal form.
    fn value_instance(&self, ty: &TypeExpr) -> Option<Instance> {
        self.instance((ty, &NatAtoms::new()), ty)
    }

    /// `value`, which Lean types as `declared` at the arguments of `inst`, at the normal form
    /// of that type.
    fn at_normal(&self, inst: &Instance, value: &str, declared: &TypeExpr) -> String {
        match inst.normal(declared) {
            Some(normal) => lean_index_cast(
                self.core,
                &self.type_scope(),
                value,
                (declared, &inst.atoms),
                (&normal, &NatAtoms::new()),
            ),
            None => value.to_owned(),
        }
    }

    /// `value`, whose Lean type is the normal form of `declared` at the arguments of `inst`, at
    /// the type that Lean computes for `declared` at those arguments.
    fn at_declared(&self, inst: &Instance, value: &str, declared: &TypeExpr) -> String {
        match inst.normal(declared) {
            Some(normal) => lean_index_cast(
                self.core,
                &self.type_scope(),
                value,
                (&normal, &NatAtoms::new()),
                (declared, &inst.atoms),
            ),
            None => value.to_owned(),
        }
    }

    /// `term : T`, ascribed with `ty` when `T` is an instance `ty` of a const-generic data type:
    /// Lean cannot solve an index of `T` from the type of a member such as `Word (?A + ?B)`.
    fn ascribe_indexed(&self, term: String, ty: Option<&TypeExpr>) -> String {
        match ty {
            Some(ty) if self.is_indexed_instance(ty) => {
                format!("({term} : {})", self.lean_type(ty))
            }
            _ => term,
        }
    }

    /// Whether `ty` is a resolved instance of a data type that has a const `Nat` parameter.
    fn is_indexed_instance(&self, ty: &TypeExpr) -> bool {
        matches!(ty, TypeExpr::Named(name, _)
            if data_generics(self.core, name)
                .iter()
                .any(|g| matches!(g, CoreGenericParam::ConstNat { .. }))
                && !type_has_int(ty))
    }

    /// Rebindings `(x, cast)` of the variables that `pat` binds at a Lean type which differs
    /// from the normal form. `lean` is the Lean type of the matched value and `normal` its
    /// normal form.
    fn pat_casts(
        &self,
        pat: &Pat,
        lean: (&TypeExpr, &NatAtoms),
        normal: &TypeExpr,
        out: &mut Vec<(String, String)>,
    ) {
        let bind = |x: &crate::lang::core_ir::VarId, out: &mut Vec<(String, String)>| {
            let name = lean_ident(x);
            let cast = lean_index_cast(
                self.core,
                &self.type_scope(),
                &name,
                lean,
                (normal, &NatAtoms::new()),
            );
            if cast != name && out.iter().all(|(bound, _)| *bound != name) {
                out.push((name, cast));
            }
        };
        match (pat, lean.0, normal) {
            (Pat::Bind(x), ..) => bind(x, out),
            (Pat::At(x, inner), ..) => {
                bind(x, out);
                self.pat_casts(inner, lean, normal, out);
            }
            (Pat::Or(a, b), ..) => {
                self.pat_casts(a, lean, normal, out);
                self.pat_casts(b, lean, normal, out);
            }
            (Pat::Some(p), TypeExpr::Option(l), TypeExpr::Option(n))
            | (Pat::ListSingle(p), TypeExpr::List(l), TypeExpr::List(n))
            | (Pat::Ok(p), TypeExpr::Result(l, _), TypeExpr::Result(n, _))
            | (Pat::Err(p), TypeExpr::Result(_, l), TypeExpr::Result(_, n)) => {
                self.pat_casts(p, (l, lean.1), n, out);
            }
            (Pat::Tuple(a, b), TypeExpr::Tuple(la, lb, ..), TypeExpr::Tuple(na, nb, ..)) => {
                self.pat_casts(a, (la, lean.1), na, out);
                self.pat_casts(b, (lb, lean.1), nb, out);
            }
            (Pat::ListCons { head, tail, .. }, TypeExpr::List(l), TypeExpr::List(n)) => {
                self.pat_casts(head, (l, lean.1), n, out);
                self.pat_casts(tail, lean, normal, out);
            }
            (Pat::Ctor { enum_name, variant, args, .. }, ..) => {
                let key = (enum_name.clone(), variant.clone());
                if let Some(inst) = self.instance(lean, normal)
                    && let Some(declared) = self.types.enum_tuples.get(&key)
                {
                    for (p, ty) in args.iter().zip(declared) {
                        self.member_pat_casts(p, &inst, ty, out);
                    }
                }
            }
            (Pat::CtorStruct { enum_name, variant, fields, .. }, ..) => {
                if let Some(inst) = self.instance(lean, normal) {
                    let declared = self.ctor_struct_field_order(enum_name, variant);
                    self.field_pat_casts(fields, &inst, &declared, out);
                }
            }
            (Pat::Struct { fields, .. }, TypeExpr::Named(name, _), _) => {
                if let Some(inst) = self.instance(lean, normal)
                    && let Some(decl) = self.core.structs.iter().find(|s| &s.name == name)
                {
                    let declared: Vec<(String, TypeExpr)> =
                        decl.fields.iter().map(|f| (f.name.clone(), f.ty.clone())).collect();
                    self.field_pat_casts(fields, &inst, &declared, out);
                }
            }
            _ => {}
        }
    }

    fn member_pat_casts(
        &self,
        pat: &Pat,
        inst: &Instance,
        declared: &TypeExpr,
        out: &mut Vec<(String, String)>,
    ) {
        if let Some(normal) = inst.normal(declared) {
            self.pat_casts(pat, (declared, &inst.atoms), &normal, out);
        }
    }

    fn field_pat_casts(
        &self,
        fields: &[FieldPat],
        inst: &Instance,
        declared: &[(String, TypeExpr)],
        out: &mut Vec<(String, String)>,
    ) {
        let field = |name: &str| declared.iter().find(|(k, _)| k == name).map(|(_, ty)| ty);
        for fp in fields {
            match fp {
                FieldPat::Rest => {}
                FieldPat::Shorthand(x) => {
                    if let Some(ty) = field(&x.name_hint) {
                        self.member_pat_casts(&Pat::Bind(x.clone()), inst, ty, out);
                    }
                }
                FieldPat::Named(name, p) => {
                    if let Some(ty) = field(name) {
                        self.member_pat_casts(p, inst, ty, out);
                    }
                }
            }
        }
    }

    /// Declared type of `field` of a generic struct value `base`, and the generic arguments of
    /// the struct.
    fn indexed_field(&self, base: &Expr, field: &str) -> Option<(TypeExpr, Instance)> {
        let ty = self.index_type(base)?;
        let TypeExpr::Named(name, _) = &ty else {
            return None;
        };
        let decl = self.core.structs.iter().find(|s| &s.name == name)?;
        let declared = decl.fields.iter().find(|f| f.name == field)?.ty.clone();
        Some((declared, self.value_instance(&ty)?))
    }

    fn emit_try(&mut self, e: &Expr) -> String {
        self.needs_res = true;
        let v = self.fresh("tr");
        let ev = self.emit_expr(e, None);
        if self.function.is_none() && self.monad == LeanMonad::Opt {
            return format!("(do let {v} ← {ev}; KayoRule.unwrap {v})");
        }
        if self.function.is_none() && self.monad == LeanMonad::Err {
            return format!("(do let {v} ← {ev}; KayoBody.err {v})");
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
        let next = rest.map_or_else(|| "(pure ())".to_owned(), |r| self.emit_expr(r, expected));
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
            .or_else(|| then_br.ty().repr().filter(|t| !type_has_placeholder_int(t)))
            .or_else(|| else_br.ty().repr().filter(|t| !type_has_placeholder_int(t)))
            .or_else(|| then_br.ty().repr().filter(|t| *t != TypeExpr::Int))
            .or_else(|| else_br.ty().repr().filter(|t| *t != TypeExpr::Int));
        let eff = expected.or_else(|| {
            br_ty
                .as_ref()
                .filter(|t| !matches!(t, TypeExpr::Result(_, _)))
        });
        let mut lets = vec![];
        let vc = self.operand(&mut lets, "if", cond, Some(&TypeExpr::Bool));
        let et = self.emit_expr(then_br, eff);
        let ee = self.emit_expr(else_br, eff);
        wrap_call_lets(&lets, &format!("if {vc} then {et} else {ee}"))
    }

    fn emit_let(
        &mut self,
        pat: &Pat,
        ann_ty: Option<&TypeExpr>,
        value: &Expr,
        body: &Expr,
        emit_body: impl FnOnce(&mut Self) -> String,
    ) -> String {
        let vty = ann_ty.cloned().or_else(|| {
            // An untyped seed/default literal is polymorphic. Lean infers its width
            // from the fold body or map values, so it cannot establish a mixed Int op.
            let inferred = self.index_type(value)?;
            let default_literal = match value {
                Expr::ListFold { init, .. } => matches!(init.as_ref(), Expr::Int(..)),
                Expr::QualCall {
                    builtin: Some(B::MapGetOr | B::ListGetOr),
                    args: Some(args),
                    ..
                } => {
                    matches!(args.last(), Some(Expr::Int(..)))
                        && args.first().and_then(|e| e.ty().repr()).is_none()
                }
                _ => false,
            };
            (inferred != TypeExpr::Int || !default_literal).then_some(inferred)
        });
        let ev = if matches!(value, Expr::None(_))
            && ann_ty.is_none()
            && let Some(TypeExpr::Option(inner)) = vty.as_ref()
        {
            Term::Value(format!("(@Option.none {})", self.lean_type(inner)))
        } else {
            self.term(value, ann_ty)
        };
        // Preserve the spelling of ordinary shadowing. Only a live outer
        // reference across this binder makes alpha-renaming necessary.
        if let Pat::Bind(v) = pat
            && self.locals.contains_key(&v.name_hint)
            && captures(v, body)
        {
            self.renamed.insert(v.id);
        }
        let vv = self.fresh("lv");
        let saved = self.locals.clone();
        if let Some(ref ty) = vty {
            self.types.bind_pat_types(pat, ty, &mut self.locals);
        }
        let eb = emit_body(self);
        self.locals = saved;
        let mut bound = BTreeSet::new();
        if let (Pat::Bind(v), Term::Value(rhs)) = (pat, &ev) {
            let name = self.var_name(v);
            let annotation = ann_ty
                .map_or_else(String::new, |t| format!(" : {}", self.lean_type(t)));
            return format!("(let {name}{annotation} := {rhs}; {eb})");
        }
        let ev = ev.action();
        let fail = "(KayoLift.kRefuse \"let-pattern-mismatch\")";
        let matched = self.emit_pat_cps(&vv, pat, vty.as_ref(), &mut bound, &eb, fail);
        self.needs_res |= matched.contains(fail);
        if let Some(t) = ann_ty {
            format!("(do let {vv} : {} ← {ev}; {matched})", self.lean_type(t))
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
        } else if self.monad == LeanMonad::Err {
            "KayoBody Unit Unit _"
        } else {
            "Outcome"
        }
    }

    fn match_type(arms: &[(Pat, Expr)]) -> Option<TypeExpr> {
        for strict in [true, false] {
            for (_, body) in arms {
                if let Some(ty) = body.ty().repr()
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
        let sty = scrutinee.ty().repr();
        let arm_ty = expected.cloned().or_else(|| Self::match_type(arms));
        let eff = expected.or_else(|| {
            arm_ty
                .as_ref()
                .filter(|t| !matches!(t, TypeExpr::Result(_, _)))
        });
        let scrut_term = self.term(scrutinee, None);
        let (v, bind) = if let Some(n) = self.reference(scrutinee) {
            (n, false)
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
            self.rename_pattern_names(pat);
            let body = self.emit_expr(arm, eff);
            self.locals = saved;
            let pattern = crate::lang::core_ir::expand_or(pat)
                .iter()
                .map(|alt| Self::native_pat(self.types, alt, &mut BTreeSet::new()))
                .collect::<Option<Vec<_>>>()
                .map(|ps| ps.join(" | "));
            guarded |= pattern.is_none();
            // A guarded arm casts each member while it destructures the value.
            let mut casts = Vec::new();
            if pattern.is_some()
                && let Some(ty) = &sty
            {
                self.pat_casts(pat, (ty, &NatAtoms::new()), ty, &mut casts);
            }
            let body = casts
                .iter()
                .rev()
                .fold(body, |body, (x, cast)| format!("(let {x} := {cast}; {body})"));
            branches.push((pat, pattern, body));
        }
        let fail = "(KayoLift.kRefuse \"non-exhaustive-match\")";
        let term = if guarded {
            let mut tail = fail.to_owned();
            for (p, pattern, body) in branches.into_iter().rev() {
                if let Some(pat) = pattern {
                    tail = if Self::is_irrefutable_pat(p, &self.types.enums) {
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
            if crate::lang::usefulness::core_needs_fallback(arms, &self.types.enums) {
                self.needs_res = true;
                let _ = write!(result, " | _ => {fail}");
            }
            result.push(')');
            result
        };
        if bind {
            match scrut_term {
                Term::Value(val) => format!("(let {v} := {val}; {term})"),
                Term::Action(act) => format!("(do let {v} ← {act}; {term})"),
            }
        } else {
            term
        }
    }

    /// Emits the body of a member of a structural `mutual` block: the `match` on the decreasing
    /// parameter `param` at the top, with the leading `let`s of `shape` and the wrapper `finish`
    /// inside every arm.
    ///
    /// The functional induction principle of the block then has one case per arm.
    pub fn emit_hoisted_match(
        &mut self,
        shape: &crate::lang::analyze::StructuralMatch<'_>,
        param: &crate::lang::core_ir::Param,
        ret: &TypeExpr,
        finish: &dyn Fn(String) -> String,
    ) -> String {
        let mut result = format!("match {} with", lean_ident(&param.name));
        for (pat, arm) in shape.arms {
            let saved = self.locals.clone();
            let saved_renamed = self.renamed.clone();
            self.types.bind_pat_types(pat, &param.ty, &mut self.locals);
            self.rename_pattern_names(pat);
            let arm = shape.lets.iter().rev().fold(arm.clone(), |body, l| match l {
                Expr::Let { pat, ty, value, result_ty, .. } => Expr::Let {
                    pat: pat.clone(),
                    ty: ty.clone(),
                    value: value.clone(),
                    body: Box::new(body),
                    result_ty: result_ty.clone(),
                },
                _ => body,
            });
            let body = self.emit_expr(&arm, Some(ret));
            self.locals = saved;
            self.renamed = saved_renamed;
            let alts: Vec<String> = crate::lang::core_ir::expand_or(pat)
                .iter()
                .filter_map(|alt| Self::native_pat(self.types, alt, &mut BTreeSet::new()))
                .collect();
            let _ = write!(result, "\n  | {} => {}", alts.join(" | "), finish(body));
        }
        if crate::lang::usefulness::core_needs_fallback(shape.arms, &self.types.enums) {
            let fail = "(KayoLift.kRefuse \"non-exhaustive-match\")".to_owned();
            let _ = write!(result, "\n  | _ => {}", finish(fail));
        }
        result
    }

    /// Whether `p` matches every value of its type without a fallback branch.
    ///
    /// A binder that repeats an earlier binder of `p` is an equality test, so it is refutable.
    pub(super) fn is_irrefutable_pat(
        p: &Pat,
        enums: &crate::lang::usefulness::EnumSigs,
    ) -> bool {
        Self::irrefutable_after(p, enums, &mut BTreeSet::new())
    }

    fn irrefutable_after(
        p: &Pat,
        enums: &crate::lang::usefulness::EnumSigs,
        seen: &mut BTreeSet<VarId>,
    ) -> bool {
        let singleton = |name: &String| enums.get(name).is_some_and(|vs| vs.len() == 1);
        let fields_ok = |fields: &[FieldPat], seen: &mut BTreeSet<VarId>| {
            fields.iter().all(|f| match f {
                FieldPat::Named(_, sub) => Self::irrefutable_after(sub, enums, seen),
                FieldPat::Shorthand(v) => seen.insert(v.clone()),
                FieldPat::Rest => true,
            })
        };
        match p {
            Pat::Wild => true,
            Pat::Bind(v) => seen.insert(v.clone()),
            Pat::At(v, inner) => {
                seen.insert(v.clone()) && Self::irrefutable_after(inner, enums, seen)
            }
            Pat::Tuple(a, b) => {
                Self::irrefutable_after(a, enums, seen) && Self::irrefutable_after(b, enums, seen)
            }
            Pat::Struct { fields, .. } => fields_ok(fields, seen),
            Pat::Or(l, r) => {
                let before = seen.clone();
                Self::irrefutable_after(l, enums, seen) || {
                    *seen = before;
                    Self::irrefutable_after(r, enums, seen)
                }
            }
            Pat::Ctor {
                enum_name, args, ..
            } => {
                singleton(enum_name)
                    && args.iter().all(|a| Self::irrefutable_after(a, enums, seen))
            }
            Pat::CtorStruct {
                enum_name, fields, ..
            } => singleton(enum_name) && fields_ok(fields, seen),
            _ => false,
        }
    }

    pub(super) fn native_pat(
        types: &crate::lang::backend::native::types::TypeCtx,
        p: &Pat,
        bound: &mut BTreeSet<String>,
    ) -> Option<String> {
        Some(match p {
            Pat::Wild => "_".to_owned(),
            Pat::Bind(n) if bound.insert(n.name_hint.clone()) => pattern_ident(n),
            Pat::At(n, p) if bound.insert(n.name_hint.clone()) => {
                format!("({}@{})", pattern_ident(n), Self::native_pat(types, p, bound)?)
            }
            Pat::Bool(b) => b.to_string(),
            Pat::Str(s) => lean_str_lit(s),
            Pat::Int(n) if *n >= 0 => n.to_string(),
            Pat::BigZ(n) => format!("({n})"),
            Pat::None => "Option.none".to_owned(),
            Pat::Some(p) => format!("(Option.some {})", Self::native_pat(types, p, bound)?),
            Pat::Ok(p) => format!("(Except.ok {})", Self::native_pat(types, p, bound)?),
            Pat::Err(p) => format!("(Except.error {})", Self::native_pat(types, p, bound)?),
            Pat::ListEmpty => "[]".to_owned(),
            Pat::ListSingle(p) => format!("[{}]", Self::native_pat(types, p, bound)?),
            Pat::ListCons { head, tail, .. } => format!(
                "({} :: {})",
                Self::native_pat(types, head, bound)?,
                Self::native_pat(types, tail, bound)?
            ),
            Pat::Tuple(a, b) => format!(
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
                let owner = if types.machines.contains_key(enum_name) {
                    format!("{}State", types.state_owner(enum_name))
                } else {
                    enum_name.clone()
                };
                format!("({owner}.{variant} {})", ps.join(" "))
            }
            Pat::CtorStruct {
                enum_name,
                variant,
                fields,
                ..
            } => {
                let owner = if types.machines.contains_key(enum_name) {
                    format!("{}State", types.state_owner(enum_name))
                } else {
                    enum_name.clone()
                };
                let mut pat = format!("({owner}.{variant}");
                for field in fields {
                    let (name, sub) = match field {
                        FieldPat::Named(n, p) => (n, Self::native_pat(types, p, bound)?),
                        FieldPat::Shorthand(n) if bound.insert(n.name_hint.clone()) => {
                            (&n.name_hint, pattern_ident(n))
                        }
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
                        FieldPat::Shorthand(n) if bound.insert(n.name_hint.clone()) => {
                            ps.push(if is_lean_pattern_name(n) {
                                format!("{} := {}", lean_ident(n), renamed_ident(n))
                            } else {
                                lean_ident(n)
                            });
                        }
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
        let sty = expr.ty().repr();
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
        ty: Option<&TypeExpr>,
    ) -> Term {
        let decl = self.core.structs.iter().find(|s| s.name == name);
        let tparams: Vec<String> = decl.map(StructDecl::generic_param_names).unwrap_or_default();
        let inst = ty.and_then(|ty| self.value_instance(ty));
        let mut lets = Vec::new();
        let base_var = base.map(|b| self.operand(&mut lets, "sb", b, b.ty().repr().as_ref()));
        let mut assigns = Vec::with_capacity(fields.len());
        let mut indexed = false;
        for (k, e) in fields {
            let fv = self.operand(&mut lets, "sf", e, e.ty().repr().as_ref());
            let declared = decl.and_then(|d| d.fields.iter().find(|f| &f.name == k));
            let cast = match (&inst, declared) {
                (Some(inst), Some(f)) => self.at_declared(inst, &fv, &f.ty),
                _ => fv.clone(),
            };
            indexed |= cast != fv;
            assigns.push(format!("{} := {cast}", lean_ident(k)));
        }
        let ty_annot = match ty {
            Some(ty) if indexed || self.is_indexed_instance(ty) => self.lean_type(ty),
            _ if tparams.is_empty() => name.to_owned(),
            _ => format!("{name}{}", " _".repeat(tparams.len())),
        };
        let ctor = match base_var {
            Some(bv) => format!("({{ {bv} with {} }} : {ty_annot})", assigns.join(", ")),
            None => format!("({{ {} }} : {ty_annot})", assigns.join(", ")),
        };
        Term::finish(&lets, ctor)
    }

    fn emit_ctor_struct(
        &mut self,
        enum_name: &str,
        variant: &str,
        fields: &[(String, Expr)],
        ty: Option<&TypeExpr>,
    ) -> Term {
        let ordered = self.ctor_struct_field_order(enum_name, variant);
        let inst = ty.and_then(|ty| self.value_instance(ty));
        let owner = if self.types.machines.contains_key(enum_name) {
            format!("{}State", self.types.state_owner(enum_name))
        } else {
            enum_name.to_owned()
        };
        let mut lets = Vec::new();
        let values: BTreeMap<_, _> = fields
            .iter()
            .map(|(name, e)| {
                (
                    name,
                    self.operand(&mut lets, "cf", e, e.ty().repr().as_ref()),
                )
            })
            .collect();
        let args: Vec<String> = ordered
            .iter()
            .map(|(name, declared)| match &inst {
                Some(inst) => self.at_declared(inst, &values[name], declared),
                None => values[name].clone(),
            })
            .collect();
        let app = if args.is_empty() {
            self.ascribe_indexed(format!("{owner}.{variant}"), ty)
        } else {
            self.ascribe_indexed(format!("({owner}.{variant} {})", args.join(" ")), ty)
        };
        Term::finish(&lets, app)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive match dispatching BuiltinOp variants to Lean emitters"
    )]
    fn emit_builtin(&mut self, code: B, as_: &[Expr], expected: Option<&TypeExpr>) -> Term {
        match code {
            B::MapEmpty
            | B::MapInsert
            | B::MapGet
            | B::MapGetOr
            | B::MapContains
            | B::MapRemove
            | B::MapEntries => self.emit_map_builtin_qual(code, as_, expected),
            B::SetEmpty | B::SetInsert | B::SetContains => {
                Some(self.emit_set_builtin_qual(code, as_, expected))
            }
            B::ListLen
            | B::ListPush
            | B::ListGet
            | B::ListGetOr
            | B::ListSet
            | B::ListTake
            | B::ListDrop
            | B::ListReverse
            | B::ListConcat => self.emit_list_str_builtin_qual(code, as_, expected),
            B::StrLen
            | B::StrConcat
            | B::StrStartsWith
            | B::StrEndsWith
            | B::StrStripPrefix
            | B::StrStripSuffix
            | B::StrSlice
            | B::StrByteAt
            | B::StrUnescapeLit => self.emit_str_builtin_qual(code, as_, expected),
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
            | B::BytesFromU256Be
            | B::IntCast(W::Int, _)
            | B::IntToStr(W::Int)
            | B::IntCheckedDiv(W::Int)
            | B::IntCheckedRem(W::Int)
            | B::IntTruncDiv(W::Int)
            | B::IntTruncRem(W::Int) => self.emit_bytes_int_builtin_qual(code, as_),
            B::SpanOf
            | B::SyntaxArenaRoot
            | B::SyntaxArenaNodeCount
            | B::SyntaxArenaNodeKind
            | B::SyntaxArenaNodeIsLeaf
            | B::SyntaxArenaNodeSpan
            | B::SyntaxArenaChildren
            | B::SyntaxArenaChildCount
            | B::SyntaxArenaChildAt
            | B::SyntaxArenaLeafText
            | B::SyntaxArenaSource => None,
            B::IntCast(..)
            | B::IntToStr(_)
            | B::U256ToHex
            | B::U256FromHex
            | B::IntWrappingAdd(_)
            | B::IntWrappingSub(_)
            | B::IntWrappingMul(_)
            | B::IntCheckedAdd(_)
            | B::IntCheckedSub(_)
            | B::IntCheckedMul(_)
            | B::IntCheckedDiv(_)
            | B::IntCheckedRem(_)
            | B::IntTruncDiv(_)
            | B::IntTruncRem(_)
            | B::IntSaturatingAdd(_)
            | B::IntSaturatingSub(_)
            | B::IntSaturatingMul(_) => Some(self.emit_width_call(code, as_)),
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
            | B::FloatCast(_, _) => Some(self.emit_float_call(code, as_)),
            B::IntClz(_)
            | B::IntCtz(_)
            | B::IntPopcnt(_)
            | B::IntRotl(_)
            | B::IntRotr(_)
            | B::IntLtS(_)
            | B::IntLeS(_)
            | B::IntGtS(_)
            | B::IntGeS(_)
            | B::IntDivS(_)
            | B::IntRemS(_)
            | B::IntCheckedDivS(_)
            | B::IntCheckedRemS(_)
            | B::IntShrSMasked(_)
            | B::IntShrSSat(_)
            | B::IntSext(_) => Some(self.emit_fixed_width_call(code, as_)),
        }
        .expect("verified builtin")
    }

    fn emit_fixed_width_call(&mut self, op: B, as_: &[Expr]) -> Term {
        let wty = op.width().expect("fixed-width builtin").repr();
        let name = match op {
            B::IntClz(_) => "kClz",
            B::IntCtz(_) => "kCtz",
            B::IntPopcnt(_) => "kPopcnt",
            B::IntRotl(_) => "kRotl",
            B::IntRotr(_) => "kRotr",
            B::IntLtS(_) => "kLtS",
            B::IntLeS(_) => "kLeS",
            B::IntGtS(_) => "kGtS",
            B::IntGeS(_) => "kGeS",
            B::IntDivS(_) => "kDivS",
            B::IntRemS(_) => "kRemS",
            B::IntCheckedDivS(_) => "kCheckedDivS",
            B::IntCheckedRemS(_) => "kCheckedRemS",
            B::IntShrSMasked(_) => "kShrSMasked",
            B::IntShrSSat(_) => "kShrSSat",
            _ => "kSext",
        };
        let mut lets = Vec::new();
        let mut vals = Vec::with_capacity(as_.len());
        for (i, arg) in as_.iter().enumerate() {
            let ty = if matches!(op, B::IntSext(_)) && i == 1 {
                TypeExpr::U32
            } else {
                wty.clone()
            };
            let prefix = if i == 0 { "fw0" } else { "fw1" };
            vals.push(self.operand(&mut lets, prefix, arg, Some(&ty)));
        }
        let call = format!("(KayoFixedWidth.{name} {})", vals.join(" "));
        if matches!(op, B::IntDivS(_) | B::IntRemS(_) | B::IntSext(_)) {
            self.needs_res = true;
            return Term::Action(wrap_call_lets(&lets, &format!("KayoLift.kLift {call}")));
        }
        Term::finish(&lets, call)
    }

    fn emit_float_call(&mut self, op: B, as_: &[Expr]) -> Term {
        use crate::lang::core_ir::FloatWidth as FW;
        let ns_of = |w: FW| match w {
            FW::F32 => "KayoF32",
            FW::F64 => "KayoF64",
        };
        let unary = |this: &mut Self, arg: &Expr, ty: &TypeExpr, func: &str| {
            let mut lets = Vec::new();
            let v = this.operand(&mut lets, "f0", arg, Some(ty));
            Term::finish(&lets, format!("({func} {v})"))
        };
        let binary = |this: &mut Self, a: &Expr, b: &Expr, ty: &TypeExpr, func: &str| {
            let mut lets = Vec::new();
            let v0 = this.operand(&mut lets, "f0", a, Some(ty));
            let v1 = this.operand(&mut lets, "f1", b, Some(ty));
            Term::finish(&lets, format!("({func} {v0} {v1})"))
        };
        match op {
            B::FloatFromBits(FW::F32) => unary(self, &as_[0], &TypeExpr::U32, "KayoF32.fromBits"),
            B::FloatFromBits(FW::F64) => unary(self, &as_[0], &TypeExpr::U64, "KayoF64.fromBits"),
            B::FloatToBits(w) => unary(self, &as_[0], &w.to_type_expr(), &format!("{}.toBits", ns_of(w))),
            B::FloatIsNaN(w) => unary(self, &as_[0], &w.to_type_expr(), &format!("{}.isNaN", ns_of(w))),
            B::FloatIsInfinite(w) => unary(self, &as_[0], &w.to_type_expr(), &format!("{}.isInfinite", ns_of(w))),
            B::FloatNeg(w) => unary(self, &as_[0], &w.to_type_expr(), &format!("{}.neg", ns_of(w))),
            B::FloatAbs(w) => unary(self, &as_[0], &w.to_type_expr(), &format!("{}.abs", ns_of(w))),
            B::FloatSqrt(w) => unary(self, &as_[0], &w.to_type_expr(), &format!("{}.sqrt", ns_of(w))),
            B::FloatAdd(w) => binary(self, &as_[0], &as_[1], &w.to_type_expr(), &format!("{}.add", ns_of(w))),
            B::FloatSub(w) => binary(self, &as_[0], &as_[1], &w.to_type_expr(), &format!("{}.sub", ns_of(w))),
            B::FloatMul(w) => binary(self, &as_[0], &as_[1], &w.to_type_expr(), &format!("{}.mul", ns_of(w))),
            B::FloatDiv(w) => binary(self, &as_[0], &as_[1], &w.to_type_expr(), &format!("{}.div", ns_of(w))),
            B::FloatRem(w) => binary(self, &as_[0], &as_[1], &w.to_type_expr(), &format!("{}.rem", ns_of(w))),
            B::FloatIeeeEq(w) => binary(self, &as_[0], &as_[1], &w.to_type_expr(), &format!("{}.ieeeEq", ns_of(w))),
            B::FloatIeeeLt(w) => binary(self, &as_[0], &as_[1], &w.to_type_expr(), &format!("{}.ieeeLt", ns_of(w))),
            B::FloatIeeeLe(w) => binary(self, &as_[0], &as_[1], &w.to_type_expr(), &format!("{}.ieeeLe", ns_of(w))),
            B::FloatIeeeGt(w) => binary(self, &as_[0], &as_[1], &w.to_type_expr(), &format!("{}.ieeeGt", ns_of(w))),
            B::FloatIeeeGe(w) => binary(self, &as_[0], &as_[1], &w.to_type_expr(), &format!("{}.ieeeGe", ns_of(w))),
            B::FloatCast(FW::F32, FW::F64) => unary(self, &as_[0], &TypeExpr::F32, "KayoF32.toF64"),
            B::FloatCast(FW::F64, FW::F32) => unary(self, &as_[0], &TypeExpr::F64, "KayoF64.toF32"),
            _ => unreachable!("handled above"),
        }
    }

    fn emit_width_unary_call(&mut self, op: B, wty: &TypeExpr, arg: &Expr) -> Term {
        let arg_ty = if op == B::U256FromHex {
            TypeExpr::Str
        } else {
            wty.clone()
        };
        let mut lets = Vec::new();
        let v0 = self.numeric_operand(&mut lets, "w0", arg, Some(&arg_ty));
        let conv = match op {
            B::IntCast(W::U8 | W::U64, W::U32) => format!("(UInt32.ofNat {v0}.toNat)"),
            B::IntCast(W::U8 | W::U16 | W::U32, W::U64) => format!("(UInt64.ofNat {v0}.toNat)"),
            B::IntCast(W::U8 | W::U64, W::U256) => {
                format!("(KayoU256.ofNat {v0}.toNat)")
            }
            B::IntCast(W::U8 | W::U16 | W::U32 | W::U64, W::Int) => {
                format!("(Int.ofNat {v0}.toNat)")
            }
            B::IntCast(W::I64, W::Int) => format!("({v0}.toInt)"),
            B::IntCast(W::Int, W::I64) => format!("(Int64.ofInt {v0})"),
            B::IntCast(W::U32 | W::U64, W::U8) => format!("(UInt8.ofNat {v0}.toNat)"),
            B::IntCast(W::U64, W::I64) => format!("(kayoU64ToI64 {v0})"),
            B::IntCast(W::I64, W::U64) => format!("(kayoI64ToU64 {v0})"),
            B::IntToStr(W::I64) => format!("(toString {v0}.toInt)"),
            B::IntToStr(W::U8 | W::U16 | W::U32 | W::U64) => {
                format!("(toString ({v0} : {}))", self.lean_type(wty))
            }
            B::IntCast(W::Int, W::U256) => format!("(kayoIntToU256 {v0})"),
            B::IntCast(W::U256, W::U8) => format!("(UInt8.ofNat {v0}.val)"),
            B::IntCast(W::U256, W::U64) => format!("(UInt64.ofNat {v0}.val)"),
            B::IntCast(W::U256, W::Int) => signed_int(&v0),
            B::IntToStr(W::U256) => format!("(KayoU256.toStr {v0})"),
            B::U256ToHex => format!("(KayoU256.toHex {v0})"),
            B::U256FromHex => format!("(KayoU256.fromHex {v0})"),
            _ => v0.clone(),
        };
        Term::finish(&lets, conv)
    }

    fn emit_width_call(&mut self, op: B, as_: &[Expr]) -> Term {
        let width = op.width().expect("numeric");
        let ns = format!("{width:?}");
        let wty = &width.repr();
        if let [arg] = as_ {
            return self.emit_width_unary_call(op, wty, arg);
        }
        let [a, b] = as_ else {
            self.needs_res = true;
            return Term::Action(r#"(KayoLift.kRefuse "unknown-width-op")"#.to_owned());
        };
        let mut lets = Vec::new();
        let mut operand = |this: &mut Self, prefix: &str, arg: &Expr| -> String {
            if matches!(
                op,
                B::IntWrappingAdd(_) | B::IntWrappingSub(_) | B::IntWrappingMul(_)
            ) && matches!(
                wty,
                TypeExpr::U8 | TypeExpr::U16 | TypeExpr::U32 | TypeExpr::U64
            ) && matches!(arg.ty().repr(), Some(TypeExpr::Int | TypeExpr::I64))
                && !matches!(arg, Expr::Int(0.., _))
            {
                this.needs_coercion = true;
                let value = this.operand(&mut lets, "int", arg, Some(&TypeExpr::Int));
                format!("({}.ofInt {value})", this.lean_type(wty))
            } else {
                this.operand(&mut lets, prefix, arg, Some(wty))
            }
        };
        let v0 = operand(self, "w0", a);
        let v1 = operand(self, "w1", b);
        let expr = match op {
            B::IntWrappingAdd(_) => format!("(kayoWrapAdd{ns} {v0} {v1})"),
            B::IntWrappingSub(_) => format!("(kayoWrapSub{ns} {v0} {v1})"),
            B::IntWrappingMul(_) => format!("(kayoWrapMul{ns} {v0} {v1})"),
            B::IntCheckedAdd(_) => format!("(kayoCheckedAdd {v0} {v1})"),
            B::IntCheckedSub(_) => format!("(kayoCheckedSub {v0} {v1})"),
            B::IntCheckedMul(_) => format!("(kayoCheckedMul {v0} {v1})"),
            B::IntCheckedDiv(_) => format!("(kayoCheckedDiv {v0} {v1})"),
            B::IntCheckedRem(_) => format!("(kayoCheckedRem {v0} {v1})"),
            B::IntSaturatingAdd(_) if width == W::I64 => {
                format!("(kayoI64SaturatingAdd {v0} {v1})")
            }
            B::IntSaturatingSub(_) if width == W::I64 => {
                format!("(kayoI64SaturatingSub {v0} {v1})")
            }
            B::IntSaturatingMul(_) if width == W::I64 => {
                format!("(kayoI64SaturatingMul {v0} {v1})")
            }
            B::IntTruncDiv(_) | B::IntTruncRem(_) => {
                self.needs_res = true;
                let func = if matches!(op, B::IntTruncDiv(_)) {
                    "KayoInt.kTruncDiv"
                } else {
                    "KayoInt.kTruncRem"
                };
                return Term::Action(wrap_call_lets(
                    &lets,
                    &format!("KayoLift.kLift ({func} {v0} {v1})"),
                ));
            }
            B::IntSaturatingAdd(_) => format!("(kayoSatAdd{ns} {v0} {v1})"),
            B::IntSaturatingSub(_) => format!("(kayoSatSub {v0} {v1})"),
            B::IntSaturatingMul(_) => format!("(kayoSatMul{ns} {v0} {v1})"),
            _ => {
                self.needs_res = true;
                return Term::Action(wrap_call_lets(
                    &lets,
                    &format!(
                        r#"(do let bad : {} ← KayoLift.kRefuse "unknown-width-op"; pure bad)"#,
                        self.lean_type(wty)
                    ),
                ));
            }
        };
        Term::finish(&lets, expr)
    }

    fn numeric_operand(
        &mut self,
        lets: &mut Vec<String>,
        prefix: &str,
        arg: &Expr,
        expected: Option<&TypeExpr>,
    ) -> String {
        if let Some(ty) = expected
            && is_int_type(ty)
            && *ty != TypeExpr::Int
            && !matches!(arg, Expr::Int(..))
            && arg.ty().repr() == Some(TypeExpr::Int)
        {
            let v = self.operand(lets, prefix, arg, Some(&TypeExpr::Int));
            return match ty {
                TypeExpr::U256 => format!("(kayoIntToU256 {v})"),
                TypeExpr::I64 => format!("(Int64.ofInt {v})"),
                _ => format!("({}.ofInt {v})", self.lean_type(ty)),
            };
        }
        self.operand(lets, prefix, arg, expected)
    }

    fn emit_map_builtin_qual(
        &mut self,
        op: B,
        as_: &[Expr],
        expected: Option<&TypeExpr>,
    ) -> Option<Term> {
        let mut lets = Vec::new();
        let out = match op {
            B::MapEmpty => match expected {
                Some(TypeExpr::Map(k, v)) => {
                    format!(
                        "(KayoMap.empty : KayoMap {} {})",
                        self.lean_type(k),
                        self.lean_type(v)
                    )
                }
                _ => "KayoMap.empty".to_owned(),
            },
            B::MapInsert => {
                let mty = expected.cloned().or_else(|| as_[0].ty().repr());
                let (kt, vt) = match &mty {
                    Some(TypeExpr::Map(k, v)) => (Some(k.as_ref()), Some(v.as_ref())),
                    _ => (None, None),
                };
                let vm = self.operand(&mut lets, "m", &as_[0], mty.as_ref());
                let vk = self.numeric_operand(&mut lets, "k", &as_[1], kt);
                let vv = self.operand(&mut lets, "v", &as_[2], vt);
                format!("(KayoMap.insert {vm} {vk} {vv})")
            }
            B::MapEntries => {
                let vm = self.operand(&mut lets, "m", &as_[0], None);
                format!("({vm}).entries")
            }
            B::MapGet | B::MapRemove | B::MapContains => {
                let mty = as_[0].ty().repr();
                let kt = match &mty {
                    Some(TypeExpr::Map(k, _)) => Some(k.as_ref()),
                    _ => None,
                };
                let vm = self.operand(
                    &mut lets,
                    "m",
                    &as_[0],
                    if op == B::MapRemove { expected } else { None },
                );
                let vk = self.numeric_operand(&mut lets, "k", &as_[1], kt);
                let op_name = match op {
                    B::MapGet => "get",
                    B::MapRemove => "remove",
                    _ => "contains",
                };
                format!("(KayoMap.{op_name} {vm} {vk})")
            }
            B::MapGetOr => {
                let mty = as_[0].ty().repr();
                let (kt, vt) = match &mty {
                    Some(TypeExpr::Map(k, v)) => (Some(k.as_ref()), Some(v.as_ref())),
                    _ => (None, expected),
                };
                let vm = self.operand(&mut lets, "m", &as_[0], None);
                let vk = self.numeric_operand(&mut lets, "k", &as_[1], kt);
                let vd = self.operand(&mut lets, "d", &as_[2], vt.or(expected));
                format!("(KayoMap.getOr {vm} {vk} {vd})")
            }
            _ => return None,
        };
        Some(Term::finish(&lets, out))
    }

    fn emit_list_str_builtin_qual(
        &mut self,
        op: B,
        as_: &[Expr],
        expected: Option<&TypeExpr>,
    ) -> Option<Term> {
        let mut lets = Vec::new();
        let out = match op {
            B::ListLen => {
                let v = self.operand(&mut lets, "l", &as_[0], None);
                format!("(UInt64.ofNat ({v}).length)")
            }
            B::ListPush => {
                let et = match expected {
                    Some(TypeExpr::List(t)) => Some(t.as_ref()),
                    _ => None,
                };
                let vl = self.operand(&mut lets, "l", &as_[0], expected);
                let ve = self.operand(&mut lets, "e", &as_[1], et);
                format!("({vl} ++ [{ve}])")
            }
            B::ListGet => {
                let vl = self.operand(&mut lets, "l", &as_[0], None);
                let vi = self.operand(&mut lets, "i", &as_[1], Some(&TypeExpr::U64));
                format!("(kayoListGet {vl} {vi})")
            }
            B::ListGetOr => {
                let lty = as_[0].ty().repr();
                let et = match &lty {
                    Some(TypeExpr::List(t)) => Some(t.as_ref()),
                    _ => expected,
                };
                let vl = self.operand(&mut lets, "l", &as_[0], None);
                let vi = self.operand(&mut lets, "i", &as_[1], Some(&TypeExpr::U64));
                let vd = self.operand(&mut lets, "d", &as_[2], et.or(expected));
                format!("(kayoListGetOr {vl} {vi} {vd})")
            }
            B::ListSet => {
                let lty = expected.cloned().or_else(|| as_[0].ty().repr());
                let et = match &lty {
                    Some(TypeExpr::List(t)) => Some(t.as_ref()),
                    _ => None,
                };
                let vl = self.operand(&mut lets, "l", &as_[0], lty.as_ref());
                let vi = self.operand(&mut lets, "i", &as_[1], Some(&TypeExpr::U64));
                let vv = self.operand(&mut lets, "v", &as_[2], et);
                format!("(kayoListSet {vl} {vi} {vv})")
            }
            B::ListTake | B::ListDrop => {
                let helper = if op == B::ListTake {
                    "kayoListTake"
                } else {
                    "kayoListDrop"
                };
                let vl = self.operand(&mut lets, "l", &as_[0], expected);
                let vn = self.operand(&mut lets, "n", &as_[1], Some(&TypeExpr::U64));
                format!("({helper} {vl} {vn})")
            }
            B::ListReverse => {
                let vl = self.operand(&mut lets, "l", &as_[0], expected);
                format!("({vl}).reverse")
            }
            B::ListConcat => {
                let va = self.operand(&mut lets, "a", &as_[0], expected);
                let vb = self.operand(&mut lets, "b", &as_[1], expected);
                format!("({va} ++ {vb})")
            }
            _ => return None,
        };
        Some(Term::finish(&lets, out))
    }

    fn emit_str_builtin_qual(
        &mut self,
        op: B,
        as_: &[Expr],
        expected: Option<&TypeExpr>,
    ) -> Option<Term> {
        let mut lets = Vec::new();
        let out = match op {
            B::StrLen => {
                let v = self.operand(&mut lets, "s", &as_[0], Some(&TypeExpr::Str));
                format!("(UInt64.ofNat ({v}).utf8ByteSize)")
            }
            B::StrConcat => {
                let va = self.operand(&mut lets, "a", &as_[0], expected.or(Some(&TypeExpr::Str)));
                let vb = self.operand(&mut lets, "b", &as_[1], expected.or(Some(&TypeExpr::Str)));
                format!("({va} ++ {vb})")
            }
            B::StrStartsWith | B::StrEndsWith | B::StrStripPrefix | B::StrStripSuffix => {
                let helper = match op {
                    B::StrStartsWith => "kayoStrStartsWith",
                    B::StrEndsWith => "kayoStrEndsWith",
                    B::StrStripPrefix => "kayoStrStripPrefix",
                    _ => "kayoStrStripSuffix",
                };
                let va = self.operand(&mut lets, "sa", &as_[0], Some(&TypeExpr::Str));
                let vb = self.operand(&mut lets, "sb", &as_[1], Some(&TypeExpr::Str));
                format!("({helper} {va} {vb})")
            }
            B::StrSlice => {
                let vs = self.operand(&mut lets, "s", &as_[0], Some(&TypeExpr::Str));
                let va = self.operand(&mut lets, "a", &as_[1], Some(&TypeExpr::U64));
                let vb = self.operand(&mut lets, "b", &as_[2], Some(&TypeExpr::U64));
                format!("(kayoStrSlice {vs} {va} {vb})")
            }
            B::StrByteAt => {
                let vs = self.operand(&mut lets, "s", &as_[0], Some(&TypeExpr::Str));
                let vi = self.operand(&mut lets, "i", &as_[1], Some(&TypeExpr::U64));
                format!("(kayoStrByteAt {vs} {vi})")
            }
            B::StrUnescapeLit => {
                let vs = self.operand(&mut lets, "s", &as_[0], Some(&TypeExpr::Str));
                format!("(kayoStrUnescapeLit {vs})")
            }
            _ => return None,
        };
        Some(Term::finish(&lets, out))
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive lowering of related syntax forms"
    )]
    fn emit_bytes_int_builtin_qual(&mut self, op: B, as_: &[Expr]) -> Option<Term> {
        let mut lets = Vec::new();
        let out = match op {
            B::BytesEmpty => "KayoBytes.empty".to_owned(),
            B::BytesFromU8 => {
                let vb = self.operand(&mut lets, "b", &as_[0], Some(&TypeExpr::U8));
                format!("(KayoBytes.fromU8 {vb})")
            }
            B::BytesFromList => {
                let vl = self.operand(
                    &mut lets,
                    "bl",
                    &as_[0],
                    Some(&TypeExpr::List(Box::new(TypeExpr::U8))),
                );
                format!("(KayoBytes.fromList {vl})")
            }
            B::BytesZeros => {
                let vn = self.operand(&mut lets, "bn", &as_[0], Some(&TypeExpr::U64));
                format!("(KayoBytes.zeros {vn})")
            }
            B::BytesLen => {
                let vb = self.operand(&mut lets, "b", &as_[0], Some(&TypeExpr::Bytes));
                format!("(KayoBytes.len {vb})")
            }
            B::BytesGet => {
                let vb = self.operand(&mut lets, "b", &as_[0], Some(&TypeExpr::Bytes));
                let vi = self.operand(&mut lets, "i", &as_[1], Some(&TypeExpr::U64));
                format!("(KayoBytes.get {vb} {vi})")
            }
            B::BytesGetOr => {
                let vb = self.operand(&mut lets, "b", &as_[0], Some(&TypeExpr::Bytes));
                let vi = self.operand(&mut lets, "i", &as_[1], Some(&TypeExpr::U64));
                let vd = self.operand(&mut lets, "d", &as_[2], Some(&TypeExpr::U8));
                format!("(KayoBytes.getOr {vb} {vi} {vd})")
            }
            B::BytesSlice => {
                let vb = self.operand(&mut lets, "b", &as_[0], Some(&TypeExpr::Bytes));
                let vo = self.operand(&mut lets, "o", &as_[1], Some(&TypeExpr::U64));
                let vl = self.operand(&mut lets, "l", &as_[2], Some(&TypeExpr::U64));
                format!("(KayoBytes.slice {vb} {vo} {vl})")
            }
            B::BytesConcat => {
                let va = self.operand(&mut lets, "ba", &as_[0], Some(&TypeExpr::Bytes));
                let vb = self.operand(&mut lets, "bb", &as_[1], Some(&TypeExpr::Bytes));
                format!("(KayoBytes.concat {va} {vb})")
            }
            B::BytesToU256Be => {
                let vb = self.operand(&mut lets, "b", &as_[0], Some(&TypeExpr::Bytes));
                format!("(KayoBytes.toU256Be {vb})")
            }
            B::BytesFromU256Be => {
                let vw = self.operand(&mut lets, "w", &as_[0], Some(&TypeExpr::U256));
                format!("(KayoBytes.fromU256Be {vw})")
            }
            B::IntCast(W::Int, W::U64)
                if matches!(as_[0], Expr::Int(n, _) if u64::try_from(n).is_ok()) =>
            {
                return Some(self.term(&as_[0], Some(&TypeExpr::U64)));
            }
            B::IntCast(W::Int, W::U64) => {
                let vi = self.operand(&mut lets, "iv", &as_[0], Some(&TypeExpr::Int));
                format!("(UInt64.ofInt {vi})")
            }
            B::IntCast(W::Int, W::U256) => {
                let vi = self.operand(&mut lets, "iv", &as_[0], Some(&TypeExpr::Int));
                format!("(kayoIntToU256 {vi})")
            }
            B::IntToStr(W::Int) => {
                let vi = self.operand(&mut lets, "iv", &as_[0], Some(&TypeExpr::Int));
                format!("(toString ({vi} : Int))")
            }
            B::IntCheckedDiv(W::Int) | B::IntCheckedRem(W::Int) => {
                let v0 = self.operand(&mut lets, "w0", &as_[0], Some(&TypeExpr::Int));
                let v1 = self.operand(&mut lets, "w1", &as_[1], Some(&TypeExpr::Int));
                if self.types.mathematical {
                    let oper = if op == B::IntCheckedDiv(W::Int) {
                        "/"
                    } else {
                        "%"
                    };
                    format!(
                        "(if {v1} == 0 then Option.none else Option.some (({v0} : Int) {oper} {v1}))"
                    )
                } else {
                    let func = if op == B::IntCheckedDiv(W::Int) {
                        "kayoCheckedDiv"
                    } else {
                        "kayoCheckedRem"
                    };
                    format!("({func} {v0} {v1})")
                }
            }
            B::IntTruncDiv(W::Int) | B::IntTruncRem(W::Int) => {
                let v0 = self.operand(&mut lets, "w0", &as_[0], Some(&TypeExpr::Int));
                let v1 = self.operand(&mut lets, "w1", &as_[1], Some(&TypeExpr::Int));
                if self.types.mathematical {
                    let func = if op == B::IntTruncDiv(W::Int) {
                        "Int.tdiv"
                    } else {
                        "Int.tmod"
                    };
                    format!("({func} ({v0} : Int) {v1})")
                } else {
                    self.needs_res = true;
                    let func = if op == B::IntTruncDiv(W::Int) {
                        "KayoInt.kTruncDiv"
                    } else {
                        "KayoInt.kTruncRem"
                    };
                    return Some(Term::Action(wrap_call_lets(
                        &lets,
                        &format!("KayoLift.kLift ({func} {v0} {v1})"),
                    )));
                }
            }
            _ => return None,
        };
        Some(Term::finish(&lets, out))
    }

    fn emit_set_builtin_qual(
        &mut self,
        op: B,
        as_: &[Expr],
        expected: Option<&TypeExpr>,
    ) -> Term {
        let mut lets = Vec::new();
        let out = match op {
            B::SetEmpty => match expected {
                Some(TypeExpr::Set(t)) => {
                    format!("(KayoSet.empty : KayoSet {})", self.lean_type(t))
                }
                _ => "KayoSet.empty".to_owned(),
            },
            B::SetInsert => {
                let et = match expected {
                    Some(TypeExpr::Set(t)) => Some(t.as_ref()),
                    _ => None,
                };
                let vs = self.operand(&mut lets, "s", &as_[0], expected);
                let ve = self.operand(&mut lets, "e", &as_[1], et);
                format!("(KayoSet.insert {vs} {ve})")
            }
            B::SetContains => {
                let sty = as_[0].ty().repr();
                let et = match &sty {
                    Some(TypeExpr::Set(t)) => Some(t.as_ref()),
                    _ => None,
                };
                let vs = self.operand(&mut lets, "s", &as_[0], None);
                let ve = self.operand(&mut lets, "e", &as_[1], et);
                format!("(KayoSet.contains {vs} {ve})")
            }
            _ => {
                let vs = self.operand(&mut lets, "s", &as_[0], None);
                format!("(KayoSet.len {vs})")
            }
        };
        Term::finish(&lets, out)
    }

    fn emit_hook_or_ctor_qual(
        &mut self,
        ns: &str,
        op: &str,
        as_: &[Expr],
        ty: Option<&TypeExpr>,
    ) -> Term {
        if let Some((ptys, _)) = self
            .types
            .hooks
            .get(&(ns.to_owned(), op.to_owned()))
            .cloned()
        {
            let mut lets = Vec::new();
            let vars = as_
                .iter()
                .enumerate()
                .map(|(i, a)| self.operand(&mut lets, "ha", a, ptys.get(i)))
                .collect::<Vec<_>>();
            let field = format!("{}_{}", ns.to_ascii_lowercase(), op);
            let lookup = format!("__kayo_hook_{field} __kayo_hooks {}", vars.join(" "));
            return Term::Action(wrap_call_lets(&lets, &format!("KayoLift.kLift ({lookup})")));
        }
        let owner = if self.types.machines.contains_key(ns) {
            format!("{}State", self.types.state_owner(ns))
        } else {
            ns.to_owned()
        };
        if as_.is_empty() {
            return Term::Value(self.ascribe_indexed(format!("{owner}.{op}"), ty));
        }
        let mut lets = Vec::new();
        let mut vars = as_
            .iter()
            .map(|a| self.operand(&mut lets, "ca", a, a.ty().repr().as_ref()))
            .collect::<Vec<_>>();
        if let Some(inst) = ty.and_then(|ty| self.value_instance(ty))
            && let Some(declared) = self.types.enum_tuples.get(&(ns.to_owned(), op.to_owned()))
        {
            for (var, declared) in vars.iter_mut().zip(declared) {
                *var = self.at_declared(&inst, var, declared);
            }
        }
        let app = self.ascribe_indexed(format!("({owner}.{op} {})", vars.join(" ")), ty);
        Term::finish(&lets, app)
    }

    /// Generic arguments of a call to a const-generic `f`: the recorded generic arguments, or
    /// else the solution of the declared parameter types against the argument types.
    fn nat_call(&self, f: &CoreFn, generic_args: &[CoreGenericArg], args: &[Expr]) -> Option<NatCall> {
        let is_nat = |p: &&CoreGenericParam| matches!(p, CoreGenericParam::ConstNat { .. });
        let names = |nat: bool| -> BTreeSet<String> {
            f.generic_params
                .iter()
                .filter(|p| is_nat(p) == nat)
                .map(|p| p.name().to_owned())
                .collect()
        };
        let nats = names(true);
        if nats.is_empty() {
            return None;
        }
        let mut solution = BTreeMap::new();
        let mut types = BTreeMap::new();
        if generic_args.len() == f.generic_params.len() {
            for (p, a) in f.generic_params.iter().zip(generic_args) {
                match a {
                    CoreGenericArg::Nat(e) => {
                        solution.insert(p.name().to_owned(), e.clone());
                    }
                    CoreGenericArg::Type(ty) => {
                        if let Some(ty) = ty.repr() {
                            types.insert(p.name().to_owned(), ty);
                        }
                    }
                }
            }
        } else {
            let tparams = names(false);
            for (p, a) in f.params.iter().zip(args) {
                if let Some(actual) = self.index_type(a) {
                    match_nat_type(&p.ty, &actual, &nats, &mut solution);
                    match_type_params(&p.ty, &actual, &tparams, &mut types);
                }
            }
        }
        let mut explicit = String::new();
        let mut inst = Instance::default();
        for p in &f.generic_params {
            if let CoreGenericParam::ConstNat { name, min } = p {
                let rendered = solution.get(name).map_or_else(|| "_".to_owned(), lean_const_nat);
                let _ = write!(explicit, " {rendered}");
                if *min > 0 {
                    explicit.push_str(" (by omega)");
                }
                match solution.get(name) {
                    Some(e) => inst.bind(name, TypeExpr::ConstNat(e.clone()), rendered),
                    None => inst.open.push(name.clone()),
                }
            } else {
                match types.remove(p.name()) {
                    Some(ty) => {
                        let rendered = self.lean_type(&ty);
                        inst.bind(p.name(), ty, rendered);
                    }
                    None => inst.open.push(p.name().to_owned()),
                }
            }
        }
        Some(NatCall {
            explicit,
            solved: solution.len() == nats.len(),
            inst,
        })
    }

    /// Type of `e` with every const `Nat` index in normal form: a declared local type, the
    /// instantiated return type of a const-generic call, or else the sealed Core type.
    fn index_type(&self, e: &Expr) -> Option<TypeExpr> {
        match e {
            Expr::Var(v, _) => self.locals.get(&v.name_hint).cloned().or_else(|| e.ty().repr()),
            Expr::Call {
                callee,
                target: crate::lang::core_ir::CalleeTarget::Fn(_),
                generic_args,
                args,
                ..
            } => self
                .core
                .fns
                .iter()
                .find(|f| &f.name == callee)
                .and_then(|f| {
                    let call = self.nat_call(f, generic_args, args)?;
                    call.inst.normal(&f.ret_ty).filter(|_| call.solved)
                })
                .or_else(|| e.ty().repr()),
            Expr::Field { base, field, .. } => self
                .indexed_field(base, field)
                .and_then(|(declared, inst)| inst.normal(&declared))
                .or_else(|| e.ty().repr()),
            _ => e.ty().repr(),
        }
    }

    #[expect(clippy::too_many_lines, reason = "handles direct, recursive, fuel-threaded, and hook-scoped call emission")]
    fn emit_call(
        &mut self,
        callee: &str,
        target: &crate::lang::core_ir::CalleeTarget,
        generic_args: &[CoreGenericArg],
        args: &[Expr],
    ) -> Term {
        use crate::lang::core_ir::{CalleeTarget, GrammarOp};
        match target {
            CalleeTarget::Grammar { op, .. } => match op {
                GrammarOp::Parse | GrammarOp::Highlight => {
                    let ptys = vec![TypeExpr::List(Box::new(TypeExpr::Str)); args.len()];
                    let (lets, vars) = self.emit_call_args(args, &ptys);
                    let call = format!("(__kayo_fn_{callee} {})", vars.join(" "));
                    return Term::finish(&lets, call);
                }
                GrammarOp::ParseStr | GrammarOp::Lex => {
                    let ptys = vec![TypeExpr::Str; args.len()];
                    let (lets, vars) = self.emit_call_args(args, &ptys);
                    let call = format!("(__kayo_fn_{callee} {})", vars.join(" "));
                    return Term::finish(&lets, call);
                }
                GrammarOp::Unparse
                | GrammarOp::ParseCst
                | GrammarOp::ParseArena
                | GrammarOp::UnparseCst
                | GrammarOp::ParseBytes
                | GrammarOp::UnparseBytes => {
                    let (lets, _) = self.emit_call_args(args, &[]);
                    return Term::Action(wrap_call_lets(
                        &lets,
                        &format!("KayoLift.kRefuse \"unsupported-grammar-op:{callee}\""),
                    ));
                }
            },
            CalleeTarget::Builtin(_) => {
                let (lets, _) = self.emit_call_args(args, &[]);
                return Term::Action(wrap_call_lets(
                    &lets,
                    &format!("KayoLift.kRefuse \"unsupported-builtin:{callee}\""),
                ));
            }
            CalleeTarget::Query(_) => {
                if let Some((ptys, _)) = self.types.queries.get(callee).cloned() {
                    let (lets, vars) = self.emit_call_args(args, &ptys);
                    let call = format!(
                        "__kayo_query_{}{} __kayo_hooks {}",
                        callee,
                        if self.law_fuel_param && self.types.world_fuel.contains(callee) {
                            "_fuel __kayo_fuel"
                        } else {
                            ""
                        },
                        vars.join(" ")
                    );
                    return Term::Action(wrap_call_lets(&lets, &call));
                }
                let (lets, _) = self.emit_call_args(args, &[]);
                return Term::Action(wrap_call_lets(
                    &lets,
                    &format!("KayoLift.kRefuse \"unknown-query:{callee}\""),
                ));
            }
            CalleeTarget::Law(_) => {
                if let Some(ptys) = self.types.laws.get(callee).cloned() {
                    let (lets, vars) = self.emit_call_args(args, &ptys);
                    let call = format!(
                        "__kayo_law_{}{} __kayo_hooks {}",
                        callee,
                        if self.law_fuel_param && self.types.world_fuel.contains(callee) {
                            "_fuel __kayo_fuel"
                        } else {
                            ""
                        },
                        vars.join(" ")
                    );
                    return Term::Action(wrap_call_lets(&lets, &call));
                }
                let (lets, _) = self.emit_call_args(args, &[]);
                return Term::Action(wrap_call_lets(
                    &lets,
                    &format!("KayoLift.kRefuse \"unknown-law:{callee}\""),
                ));
            }
            CalleeTarget::Fn(_) | CalleeTarget::Mapping { .. } => {}
        }
        if let Some((ptys, _, has_dec)) = self.types.fns.get(callee).cloned() {
            let callee_fn = self.core.fns.iter().find(|f| f.name == callee);
            let nat_call = callee_fn.and_then(|f| self.nat_call(f, generic_args, args));
            let explicit = nat_call
                .as_ref()
                .map_or_else(String::new, |call| call.explicit.clone());
            let nat_call = nat_call.filter(|call| call.solved);
            let callee_tparams: Vec<String> = callee_fn.map_or_else(Vec::new, |f| {
                f.generic_params
                    .iter()
                    .filter(|p| {
                        nat_call.is_none() || !matches!(p, CoreGenericParam::ConstNat { .. })
                    })
                    .map(|p| p.name().to_owned())
                    .collect()
            });
            let resolved_ptys: Vec<TypeExpr> = ptys
                .iter()
                .enumerate()
                .map(|(i, pty)| {
                    if !callee_tparams.is_empty() && type_mentions_any_param(pty, &callee_tparams) {
                        args.get(i)
                            .and_then(|a| a.ty().repr())
                            .unwrap_or_else(|| pty.clone())
                    } else if let Some(call) = &nat_call {
                        call.inst.normal(pty).unwrap_or_else(|| pty.clone())
                    } else {
                        pty.clone()
                    }
                })
                .collect();
            let (lets, mut vars) = self.emit_call_args(args, &resolved_ptys);
            // Lean types a parameter and the result at the rendered generic arguments, which it
            // does not normalize; the caller holds every value at the normal form.
            if let Some(call) = &nat_call {
                for (var, pty) in vars.iter_mut().zip(&ptys) {
                    *var = self.at_declared(&call.inst, var, pty);
                }
            }
            let result_cast = nat_call.as_ref().zip(callee_fn).filter(|(call, f)| {
                self.at_normal(&call.inst, "__kayo_ret", &f.ret_ty) != "__kayo_ret"
            });
            let hooks = format!(
                "{explicit}{}",
                if self.types.hook_fns.contains(callee) {
                    " __kayo_hooks"
                } else {
                    ""
                }
            );
            let args = vars.join(" ");
            let here = self.function.unwrap_or_default();
            let here_fn = self.core.fns.iter().find(|f| f.name == here);
            let same_measure_owner = has_dec
                && !self.in_contract
                && here_fn.is_some_and(|hf| {
                    hf.decreases.is_some()
                        && callee_fn.is_some_and(|cf| hf.measure_owner() == cf.measure_owner())
                });
            let cross_owner_call = same_measure_owner && here != callee;
            let call = if self.types.ir_machine
                && here == "run_core_machine"
                && callee == "run_machine_loop"
            {
                format!("__kayo_fn_{callee}_fuel irMachineDispatcherFuel{hooks} {args}")
            } else if cross_owner_call && self.types.fuel.contains_key(callee) {
                let fuel = if self.law_fuel_param {
                    "__kayo_fuel"
                } else {
                    "defaultFuel"
                };
                format!("__kayo_worker_{callee} {fuel}{hooks} {args} (Option.some __dec)")
            } else if cross_owner_call && self.types.cross_measured.contains(callee) {
                if self.law_fuel_param && self.types.timeout.contains(callee) {
                    format!(
                        "__kayo_worker_{callee}_fuel __kayo_fuel{hooks} {args} (Option.some __dec)"
                    )
                } else {
                    format!("__kayo_worker_{callee}{hooks} {args} (Option.some __dec)")
                }
            } else if self.law_fuel_param && self.types.timeout.contains(callee) {
                format!("__kayo_fn_{callee}_fuel __kayo_fuel{hooks} {args}")
            } else {
                format!("{}{hooks} {args}", self.types.fn_ident(callee))
            };
            if self.types.pure.contains(callee)
                && !(here == callee && self.types.measured.contains_key(here))
            {
                let value = format!("({call})");
                let value = match result_cast {
                    Some((call, f)) => self.at_normal(&call.inst, &value, &f.ret_ty),
                    None => value,
                };
                return Term::finish(&lets, value);
            }
            let mut tail = if self.types.pure.contains(callee) {
                format!("pure ({call})")
            } else if self.types.fuel.contains_key(here)
                && self.types.fuel.get(here) == self.types.fuel.get(callee)
            {
                if has_dec {
                    vars.push(
                        if same_measure_owner {
                            "(Option.some __dec)".into()
                        } else {
                            "Option.none".into()
                        },
                    );
                }
                format!(
                    "(__kayo_req_{callee}{hooks} {})",
                    vars.join(" ")
                )
            } else if self.types.timeout.contains(callee) {
                if self.types.timeout.contains(here)
                    || (self.function.is_none() && self.monad == LeanMonad::Err)
                {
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
                let old = self.measured_old.clone().unwrap_or_else(|| {
                    self.var_name(&crate::lang::core_ir::VarId {
                        id: f.params[i].id,
                        name_hint: f.params[i].name.clone(),
                    })
                });
                let measure = format!("KayoMeasure.kMeasure {}", vars[i]);
                let code = format!(
                    "(if {measure} < 0 then \"decreases-negative\" else \"decreases-not-decreasing\")"
                );
                let reject = if let Some(req) = &f.requires {
                    let mut pre = LeanEmitCtx::new(self.core, self.types, self.monad);
                    pre.function = self.function;
                    pre.law_fuel_param = self.law_fuel_param;
                    let mut binders = String::new();
                    for p in &f.params {
                        pre.locals.insert(p.name.clone(), p.ty.clone());
                        let _ = write!(
                            binders,
                            " ({} : {})",
                            lean_ident(&p.name),
                            self.lean_type(&p.ty)
                        );
                    }
                    let check = pre.emit_expr(req, Some(&TypeExpr::Bool));
                    format!(
                        "((fun{binders} (__why : String) => do let __ok ← {check}; KayoLift.kRefuse (if __ok then __why else \"fn-requires-failed\")) {args} {code})"
                    )
                } else {
                    format!("KayoLift.kRefuse {code}")
                };
                tail = format!(
                    "(if __lt : 0 ≤ {measure} ∧ {measure} < KayoMeasure.kMeasure {old} then {tail} else {reject})"
                );
            }
            if let Some((call, f)) = result_cast {
                let ret = self.fresh("ret");
                let cast = self.at_normal(&call.inst, &ret, &f.ret_ty);
                tail = format!("(do let {ret} ← {tail}; pure {cast})");
            }
            return Term::Action(wrap_call_lets(&lets, &tail));
        }
        let (lets, vars) = self.emit_call_args(args, &[]);
        Term::finish(&lets, format!("({} {})", lean_ident(callee), vars.join(" ")))
    }

    fn emit_call_args(&mut self, args: &[Expr], ptys: &[TypeExpr]) -> (Vec<String>, Vec<String>) {
        let mut lets = Vec::with_capacity(args.len());
        let mut vars = Vec::with_capacity(args.len());
        for (i, a) in args.iter().enumerate() {
            let expected = ptys.get(i);
            let actual_ty = match a {
                Expr::Var(v, _) => self
                    .locals
                    .get(&v.name_hint)
                    .cloned()
                    .or_else(|| a.ty().repr()),
                _ => a.ty().repr(),
            };
            let av = if let Some(n) = self.reference(a)
                && !actual_ty
                    .as_ref()
                    .zip(expected)
                    .is_some_and(|(a, t)| Self::needs_conversion(a, t))
            {
                n
            } else {
                self.operand(&mut lets, "arg", a, expected)
            };
            vars.push(av);
        }
        (lets, vars)
    }

    fn emit_quantifier(
        &mut self,
        is_forall: bool,
        var: &str,
        list_id: &VarId,
        pred: &Expr,
    ) -> String {
        let saved = self.locals.clone();
        if let Some(TypeExpr::List(et)) = self.locals.get(&list_id.name_hint).cloned() {
            self.locals.insert(var.to_owned(), *et);
        }
        let ep = self.emit_expr(pred, Some(&TypeExpr::Bool));
        self.locals = saved;
        let rvar = lean_ident(var);
        let rlist = self.var_name(list_id);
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

    // Proofs.Pattern, Proofs.Definition, Proofs.Told and Equiv.Subst unfold these
    // folds by definitional equality. LawfulMonad.bind_assoc is only propositional.
    fn proof_requires_fold(&self) -> bool {
        use crate::lang::{core_hash::QualKey, core_ir::DeclNamespace};
        let Some(name) = self.function else {
            return false;
        };
        let modules = &self.core.decl_modules;
        let Some(owner) = modules.get(DeclNamespace::Value, name) else {
            return false;
        };
        let (package, module) = QualKey::split_module_id(owner);
        modules
            .package(package)
            .is_some_and(|p| p.name == "kore-in-kayo-spec")
            && matches!(
                (module, modules.source_name(name).as_ref()),
                (
                    "normalize",
                    "norm_app" | "norm_pat" | "norm_attrs" | "norm_sentences" | "norm_modules"
                ) | ("theory", "subst_sort_pat")
                    | ("rulings", "axiom_bodies" | "units_of" | "hook_valued")
            )
    }

    fn emit_list_fold(
        &mut self,
        list: &Expr,
        init: &Expr,
        acc_var: &crate::lang::core_ir::VarId,
        elem_var: &crate::lang::core_ir::VarId,
        body: &Expr,
        expected: Option<&TypeExpr>,
    ) -> String {
        for v in [acc_var, elem_var] {
            if self.locals.contains_key(&v.name_hint) && captures(v, body) {
                self.renamed.insert(v.id);
            }
        }
        let lty = list.ty().repr();
        let ety = match &lty {
            Some(TypeExpr::List(t)) => Some((**t).clone()),
            Some(TypeExpr::Trace(m)) => match m.unrestricted() {
                TypeExpr::Named(mn, _) => Some(TypeExpr::Named(format!("{mn}__Step"), Vec::new())),
                other => Some(other.clone()),
            },
            _ => None,
        };
        let init_ty = expected
            .cloned()
            .or_else(|| init.ty().repr().filter(|t| !matches!(t, TypeExpr::Int)))
            .or_else(|| body.ty().repr().filter(|t| !matches!(t, TypeExpr::Int)));
        let vl = self.fresh("fl");
        let vi = self.fresh("fi");
        let el = self.emit_expr(list, None);
        if let Expr::List(items, _) = init
            && items.is_empty()
            && let Some(TypeExpr::List(output)) = &init_ty
            && let Expr::Let {
                pat,
                ty: None,
                value,
                body: step,
                ..
            } = body
            && acc_var.id != elem_var.id
            && is_var(value, elem_var)
            && !pattern_mentions(acc_var.id, pat)
            && let Some(gather) = gather_step(step, acc_var, elem_var)
            && !self.proof_requires_fold()
        {
            let saved = self.locals.clone();
            if let Some(et) = ety {
                self.locals.insert(elem_var.name_hint.clone(), et);
            }
            let elem = self.var_name(elem_var);
            let callback = self.emit_let(pat, None, value, step, |ctx| match gather {
                Gather::FilterMap(f) => ctx.emit_expr(f, Some(&TypeExpr::Option(output.clone()))),
                Gather::Map(f) => {
                    let mut lets = Vec::new();
                    let item = ctx.operand(&mut lets, "item", f, Some(output));
                    Term::finish(&lets, format!("(Option.some {item})")).action()
                }
                Gather::Filter(pred) => {
                    let mut lets = Vec::new();
                    let keep = ctx.operand(&mut lets, "keep", pred, Some(&TypeExpr::Bool));
                    Term::finish(
                        &lets,
                        format!("(if {keep} then Option.some {elem} else Option.none)"),
                    )
                    .action()
                }
            });
            self.locals = saved;
            let law = if self.function.is_none() && self.monad == LeanMonad::Opt {
                "letI : LawfulMonad KayoRule := LawfulMonad.mk' KayoRule \
                 (id_map := fun x => by cases x <;> rfl) (pure_bind := fun _ _ => rfl) \
                 (bind_assoc := fun x _ _ => by cases x <;> rfl); "
            } else {
                ""
            };
            return format!(
                "(do let {vl} ← {el}; {law}kayoFilterMapGather (β := {}) {vl} (fun {elem} => {callback}))",
                self.lean_type(output)
            );
        }
        let ei = self.emit_expr(init, init_ty.as_ref());
        let saved = self.locals.clone();
        if let Some(ref at) = init_ty {
            self.locals.insert(acc_var.name_hint.clone(), at.clone());
        }
        if let Some(et) = ety {
            self.locals.insert(elem_var.name_hint.clone(), et);
        }
        let eb = self.emit_expr(body, init_ty.as_ref());
        self.locals = saved;
        format!(
            "(do let {vl} ← {el}; let {vi} ← {ei}; {vl}.foldlM (fun {} {} => {eb}) {vi})",
            self.var_name(acc_var),
            self.var_name(elem_var)
        )
    }

    #[expect(clippy::too_many_arguments, reason = "temporal match AST fields")]
    fn emit_temporal_match(
        &mut self,
        trace: &Expr,
        s1: &str,
        mid: &VarId,
        s2: &str,
        clauses: &[QueryClause],
        then_br: &Expr,
        else_br: &Expr,
        expected: Option<&TypeExpr>,
    ) -> String {
        let t_ty = trace.ty().repr();
        let step_ty = match &t_ty {
            Some(TypeExpr::Trace(m)) => match m.unrestricted() {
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
                .insert(mid.name_hint.clone(), TypeExpr::List(Box::new(st.clone())));
        }
        let saved_monad = self.monad;
        self.monad = LeanMonad::Res;
        let inner = self.emit_query_clauses_opt(clauses, then_br, expected);
        self.monad = saved_monad;
        self.locals = saved;
        let ee = self.emit_expr(else_br, expected);
        let rs1 = lean_ident(s1);
        let rs2 = lean_ident(s2);
        let (scan, binders) = if temporal_body_reads(mid.id, clauses, then_br) {
            (
                "kayoTemporalScan",
                format!("{rs1} {} {rs2}", self.var_name(mid)),
            )
        } else {
            ("kayoTemporalScanEndpoints", format!("{rs1} {rs2}"))
        };
        let res = self.fresh("tmres");
        format!(
            "(do let {vt} ← {et}; let {res} ← KayoLift.kLift ({scan} {vt} (fun {binders} => {inner})); match {res} with | Option.some v => pure v | Option.none => {ee})"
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
            QueryClause::Requires(cond) => {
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
            QueryClause::Let(pat, expr) => {
                let vt = expr.ty().repr();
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
        let (setup, _, tapes) = self.emit_machine_setup(machine, fields, hook_binds);
        format!("(do {setup}; pure ({machine}_init_trace {tapes}))")
    }

    fn emit_machine_run(
        &mut self,
        machine: &str,
        fields: &[(String, Expr)],
        handle_arms: &[HandleArm],
        hook_binds: &[HookBind],
    ) -> String {
        let (setup, hooks, tapes) = self.emit_machine_setup(machine, fields, hook_binds);
        let handler = self.emit_handle_closure(machine, handle_arms, &hooks);
        format!("(do {setup}; ({machine}_run_with {hooks} {tapes} {handler}))")
    }

    fn emit_machine_setup(
        &mut self,
        machine: &str,
        fields: &[(String, Expr)],
        hook_binds: &[HookBind],
    ) -> (String, String, String) {
        let overrides = self.emit_hooks_override(hook_binds);
        let hooks = self.fresh("hk");
        let tapes = self.fresh("tp");
        let mut lets = vec![
            format!("let {hooks} ← {overrides}"),
            format!("let __kayo_hooks := {hooks}"),
        ];
        let mut assigns = Vec::new();
        if let Some(m) = self.types.machines.get(machine).cloned() {
            for (name, e) in fields {
                if let Some(t) = m.tapes.iter().find(|t| &t.name == name) {
                    let fv = self.fresh("mt");
                    let ef = self.emit_expr(e, Some(&t.ty));
                    lets.push(format!("let {fv} ← {ef}"));
                    assigns.push(format!("{} := {fv}", lean_ident(&t.name)));
                }
            }
        }
        lets.push(format!(
            "let {tapes} := ({{ {} }} : {machine}Tapes)",
            assigns.join(", ")
        ));
        (lets.join("; "), hooks, tapes)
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
        let mut live = BTreeSet::new();
        let mut live_consts = BTreeSet::new();
        for arm in arms.iter().rev() {
            let pat = state_pat_to_pat(machine, &arm.state_pat);
            live.extend(&arm.captures);
            collect_consts_into(&arm.arg, &mut live_consts);
            for_each_pat_var(&pat, &mut |v| {
                if is_lean_pattern_name(v)
                    || live_consts.contains(&v.name_hint)
                    || live
                        .iter()
                        .any(|x| x.id != v.id && x.name_hint == v.name_hint)
                {
                    self.renamed.insert(v.id);
                }
            });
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
                "(do let {av} ← {ea}; let stepResult ← {machine}_input_step_{} {hvar} {cfg_v} {av}; match stepResult with | Option.some pair => pure (Option.some pair) | Option.none => .refused \"input-rule-not-enabled\")",
                arm.rule_name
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
        let bty = base.ty().repr();
        let mn = match &bty {
            Some(TypeExpr::Trace(m)) => match m.unrestricted() {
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
            method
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
            Pat::Wild => ok_k.to_owned(),
            Pat::Int(n) => format!(
                "(if {val_var} == {} then {ok_k} else {fail_k})",
                lean_int_lit(*n, ty)
            ),
            Pat::BigZ(u) => format!("(if {val_var} == ({u} : Int) then {ok_k} else {fail_k})"),
            Pat::U256(u) => format!(
                "(if {val_var} == ({} : KayoU256) then {ok_k} else {fail_k})",
                u.to_dec_string()
            ),
            Pat::Float(crate::lang::core_ir::FloatWidth::F32, bits) => format!(
                "(if {val_var} == (KayoF32.fromBits 0x{:08x}) then {ok_k} else {fail_k})",
                *bits
            ),
            Pat::Float(crate::lang::core_ir::FloatWidth::F64, bits) => format!(
                "(if {val_var} == (KayoF64.fromBits 0x{:016x}) then {ok_k} else {fail_k})",
                *bits
            ),
            Pat::Bool(b) => format!("(if {val_var} == {b} then {ok_k} else {fail_k})"),
            Pat::Str(s) => format!(
                "(if {val_var} == {} then {ok_k} else {fail_k})",
                lean_str_lit(s)
            ),
            Pat::Bind(x) | Pat::EqVar(x) => {
                let rx = self.var_name(x);
                if matches!(pat, Pat::EqVar(_)) {
                    format!("(if {val_var} == {rx} then {ok_k} else {fail_k})")
                } else {
                    bound.insert(x.name_hint.clone());
                    format!("(let {rx} := {val_var}; {ok_k})")
                }
            }
            Pat::At(x, inner) => {
                let rx = self.var_name(x);
                if bound.contains(&x.name_hint) {
                    let inner_k = self.emit_pat_cps(val_var, inner, ty, bound, ok_k, fail_k);
                    format!("(if {val_var} == {rx} then {inner_k} else {fail_k})")
                } else {
                    bound.insert(x.name_hint.clone());
                    let inner_val = if mentions_ident(val_var, &rx) {
                        rx.as_str()
                    } else {
                        val_var
                    };
                    let inner_k = self.emit_pat_cps(inner_val, inner, ty, bound, ok_k, fail_k);
                    format!("(let {rx} := {val_var}; {inner_k})")
                }
            }
            Pat::Or(p1, p2) => {
                let mut shadows = false;
                for_each_pat_var(p1, &mut |v| {
                    if mentions_ident(val_var, &self.var_name(v)) {
                        shadows = true;
                    }
                });
                let mut b2 = bound.clone();
                if shadows {
                    let tmp = self.fresh("or");
                    let alt2 = self.emit_pat_cps(&tmp, p2, ty, &mut b2, ok_k, fail_k);
                    let step = self.emit_pat_cps(&tmp, p1, ty, bound, ok_k, &alt2);
                    format!("(let {tmp} := {val_var}; {step})")
                } else {
                    let alt2 = self.emit_pat_cps(val_var, p2, ty, &mut b2, ok_k, fail_k);
                    self.emit_pat_cps(val_var, p1, ty, bound, ok_k, &alt2)
                }
            }
            Pat::Some(p) => {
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
            Pat::None => format!(
                "(match {val_var} with | Option.none => {ok_k} | Option.some _ => {fail_k})"
            ),
            Pat::Ok(p) => {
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
            Pat::Err(p) => {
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
            Pat::Tuple(p1, p2) => {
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
            Pat::ListEmpty => format!("(match {val_var} with | [] => {ok_k} | _ => {fail_k})"),
            Pat::ListSingle(p) => {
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
            Pat::Bits(bfs) => self.emit_bits_pat_cps(val_var, bfs, ty, bound, ok_k, fail_k),
            Pat::Ctor {
                enum_name,
                variant,
                args,
                ..
            } => self.emit_ctor_pat_cps(val_var, enum_name, variant, args, ty, bound, ok_k, fail_k),
            Pat::CtorStruct {
                enum_name,
                variant,
                fields,
                ..
            } => self.emit_ctor_struct_pat_cps(
                val_var, enum_name, variant, fields, ty, bound, ok_k, fail_k,
            ),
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
        &mut self,
        val_var: &str,
        bfs: &[BitField],
        ty: Option<&TypeExpr>,
        bound: &mut BTreeSet<String>,
        ok_k: &str,
        fail_k: &str,
    ) -> String {
        if matches!(ty, Some(TypeExpr::Int)) {
            for bf in bfs {
                if let BitField::Var { name, .. } = bf {
                    bound.insert(name.name_hint.clone());
                }
            }
            return fail_k.to_owned();
        }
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
            let fresh =
                matches!(bf, BitField::Var { name, .. } if bound.insert(name.name_hint.clone()));
            ops.push((bf, shift, w, fresh));
        }
        let mut extracted = Vec::with_capacity(ops.len());
        let mut lets = Vec::new();
        for (bf, sh, width, fresh) in ops {
            let extract = format!(
                "(Nat.land (Nat.shiftRight (KayoBitPattern.bitsNat {val_var}) {sh}) (2^{width} - 1))"
            );
            let tmp = self.fresh("bf");
            match bf {
                BitField::Lit { value, .. } => {
                    lets.push(format!("let {tmp} := {extract}"));
                    extracted.push((bf, tmp, *value, fresh));
                }
                BitField::Var { .. } => {
                    let fv = match crate::lang::core_ir::IntWidth::for_bit_width(width) {
                        crate::lang::core_ir::IntWidth::U8 => format!("(UInt8.ofNat {extract})"),
                        crate::lang::core_ir::IntWidth::U16 => format!("(UInt16.ofNat {extract})"),
                        crate::lang::core_ir::IntWidth::U32 => format!("(UInt32.ofNat {extract})"),
                        crate::lang::core_ir::IntWidth::U64 => format!("(UInt64.ofNat {extract})"),
                        crate::lang::core_ir::IntWidth::U256 => {
                            format!("(KayoU256.ofNat {extract})")
                        }
                        crate::lang::core_ir::IntWidth::I64 => format!("(Int64.ofNat {extract})"),
                        crate::lang::core_ir::IntWidth::Int => format!("(Int.ofNat {extract})"),
                    };
                    lets.push(format!("let {tmp} := {fv}"));
                    extracted.push((bf, tmp, 0, fresh));
                }
            }
        }
        let mut acc = ok_k.to_owned();
        for (bf, tmp, lit_val, fresh) in extracted.into_iter().rev() {
            match bf {
                BitField::Lit { .. } => {
                    acc = format!("(if {tmp} == {lit_val} then {acc} else {fail_k})");
                }
                BitField::Var { name, .. } => {
                    let rx = self.var_name(name);
                    if fresh {
                        acc = format!("(let {rx} := {tmp}; {acc})");
                    } else {
                        acc = format!("(if {tmp} == {rx} then {acc} else {fail_k})");
                    }
                }
            }
        }
        for bind in lets.into_iter().rev() {
            acc = format!("({bind}; {acc})");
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
        ty: Option<&TypeExpr>,
        bound: &mut BTreeSet<String>,
        ok_k: &str,
        fail_k: &str,
    ) -> String {
        let owner = if self.types.machines.contains_key(enum_name) {
            format!("{}State", self.types.state_owner(enum_name))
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
        let arg_tys = if let Some(m) = self.types.machines.get(enum_name) {
            Some(m.state_tuple(variant).to_vec())
        } else {
            self.types
                .enum_tuples
                .get(&(enum_name.to_owned(), variant.to_owned()))
                .cloned()
        };
        let vars: Vec<String> = (0..args.len()).map(|_| self.fresh("cv")).collect();
        let mut bound_stages: Vec<BTreeSet<String>> = Vec::with_capacity(args.len() + 1);
        let mut cur_b = bound.clone();
        for sub_p in args {
            bound_stages.push(cur_b.clone());
            collect_pat_vars_into(sub_p, &mut cur_b);
        }
        let inst = ty.and_then(|ty| self.value_instance(ty));
        let mut acc = ok_k.to_owned();
        for (i, (sub_p, v)) in args.iter().zip(&vars).enumerate().rev() {
            let declared = arg_tys.as_ref().and_then(|ts| ts.get(i));
            let sub_ty = declared.map(|t| self.types.member_type(ty, t));
            let member = match (&inst, declared) {
                (Some(inst), Some(t)) => self.at_normal(inst, v, t),
                _ => v.clone(),
            };
            let mut stage_b = bound_stages[i].clone();
            acc = self.emit_pat_cps(&member, sub_p, sub_ty.as_ref(), &mut stage_b, &acc, fail_k);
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
        ty: Option<&TypeExpr>,
        bound: &mut BTreeSet<String>,
        ok_k: &str,
        fail_k: &str,
    ) -> String {
        let owner = if self.types.machines.contains_key(enum_name) {
            format!("{}State", self.types.state_owner(enum_name))
        } else {
            enum_name.to_owned()
        };
        let ordered = self.ctor_struct_field_order(enum_name, variant);
        let vars: Vec<String> = ordered.iter().map(|_| self.fresh("sv")).collect();
        let inst = ty.and_then(|ty| self.value_instance(ty));
        let members: Vec<String> = vars
            .iter()
            .zip(&ordered)
            .map(|(v, (_, declared))| match &inst {
                Some(inst) => self.at_normal(inst, v, declared),
                None => v.clone(),
            })
            .collect();
        let mut acc = ok_k.to_owned();
        let mut stages = field_bound_stages(fields, bound);
        for (fp, bound) in fields.iter().zip(stages.iter_mut()).rev() {
            match fp {
                FieldPat::Rest => {}
                FieldPat::Shorthand(f) => {
                    if let Some(pos) = ordered.iter().position(|(k, _)| k == &f.name_hint) {
                        let sub = Pat::Bind(f.clone());
                        acc = self.emit_pat_cps(
                            &members[pos],
                            &sub,
                            Some(&self.types.member_type(ty, &ordered[pos].1)),
                            bound,
                            &acc,
                            fail_k,
                        );
                    }
                }
                FieldPat::Named(f, p) => {
                    if let Some(pos) = ordered.iter().position(|(k, _)| k == f) {
                        acc = self.emit_pat_cps(
                            &members[pos],
                            p,
                            Some(&self.types.member_type(ty, &ordered[pos].1)),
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
        let mut shadows = false;
        let mut check_var = |v: &VarId| {
            if mentions_ident(val_var, &self.var_name(v)) {
                shadows = true;
            }
        };
        for fp in fields {
            match fp {
                FieldPat::Rest => {}
                FieldPat::Shorthand(f) => check_var(f),
                FieldPat::Named(_, p) => for_each_pat_var(p, &mut check_var),
            }
        }
        let (target_var, wrap) = if shadows {
            (self.fresh("sp"), true)
        } else {
            (val_var.to_owned(), false)
        };
        let inst = ty.and_then(|ty| self.value_instance(ty));
        let struct_name = name.or(match ty {
            Some(TypeExpr::Named(n, _)) => Some(n.as_str()),
            _ => None,
        });
        let decl = struct_name.and_then(|n| self.core.structs.iter().find(|s| s.name == n));
        let member = |this: &Self, field: &str| {
            let fv = format!("({target_var}).{}", lean_ident(field));
            let declared = decl.and_then(|d| d.fields.iter().find(|f| f.name == field));
            match (&inst, declared) {
                (Some(inst), Some(f)) => this.at_normal(inst, &fv, &f.ty),
                _ => fv,
            }
        };
        let mut acc = ok_k.to_owned();
        let mut stages = field_bound_stages(fields, bound);
        for (fp, bound) in fields.iter().zip(stages.iter_mut()).rev() {
            match fp {
                FieldPat::Rest => {}
                FieldPat::Shorthand(f) => {
                    let fty = self.types.struct_field_type(name, ty, &f.name_hint);
                    let sub = Pat::Bind(f.clone());
                    let fv = member(self, &f.name_hint);
                    acc = self.emit_pat_cps(&fv, &sub, fty.as_ref(), bound, &acc, fail_k);
                }
                FieldPat::Named(f, p) => {
                    let fty = self.types.struct_field_type(name, ty, f);
                    let fv = member(self, f);
                    acc = self.emit_pat_cps(&fv, p, fty.as_ref(), bound, &acc, fail_k);
                }
            }
        }
        if wrap {
            format!("(let {target_var} := {val_var}; {acc})")
        } else {
            acc
        }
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
        for t in [lhs.ty().repr(), rhs.ty().repr()].into_iter().flatten() {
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
                    .all(|e| e.ty().repr() == Some(TypeExpr::Int))
                    && (!self.types.mathematical
                        || !matches!((lhs, rhs), (Expr::Int(..), Expr::Int(..)))))
        {
            return Some(TypeExpr::Int);
        }
        None
    }

    fn pick_cmp_type(lhs: &Expr, rhs: &Expr) -> Option<TypeExpr> {
        let (lt, rt) = crate::lang::backend::native::types::TypeCtx::comparison_types(lhs, rhs);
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

fn type_mentions_any_param(ty: &TypeExpr, params: &[String]) -> bool {
    match ty {
        TypeExpr::Named(n, args) => {
            params.iter().any(|p| p == n)
                || args.iter().any(|a| type_mentions_any_param(a, params))
        }
        TypeExpr::Option(t)
        | TypeExpr::List(t)
        | TypeExpr::Set(t)
        | TypeExpr::Trace(t)
        | TypeExpr::Pool(t)
        | TypeExpr::MachineStates(t, _) => type_mentions_any_param(t, params),
        TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
            type_mentions_any_param(a, params) || type_mentions_any_param(b, params)
        }
        _ => false,
    }
}

pub(super) fn lean_int_lit(n: i128, ty: Option<&TypeExpr>) -> String {
    let n = ty.map_or(n, |ty| {
        crate::lang::core_eval::mask_width(crate::lang::core_ir::IntWidth::from_type(ty), n)
    });
    match ty {
        Some(TypeExpr::I64) => format!("(Int64.ofInt ({n}))"),
        Some(TypeExpr::U256) => format!("(KayoU256.ofNat {n})"),
        Some(t @ (TypeExpr::U8 | TypeExpr::U16 | TypeExpr::U32 | TypeExpr::U64)) => {
            let ty_name = match t {
                TypeExpr::U8 => "UInt8",
                TypeExpr::U16 => "UInt16",
                TypeExpr::U32 => "UInt32",
                _ => "UInt64",
            };
            if n < 0 {
                format!("(({n}) : {ty_name})")
            } else {
                format!("({n} : {ty_name})")
            }
        }
        _ => {
            if n < 0 {
                format!("(({n}) : Int)")
            } else {
                format!("({n} : Int)")
            }
        }
    }
}

fn collect_pat_vars_into(pat: &Pat, out: &mut BTreeSet<String>) {
    for_each_pat_var(pat, &mut |v| {
        out.insert(v.name_hint.clone());
    });
}

fn for_each_pat_var(pat: &Pat, f: &mut dyn FnMut(&VarId)) {
    match pat {
        Pat::Bind(x) | Pat::EqVar(x) => f(x),
        Pat::At(x, inner) => {
            f(x);
            for_each_pat_var(inner, f);
        }
        Pat::Or(a, b) | Pat::Tuple(a, b) => {
            for_each_pat_var(a, f);
            for_each_pat_var(b, f);
        }
        Pat::Some(p) | Pat::Ok(p) | Pat::Err(p) | Pat::ListSingle(p) => {
            for_each_pat_var(p, f);
        }
        Pat::ListCons { head, tail, .. } => {
            for_each_pat_var(head, f);
            for_each_pat_var(tail, f);
        }
        Pat::Bits(bfs) => {
            for bf in bfs {
                if let BitField::Var { name, .. } = bf {
                    f(name);
                }
            }
        }
        Pat::Ctor { args, .. } => {
            for a in args {
                for_each_pat_var(a, f);
            }
        }
        Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => {
            for fp in fields {
                match fp {
                    FieldPat::Shorthand(v) => f(v),
                    FieldPat::Named(_, p) => for_each_pat_var(p, f),
                    FieldPat::Rest => {}
                }
            }
        }
        Pat::Wild
        | Pat::Int(_)
        | Pat::BigZ(_)
        | Pat::U256(_)
        | Pat::Float(_, _)
        | Pat::Bool(_)
        | Pat::Str(_)
        | Pat::None
        | Pat::ListEmpty => {}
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

/// Whether `ty` mentions `Int`, which may stand for a literal whose width is not resolved.
fn type_has_int(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named(_, args) => args.iter().any(type_has_int),
        TypeExpr::Trace(a) | TypeExpr::Pool(a) | TypeExpr::MachineStates(a, _) => type_has_int(a),
        _ => type_has_placeholder_int(ty),
    }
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
    match sp {
        StatePat::Unit(v) => Pat::Ctor {
            enum_name: mn.to_owned(),
            variant: v.clone(),
            args: Vec::new(),
            owner: crate::lang::core_ir::CtorOwner::MachineState,
        },
        StatePat::Tuple(v, ps) => Pat::Ctor {
            enum_name: mn.to_owned(),
            variant: v.clone(),
            args: ps.clone(),
            owner: crate::lang::core_ir::CtorOwner::MachineState,
        },
        StatePat::Struct(v, fps) => Pat::CtorStruct {
            enum_name: mn.to_owned(),
            variant: v.clone(),
            fields: fps.clone(),
            owner: crate::lang::core_ir::CtorOwner::MachineState,
        },
    }
}

pub(super) fn bind_state_pat_types(
    sp: &StatePat,
    m: &crate::lang::core_ir::CoreMachine,
    types: &TypeCtx,
    locals: &mut BTreeMap<String, TypeExpr>,
) {
    let sname = crate::lang::core_ir::state_pat_name(sp);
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
                        if let Some(fd) = fs.iter().find(|d| d.name == f.name_hint) {
                            locals.insert(f.name_hint.clone(), fd.ty.clone());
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
    se: &Expr,
) -> String {
    let mn = ectx.types.state_owner(&m.name).to_owned();
    match se {
        Expr::QualCall {
            op: v, args: None, ..
        } => format!("(pure {mn}State.{v})"),
        Expr::QualCall {
            op: v,
            args: Some(es),
            ..
        } => {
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
        Expr::CtorStruct {
            variant: v,
            fields: fs,
            ..
        } => {
            let ordered = m.state_fields(v);
            let mut lets = Vec::new();
            let mut values = BTreeMap::new();
            for (name, e) in fs {
                if let Some(fd) = ordered.iter().find(|fd| &fd.name == name) {
                    let sv = ectx.fresh("st");
                    let ee = ectx.emit_expr(e, Some(&fd.ty));
                    lets.push(format!("let {sv} ← {ee}"));
                    values.insert(name, sv);
                }
            }
            let vars: Vec<_> = ordered
                .iter()
                .filter_map(|fd| values.get(&fd.name).map(String::as_str))
                .collect();
            format!(
                "(do {}; pure ({mn}State.{v} {}))",
                lets.join("; "),
                vars.join(" ")
            )
        }
        Expr::If {
            cond,
            then_br: then_st,
            else_br: else_st,
            ..
        } => {
            let mut lets = vec![];
            let vc = ectx.operand(&mut lets, "stc", cond, Some(&TypeExpr::Bool));
            let et = emit_state_expr_lean(ectx, m, then_st);
            let ee = emit_state_expr_lean(ectx, m, else_st);
            wrap_call_lets(&lets, &format!("if {vc} then {et} else {ee}"))
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            let sty = scrutinee.ty().repr();
            let es = ectx.emit_expr(scrutinee, None);
            let (v, bind) = if let Some(n) = ectx.reference(scrutinee) {
                (n, false)
            } else {
                (ectx.fresh("st_scrut"), true)
            };
            let mut branches = Vec::new();
            let mut guarded = false;
            for (pat, arm_st) in arms {
                let saved = ectx.locals.clone();
                if let Some(ty) = &sty {
                    ectx.types.bind_pat_types(pat, ty, &mut ectx.locals);
                }
                ectx.rename_pattern_names(pat);
                let body = emit_state_expr_lean(ectx, m, arm_st);
                ectx.locals = saved;
                let pattern = crate::lang::core_ir::expand_or(pat)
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
                        tail = if LeanEmitCtx::is_irrefutable_pat(p, &ectx.types.enums) {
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
                if crate::lang::usefulness::core_needs_fallback(arms, &ectx.types.enums) {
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
        _ => unreachable!("invalid state expression"),
    }
}

fn pattern_mentions(id: u32, pat: &Pat) -> bool {
    let mut found = false;
    for_each_pat_var(pat, &mut |v| found |= v.id == id);
    found
}

fn temporal_body_reads(id: u32, clauses: &[QueryClause], result: &Expr) -> bool {
    clauses.iter().any(|clause| match clause {
        QueryClause::Requires(cond) => reads_var(id, cond),
        QueryClause::Let(pat, value) => pattern_mentions(id, pat) || reads_var(id, value),
        QueryClause::RequiresForall { list_id, pred, .. } => {
            list_id.id == id || reads_var(id, pred)
        }
    }) || reads_var(id, result)
}

// List sources and equality patterns are not children in the expression traversal.
fn reads_var(id: u32, expr: &Expr) -> bool {
    let mut found = match expr {
        Expr::Var(v, _) | Expr::Quantifier { list_id: v, .. } => v.id == id,
        Expr::Let { pat, .. } | Expr::IsPat { pat, .. } => pattern_mentions(id, pat),
        Expr::Match { arms, .. } => arms.iter().any(|(pat, _)| pattern_mentions(id, pat)),
        Expr::MachineRun {
            machine,
            handle_arms,
            ..
        } => handle_arms.iter().any(|arm| {
            arm.captures.iter().any(|v| v.id == id)
                || pattern_mentions(id, &state_pat_to_pat(machine, &arm.state_pat))
        }),
        Expr::TemporalMatch {
            trace,
            clauses,
            then_br,
            else_br,
            ..
        } => {
            return reads_var(id, trace)
                || temporal_body_reads(id, clauses, then_br)
                || reads_var(id, else_br);
        }
        _ => false,
    };
    crate::lang::core_ir::for_each_child(expr, &mut |child| {
        found = found || reads_var(id, child);
    });
    found
}

/// Local IDs are allocated outside-in. Later binders with the same hint
/// are nested shadowing and cannot be free references to an outer binder.
pub(super) fn captures(v: &crate::lang::core_ir::VarId, body: &Expr) -> bool {
    let mut found = matches!(body,Expr::Var(x,_) if x.id<v.id && x.name_hint==v.name_hint);
    crate::lang::core_ir::for_each_child(body, &mut |e| found = found || captures(v, e));
    found
}

pub(super) fn expr_binds_name(e: &Expr, name: &str, exclude_id: u32) -> bool {
    let matches_var = |v: &VarId| v.name_hint == name && v.id != exclude_id;
    let pat_binds = |pat: &Pat| {
        let mut found = false;
        for_each_pat_var(pat, &mut |v| found |= matches_var(v));
        found
    };
    let mut found = match e {
        Expr::Let { pat, .. } => pat_binds(pat),
        Expr::Match { arms, .. } => arms.iter().any(|(p, _)| pat_binds(p)),
        Expr::Quantifier { var, .. } => matches_var(var),
        Expr::ListFold {
            acc_var, elem_var, ..
        } => matches_var(acc_var) || matches_var(elem_var),
        Expr::MachineRun {
            machine,
            handle_arms,
            ..
        } => handle_arms
            .iter()
            .any(|arm| pat_binds(&state_pat_to_pat(machine, &arm.state_pat))),
        Expr::TemporalMatch {
            s1,
            mid,
            s2,
            clauses,
            ..
        } => {
            matches_var(s1)
                || matches_var(mid)
                || matches_var(s2)
                || clauses.iter().any(|c| match c {
                    QueryClause::Let(pat, _) => pat_binds(pat),
                    QueryClause::RequiresForall { var, .. } => matches_var(var),
                    QueryClause::Requires(_) => false,
                })
        }
        _ => false,
    };
    crate::lang::core_ir::for_each_child(e, &mut |child| {
        if !found {
            found = expr_binds_name(child, name, exclude_id);
        }
    });
    found
}

fn mentions_ident(expr: &str, ident: &str) -> bool {
    if ident.is_empty() {
        return false;
    }
    if ident.starts_with('«') {
        return expr.contains(ident);
    }
    let bytes = expr.as_bytes();
    let is_id = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'\'';
    let mut i = 0;
    while i < bytes.len() {
        if is_id(bytes[i]) {
            let start = i;
            while i < bytes.len() && is_id(bytes[i]) {
                i += 1;
            }
            let preceded_by_dot = start > 0 && bytes[start - 1] == b'.';
            if !preceded_by_dot && &expr[start..i] == ident {
                return true;
            }
        } else {
            i += 1;
        }
    }
    false
}

fn collect_consts_into(e: &Expr, out: &mut BTreeSet<String>) {
    if let Expr::Const(name, _) = e {
        out.insert(name.clone());
    }
    crate::lang::core_ir::for_each_child(e, &mut |child| collect_consts_into(child, out));
}

fn field_bound_stages(fields: &[FieldPat], bound: &mut BTreeSet<String>) -> Vec<BTreeSet<String>> {
    fields
        .iter()
        .map(|field| {
            let before = bound.clone();
            match field {
                FieldPat::Rest => (),
                FieldPat::Shorthand(f) => {
                    bound.insert(f.name_hint.clone());
                }
                FieldPat::Named(_, pat) => collect_pat_vars_into(pat, bound),
            }
            before
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use crate::lang::backend::Backend;
    use crate::lang::backend::lean::LeanBackend;
    use crate::lang::compare::{CompareLeg, compare_core_all_tests, lean_toolchain_available};

    #[test]
    fn generic_call_with_a_literal_argument_uses_the_argument_type() {
        let core = crate::lang::elaborate_spec(
            "fn idf<T>(x: T) -> T { x }\ntest t { idf(3) }\n",
        )
        .expect("elaborates");
        let out = LeanBackend.emit(&core).expect("emits");
        let spec = &out
            .files
            .iter()
            .find(|f| f.path == "Spec.lean")
            .expect("Spec.lean")
            .contents;
        let call = spec
            .lines()
            .find(|l| l.contains("(__kayo_fn_idf "))
            .expect("call to idf");
        assert!(call.contains("(3 : Int)"), "literal argument is not typed by its Core type: {call}");
        assert!(!call.contains(": T)"), "type parameter leaked into a literal: {call}");
        if lean_toolchain_available() {
            let results = compare_core_all_tests(&core, &[CompareLeg::CoreEval, CompareLeg::Lean]);
            for (test, legs) in results {
                assert!(
                    matches!(
                        legs.get(&CompareLeg::Lean),
                        Some(crate::lang::compare::CanonicalOutcome::Finished { .. })
                    ),
                    "{test}: {legs:?}"
                );
                assert_eq!(
                    legs.get(&CompareLeg::CoreEval),
                    legs.get(&CompareLeg::Lean),
                    "{test}: {legs:?}"
                );
            }
        }
    }

    #[test]
    fn repeated_at_binders_are_refutable() {
        let core = crate::lang::elaborate_spec(
            "struct P { x: Bool, y: Bool }\n\
             enum One { V(Bool, Bool) }\n\
             fn f(p: (Bool, Bool)) -> U8 { match p { (x, x @ _) => 1, (true, _) => 2, (false, _) => 3 } }\n\
             fn fields(p: P) -> U8 { match p { P { x, y: x @ _ } => 1, P { x: true, .. } => 2, P { x: false, .. } => 3 } }\n\
             fn ctor(p: One) -> U8 { match p { One::V(x, x @ _) => 1, One::V(true, _) => 2, One::V(false, _) => 3 } }\n\
             fn alts(p: (Bool, Bool)) -> U8 { match p { (x, x @ true) | (x, x @ _) => 1, (true, _) => 2, (false, _) => 3 } }\n\
             fn bind(p: (Bool, Bool)) -> Bool { let (x, x @ _) = p; x }\n\
             fn distinct(p: (Bool, Bool)) -> Bool { let (x, y @ _) = p; x && y }\n\
             test f_eq { (f((true, true)), f((false, false))) }\n\
             test f_ne { (f((true, false)), f((false, true))) }\n\
             test fields_all { (fields(new P { x: true, y: true }), (fields(new P { x: true, y: false }), fields(new P { x: false, y: true }))) }\n\
             test ctor_all { (ctor(One::V(true, true)), (ctor(One::V(true, false)), ctor(One::V(false, true)))) }\n\
             test alts_all { (alts((false, false)), (alts((true, false)), alts((false, true)))) }\n\
             test bind_eq { bind((true, true)) }\n\
             test bind_ne { bind((true, false)) }\n\
             test distinct_ne { distinct((true, false)) }\n",
        )
        .expect("elaborates");
        if lean_toolchain_available() {
            let results = compare_core_all_tests(&core, &[CompareLeg::CoreEval, CompareLeg::Lean]);
            assert_eq!(results.len(), 8);
            for (test, legs) in results {
                assert_eq!(
                    legs.get(&CompareLeg::CoreEval),
                    legs.get(&CompareLeg::Lean),
                    "{test}: {legs:?}"
                );
            }
        }
    }

    #[test]
    fn mixed_sign_i64_patterns_compare_with_literals() {
        let core = crate::lang::elaborate_spec(
            "fn sign(x: I64) -> U8 { match x { -1 => 1, 0 => 2, 1 => 3, _ => 4 } }\n\
             fn nested(x: Option<I64>) -> U8 { match x { Option::Some(-1) => 1, Option::Some(1) => 2, _ => 3 } }\n\
             fn tuple_fall(p: (I64, Option<I64>)) -> I64 { match p { (-1, Option::Some(n @ -7)) => n, (a, _) => a } }\n\
             fn opt_exhaust(x: Option<I64>) -> I64 { match x { Option::Some(-1) => 10, Option::Some(n) => n, Option::None => 0 } }\n\
             machine M {\n    states { A, B }\n    tapes { x: I64 }\n    rule go(): A -> match v { -1 => B, 0 => A, 1 => B, _ => A } { x: v }\n}\n\
             test minus { sign(-1) }\ntest zero { sign(0) }\ntest one { sign(1) }\ntest other { sign(-7) }\n\
             test some_minus { nested(Option::Some(-1)) }\ntest some_one { nested(Option::Some(1)) }\n\
             test tup_hit { tuple_fall((-1, Option::Some(-7))) }\ntest tup_miss { tuple_fall((-1, Option::Some(7))) }\n\
             test opt_hit { opt_exhaust(Option::Some(-1)) }\ntest opt_other { opt_exhaust(Option::Some(5)) }\ntest opt_none { opt_exhaust(Option::None) }\n\
             test step_minus { M::init({ x: -1 }).go() }\ntest step_zero { M::init({ x: 0 }).go() }\n",
        )
        .expect("elaborates");
        let out = LeanBackend.emit(&core).expect("emits");
        let spec = &out
            .files
            .iter()
            .find(|f| f.path == "Spec.lean")
            .expect("Spec.lean")
            .contents;
        assert!(!spec.contains("| (-1) =>"), "{spec}");
        assert!(!spec.contains("(Option.some (-1))"), "{spec}");
        assert!(spec.matches("== (Int64.ofInt (-1))").count() >= 3, "{spec}");
        if lean_toolchain_available() {
            for (test, legs) in
                compare_core_all_tests(&core, &[CompareLeg::CoreEval, CompareLeg::Lean])
            {
                assert!(
                    matches!(
                        legs.get(&CompareLeg::Lean),
                        Some(crate::lang::compare::CanonicalOutcome::Finished { .. })
                    ),
                    "{test}: {legs:?}"
                );
                assert_eq!(
                    legs.get(&CompareLeg::CoreEval),
                    legs.get(&CompareLeg::Lean),
                    "{test}: {legs:?}"
                );
            }
        }
    }

    fn handle_arm_spec(lists: bool, body: &str) -> crate::lang::core_ir::CoreProgram {
        let (field, value) = if lists {
            ("xs: List<U8>", "xs: [1, 2]")
        } else {
            ("k: U8", "k: 3")
        };
        crate::lang::elaborate_spec(&format!(
            "machine W {{\n\
                 tapes {{ a: U8, n: U8 }}\n\
                 states {{ Run, Wait {{ {field}, n: U8 }}, terminal Done }}\n\
                 rule ask: Run -> Wait {{ {value}, n: m }} {{ n: m => m }}\n\
                 rule feed(x: U8): Wait {{ .. }} -> Done {{ a: av => av + x }}\n\
             }}\n{body}"
        ))
        .expect("elaborates")
    }

    fn emitted_spec(core: &crate::lang::core_ir::CoreProgram) -> String {
        LeanBackend
            .emit(core)
            .expect("emits")
            .files
            .into_iter()
            .find(|f| f.path == "Spec.lean")
            .expect("Spec.lean")
            .contents
    }

    fn assert_lean_matches_core_eval(core: &crate::lang::core_ir::CoreProgram) {
        if !lean_toolchain_available() {
            return;
        }
        for (test, legs) in compare_core_all_tests(core, &[CompareLeg::CoreEval, CompareLeg::Lean])
        {
            assert!(
                matches!(
                    legs.get(&CompareLeg::Lean),
                    Some(crate::lang::compare::CanonicalOutcome::Finished { .. })
                ),
                "{test}: {legs:?}"
            );
            assert_eq!(
                legs.get(&CompareLeg::CoreEval),
                legs.get(&CompareLeg::Lean),
                "{test}: {legs:?}"
            );
        }
    }

    #[test]
    fn gather_steps_equal_the_original_folds_for_every_lawful_monad() {
        if !lean_toolchain_available() {
            return;
        }
        let mut src = String::new();
        super::super::prelude::common(&mut src);
        src.push_str(r"
set_option autoImplicit false
open KayoSpec
variable {α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m] (xs : List α)
theorem map_exact (f : α → m β) :
    xs.foldlM (fun a x => do let y ← f x; pure (a ++ [y])) [] =
    kayoFilterMapGather xs (fun x => do let y ← f x; pure (some y)) := by
  unfold kayoFilterMapGather
  congr 1
  funext a x
  simp only [bind_assoc, pure_bind]
theorem filter_exact (p : α → m Bool) :
    xs.foldlM (fun a x => do let b ← p x; if b then pure (a ++ [x]) else pure a) [] =
    kayoFilterMapGather xs (fun x => do let b ← p x; pure (if b then some x else none)) := by
  unfold kayoFilterMapGather
  congr 1
  funext a x
  simp only [bind_assoc, pure_bind]
  congr 1
  funext b
  cases b <;> rfl
theorem filter_map_exact (f : α → m (Option β)) :
    xs.foldlM (fun a x => do match ← f x with
      | some y => pure (a ++ [y])
      | none => pure a) [] =
    kayoFilterMapGather xs f := by
  unfold kayoFilterMapGather
  congr 1
  funext a x
  congr 1
  funext y
  cases y <;> rfl
");
        let out = kayo_process::ProcessSpec::new("lean")
            .env("ELAN_TOOLCHAIN", super::super::TOOLCHAIN)
            .args(["-DwarningAsError=true", "--stdin"])
            .stdin_bytes(src)
            .run()
            .expect("run Lean");
        assert!(out.success(), "{}{}", out.stdout_lossy(), out.stderr_lossy());
    }

    #[test]
    fn gather_preserves_order_empty_inputs_and_nested_binders() {
        let core = crate::lang::elaborate_spec(
            "fn gather(xs: List<Int>) -> (List<Int>, (List<Int>, List<U8>)) {
                 (List::map(xs, |x| x + 1),
                  (List::filter(xs, |x| x > 0),
                   List::filter_map(xs, |x| if x > 0 { Option::Some(7) } else { Option::None })))
             }
             fn nested(xs: List<Int>) -> List<List<Int>> {
                 List::map(xs, |x| List::map([x, x + 1], |x| x * 2))
             }
             test empty { gather([]) }
             test none_kept { gather([0, -1]) }
             test kept { gather([3, 2, 3]) }
             test mixed { gather([2, 0, 1, -2]) }
             test shadow { nested([1, 4]) }",
        )
        .expect("elaborates");
        let spec = emitted_spec(&core);
        assert!(spec.matches("kayoFilterMapGather (β :=").count() >= 5);
        assert!(!spec.contains(".foldlM (fun __fold_acc_"));
        assert_lean_matches_core_eval(&core);
    }

    #[test]
    fn gather_propagates_first_refusal_none_and_error() {
        let core = crate::lang::elaborate_spec(
            "fn checked(xs: List<Int>) -> List<Int> { List::map(xs, |x| 10 / x) }
             fn opt(xs: List<Option<Int>>) -> Option<List<Int>> {
                 Option::Some(List::filter_map(xs, |x| Option::Some(10 / x?)))
             }
             fn res(xs: List<Result<Int, Int>>) -> Result<List<Result<Int, Int>>, Int> {
                 Result::Ok(List::map(xs, |x| Result::Ok(10 / x?)))
             }
             test refuse { checked([1, 0, 2]) }
             test stop { opt([Option::Some(2), Option::None, Option::Some(0)]) }
             test err { res([Result::Ok(2), Result::Err(7), Result::Err(8), Result::Ok(0)]) }",
        )
        .expect("elaborates");
        let spec = emitted_spec(&core);
        assert!(spec.matches("kayoFilterMapGather (β :=").count() >= 3);
        assert!(!spec.contains(".foldlM (fun __fold_acc_"));
        assert_lean_outcomes(&core, &[("refuse", "div-by-zero")]);
    }

    #[test]
    fn gather_rejects_accumulator_reads_and_nonempty_seeds() {
        let core = crate::lang::elaborate_spec(
            "fn lengths(xs: List<U64>) -> List<U64> {
                 List::fold(xs, [], |acc, x| { let y = x; List::push(acc, y + List::len(acc)) })
             }
             fn prior(xs: List<Int>) -> List<Int> {
                 List::fold(xs, [], |acc, x| { let y = x; List::push(acc, List::get_or(acc, 0, y)) })
             }
             fn distinct(xs: List<Int>) -> List<Int> {
                 List::fold(xs, [], |acc, x| { let y = x;
                     if (exists z in acc. z == y) { List::push(acc, x) } else { acc }
                 })
             }
             fn seeded(xs: List<Int>) -> List<Int> {
                 List::fold(xs, [5], |acc, x| { let y = x; List::push(acc, y) })
             }
             test folds { (lengths([1, 2]), (prior([1, 2]), (distinct([1, 1]), seeded([2])))) }",
        ).expect("elaborates");
        let spec = emitted_spec(&core);
        assert!(!spec.contains("kayoFilterMapGather (β :="));
        assert!(spec.matches(".foldlM (fun acc ").count() >= 4);
        assert_lean_matches_core_eval(&core);
    }

    #[test]
    fn gather_compares_binder_ids_even_when_hints_agree() {
        use super::{Expr, gather_step};
        let core = crate::lang::elaborate_spec(
            "fn f(xs: List<Int>) -> List<Int> { List::filter(xs, |x| x > 0) }",
        )
        .expect("elaborates");
        let Expr::ListFold {
            acc_var,
            elem_var,
            body,
            ..
        } = &core.fns[0].body
        else {
            panic!("expected fold")
        };
        let Expr::Let { body: step, .. } = body.as_ref() else {
            panic!("expected let")
        };
        assert!(gather_step(step, acc_var, elem_var).is_some());
        let mut other = acc_var.clone();
        other.id += 100;
        assert!(gather_step(step, &other, elem_var).is_none());
        other.clone_from(elem_var);
        other.id += 100;
        assert!(gather_step(step, acc_var, &other).is_none());
    }

    #[test]
    fn gather_in_recursive_callbacks_and_machine_rules() {
        let core = crate::lang::elaborate_spec(
            "partial fn recur(n: Int) -> Int {
                 if n == 0 { 1 } else { List::get_or(List::map([n], |x| recur(x - 1)), 0, 0) }
             }
             machine M {
                 tapes { xs: List<Int>, done: Bool }
                 rule tick { xs: vs => List::map(vs, |x| x + 1), done: false => true }
             }
             test rec_call { recur(3) }
             test run_m { M::run({ xs: [1, 3], done: false }) }",
        )
        .expect("elaborates");
        let spec = emitted_spec(&core);
        assert!(spec.matches("kayoFilterMapGather (β :=").count() >= 2);
        assert_lean_matches_core_eval(&core);
    }

    fn temporal_scan(clauses: &str, result: &str, endpoints: bool) {
        let core = crate::lang::elaborate_spec(&format!(
            "machine M {{
                tapes {{ n: U8 }}
                rule tick {{ n: v => v + 1 }} where {{ requires v < 3; }}
            }}
            query q(t: Trace<M>) -> Bool {{
                match (t) {{
                    [.., a, mid @ .., b, ..] where {{
                        requires a.tapes.n < b.tapes.n;
                        {clauses}
                    }} => {result},
                    _ => false,
                }}
            }}
            test pairs {{ q(M::run({{ n: 0 }})) }}"
        ))
        .expect("elaborates");
        let spec = emitted_spec(&core);
        let call = spec
            .lines()
            .find(|line| line.contains("KayoLift.kLift (kayoTemporalScan"))
            .expect("temporal scan");
        if endpoints {
            assert!(
                call.contains("kayoTemporalScanEndpoints ") && call.contains("(fun a b =>"),
                "{call}"
            );
        } else {
            assert!(
                call.contains("kayoTemporalScan ") && call.contains("(fun a mid b =>"),
                "{call}"
            );
        }
        assert_lean_matches_core_eval(&core);
    }

    #[test]
    fn temporal_unused_middle_uses_endpoints() {
        temporal_scan("", "true", true);
    }

    #[test]
    fn temporal_shadowed_middle_uses_endpoints() {
        temporal_scan(
            "let mid = a.tapes.n; requires mid < b.tapes.n;",
            "true",
            true,
        );
    }

    #[test]
    fn temporal_guard_and_result_read_middle() {
        temporal_scan("requires List::len(mid) == 0;", "true", false);
        temporal_scan("", "List::len(mid) == 0", false);
        temporal_scan("let n = List::len(mid); requires n == 0;", "true", false);
    }

    #[test]
    fn temporal_forall_and_nested_quantifier_read_middle() {
        temporal_scan("requires forall x in mid. x.tapes.n > 0;", "true", false);
        temporal_scan("", "!(exists x in mid. x.tapes.n == 0)", false);
        temporal_scan(
            "let xs = [a]; requires forall x in xs. List::len(mid) == 0;",
            "true",
            false,
        );
    }

    #[test]
    fn temporal_equality_pattern_reads_middle_by_id() {
        use super::{Expr, Pat, QueryClause, VarId, temporal_body_reads};
        use crate::lang::core_ir::CoreTy;
        let mid = VarId {
            id: 1,
            name_hint: "mid".into(),
        };
        let unit = Expr::Unit(CoreTy::Unit);
        let pat = Pat::Some(Box::new(Pat::EqVar(mid)));
        let clauses = [QueryClause::Let(pat, unit.clone())];
        assert!(temporal_body_reads(1, &clauses, &unit));
        assert!(!temporal_body_reads(2, &clauses, &unit));
    }

    #[test]
    fn handle_arm_binders_do_not_capture_fallthrough_arms() {
        let arms = "handle { Wait { k, n: 1 } => feed(k), Wait { n: 2, .. } => feed(k), Wait { k, .. } => feed(k + 1) }; t.last.tapes.a }\n";
        let core = handle_arm_spec(
            false,
            &format!(
                "test first {{ let k: U8 = 100; let t = W::run({{ a: 1, n: 1 }}) {arms}\
                 test second {{ let k: U8 = 100; let t = W::run({{ a: 1, n: 2 }}) {arms}\
                 test third {{ let k: U8 = 100; let t = W::run({{ a: 1, n: 3 }}) {arms}"
            ),
        );
        assert_lean_matches_core_eval(&core);
        let spec = emitted_spec(&core);
        assert!(spec.contains("(let k__"), "{spec}");
    }

    #[test]
    fn handle_arm_binders_do_not_capture_fallthrough_consts() {
        let arms = "handle { Wait { k, n: 1 } => feed(k), Wait { .. } => feed(if true { k + 1 } else { 0 }) }; t.last.tapes.a }\n";
        let core = handle_arm_spec(
            false,
            &format!(
                "const k: U8 = 100;\n\
                 test first {{ let t = W::run({{ a: 1, n: 1 }}) {arms}\
                 test fallthrough {{ let t = W::run({{ a: 1, n: 2 }}) {arms}"
            ),
        );
        assert_lean_matches_core_eval(&core);
        let spec = emitted_spec(&core);
        assert!(spec.contains("(let k__"), "{spec}");
    }

    #[test]
    fn handle_arm_binders_shadowing_unread_consts_keep_their_spelling() {
        let core = handle_arm_spec(
            false,
            "const k: U8 = 100;\n\
             test shadow { let t = W::run({ a: 1, n: 2 }) handle { Wait { k, n: 1 } => feed(k), Wait { k, .. } => feed(k + 1) }; (t.last.tapes.a, k) }\n",
        );
        let spec = emitted_spec(&core);
        assert!(!spec.contains("k__"), "{spec}");
        assert!(spec.contains("(let k := __k_sv_"), "{spec}");
        assert_lean_matches_core_eval(&core);
    }

    #[test]
    fn renamed_handle_arm_binders_are_quantifier_lists() {
        let arms = "handle { Wait { xs, n: 1 } => feed(if (forall x in xs . x < 5) { 10 } else { 20 }), Wait { .. } => feed(if (forall x in xs . x < 5) { 30 } else { 40 }) }; t.last.tapes.a }\n";
        let core = handle_arm_spec(
            true,
            &format!(
                "test inner {{ let xs: List<U8> = [9]; let t = W::run({{ a: 1, n: 1 }}) {arms}\
                 test outer {{ let xs: List<U8> = [9]; let t = W::run({{ a: 1, n: 2 }}) {arms}"
            ),
        );
        assert_lean_matches_core_eval(&core);
        let spec = emitted_spec(&core);
        assert!(spec.contains("(let xs__"), "{spec}");
    }

    #[test]
    fn handle_arm_binders_without_capture_keep_their_spelling() {
        let core = handle_arm_spec(
            false,
            "test shadow { let k: U8 = 100; let t = W::run({ a: 1, n: 2 }) handle { Wait { k, n: 1 } => feed(k), Wait { k, .. } => feed(k + 1) }; (t.last.tapes.a, k) }\n",
        );
        let spec = emitted_spec(&core);
        assert!(!spec.contains("k__"), "{spec}");
        assert!(spec.contains("(let k := __k_sv_"), "{spec}");
        assert_lean_matches_core_eval(&core);
    }

    fn assert_lean_outcomes(
        core: &crate::lang::core_ir::CoreProgram,
        refusals: &[(&str, &str)],
    ) {
        use crate::lang::compare::CanonicalOutcome;
        if !lean_toolchain_available() {
            return;
        }
        for (test, legs) in compare_core_all_tests(core, &[CompareLeg::CoreEval, CompareLeg::Lean])
        {
            let expected = refusals.iter().find(|(t, _)| *t == test).map(|(_, c)| *c);
            match (&legs[&CompareLeg::CoreEval], expected) {
                (CanonicalOutcome::Finished { .. }, None) => {}
                (CanonicalOutcome::Refused { code, .. }, Some(want)) => {
                    assert_eq!(code, want, "{test}: {legs:?}");
                }
                _ => panic!("{test}: {legs:?}"),
            }
            assert_eq!(
                legs[&CompareLeg::CoreEval],
                legs[&CompareLeg::Lean],
                "{test}: {legs:?}"
            );
        }
    }

    #[test]
    fn native_pattern_binders_named_like_constructors_bind() {
        let core = crate::lang::elaborate_spec(
            "enum E { V(U8), W { v: U8 } }\n\
             fn direct(x: Option<U8>) -> U8 { match x { Option::Some(none) => none, Option::None => 0 } }\n\
             fn general(x: Option<U8>) -> U8 { match x { Option::Some(some) => some + 1, Option::None => 0 } }\n\
             fn proof(x: Option<U8>) -> U8 { match x { Option::Some(rfl) => rfl, Option::None => 0 } }\n\
             fn decidable(e: E) -> U8 { match e { E::V(isTrue) => isTrue, E::W { v: isFalse } => isFalse } }\n\
             fn whole(x: Option<U8>) -> Option<U8> { match x { none @ Option::Some(_) => none, some => some } }\n\
             test direct_some { direct(Option::Some(7)) }\ntest direct_none { direct(Option::None) }\n\
             test general_some { general(Option::Some(7)) }\ntest general_none { general(Option::None) }\n\
             test proof_some { proof(Option::Some(7)) }\ntest proof_none { proof(Option::None) }\n\
             test decidable_v { decidable(E::V(3)) }\ntest decidable_w { decidable(E::W { v: 4 }) }\n\
             test whole_some { whole(Option::Some(9)) }\ntest whole_none { whole(Option::None) }\n",
        )
        .expect("elaborates");
        let spec = emitted_spec(&core);
        for name in ["none", "some", "rfl"] {
            assert!(spec.contains(&format!("(Option.some {name}__")), "{spec}");
            assert!(!spec.contains(&format!("(Option.some {name})")), "{spec}");
        }
        assert_lean_outcomes(&core, &[]);
    }

    #[test]
    fn renamed_struct_shorthand_keeps_the_field_name() {
        let core = crate::lang::elaborate_spec(
            "struct P { none: U8, b: U8 }\n\
             enum E { V { some: U8 }, W }\n\
             fn f(p: P) -> U8 { match p { P { none, .. } => none } }\n\
             fn g(e: E) -> U8 { match e { E::V { some } => some, E::W => 0 } }\n\
             fn h(p: P) -> U8 { match p { P { none, b } => none + b } }\n\
             test tf { f(new P { none: 3, b: 4 }) }\n\
             test tg { (g(E::V { some: 5 }), g(E::W)) }\n\
             test th { h(new P { none: 3, b: 4 }) }\n",
        )
        .expect("elaborates");
        let spec = emitted_spec(&core);
        assert!(spec.contains("{ none := none__"), "{spec}");
        assert!(spec.contains("(some := some__"), "{spec}");
        assert_lean_outcomes(&core, &[]);
    }

    #[test]
    fn renamed_binders_agree_in_or_and_guarded_arms() {
        let core = crate::lang::elaborate_spec(
            "fn alts(p: (U8, Option<U8>)) -> U8 { match p { (none, Option::None) | (_, Option::Some(none)) => none } }\n\
             fn guarded(p: (I64, U8)) -> U8 { match p { (-1, none) => none, (0, some) => some + 1, (_, none) => none + 2 } }\n\
             fn repeated(p: (U8, U8)) -> U8 { match p { (none, none) => none, (some, none) => some - none } }\n\
             test alts_all { (alts((1, Option::None)), alts((1, Option::Some(2)))) }\n\
             test guarded_all { (guarded((-1, 5)), (guarded((0, 5)), guarded((3, 5)))) }\n\
             test repeated_all { (repeated((4, 4)), repeated((9, 4))) }\n",
        )
        .expect("elaborates");
        assert_lean_outcomes(&core, &[]);
        let spec = emitted_spec(&core);
        assert!(!spec.contains("(let none := "), "{spec}");
    }

    #[test]
    fn state_target_match_binders_named_like_constructors_bind() {
        let core = crate::lang::elaborate_spec(
            "machine M {\n    states { A, B(U8) }\n    tapes { x: Option<U8> }\n\
             rule go(): A -> match v { Option::Some(none) => B(none), Option::None => A } { x: v }\n}\n\
             test hit { M::init({ x: Option::Some(7) }).go() }\n\
             test miss { M::init({ x: Option::None }).go() }\n",
        )
        .expect("elaborates");
        let spec = emitted_spec(&core);
        assert!(spec.contains("(Option.some none__"), "{spec}");
        assert_lean_outcomes(&core, &[]);
    }

    #[test]
    fn handle_arm_binders_named_like_constructors_are_renamed() {
        let arms = "handle { Wait { k: some, n: 1 } => feed(some), Wait { k, .. } => feed(k + 1) }; t.last.tapes.a }\n";
        let core = handle_arm_spec(
            false,
            &format!(
                "test first {{ let t = W::run({{ a: 1, n: 1 }}) {arms}\
                 test second {{ let t = W::run({{ a: 1, n: 2 }}) {arms}"
            ),
        );
        let spec = emitted_spec(&core);
        assert!(spec.contains("(let some__"), "{spec}");
        assert_lean_outcomes(&core, &[]);
    }

    #[test]
    fn state_target_fields_evaluate_in_source_order() {
        let core = crate::lang::elaborate_spec(
            "machine M {\n    states { A, B { x: U8, y: U8 } }\n    tapes { n: U8, z: U8 }\n\
             rule go(): A -> B { y: nn / zz, x: nn + 1 } { n: nn, z: zz }\n}\n\
             test both_refuse { M::init({ n: 255, z: 0 }).go() }\n\
             test add_refuses { M::init({ n: 255, z: 1 }).go() }\n\
             test placed { M::init({ n: 6, z: 2 }).go() }\n",
        )
        .expect("elaborates");
        assert_lean_outcomes(
            &core,
            &[("both_refuse", "div-by-zero"), ("add_refuses", "int-overflow")],
        );
        let spec = emitted_spec(&core);
        let div = spec.find("(KayoInt.kDiv nn zz)").expect("division");
        let add = spec.find("(KayoInt.kAdd nn (1 : UInt8))").expect("addition");
        assert!(div < add, "{spec}");
    }

    #[test]
    fn tuple_state_literal_patterns_use_the_payload_type() {
        let machine = |name: &str, payload: &str, pat: &str| {
            format!(
                "machine {name} {{\n    states {{ Idle, Busy({payload}), terminal Done }}\n    tapes {{ v: {payload}, out: U8 }}\n\
                 rule start: Idle -> Busy(x) {{ v: x }}\n\
                 rule hit: Busy({pat}) -> Done {{ out: _ => 1 }}\n\
                 rule miss: Busy(_) -> Done {{ out: _ => 2 }}\n}}\n"
            )
        };
        let core = crate::lang::elaborate_spec(&format!(
            "{}{}{}\
             test byte_hit {{ B::run({{ v: 7, out: 0 }}).last.tapes.out }}\n\
             test byte_miss {{ B::run({{ v: 3, out: 0 }}).last.tapes.out }}\n\
             test signed_hit {{ S::run({{ v: -7, out: 0 }}).last.tapes.out }}\n\
             test signed_miss {{ S::run({{ v: 7, out: 0 }}).last.tapes.out }}\n\
             test nested_hit {{ N::run({{ v: Option::Some(7), out: 0 }}).last.tapes.out }}\n\
             test nested_miss {{ N::run({{ v: Option::Some(3), out: 0 }}).last.tapes.out }}\n",
            machine("B", "U8", "7"),
            machine("S", "I64", "-7"),
            machine("N", "Option<U8>", "Option::Some(7)"),
        ))
        .expect("elaborates");
        let spec = emitted_spec(&core);
        assert!(spec.contains("(7 : UInt8)"), "{spec}");
        assert!(!spec.contains("(7 : Int)"), "{spec}");
        assert_lean_outcomes(&core, &[]);
    }

    #[test]
    fn struct_literals_keep_source_order_and_base_first() {
        let core = crate::lang::elaborate_spec(
            "struct P { x: U8, y: U8 }\n\
             fn swapped(n: U8, z: U8) -> P { new P { y: n / z, x: n + 1 } }\n\
             fn base(z: U8) -> P { new P { x: 1 / z, y: 2 } }\n\
             fn update(n: U8, z: U8) -> P { new P { ..base(z), x: n + 1 } }\n\
             test swapped_both { swapped(255, 0) }\n\
             test swapped_ok { swapped(6, 2) }\n\
             test update_both { update(255, 0) }\n\
             test update_field { update(255, 1) }\n\
             test update_ok { update(6, 1) }\n",
        )
        .expect("elaborates");
        assert_lean_outcomes(
            &core,
            &[
                ("swapped_both", "div-by-zero"),
                ("update_both", "div-by-zero"),
                ("update_field", "int-overflow"),
            ],
        );
    }

    #[test]
    fn let_binders_named_none_keep_their_spelling() {
        let core = crate::lang::elaborate_spec(
            "fn f(xs: List<U8>) -> U8 { let none = 1 + 1; List::fold(xs, none, |t, x| t + x) }\n\
             test t { f([1, 2]) }\n",
        )
        .expect("elaborates");
        let spec = emitted_spec(&core);
        assert!(spec.contains("(let none := "), "{spec}");
        assert!(!spec.contains("none__"), "{spec}");
        assert_lean_outcomes(&core, &[]);
    }

    #[test]
    fn mutual_partial_calls_with_a_none_binder() {
        let core = crate::lang::elaborate_spec(
            "#[decreases(n)]\npartial fn ping(n: Int, x: Option<Int>) -> Int { if n <= 0 { 0 } else { match x { Option::Some(none) => none + pong(n - 1, Option::Some(none)), Option::None => 1 } } }\n\
             #[decreases(n)]\npartial fn pong(n: Int, x: Option<Int>) -> Int { if n <= 0 { 0 } else { ping(n - 1, x) } }\n\
             test t { ping(5, Option::Some(3)) }\n\
             test u { ping(5, Option::None) }\n",
        )
        .expect("elaborates");
        let spec = emitted_spec(&core);
        let body = spec
            .lines()
            .find(|l| l.contains("(__kayo_req_pong "))
            .expect("call to pong");
        assert!(body.contains("(Option.some none__"), "{body}");
        let call = &body[body.find("(__kayo_req_pong ").expect("call")..];
        assert!(call.contains(" Option.none)"), "{call}");
        assert_lean_outcomes(&core, &[]);
    }

    #[test]
    fn option_constructors_are_qualified_under_user_none_and_some_binders() {
        let core = crate::lang::elaborate_spec(
            "partial fn try_none(none: Int, x: Option<Int>) -> Option<Int> {\n\
                 if none <= 0 { let v = x?; Option::Some(v + none) } else { try_none(none - 1, x) }\n\
             }\n\
             #[decreases(none)]\n\
             partial fn dec_none(none: Int) -> Int {\n\
                 if none <= 0 { 0 } else { dec_none(none - 1) }\n\
             }\n\
             #[decreases(n)]\n\
             partial fn dec_some(n: Int, some: Int) -> Int {\n\
                 if n <= 0 { some } else { dec_some(n - 1, some + 1) }\n\
             }\n\
             partial fn collide(none: Int, none__: Int) -> Int {\n\
                 if none <= 0 { none__ } else { collide(none - 1, none__ + 1) }\n\
             }\n\
             test t_try_some { try_none(2, Option::Some(7)) }\n\
             test t_try_none { try_none(2, Option::None) }\n\
             test t_dec_none { dec_none(3) }\n\
             test t_dec_some { dec_some(3, 10) }\n\
             test t_collide { collide(3, 10) }\n",
        )
        .expect("elaborates");
        assert_lean_outcomes(&core, &[]);
    }

    #[test]
    fn mutual_structural_scc_renames_lean_pattern_names() {
        let core = crate::lang::elaborate_spec(
            "enum Ex { Leaf(Int), Not(Ex), Both(Ex, Ex) }\n\
             fn eval_a(e: Ex) -> Int {\n\
                 match e {\n\
                     Ex::Leaf(none) => none,\n\
                     Ex::Not(x) => eval_b(x),\n\
                     Ex::Both(a, b) => eval_a(a) + eval_b(b),\n\
                 }\n\
             }\n\
             fn eval_b(e: Ex) -> Int {\n\
                 match e {\n\
                     Ex::Leaf(some) => some + 1,\n\
                     Ex::Not(x) => eval_a(x),\n\
                     Ex::Both(a, b) => eval_b(a) + eval_a(b),\n\
                 }\n\
             }\n\
             enum Tree { Leaf(Int), Node(List<Tree>) }\n\
             fn sum_tree(t: Tree) -> Int {\n\
                 match t {\n\
                     Tree::Leaf(none) => none,\n\
                     Tree::Node(cs) => sum_list(cs),\n\
                 }\n\
             }\n\
             fn sum_list(cs: List<Tree>) -> Int {\n\
                 match cs {\n\
                     [] => 0,\n\
                     [h, rest @ ..] => sum_tree(h) + sum_list(rest),\n\
                 }\n\
             }\n\
             test ex_a { eval_a(Ex::Both(Ex::Leaf(4), Ex::Not(Ex::Leaf(5)))) }\n\
             test ex_b { eval_b(Ex::Leaf(9)) }\n\
             test tree { sum_tree(Tree::Node([Tree::Leaf(3), Tree::Node([Tree::Leaf(4), Tree::Leaf(5)])])) }\n",
        )
        .expect("elaborates");
        let types = crate::lang::backend::lean::TypeCtx::from_core(&core);
        assert!(types.structural.contains_key("eval_a"));
        assert!(types.structural.contains_key("sum_tree"));
        assert_lean_outcomes(&core, &[]);
    }

    #[test]
    fn struct_pattern_cps_does_not_capture_scrutinee_on_shadowing() {
        let core = crate::lang::elaborate_spec(
            "struct P { p: Int, y: Int }\n\
             struct Inner { p: Int, y: Int }\n\
             struct Outer { p: Inner, z: Int }\n\
             fn f(p: P) -> Int { match p { P { p, y: -1 } => p + 1, _ => 2 } }\n\
             fn g(p: Outer) -> Int { match p { Outer { p: Inner { p, y: -1 }, z: 0 } => p, _ => 9 } }\n\
             fn h(p: P) -> Int { match p { P { p, y: -1 } | P { p, y: 1 } => p, _ => 0 } }\n\
             test f_hit { f(new P { p: 10, y: -1 }) }\n\
             test f_miss { f(new P { p: 10, y: 3 }) }\n\
             test g_hit { g(new Outer { p: new Inner { p: 7, y: -1 }, z: 0 }) }\n\
             test g_miss { g(new Outer { p: new Inner { p: 7, y: -1 }, z: 1 }) }\n\
             test h_first { h(new P { p: 5, y: -1 }) }\n\
             test h_second { h(new P { p: 6, y: 1 }) }\n\
             test h_miss { h(new P { p: 6, y: 2 }) }\n",
        )
        .expect("elaborates");
        assert_lean_outcomes(&core, &[]);
    }

    #[test]
    fn measured_function_termination_check_survives_shadowing() {
        let core = crate::lang::elaborate_spec(
            "#[decreases(n)]\n\
             fn shadow_let(n: Int) -> Int {\n\
                 if n <= 0 { 0 } else { let n = n - 1; shadow_let(n) }\n\
             }\n\
             #[decreases(n)]\n\
             fn shadow_match(n: Int) -> Int {\n\
                 if n <= 0 { 0 } else {\n\
                     match Option::Some(n - 1) {\n\
                         Option::Some(n) => shadow_match(n),\n\
                         Option::None => 0,\n\
                     }\n\
                 }\n\
             }\n\
             #[decreases(n)]\n\
             fn shadow_bad(n: Int) -> Int {\n\
                 if n <= 0 { 0 } else { let n = n; shadow_bad(n) }\n\
             }\n\
             #[decreases(n)]\n\
             fn shadow_inc(n: Int) -> Int {\n\
                 if n <= 0 { 0 } else { let n = n + 1; shadow_inc(n) }\n\
             }\n\
             #[decreases(n)]\n\
             fn shadow_neg(n: Int) -> Int {\n\
                 if n <= 0 { 0 } else { let n = -1; shadow_neg(n) }\n\
             }\n\
             #[decreases(xs)]\n\
             fn shadow_list(xs: List<Int>) -> Int {\n\
                 match xs {\n\
                     [] => 0,\n\
                     [_, xs @ ..] => 1 + shadow_list(xs),\n\
                 }\n\
             }\n\
             test ok_let { shadow_let(4) }\n\
             test ok_match { shadow_match(4) }\n\
             test ok_list { shadow_list([1, 2, 3]) }\n\
             test bad { shadow_bad(4) }\n\
             test inc { shadow_inc(4) }\n\
             test neg { shadow_neg(4) }\n",
        )
        .expect("elaborates");
        let types = crate::lang::backend::lean::TypeCtx::from_core(&core);
        assert!(types.measured.contains_key("shadow_let"));
        assert!(types.measured.contains_key("shadow_match"));
        assert!(types.measured.contains_key("shadow_inc"));
        assert!(types.measured.contains_key("shadow_list"));
        assert_lean_outcomes(
            &core,
            &[
                ("bad", "decreases-not-decreasing"),
                ("inc", "decreases-not-decreasing"),
                ("neg", "decreases-negative"),
            ],
        );
    }

    #[test]
    fn shared_measure_owner_propagates_across_acyclic_generic_instances() {
        let core = crate::lang::elaborate_spec(
            "fn tag<T, const N: Nat>(x: T) -> Int { N }\n\
             #[decreases(n)]\n\
             fn hop_bad<T>(n: Int, done: Bool, x: T) -> Int {\n\
                 if done { tag::<T, 1>(x) + n } else { hop_bad::<Bool>(n, true, true) }\n\
             }\n\
             #[decreases(n)]\n\
             fn hop_ok<T>(n: Int, done: Bool, x: T) -> Int {\n\
                 if done { tag::<T, 1>(x) + n } else { hop_ok::<Bool>(n - 1, true, true) }\n\
             }\n\
             #[decreases(n)]\n\
             fn rec_bad<T>(n: Int, done: Bool, x: T) -> Int {\n\
                 if done || n <= 0 { tag::<T, 2>(x) } else { rec_bad::<Bool>(n, true, true) }\n\
             }\n\
             #[decreases(n + 1)]\n\
             partial fn fuel_bad<T>(n: Int, done: Bool, x: T) -> Int {\n\
                 if done || n <= 0 { tag::<T, 3>(x) } else { fuel_bad::<Bool>(n, true, true) }\n\
             }\n\
             #[decreases(n + 1)]\n\
             partial fn fuel_ok<T>(n: Int, done: Bool, x: T) -> Int {\n\
                 if done || n <= 0 { tag::<T, 3>(x) } else { fuel_ok::<Bool>(n - 1, true, true) }\n\
             }\n\
             test t_hop_bad { hop_bad::<Int>(3, false, 0) }\n\
             test t_hop_ok { hop_ok::<Int>(3, false, 0) }\n\
             test t_rec_bad { rec_bad::<Int>(3, false, 0) }\n\
             test t_fuel_bad { fuel_bad::<Int>(3, false, 0) }\n\
             test t_fuel_ok { fuel_ok::<Int>(3, false, 0) }\n",
        )
        .expect("elaborates");
        let exe = core.executable().expect("closes");
        assert_lean_outcomes(
            exe,
            &[
                ("t_hop_bad", "decreases-not-decreasing"),
                ("t_rec_bad", "decreases-not-decreasing"),
                ("t_fuel_bad", "decreases-not-decreasing"),
            ],
        );
    }

    #[test]
    fn empty_struct_variant_canon_matches_core_eval() {
        let core = crate::lang::elaborate_spec(
            "enum E { U {}, K, S { a: U8 }, T(U8) }\n\
             test u { E::U {} }\n\
             test k { E::K }\n\
             test s { E::S { a: 1 } }\n\
             test t { E::T(2) }\n",
        )
        .expect("elaborates");
        let spec = emitted_spec(&core);
        assert!(spec.contains("ctor_struct(E::U{"), "{spec}");
        assert_lean_outcomes(&core, &[]);
    }

    #[test]
    fn zero_variant_enum_compiles_and_matches_core_eval() {
        let core = crate::lang::elaborate_spec(
            "enum Never {}\n\
             enum NeverG<T> {}\n\
             enum NeverN<const N: Nat> {}\n\
             fn opt_none() -> Option<Never> { Option::None }\n\
             fn opt_g() -> Option<NeverG<U8>> { Option::None }\n\
             fn opt_n() -> Option<NeverN<2>> { Option::None }\n\
             test unit { 1 }\n\
             test opt { (opt_none(), (opt_g(), opt_n())) }\n",
        )
        .expect("elaborates");
        assert_lean_matches_core_eval(&core);
    }

    #[test]
    fn user_type_ending_in_double_underscore_step_does_not_remap_to_step_rec() {
        let core = crate::lang::elaborate_spec(
            "struct Foo__Step { v: U8 }\n\
             enum Bar__Step { A(U8), B }\n\
             machine Door { tapes { n: U8 } rule inc() { n: x => x + 1 } }\n\
             fn g(x: Foo__Step) -> U8 { x.v }\n\
             fn h(x: Bar__Step) -> U8 { match x { Bar__Step::A(v) => v, Bar__Step::B => 0 } }\n\
             fn id_param<Door__Step>(x: Door__Step) -> Option<Door__Step> {\n\
                 let y: Door__Step = x;\n\
                 Option::Some(y)\n\
             }\n\
             #[decreases(n)]\n\
             fn rec_step<Door__Step>(n: Int, x: Door__Step) -> Door__Step requires n >= 0 {\n\
                 if n == 0 { x } else { rec_step::<Door__Step>(n - 1, x) }\n\
             }\n\
             test struct_step { g(new Foo__Step { v: 1 }) }\n\
             test enum_step { (h(Bar__Step::A(4)), h(Bar__Step::B)) }\n\
             test generic_step_param { id_param::<U8>(9) }\n\
             test recursive_generic_step_param { rec_step::<U8>(3, 7) }\n\
             test real_machine_trace { Door::init({ n: 2 }).inc().last.tapes.n }\n",
        )
        .expect("elaborates");
        assert_lean_matches_core_eval(&core);
    }

    #[test]
    fn user_type_named_machine_trace_does_not_collide_with_machine_trace_def() {
        let core = crate::lang::elaborate_spec(
            "struct DoorTrace { v: U8 }\n\
             enum GateTrace { Open, Shut(U8) }\n\
             machine Door { tapes { n: U8 } rule go { n: x => x } where { requires x < 1; } }\n\
             machine Gate { tapes { n: U8 } rule go { n: x => x } where { requires x < 1; } }\n\
             machine Plain { tapes { n: U8 } rule go { n: x => x } where { requires x < 1; } }\n\
             test t_struct { (new DoorTrace { v: 1 }).v }\n\
             test t_enum { GateTrace::Shut(3) }\n\
             test m_door { Door::init({ n: 2 }).last.tapes.n }\n\
             test m_gate { Gate::init({ n: 4 }).last.tapes.n }\n",
        )
        .expect("elaborates");
        let spec = emitted_spec(&core);
        assert!(spec.contains("def __kayo_DoorTrace "), "{spec}");
        assert!(spec.contains("def __kayo_GateTrace "), "{spec}");
        assert!(spec.contains("def PlainTrace "), "{spec}");
        assert_lean_matches_core_eval(&core);
    }

    #[test]
    fn nested_machine_state_pattern_payload_matches_core_eval() {
        let core = crate::lang::elaborate_spec(
            "machine Conn { states { Open, terminal Closed } tapes { n: U8 } rule close(): Open -> Closed { n: x => x } }\n\
             machine Door { states { Free, Held(Conn) } tapes { n: U8 } rule hold(c: Conn): Free -> Held(c) { n: x => x } rule release(): Held(Conn::Open) -> Free { n: x => x } }\n\
             machine Host { tapes { d: Door, c: Conn } rule go() { d: x @ Door::Free => x.hold(c), c: y => y } rule drop() { d: x @ Door::Held(Conn::Open) => x.release()?, c: y => y } }\n\
             machine Collide { tapes { acc: U8 } rule add(c: U8, tr: U8, last: U8, cur: U8) { acc: x => x + c + tr + last + cur } }\n\
             test host_go {\n\
                 Host::init({ d: Door::init({ n: 5 }), c: Conn::init({ n: 3 }) }).go().drop().last.tapes.d\n\
             }\n\
             test door_hold_release {\n\
                 Door::init({ n: 1 }).hold(Conn::init({ n: 7 })).release().last.tapes.n\n\
             }\n\
             test collide_params {\n\
                 Collide::init({ acc: 1 }).add(2, 3, 4, 5).last.tapes.acc\n\
             }\n",
        )
        .expect("elaborates");
        assert_lean_matches_core_eval(&core);
    }

    #[test]
    fn non_colliding_v2_emission_is_pinned() {
        let core = crate::lang::elaborate_spec(
            "pub enum Shape { Dot, Box(U8), Pair { l: U8, r: U8 } }\n\
             pub struct P { a: U8, b: U8 }\n\
             pub transparent fn area(s: Shape) -> U8 { match s { Shape::Dot => 0, Shape::Box(n) => n, Shape::Pair { l, r } => if l < r { l } else { r } } }\n\
             pub transparent fn build(x: U8) -> P { new P { b: x + 1, a: 1 } }\n\
             pub transparent fn first(p: P) -> U8 { match p { P { a, .. } => a } }\n\
             pub machine Base {\n    tapes { n: U8, m: U8 }\n    states { Idle, Pos { x: U8, y: U8 }, Busy(U8), terminal Done }\n\
             rule step(): Idle -> Pos { x: nn + 1, y: mm / nn } { n: nn, m: mm }\n\
             rule go(): Pos { x, y } -> Busy(x) { n: _ => y }\n\
             rule fin(): Busy(k) -> Done { n: _ => build(k).a }\n}\n\
             machine Impl {\n    tapes { n: U8, m: U8 }\n    states { Idle, Pos { x: U8, y: U8 }, Busy(U8), terminal Done }\n\
             rule step(): Idle -> Pos { x: nn + 1, y: mm / nn } { n: nn, m: mm }\n\
             rule go(): Pos { x, y } -> Busy(x) { n: _ => y }\n\
             rule fin(): Busy(k) -> Done { n: _ => 1 }\n}\n\
             refinement ImplRefinesBase : Impl => Base {\n}\n",
        )
        .expect("elaborates");
        let pkg = crate::lang::backend::lean::v2::V2Package::from_core(&core, "Pin").expect("v2");
        let source: String = pkg
            .spec
            .iter()
            .map(|d| d.source.as_str())
            .chain(pkg.sems.iter().map(|s| s.source.as_str()))
            .collect();
        let lines: Vec<&str> = source.lines().collect();
        let pinned: String = lines
            .windows(2)
            .filter(|w| w[0].starts_with("def __kayo_fn_") || w[0].starts_with("def Base_v2rule_"))
            .fold(String::new(), |mut acc, w| {
                acc.push_str(w[0]);
                acc.push('\n');
                acc.push_str(w[1]);
                acc.push('\n');
                acc
            });
        assert_eq!(pinned, PINNED_V2, "{pinned}");
    }

    const PINNED_V2: &str = r"def __kayo_fn_area (s : Shape) : UInt8 :=
  (match s with | (Shape.Dot ) => (0 : UInt8) | (Shape.Box n) => n | (Shape.Pair (l := l) (r := r) ..) => (if (decide (l < r)) then l else r))
def __kayo_fn_build (x : UInt8) : KayoRes P :=
  (do let __k_sf_0 ← (KayoLift.kLift (KayoInt.kAdd x (1 : UInt8))); pure ({ b := __k_sf_0, a := (1 : UInt8) } : P))
def __kayo_fn_first (p : P) : UInt8 :=
  (match p with | { a, .. } => a)
def Base_v2rule_step_0 (__kayo_hooks : __KayoHooks) (__kayo_cfg : BaseCfg) : KayoRule (BaseCfg × Option Unit × Unit) :=
  (let n := __kayo_cfg.tapes.n; let m := __kayo_cfg.tapes.m; (match __kayo_cfg.state with | BaseState.Idle => (let nn := __kayo_cfg.tapes.n; (let mm := __kayo_cfg.tapes.m; (do let __k_nst_0 ← (do let __k_st_1 ← (KayoLift.kLift (KayoInt.kAdd nn (1 : UInt8))); let __k_st_2 ← (KayoLift.kLift (KayoInt.kDiv mm nn)); pure (BaseState.Pos __k_st_1 __k_st_2)); pure ({ tapes := __kayo_cfg.tapes, state := __k_nst_0 }, Option.none, ())))) | _ => KayoRule.propNone))
def Base_v2rule_go_1 (__kayo_hooks : __KayoHooks) (__kayo_cfg : BaseCfg) : KayoRule (BaseCfg × Option Unit × Unit) :=
  (let n := __kayo_cfg.tapes.n; let m := __kayo_cfg.tapes.m; (match __kayo_cfg.state with | BaseState.Pos __k_sv_3 __k_sv_4 => (let x := __k_sv_3; (let y := __k_sv_4; (do let __k_nst_0 ← (do let __k_st_1 ← (pure x); pure (BaseState.Busy __k_st_1)); let __k_nt_2 ← (pure y); pure ({ tapes := { __kayo_cfg.tapes with n := __k_nt_2 }, state := __k_nst_0 }, Option.none, ())))) | _ => KayoRule.propNone))
def Base_v2rule_fin_2 (__kayo_hooks : __KayoHooks) (__kayo_cfg : BaseCfg) : KayoRule (BaseCfg × Option Unit × Unit) :=
  (let n := __kayo_cfg.tapes.n; let m := __kayo_cfg.tapes.m; (match __kayo_cfg.state with | BaseState.Busy __k_cv_3 => (let k := __k_cv_3; (do let __k_nst_0 ← (pure BaseState.Done); let __k_nt_1 ← (do let __k_fb_2 ← (KayoLift.kLift (__kayo_fn_build k)); pure (__k_fb_2).a); pure ({ tapes := { __kayo_cfg.tapes with n := __k_nt_1 }, state := __k_nst_0 }, Option.none, ()))) | _ => KayoRule.propNone))
";
}
