//! Native equations for pure functions. When an expression needs more
//! type information or pattern guards, the general emitter can still give
//! it a pure signature by evaluating the body in Lean's identity monad.

use super::{
    TypeCtx, WithTypeParams,
    expr::{LeanEmitCtx, binds_lean_pattern_name, lean_str_lit},
    lean_ident, lean_type,
};
use crate::lang::core_ir::{BinOp, CoreGenericParam, Expr, FnDecl, Pat, TypeExpr};
use crate::lang::core_ir::{BuiltinOp as B, IntWidth as W};
use std::{collections::BTreeSet, fmt::Write as _};

pub(super) fn term(f: &FnDecl, t: &TypeCtx) -> Option<String> {
    let arithmetic = f
        .params
        .iter()
        .all(|p| matches!(p.ty, TypeExpr::Int | TypeExpr::Named(..)))
        && f.ret_ty == TypeExpr::Int;
    let mut direct = Direct {
        types: t,
        type_params: &f.generic_params,
        arithmetic,
    };
    direct.emit(&f.body)
}

struct Direct<'a> {
    types: &'a TypeCtx,
    type_params: &'a [CoreGenericParam],
    arithmetic: bool,
}
impl Direct<'_> {
    fn args(&mut self, xs: &[Expr], sep: &str) -> Option<String> {
        Some(
            xs.iter()
                .map(|e| self.emit(e))
                .collect::<Option<Vec<_>>>()?
                .join(sep),
        )
    }
    fn emit(&mut self, e: &Expr) -> Option<String> {
        Some(match e {
            Expr::Unit(_) => "()".into(),
            Expr::Var(n, _) => lean_ident(n),
            Expr::Const(n, _) => lean_ident(n),
            Expr::ConstParam { name, .. } => format!("(({} : Int))", lean_ident(name)),
            Expr::Int(n, ty) => super::expr::lean_int_lit(*n, ty.repr().as_ref()),
            Expr::BigInt(n, _) if self.arithmetic => format!("(({n}) : Int)"),
            Expr::Bool(b, _) => b.to_string(),
            Expr::Str(s, _) => lean_str_lit(s),
            Expr::None(_) => "Option.none".into(),
            Expr::Some(v, _) => format!("(Option.some {})", self.emit(v)?),
            Expr::Ok(v, _) => format!("(Except.ok {})", self.emit(v)?),
            Expr::Err(v, _) => format!("(Except.error {})", self.emit(v)?),
            Expr::Tuple(x, y, _) => format!("({}, {})", self.emit(x)?, self.emit(y)?),
            Expr::List(xs, _) => format!("[{}]", self.args(xs, ", ")?),
            Expr::ListCons { head, tail, .. } => {
                format!("({} :: {})", self.emit(head)?, self.emit(tail)?)
            }
            Expr::Call {
                callee,
                target,
                args,
                ..
            } if matches!(
                target,
                crate::lang::core_ir::CalleeTarget::Fn(_)
                    | crate::lang::core_ir::CalleeTarget::Mapping { .. }
            ) && self.types.pure.contains(callee) =>
            {
                format!("(__kayo_fn_{callee} {})", self.args(args, " ")?)
            }
            Expr::QualCall {
                ns,
                op,
                builtin,
                args,
                ..
            } => self.qual_call(ns, op, *builtin, args.as_deref())?,
            Expr::If {
                cond,
                then_br,
                else_br,
                ..
            } => format!(
                "(if {} then {} else {})",
                self.emit(cond)?,
                self.emit(then_br)?,
                self.emit(else_br)?
            ),
            Expr::Let {
                pat: Pat::Bind(n),
                ty,
                value,
                body,
                ..
            } => {
                if super::expr::captures(n, body) {
                    return None;
                }
                let ann = ty.as_ref().map_or_else(
                    || {
                        if self.arithmetic && matches!(value.as_ref(), Expr::Int(..)) {
                            " : Int".to_owned()
                        } else {
                            String::new()
                        }
                    },
                    |t| {
                        let scope = WithTypeParams {
                            scope: self.types,
                            params: self.type_params,
                        };
                        format!(" : {}", lean_type(&scope, t))
                    },
                );
                format!(
                    "(let {}{ann} := {}; {})",
                    lean_ident(n),
                    self.emit(value)?,
                    self.emit(body)?
                )
            }
            Expr::Match {
                scrutinee, arms, ..
            } => {
                if arms.iter().any(|(p, _)| binds_lean_pattern_name(p)) {
                    return None;
                }
                let mut text = format!("(match {} with", self.emit(scrutinee)?);
                for (p, a) in arms {
                    let pat = LeanEmitCtx::native_pat(self.types, p, &mut BTreeSet::new())?;
                    let _ = write!(text, " | {pat} => {}", self.emit(a)?);
                }
                text.push(')');
                text
            }
            Expr::Binary { op, lhs, rhs, .. } => self.binary(*op, lhs, rhs)?,
            _ => return None,
        })
    }

    fn qual_call(
        &mut self,
        ns: &str,
        op: &str,
        builtin: Option<B>,
        args: Option<&[Expr]>,
    ) -> Option<String> {
        if self.arithmetic
            && matches!(
                builtin,
                Some(B::IntTruncDiv(W::Int) | B::IntTruncRem(W::Int))
            )
            && let Some([l, r]) = args
        {
            let helper = if builtin == Some(B::IntTruncDiv(W::Int)) {
                "Int.tdiv"
            } else {
                "Int.tmod"
            };
            return Some(format!(
                "({helper} ({} : Int) {})",
                self.emit(l)?,
                self.emit(r)?
            ));
        }
        if builtin == Some(B::ListConcat)
            && let Some([l, r]) = args
        {
            return Some(
                if let Expr::List(xs, _) = l
                    && xs.len() == 1
                {
                    format!("({} :: {})", self.emit(&xs[0])?, self.emit(r)?)
                } else {
                    format!("({} ++ {})", self.emit(l)?, self.emit(r)?)
                },
            );
        }
        if self
            .types
            .enum_tuples
            .contains_key(&(ns.to_owned(), op.to_owned()))
        {
            let args = self.args(args.unwrap_or_default(), " ")?;
            return Some(format!("({ns}.{op} {args})"));
        }
        None
    }

    fn binary(&mut self, op: BinOp, lhs: &Expr, rhs: &Expr) -> Option<String> {
        let l = self.emit(lhs)?;
        let r = self.emit(rhs)?;
        Some(match op {
            BinOp::Add if self.arithmetic => format!("(({l} : Int) + {r})"),
            BinOp::Sub if self.arithmetic => format!("(({l} : Int) - {r})"),
            BinOp::Mul if self.arithmetic => format!("(({l} : Int) * {r})"),
            BinOp::Div if self.arithmetic => format!("(({l} : Int) / {r})"),
            BinOp::Rem if self.arithmetic => format!("(({l} : Int) % {r})"),
            BinOp::Eq => format!("({l} == {r})"),
            BinOp::Ne => format!("({l} != {r})"),
            BinOp::Lt => format!("(decide ({l} < {r}))"),
            BinOp::Gt => format!("(decide ({l} > {r}))"),
            BinOp::Le => format!("(decide ({l} ≤ {r}))"),
            BinOp::Ge => format!("(decide ({l} ≥ {r}))"),
            _ => return None,
        })
    }
}
