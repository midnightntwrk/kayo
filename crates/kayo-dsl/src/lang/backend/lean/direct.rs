//! Native equations for pure functions. When an expression needs more
//! type information or pattern guards, the general emitter can still give
//! it a pure signature by evaluating the body in Lean's identity monad.

use super::{
    TypeCtx,
    expr::{LeanEmitCtx, lean_str_lit},
    lean_ident, lean_type,
};
use crate::lang::ast::{BinOp, Expr, FnDecl, Pat, TypeExpr};
use std::{collections::BTreeSet, fmt::Write as _};

pub(super) fn term(f: &FnDecl, t: &TypeCtx) -> Option<String> {
    let arithmetic = f
        .params
        .iter()
        .all(|p| matches!(p.ty, TypeExpr::Int | TypeExpr::Named(..)))
        && f.ret_ty == TypeExpr::Int;
    let mut direct = Direct {
        types: t,
        arithmetic,
    };
    direct.emit(&f.body)
}

struct Direct<'a> {
    types: &'a TypeCtx,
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
            Expr::Int(n, _) => n.to_string(),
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
            Expr::Call { callee, args, .. } if self.types.pure.contains(callee) => {
                format!("(__kayo_fn_{callee} {})", self.args(args, " ")?)
            }
            Expr::QualCall {
                ns,
                op,
                args: Some(args),
                ..
            } if ns == "List" && op == "concat" => {
                let [l, r] = args.as_slice() else { return None };
                if let Expr::List(xs, _) = l
                    && xs.len() == 1
                {
                    format!("({} :: {})", self.emit(&xs[0])?, self.emit(r)?)
                } else {
                    format!("({} ++ {})", self.emit(l)?, self.emit(r)?)
                }
            }
            Expr::QualCall { ns, op, args, .. }
                if self
                    .types
                    .enum_tuples
                    .contains_key(&(ns.clone(), op.clone())) =>
            {
                let args = self.args(args.as_deref().unwrap_or_default(), " ")?;
                format!("({ns}.{op} {args})")
            }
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
                pat: Pat::Var(n, _),
                ty,
                value,
                body,
                ..
            } => {
                let ann = ty.as_ref().map_or_else(
                    || {
                        if self.arithmetic && matches!(value.as_ref(), Expr::Int(..)) {
                            " : Int".to_owned()
                        } else {
                            String::new()
                        }
                    },
                    |t| format!(" : {}", lean_type(t)),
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

    fn binary(&mut self, op: BinOp, lhs: &Expr, rhs: &Expr) -> Option<String> {
        let l = self.emit(lhs)?;
        let r = self.emit(rhs)?;
        Some(match op {
            BinOp::Add if self.arithmetic => format!("(({l} : Int) + {r})"),
            BinOp::Sub if self.arithmetic => format!("(({l} : Int) - {r})"),
            BinOp::Mul if self.arithmetic => format!("(({l} : Int) * {r})"),
            BinOp::Rem => format!("(KayoInt.kRem {l} {r})"),
            BinOp::Div => format!("(KayoInt.kDiv {l} {r})"),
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
