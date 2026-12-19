//! Relational and progress queries over the same typed guards as rule overlap.
use super::{
    Binding, CoreMachine, CoreProgram, E, Expr, Lower, Query, RuleDecl, Scope, SmtBoolOp, TypeExpr,
    WhereClause,
};
use crate::lang::core_ir::state_pat_name;
use std::collections::BTreeMap;

pub(crate) struct Obligation {
    pub query: Query,
    pub inputs: BTreeMap<String, String>,
}

fn combine(op: SmtBoolOp, terms: impl IntoIterator<Item = E>) -> E {
    terms
        .into_iter()
        .reduce(|one, two| E::BoolBin(op, one.into(), two.into()))
        .unwrap_or(E::BoolLit(op == SmtBoolOp::And))
}

impl<'a> Lower<'a> {
    fn property(core: &'a CoreProgram) -> Self {
        let mut ctx = Self::new(core);
        ctx.shared = Some(BTreeMap::new());
        ctx
    }

    pub(super) fn shared_input(&mut self, key: String, ty: &TypeExpr) -> Option<E> {
        if let Some(e) = self.shared.as_ref().and_then(|m| m.get(&key)) {
            return Some(e.clone());
        }
        let v = self.input(ty)?;
        if let Some(m) = &mut self.shared {
            m.insert(key, v.clone());
        }
        Some(v)
    }

    fn configuration(&mut self, m: &CoreMachine, copy: &str, secrets: &[String]) -> Option<Scope> {
        m.tapes
            .iter()
            .map(|t| {
                let key = if secrets.contains(&t.name) {
                    format!("{copy}.{}", t.name)
                } else {
                    t.name.clone()
                };
                Some((
                    t.name.clone(),
                    Binding::Scalar(self.shared_input(key, &t.ty)?),
                ))
            })
            .collect()
    }

    fn enabled(&mut self, m: &CoreMachine, r: &RuleDecl, pre: &Scope) -> Option<(E, Scope)> {
        let scope = self.guards(m, r, pre)?;
        let guards = std::mem::take(&mut self.query.guards);
        Some((E::Enabled(combine(SmtBoolOp::And, guards).into()), scope))
    }

    fn finish(mut self, goal: E) -> Obligation {
        self.query.goal = Some(goal);
        let labels = self
            .shared
            .into_iter()
            .flatten()
            .filter_map(|(name, e)| {
                let var = match &e {
                    E::Cmp(_, lhs, _) => lhs.as_ref(),
                    v => v,
                };
                if let E::Var(id, _) = var {
                    Some((name, format!("v{}", id.0)))
                } else {
                    None
                }
            })
            .collect();
        Obligation {
            query: self.query,
            inputs: labels,
        }
    }

    fn observation(
        &mut self,
        e: &Expr,
        scope: &Scope,
        ty: Option<&TypeExpr>,
    ) -> Option<Observation> {
        let mut child = |x: &Expr| self.observation(x, scope, None);
        let node = |name: &str, children| Observation::Node(name.into(), children);
        Some(match e {
            Expr::Unit(_) => node("()", vec![]),
            Expr::Str(text, _) => node(text, vec![]),
            Expr::If {
                cond,
                then_br,
                else_br,
                ..
            } if !matches!(e.ty(), super::Ty::Int(_) | super::Ty::Bool) => Observation::Branch(
                self.lower_to_smt_ir(cond, scope, 0)?,
                Box::new(self.observation(then_br, scope, ty)?),
                Box::new(self.observation(else_br, scope, ty)?),
            ),
            Expr::QualCall {
                owner: Some(_),
                op,
                args,
                ..
            } => node(op, args.iter().flatten().map(child).collect::<Option<_>>()?),
            Expr::CtorStruct {
                variant, fields, ..
            }
            | Expr::StructLit {
                name: variant,
                base: None,
                fields,
                ..
            } => {
                let mut ordered: Vec<_> = fields.iter().collect();
                ordered.sort_by_key(|(key, _)| key);
                node(
                    variant,
                    ordered
                        .into_iter()
                        .map(|(_, x)| child(x))
                        .collect::<Option<_>>()?,
                )
            }
            Expr::Tuple(x, y, _) => node("pair", vec![child(x)?, child(y)?]),
            _ => {
                let v = self.lower_to_smt_ir(e, scope, 0)?;
                Observation::Scalar(if let Some(t) = ty { v.coerce(t)? } else { v })
            }
        })
    }
}

enum Observation {
    Scalar(E),
    Node(String, Vec<Self>),
    Branch(E, Box<Self>, Box<Self>),
}

impl Observation {
    fn defined(&self) -> E {
        match self {
            Self::Scalar(value) => E::Enabled(value.clone().equal(value.clone()).into()),
            Self::Node(_, fields) => combine(SmtBoolOp::And, fields.iter().map(Self::defined)),
            Self::Branch(test, yes, no) => E::Enabled(
                E::Ite(
                    test.clone().into(),
                    yes.defined().into(),
                    no.defined().into(),
                )
                .into(),
            ),
        }
    }

    fn equal(&self, other: &Self) -> E {
        match (self, other) {
            (Self::Branch(test, yes, no), rhs) | (rhs, Self::Branch(test, yes, no)) => E::Ite(
                test.clone().into(),
                yes.equal(rhs).into(),
                no.equal(rhs).into(),
            ),
            (Self::Node(a, xs), Self::Node(b, ys)) if a == b && xs.len() == ys.len() => {
                combine(SmtBoolOp::And, xs.iter().zip(ys).map(|(x, y)| x.equal(y)))
            }
            (Self::Scalar(x), Self::Scalar(y)) => x.clone().equal(y.clone()),
            _ => E::BoolLit(false),
        }
    }
}

pub(crate) fn live(core: &CoreProgram, m: &CoreMachine, r: &RuleDecl) -> Option<Obligation> {
    let mut c = Lower::property(core);
    let pre = c.configuration(m, "", &[])?;
    let (enabled, _) = c.enabled(m, r, &pre)?;
    Some(c.finish(E::Not(enabled.into())))
}

pub(crate) fn covered(
    core: &CoreProgram,
    m: &CoreMachine,
    state: Option<&str>,
) -> Option<Obligation> {
    let mut c = Lower::property(core);
    let pre = c.configuration(m, "", &[])?;
    let mut choices = vec![];
    for r in &m.rules {
        if r.state_trans.as_ref().map(|s| state_pat_name(&s.from)) != state {
            continue;
        }
        let (mut enabled, _) = c.enabled(m, r, &pre)?;
        let n = usize::from(r.input.is_some()) + r.extra_inputs.len();
        if n > 0 {
            let vars = c
                .query
                .inputs
                .split_off(c.query.inputs.len().checked_sub(n)?);
            enabled = E::Exists(vars, enabled.into());
        }
        choices.push(enabled);
    }
    Some(c.finish(combine(SmtBoolOp::Or, choices)))
}

pub(crate) fn independent(
    core: &CoreProgram,
    machine: &CoreMachine,
    rule: &RuleDecl,
    secrets: &[String],
    outputs: bool,
) -> Option<Obligation> {
    let mut c = Lower::property(core);
    let first = c.configuration(machine, "cfg1", secrets)?;
    let second = c.configuration(machine, "cfg2", secrets)?;
    let (left, one) = c.enabled(machine, rule, &first)?;
    let (right, two) = c.enabled(machine, rule, &second)?;
    if !outputs {
        return Some(c.finish(left.equal(right)));
    }
    let mut same = vec![];
    let mut success = vec![];
    let mut observe = |expr: &Expr, ty: Option<&TypeExpr>, public: bool| {
        let x = c.observation(expr, &one, ty)?;
        let y = c.observation(expr, &two, ty)?;
        success.push((x.defined(), y.defined()));
        if public {
            same.push(x.equal(&y));
        }
        Some(())
    };
    for d in &rule.diffs {
        if let Some(e) = &d.after {
            let ty = &machine.tapes.iter().find(|t| t.name == d.tape)?.ty;
            observe(e, Some(ty), !secrets.contains(&d.tape))?;
        }
    }
    for clause in &rule.where_clauses {
        if let WhereClause::Emit(e) = clause {
            observe(e, None, true)?;
        }
    }
    if let Some(e) = &rule.ret_expr {
        observe(e, rule.ret_ty.as_ref(), true)?;
    }
    if let Some(st) = &rule.state_trans {
        observe(&st.to, None, true)?;
    }
    c.query.guards.extend([left, right]);
    let (x, y): (Vec<_>, Vec<_>) = success.into_iter().unzip();
    let (x, y) = (combine(SmtBoolOp::And, x), combine(SmtBoolOp::And, y));
    let visible = E::BoolBin(
        SmtBoolOp::Implies,
        x.clone().into(),
        combine(SmtBoolOp::And, same).into(),
    );
    Some(c.finish(combine(SmtBoolOp::And, [x.equal(y), visible])))
}
