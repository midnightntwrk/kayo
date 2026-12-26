//! Relational and progress queries over the same typed guards as rule overlap.
use super::{
    Binding, CoreMachine, CoreProgram, E, Expr, Lower, Query, RuleDecl, Scope, SmtBoolOp, TypeExpr,
    WhereClause,
};
use kayo_lang_core::lang::core_ir::state_pat_name;
use std::collections::BTreeMap;

#[doc(hidden)]
pub struct Obligation {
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
        ctx.allow_bitwise = true;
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

    fn configuration(
        &mut self,
        m: &CoreMachine,
        copy: &str,
        secrets: &[String],
    ) -> Option<super::Tapes> {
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

    fn execution(
        &mut self,
        m: &CoreMachine,
        r: &RuleDecl,
        pre: &super::Tapes,
        secrets: &[String],
    ) -> Option<Execution> {
        let mut scope = self.head(m, r, pre)?;
        let mut outputs = Vec::new();
        for clause in &r.where_clauses {
            match clause {
                WhereClause::Requires(e) => {
                    let test = self.lower_to_smt_ir(e, &scope, 0)?;
                    self.query.guards.push(test);
                }
                WhereClause::Let(pat, e) => {
                    let value = self.lower_to_smt_ir(e, &scope, 0)?;
                    self.query.guards.push(value.clone().equal(value.clone()));
                    let mut bindings = Scope::new();
                    self.pattern(pat, &Binding::Scalar(value), &mut bindings)?;
                    scope.extend(bindings);
                }
                WhereClause::Emit(e) => {
                    let value = self.observation(e, &scope, None)?;
                    self.query.guards.push(value.evaluate());
                    outputs.push(value);
                }
            }
        }
        let mut update = |expr: &Expr, ty, public| {
            let value = self.observation(expr, &scope, ty)?;
            self.query.guards.push(value.evaluate());
            if public {
                outputs.push(value);
            }
            Some(())
        };
        if let Some(st) = &r.state_trans {
            update(&st.to, None, true)?;
        }
        for d in &r.diffs {
            if let Some(e) = &d.after {
                let ty = &m.tapes.iter().find(|t| t.name == d.tape)?.ty;
                update(e, Some(ty), !secrets.contains(&d.tape))?;
            }
        }
        if let Some(e) = &r.ret_expr {
            update(e, r.ret_ty.as_ref(), true)?;
        }
        Some(Execution {
            outcome: E::Outcome(std::mem::take(&mut self.query.guards)),
            outputs,
        })
    }

    fn reached(&mut self, m: &CoreMachine, r: &RuleDecl, pre: &super::Tapes) -> Option<E> {
        let mut disabled = vec![];
        if !callable(r) {
            for earlier in m.rules.iter().take_while(|other| !std::ptr::eq(*other, r)) {
                if !callable(earlier) && state_of(earlier) == state_of(r) {
                    disabled.push(self.execution(m, earlier, pre, &[])?.disabled());
                }
            }
        }
        Some(combine(SmtBoolOp::And, disabled))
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
            Expr::Try(v, _, _) if matches!(v.as_ref(), Expr::None(_)) => Observation::Disabled,
            Expr::Unit(_) => node("()", vec![]),
            Expr::Str(text, _) => node(text, vec![]),
            Expr::If {
                cond,
                then_br,
                else_br,
                ..
            } if !matches!(
                e.ty(),
                super::Ty::Int(_) | super::Ty::Float(_) | super::Ty::Bool
            ) => Observation::Branch(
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
                let by_name: BTreeMap<&str, &Expr> =
                    fields.iter().map(|(f, x)| (f.as_str(), x)).collect();
                node(
                    variant,
                    by_name
                        .into_iter()
                        .map(|(field, x)| Some(node(field, vec![child(x)?])))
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
    Disabled,
    Scalar(E),
    Node(String, Vec<Self>),
    Branch(E, Box<Self>, Box<Self>),
}

impl Observation {
    fn evaluate(&self) -> E {
        match self {
            Self::Disabled => E::BoolLit(false),
            Self::Scalar(value) => value.clone().equal(value.clone()),
            Self::Node(_, fields) => combine(SmtBoolOp::And, fields.iter().map(Self::evaluate)),
            Self::Branch(test, yes, no) => E::Ite(
                test.clone().into(),
                yes.evaluate().into(),
                no.evaluate().into(),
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

struct Execution {
    outcome: E,
    outputs: Vec<Observation>,
}

impl Execution {
    fn disabled(&self) -> E {
        self.outcome
            .clone()
            .equal(E::IntLit("0".into(), super::W::Int))
    }
    fn fired(&self) -> E {
        self.outcome
            .clone()
            .equal(E::IntLit("1".into(), super::W::Int))
    }
}

fn callable(r: &RuleDecl) -> bool {
    r.has_input_parens || r.input.is_some()
}

fn state_of(r: &RuleDecl) -> Option<&str> {
    r.state_trans.as_ref().map(|s| state_pat_name(&s.from))
}

#[doc(hidden)]
#[must_use]
pub fn live(core: &CoreProgram, m: &CoreMachine, r: &RuleDecl) -> Option<Obligation> {
    let mut c = Lower::property(core);
    let pre = c.configuration(m, "", &[])?;
    let reached = c.reached(m, r, &pre)?;
    let fired = c.execution(m, r, &pre, &[])?.fired();
    Some(c.finish(E::Not(combine(SmtBoolOp::And, [reached, fired]).into())))
}

#[doc(hidden)]
#[must_use]
pub fn covered(
    core: &CoreProgram,
    m: &CoreMachine,
    state: Option<&str>,
) -> Option<Obligation> {
    let mut c = Lower::property(core);
    let pre = c.configuration(m, "", &[])?;
    let mut choices = vec![];
    for r in &m.rules {
        if state_of(r) != state {
            continue;
        }
        let reached = c.reached(m, r, &pre)?;
        let fired = c.execution(m, r, &pre, &[])?.fired();
        let mut success = combine(SmtBoolOp::And, [reached, fired]);
        let n = usize::from(r.input.is_some()) + r.extra_inputs.len();
        if n > 0 {
            let vars = c
                .query
                .inputs
                .split_off(c.query.inputs.len().checked_sub(n)?);
            success = E::Exists(vars, success.into());
        }
        choices.push(success);
    }
    Some(c.finish(combine(SmtBoolOp::Or, choices)))
}

#[doc(hidden)]
#[must_use]
pub fn independent(
    core: &CoreProgram,
    machine: &CoreMachine,
    rule: &RuleDecl,
    secrets: &[String],
    outputs: bool,
) -> Option<Obligation> {
    let mut c = Lower::property(core);
    let first = c.configuration(machine, "cfg1", secrets)?;
    let second = c.configuration(machine, "cfg2", secrets)?;
    let a = c.reached(machine, rule, &first)?;
    let b = c.reached(machine, rule, &second)?;
    let left = c.execution(machine, rule, &first, secrets)?;
    let right = c.execution(machine, rule, &second, secrets)?;
    c.query.guards.extend([a, b]);
    if !outputs {
        return Some(c.finish(left.outcome.equal(right.outcome)));
    }
    c.query.guards.extend([left.fired(), right.fired()]);
    if left.outputs.len() != right.outputs.len() {
        return None;
    }
    let same = left
        .outputs
        .iter()
        .zip(&right.outputs)
        .map(|(x, y)| x.equal(y));
    Some(c.finish(combine(SmtBoolOp::And, same)))
}

#[cfg(test)]
mod tests {
    use crate::{SmtCmpOp, flatten_conjuncts};
    use super::{E, independent};

    fn goal(src: &str, secrets: &[&str]) -> E {
        let core = kayo_lang_core::lang::elaborate_spec(src).expect("valid spec");
        let m = core.machines.iter().find(|m| m.name == "Leak").expect("Leak");
        let r = m.rules.iter().find(|r| r.name == "go").expect("go");
        let secrets: Vec<String> = secrets.iter().map(|s| (*s).to_owned()).collect();
        independent(&core, m, r, &secrets, true)
            .expect("lowerable obligation")
            .query
            .goal
            .expect("goal")
    }

    fn mentions_false(e: &E) -> bool {
        match e {
            E::BoolLit(false) => true,
            E::Not(x) => mentions_false(x),
            E::BoolBin(_, a, b) | E::Cmp(_, a, b) => mentions_false(a) || mentions_false(b),
            E::Ite(c, a, b) => mentions_false(c) || mentions_false(a) || mentions_false(b),
            _ => false,
        }
    }

    #[test]
    fn every_emit_is_an_observation() {
        let g = goal(
            "struct Ev { a: U8, b: U8 }
             machine Leak emits Ev {
                 tapes { s: U8, p: U8, }
                 rule go() { p: x => x, } where { emit new Ev { a: s, b: 0 }; }
             }",
            &["s"],
        );
        let mut conjuncts = Vec::new();
        flatten_conjuncts(&g, &mut conjuncts);
        let equalities = conjuncts
            .iter()
            .filter(|c| matches!(c, E::Cmp(SmtCmpOp::Eq, ..)))
            .count();
        assert_eq!(equalities, 3, "{g:?}");
    }

    #[test]
    fn struct_observations_ignore_field_order() {
        let g = goal(
            "struct P { a: U8, b: U8 }
             machine Leak emits P {
                 tapes { s: U8, }
                 rule go() { s: x => x, } where {
                     emit if x > 0 { new P { a: 1, b: 2 } } else { new P { b: 2, a: 1 } };
                 }
             }",
            &["s"],
        );
        assert!(!mentions_false(&g), "{g:?}");
    }
}
