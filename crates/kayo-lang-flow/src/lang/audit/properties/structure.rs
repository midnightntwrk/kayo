use super::{
    AuditSettings, BTreeMap, BTreeSet, CoreMachine, CoreProgram, DeterminismRequirement,
    StepComplexityRequirement,
};
use crate::lang::{
    analyze::tarjan_scc,
    core_ir::{
        BinaryMode, BuiltinOp as B, Expr, GrammarItem, LawBody, RuleDecl, WhereClause,
        for_each_child, state_pat_name,
    },
};

fn constant_cost(op: B) -> bool {
    matches!(
        op,
        B::MapEmpty
            | B::SetEmpty
            | B::ListLen
            | B::BytesEmpty
            | B::BytesFromU8
            | B::BytesLen
            | B::BytesGet
            | B::BytesGetOr
            | B::BytesFromU256Be
            | B::U256ToHex
            | B::SpanOf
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
            | B::IntSaturatingMul(_)
            | B::IntCast(_, _)
    )
}

fn dependency(e: &Expr) -> Option<String> {
    match e {
        Expr::Call { callee, .. } => Some(format!("fn {callee}")),
        Expr::Const(name, _) => Some(format!("const {name}")),
        _ => None,
    }
}

fn dependencies(e: &Expr, out: &mut BTreeSet<String>) {
    out.extend(dependency(e));
    for_each_child(e, &mut |child| dependencies(child, out));
}

#[derive(Default, Clone)]
struct Issues {
    choices: BTreeSet<String>,
    unbounded: BTreeSet<String>,
}

impl Issues {
    fn scan(&mut self, expr: &Expr, known: &BTreeMap<String, Self>) {
        match expr {
            Expr::Unconstrained(_) => {
                self.choices.insert("unconstrained<T>()".into());
            }
            Expr::ListFold { .. } => {
                self.unbounded.insert("List::fold".into());
            }
            Expr::Quantifier { .. } => {
                self.unbounded.insert("collection quantifier".into());
            }
            Expr::QualCall {
                ns,
                op,
                builtin,
                owner: None,
                ..
            } if !builtin.is_some_and(constant_cost) => {
                self.unbounded.insert(format!("{ns}::{op}"));
            }
            Expr::ListCons { .. }
            | Expr::Binary {
                mode: BinaryMode::Concat,
                ..
            } => {
                self.unbounded.insert("sequence concatenation".into());
            }
            Expr::MachineRun { .. } | Expr::MethodCall { .. } => {
                self.unbounded
                    .insert("unclassified machine operation".into());
            }
            Expr::Call { .. } | Expr::Const(..) => {
                if let Some(other) = dependency(expr).and_then(|key| known.get(&key)) {
                    self.choices.extend(other.choices.iter().cloned());
                    self.unbounded.extend(other.unbounded.iter().cloned());
                }
            }
            _ => {}
        }
        for_each_child(expr, &mut |e| self.scan(e, known));
    }
}

#[derive(Default)]
pub(super) struct Analysis(BTreeMap<String, Issues>);

impl Analysis {
    pub fn new(core: &CoreProgram, s: &AuditSettings) -> Self {
        if s.step_complexity == StepComplexityRequirement::Any
            && s.step_complexity_overrides.is_empty()
            && s.determinism == DeterminismRequirement::Any
            && s.determinism_overrides.is_empty()
            && s.totality == super::TotalityRequirement::Any
        {
            return Self::default();
        }
        let mut known = BTreeMap::new();
        let mut declarations = BTreeMap::new();
        for f in &core.fns {
            declarations.insert(
                format!("fn {}", f.name),
                f.requires
                    .iter()
                    .chain(&f.decreases)
                    .chain([&f.body])
                    .collect::<Vec<_>>(),
            );
        }
        for c in &core.consts {
            declarations.insert(format!("const {}", c.name), vec![&c.value]);
        }
        let graph = declarations
            .iter()
            .map(|(name, body)| {
                let mut deps = BTreeSet::new();
                for e in body {
                    dependencies(e, &mut deps);
                }
                deps.retain(|key| declarations.contains_key(key));
                (name.clone(), deps)
            })
            .collect::<BTreeMap<_, _>>();
        let nodes = graph.keys().cloned().collect::<Vec<_>>();
        for group in tarjan_scc(&nodes, &graph) {
            let mut issues = Issues::default();
            for name in &group {
                if group.len() > 1 || graph[name].contains(name) {
                    issues.unbounded.insert(format!("recursive {name}"));
                }
                for e in &declarations[name] {
                    issues.scan(e, &known);
                }
            }
            for name in group {
                known.insert(name, issues.clone());
            }
        }
        Self(known)
    }

    pub fn unmeasured_recursive_fns(&self, core: &CoreProgram) -> Vec<String> {
        let mut out = Vec::new();
        for f in &core.fns {
            if f.is_partial || f.decreases.is_some() {
                continue;
            }
            let key = format!("fn {}", f.name);
            let rec_marker = format!("recursive fn {}", f.name);
            if self
                .0
                .get(&key)
                .is_some_and(|issues| issues.unbounded.contains(&rec_marker))
            {
                out.push(format!("unmeasured recursive fn {}", f.name));
            }
        }
        out
    }

    pub fn global_choices(&self, core: &CoreProgram) -> Vec<String> {
        let mut failures = BTreeSet::new();
        for c in &core.consts {
            if !self.0[&format!("const {}", c.name)].choices.is_empty() {
                failures.insert(format!("unconstrained choice in const {}", c.name));
            }
        }
        for f in &core.fns {
            if !self.0[&format!("fn {}", f.name)].choices.is_empty() {
                failures.insert(format!("unconstrained choice in fn {}", f.name));
            }
        }
        let mut inspect = |kind: &str, name: &str, e: &Expr| {
            let mut issues = Issues::default();
            issues.scan(e, &self.0);
            if !issues.choices.is_empty() {
                failures.insert(format!("unconstrained choice in {kind} {name}"));
            }
        };
        for law in core
            .laws
            .iter()
            .chain(core.hooks.iter().flat_map(|h| &h.laws))
        {
            let (LawBody::Expr(e)
            | LawBody::Steps { body: e, .. }
            | LawBody::Runs { body: e, .. }
            | LawBody::ForallVal { body: e, .. }) = &law.body;
            inspect("law", &law.name, e);
        }
        for q in &core.queries {
            inspect("query", &q.name, &q.body);
        }
        for t in &core.tests {
            inspect("test", &t.name, &t.body);
            for h in &t.hook_binds {
                for e in h.args.iter().chain([&h.result]) {
                    inspect("test", &t.name, e);
                }
            }
        }
        for g in &core.grammars {
            for rule in &g.rules {
                for expr in rule
                    .guard
                    .iter()
                    .chain(rule.items.iter().flat_map(|item| match item {
                        GrammarItem::ByteRead { len_expr, .. } => {
                            len_expr.as_deref().map_or(&[][..], std::slice::from_ref)
                        }
                        GrammarItem::TypedNonTerm { args, .. } => args.as_slice(),
                        _ => &[],
                    }))
                {
                    inspect("grammar", &g.name, expr);
                }
            }
        }
        failures.into_iter().collect()
    }

    pub fn rule_issues(&self, m: &CoreMachine, choices: bool) -> Vec<String> {
        let mut failures = vec![];
        for r in &m.rules {
            let mut issues = Issues::default();
            for e in expressions(r) {
                issues.scan(e, &self.0);
            }
            for issue in if choices {
                issues.choices
            } else {
                issues.unbounded
            } {
                failures.push(format!("rule {} calls {issue}", r.name));
            }
        }
        failures
    }
}

fn expressions(r: &RuleDecl) -> impl Iterator<Item = &Expr> {
    r.diffs
        .iter()
        .filter_map(|d| d.after.as_ref())
        .chain(r.state_trans.iter().map(|t| &t.to))
        .chain(&r.ret_expr)
        .chain(r.where_clauses.iter().map(|clause| match clause {
            WhereClause::Let(_, e) | WhereClause::Requires(e) | WhereClause::Emit(e) => e,
        }))
}

fn targets<'a>(e: &'a Expr, pending: &mut Vec<&'a str>) {
    match e {
        Expr::QualCall { op, .. } => pending.push(op),
        Expr::CtorStruct { variant, .. } => pending.push(variant),
        Expr::If {
            then_br, else_br, ..
        } => {
            targets(then_br, pending);
            targets(else_br, pending);
        }
        Expr::Match { arms, .. } => {
            for (_, arm) in arms {
                targets(arm, pending);
            }
        }
        _ => {}
    }
}

pub(super) fn unreachable(m: &CoreMachine) -> Vec<String> {
    let Some(first) = m.states.first() else {
        return vec![];
    };
    let mut pending = vec![first.name.as_str()];
    let mut seen = BTreeSet::new();
    while let Some(state) = pending.pop() {
        if seen.insert(state) {
            for trans in m.rules.iter().filter_map(|r| r.state_trans.as_ref()) {
                if state_pat_name(&trans.from) == state {
                    targets(&trans.to, &mut pending);
                }
            }
        }
    }
    m.states
        .iter()
        .filter(|st| !seen.contains(st.name.as_str()))
        .map(|st| format!("unreachable state {}", st.name))
        .collect()
}
