#![forbid(unsafe_code)]
#![expect(
    clippy::many_single_char_names,
    clippy::too_many_lines,
    reason = "machine lowering mirrors core_eval step-by-step; bindings mirror the emitted DSL variables"
)]
//! Machine lowering: rule evaluators, ordered rule selection, run loops with `handle` arms,
//! trace method calls, and the `KAYO-MACHINE` rewrite module.
//!
//! A configuration is a sorted tape chain plus a state value. Rule evaluators return
//! `StepOk(tapes, state, event)`, `StepStuck()`, or `Abr(..)`. Rule left-hand sides use the full
//! declared tape chain, so a run whose tapes were only partially initialised stays an unreduced
//! residual instead of being reported as stuck.

use super::kdsl::{EqnAttr, KSort, SymKind, Term, Unit};
use super::lower::{Alt, Arm, Cx, Lowerer, esc, lit_str, uv, wl};
use super::prelude::rf;
use kayo_lang_core::lang::core_ir::CoreMachine;
use kayo_lang_core::lang::core_ir::{
    Expr, HandleArm, HookBind, Pat, RuleDecl, StatePat, TypeExpr, WhereClause,
};

use std::collections::{BTreeMap, BTreeSet};

const EV: &str = "#ev";
const TC: &str = "#tc";
const SC: &str = "#sc";

fn state_pat(m: &str, sp: &StatePat) -> Pat {
    match sp {
        StatePat::Unit(s) => Pat::Ctor {
            enum_name: m.to_owned(),
            variant: s.clone(),
            args: Vec::new(),
            owner: kayo_lang_core::lang::core_ir::CtorOwner::MachineState,
        },
        StatePat::Tuple(s, ps) => Pat::Ctor {
            enum_name: m.to_owned(),
            variant: s.clone(),
            args: ps.clone(),
            owner: kayo_lang_core::lang::core_ir::CtorOwner::MachineState,
        },
        StatePat::Struct(s, fps) => Pat::CtorStruct {
            enum_name: m.to_owned(),
            variant: s.clone(),
            fields: fps.clone(),
            owner: kayo_lang_core::lang::core_ir::CtorOwner::MachineState,
        },
    }
}

/// Sorted, de-duplicated tape declarations of `m`.
fn tapes(m: &CoreMachine) -> Vec<(String, TypeExpr)> {
    let mut t: BTreeMap<String, TypeExpr> = BTreeMap::new();
    for tp in &m.tapes {
        t.entry(tp.name.clone()).or_insert_with(|| tp.ty.clone());
    }
    t.into_iter().collect()
}

fn chain(entries: &[(String, String)]) -> String {
    let mut out = "FNil()".to_owned();
    for (k, v) in entries.iter().rev() {
        out = format!("FCons({}, {v}, {out})", lit_str(k));
    }
    out
}

fn is_input(r: &RuleDecl) -> bool {
    r.has_input_parens || r.input.is_some()
}

fn input_params(r: &RuleDecl) -> Vec<(String, TypeExpr)> {
    let mut v = Vec::new();
    if let Some((n, t)) = &r.input {
        v.push((n.clone(), t.clone()));
    }
    v.extend(r.extra_inputs.iter().cloned());
    v
}

impl Lowerer<'_> {
    fn msym(kind: &str, m: &str) -> String {
        format!("{kind}'{}", esc(m))
    }

    fn rule_sym(m: &str, idx: usize) -> String {
        format!("R'{}'{idx}", esc(m))
    }

    fn pick_sym(m: &str, idx: usize) -> String {
        format!("Pk'{}'{idx}", esc(m))
    }

    /// Indices of the automatic (non-input) rules of `m`, in declaration order.
    fn auto_rules(m: &CoreMachine) -> Vec<usize> {
        m.rules
            .iter()
            .enumerate()
            .filter(|(_, rule)| !is_input(rule))
            .map(|(i, _)| i)
            .collect()
    }

    /// Ordered rule selection over `order`: `Pk'm'i(R'm'i(..), ..)` evaluates only rule `i`, and
    /// the `Pk'm'i` continuation evaluates the next rule only when rule `i` is `StepStuck()`.
    fn pick_from(m: &str, order: &[usize], t: &str, s: &str, h: &str, d: &str) -> String {
        match order {
            [] => "StepStuck()".to_owned(),
            [only] => format!("{}({t}, {s}, {h}, {d})", Self::rule_sym(m, *only)),
            [first, ..] => format!(
                "{}({}({t}, {s}, {h}, {d}), {t}, {s}, {h}, {d})",
                Self::pick_sym(m, *first),
                Self::rule_sym(m, *first)
            ),
        }
    }

    fn pick_call(m: &CoreMachine, t: &str, s: &str, h: &str, d: &str) -> String {
        Self::pick_from(&m.name, &Self::auto_rules(m), t, s, h, d)
    }

    /// Declare the `Pk'm'i` continuations used by [`Self::pick_call`].
    fn lower_pick_chain(&mut self, m: &CoreMachine) {
        let order = Self::auto_rules(m);
        for (k, &i) in order.iter().enumerate() {
            if k + 1 >= order.len() {
                break;
            }
            let pk = Self::pick_sym(&m.name, i);
            self.sym(
                &pk,
                &[KSort::Val, KSort::Val, KSort::Val, KSort::Val, KSort::Int],
            );
        }
        for (k, &i) in order.iter().enumerate() {
            let rest = &order[k + 1..];
            if rest.is_empty() {
                break;
            }
            let pk = Self::pick_sym(&m.name, i);
            self.eq(&format!(
                "{pk}(StepOk(t2, s2, e2), t, s, h, d) => StepOk(t2, s2, e2) @20"
            ));
            self.eq(&format!("{pk}(Abr(x), t, s, h, d) => Abr(x) @20"));
            let next = Self::pick_from(&m.name, rest, "t", "s", "h", "d");
            self.eq(&format!("{pk}(StepStuck(), t, s, h, d) => {next} @20"));
        }
    }

    /// Lower every machine (rule evaluators, pick, plain loops).
    pub fn lower_machines(&mut self) {
        let machines = self.core.machines.clone();
        for m in &machines {
            self.lower_machine(m);
        }
    }

    fn lower_machine(&mut self, m: &CoreMachine) {
        self.begin_declaration();
        for (i, r) in m.rules.iter().enumerate() {
            let sym = Self::rule_sym(&m.name, i);
            let inputs = if is_input(r) {
                input_params(r)
            } else {
                Vec::new()
            };
            self.lower_rule(m, r, &sym, &inputs);
        }
        self.lower_pick_chain(m);
        self.gen_loop(m, None, false, "Run", &[]);
        self.gen_loop(m, None, true, "RunL", &[]);
    }

    fn loop_name(m: &str, tag: &str) -> String {
        format!("{tag}'{}", esc(m))
    }

    /// Loop-variable suffix `, hc0, .., hc{n-1}` carrying `n` lifted `handle` captures.
    fn cap_vars(n: usize) -> String {
        (0..n)
            .map(|i| format!(", hc{i}"))
            .collect::<Vec<_>>()
            .concat()
    }

    /// Emit a run loop; returns the loop symbol name. `tag` distinguishes per-site loops, and
    /// `caps` are the run-site names captured by `arms`, threaded as trailing loop arguments.
    fn gen_loop(
        &mut self,
        m: &CoreMachine,
        arms: Option<&[HandleArm]>,
        last: bool,
        tag: &str,
        caps: &[String],
    ) -> String {
        let lp = Self::loop_name(&m.name, tag);
        let k = format!("{lp}'K");
        let ml = lit_str(&m.name);
        let cv = Self::cap_vars(caps.len());
        let mut lp_sig = vec![KSort::Val, KSort::Val, KSort::Val, KSort::Val, KSort::Int];
        lp_sig.extend(vec![KSort::Val; caps.len()]);
        self.sym(&lp, &lp_sig);
        let mut k_sig = vec![KSort::Val];
        k_sig.extend(lp_sig);
        self.sym(&k, &k_sig);
        let pick = Self::pick_call(m, "t", "s", "h", "d");
        self.eq(&format!(
            "{lp}(t, s, acc, h, d{cv}) => {k}({pick}, t, s, acc, h, d{cv}) @20"
        ));
        self.eq(&format!("{k}(Abr(x), t, s, acc, h, d{cv}) => Abr(x) @10"));
        let next = if last {
            format!("{lp}(t2, s2, e2, h, d{cv})")
        } else {
            format!("{lp}(t2, s2, LCons(VStep({ml}, t2, s2, e2), acc), h, d{cv})")
        };
        self.eq(&format!(
            "{k}(StepOk(t2, s2, e2), t, s, acc, h, d{cv}) => {next} @20"
        ));
        let done = if last {
            format!("VStep({ml}, t, s, acc)")
        } else {
            "VList(LRev(acc, LNil()))".to_owned()
        };
        let stuck = match arms {
            Some(a) if !a.is_empty() => self.handle_arms(m, a, &lp, last, caps),
            _ => done,
        };
        self.eq(&format!(
            "{k}(StepStuck(), t, s, acc, h, d{cv}) => {stuck} @20"
        ));
        lp
    }

    /// Handle-arm dispatcher on stuck; returns the call term over loop variables
    /// `t, s, acc, h, d, hc0..`, where `hc{i}` carries the run-site value of `caps[i]`.
    fn handle_arms(
        &mut self,
        m: &CoreMachine,
        arms: &[HandleArm],
        lp: &str,
        last: bool,
        caps: &[String],
    ) -> String {
        let ml = lit_str(&m.name);
        let held: Vec<String> = (0..caps.len()).map(|i| format!("#hc{i}")).collect();
        let mut reserved = vec!["#t".to_owned(), "#s".to_owned(), "#acc".to_owned()];
        reserved.extend(held.iter().cloned());
        let cx = Cx {
            scope: reserved.clone(),
            ..Cx::new(2)
        };
        let cv = Self::cap_vars(caps.len());
        let held_args = held
            .iter()
            .map(|c| format!(", {}", uv(c)))
            .collect::<Vec<_>>()
            .concat();
        let n = self.fresh();
        let mut out = Vec::new();
        for (i, arm) in arms.iter().enumerate() {
            let sp = state_pat(&m.name, &arm.state_pat);
            let alts = self.pats(&[&sp], &BTreeSet::new());
            let names = Self::alt_names(&alts);
            let acx = Cx {
                scope: names.clone(),
                ..Cx::new(2)
            }
            .with(caps);
            let lifted: BTreeMap<String, String> = caps
                .iter()
                .zip(&held)
                .filter(|(c, _)| !names.contains(*c))
                .map(|(c, h)| (uv(c), uv(h)))
                .collect();
            let arg = super::lower::subst(&self.ex(&arm.arg, &acx), &lifted);
            let ha = format!("HA'{n}'{i}");
            let mut ha_sig = vec![
                KSort::Val,
                KSort::Val,
                KSort::Val,
                KSort::Val,
                KSort::Val,
                KSort::Int,
            ];
            ha_sig.extend(vec![KSort::Val; caps.len()]);
            self.sym(&ha, &ha_sig);
            self.eq(&format!(
                "{ha}(Abr(Refused(c)), t, s, acc, h, d{cv}) => Abr(Refused(c)) @10"
            ));
            self.eq(&format!(
                "{ha}(Abr(x), t, s, acc, h, d{cv}) => {} @11",
                rf("handle-arg-eval-error")
            ));
            let inv = self.invoke_by_name(m, &arm.rule_name, &["v".to_owned()], "t", "s", "h", "d");
            let hi = format!("HI'{n}'{i}");
            let mut handle_invoke_sig = vec![KSort::Val, KSort::Val, KSort::Val, KSort::Int];
            handle_invoke_sig.extend(vec![KSort::Val; caps.len()]);
            self.sym(&hi, &handle_invoke_sig);
            self.eq(&format!(
                "{ha}(v, t, s, acc, h, d{cv}) => {hi}({inv}, acc, h, d{cv}) @20"
            ));
            self.eq(&format!("{hi}(Abr(x), acc, h, d{cv}) => Abr(x) @10"));
            let next = if last {
                format!("{lp}(t2, s2, e2, h, d{cv})")
            } else {
                format!("{lp}(t2, s2, LCons(VStep({ml}, t2, s2, e2), acc), h, d{cv})")
            };
            self.eq(&format!(
                "{hi}(StepOk(t2, s2, e2), acc, h, d{cv}) => {next} @20"
            ));
            let body = format!(
                "{ha}({arg}, {}, {}, {}, h, d{held_args})",
                uv("#t"),
                uv("#s"),
                uv("#acc")
            );
            out.push(Arm { alts, body, names });
        }
        let done = if last {
            format!("VStep({ml}, {}, {}, {})", uv("#t"), uv("#s"), uv("#acc"))
        } else {
            format!("VList(LRev({}, LNil()))", uv("#acc"))
        };
        let call = self.dispatch(
            "Hd",
            &[KSort::Val],
            &["s".to_owned()],
            &out,
            &|_| done.clone(),
            &reserved,
            &cx,
            &[],
            None,
        );
        let mut map = BTreeMap::new();
        map.insert(uv("#t"), "t".to_owned());
        map.insert(uv("#s"), "s".to_owned());
        map.insert(uv("#acc"), "acc".to_owned());
        for (i, h) in held.iter().enumerate() {
            map.insert(uv(h), format!("hc{i}"));
        }
        super::lower::subst(&call, &map)
    }

    /// Invoke input rule `name` of `m` with already-evaluated `args`; returns a step-flow term
    /// where a disabled rule becomes the `input-rule-not-enabled` refusal.
    #[expect(
        clippy::too_many_arguments,
        reason = "rule call threads tapes, state, args, hooks and depth"
    )]
    fn invoke_by_name(
        &mut self,
        m: &CoreMachine,
        name: &str,
        args: &[String],
        t: &str,
        s: &str,
        h: &str,
        d: &str,
    ) -> String {
        let Some((idx, rule)) = m
            .rules
            .iter()
            .enumerate()
            .find(|(_, r)| r.name == name && is_input(r))
        else {
            return rf("unknown-input-rule");
        };
        let params = input_params(rule);
        if params.len() != args.len() {
            return rf("input-rule-arity-mismatch");
        }
        let coerced: Vec<String> = params
            .iter()
            .zip(args)
            .map(|((_, ty), a)| self.co(ty, a))
            .collect();
        let mut parts = vec![t.to_owned(), s.to_owned()];
        parts.extend(coerced);
        parts.push(h.to_owned());
        parts.push(d.to_owned());
        format!(
            "InvK({}({}))",
            Self::rule_sym(&m.name, idx),
            parts.join(", ")
        )
    }

    /// Rule evaluator `sym(T, S, inputs.., h, d)`.
    fn lower_rule(
        &mut self,
        m: &CoreMachine,
        r: &RuleDecl,
        sym: &str,
        inputs: &[(String, TypeExpr)],
    ) {
        let tps = tapes(m);
        let input_names: Vec<String> = inputs.iter().map(|(n, _)| n.clone()).collect();
        let mut diff_tapes: Vec<&str> = Vec::new();
        for dff in &r.diffs {
            if diff_tapes.contains(&dff.tape.as_str()) || !tps.iter().any(|(n, _)| *n == dff.tape) {
                self.fail(format!(
                    "invalid tape diff {} in {}::{}",
                    dff.tape, m.name, r.name
                ));
                return;
            }
            diff_tapes.push(&dff.tape);
        }
        let sp = match &r.state_trans {
            Some(st) => state_pat(&m.name, &st.from),
            None => Pat::Wild,
        };
        let ps: Vec<_> = r.diffs.iter().map(|diff| &diff.pat).collect();
        let states = self.pats(&[&sp], &BTreeSet::new());
        let tapes = self.pats(&ps, &BTreeSet::new());
        let mut alts = Vec::new();
        for tape in tapes {
            for state in &states {
                let mut state = state.clone();
                state.lhs.extend(tape.lhs.clone());
                state.vars.extend(tape.vars.clone());
                state.eqs.extend(tape.eqs.clone());
                state.guards.extend(tape.guards.clone());
                let mut bindings = tape.binds.clone();
                bindings.append(&mut state.binds);
                state.binds = bindings;
                alts.push(state);
            }
        }
        let mut arms = Vec::new();
        for alt in alts {
            let mut entries = Vec::new();
            let mut map: BTreeMap<String, String> = BTreeMap::new();
            let mut vars = alt.vars.clone();
            let mut scope: Vec<String> = Vec::new();
            for (tn, _) in &tps {
                let term = if let Some(j) = r.diffs.iter().position(|d| d.tape == *tn) {
                    let t = alt.lhs[1 + j].clone();
                    if !input_names.contains(tn) {
                        map.insert(uv(tn), t.clone());
                        scope.push(tn.clone());
                    }
                    t
                } else if input_names.contains(tn) {
                    let v = format!("tv{}", self.fresh());
                    vars.push((v.clone(), KSort::Val));
                    v
                } else {
                    vars.push((uv(tn), KSort::Val));
                    scope.push(tn.clone());
                    uv(tn)
                };
                entries.push((tn.clone(), term));
            }
            for n in &input_names {
                vars.push((uv(n), KSort::Val));
                if !scope.contains(n) {
                    scope.push(n.clone());
                }
            }
            for (k, t) in &alt.binds {
                if input_names.contains(k) {
                    continue;
                }
                if *t != uv(k) {
                    map.insert(uv(k), t.clone());
                }
                if !scope.contains(k) {
                    scope.push(k.clone());
                }
            }
            let chain_t = chain(&entries);
            let state_t = alt.lhs[0].clone();
            map.insert(uv(TC), chain_t.clone());
            map.insert(uv(SC), state_t.clone());
            map.insert(uv(EV), "VNone()".to_owned());
            let mut full_scope = scope.clone();
            full_scope.extend([EV.to_owned(), TC.to_owned(), SC.to_owned()]);
            let rcx = Cx {
                scope: full_scope,
                ..Cx::new(1)
            };
            let body = self.where_chain(m, r, 0, &rcx);
            let body = super::lower::subst(&body, &map);
            let eqs: Vec<(String, String)> = alt
                .eqs
                .iter()
                .map(|(a, b)| (super::lower::subst(a, &map), super::lower::subst(b, &map)))
                .collect();
            let mut lhs = vec![chain_t, state_t];
            lhs.extend(input_names.iter().map(|n| uv(n)));
            arms.push(Arm {
                alts: vec![Alt {
                    lhs,
                    guards: alt.guards.clone(),
                    binds: Vec::new(),
                    eqs,
                    vars,
                }],
                body,
                names: Vec::new(),
            });
        }
        let full: Vec<(String, String)> = tps
            .iter()
            .enumerate()
            .map(|(i, (n, _))| (n.clone(), format!("o{i}")))
            .collect();
        let shape = chain(&full);
        let mut sorts = vec![KSort::Val, KSort::Val];
        sorts.extend(vec![KSort::Val; inputs.len()]);
        let mut scrut = vec!["t".to_owned(), "s".to_owned()];
        scrut.extend((0..inputs.len()).map(|i| format!("i{i}")));
        self.force_name = Some(sym.to_owned());
        let _ = self.dispatch(
            "Ru",
            &sorts,
            &scrut,
            &arms,
            &|_| "StepStuck()".to_owned(),
            &[],
            &Cx::new(1),
            &[],
            Some(&shape),
        );
    }

    /// Where clauses from index `i`, then the target state, `after` updates, and `ret_expr`.
    fn where_chain(&mut self, m: &CoreMachine, r: &RuleDecl, i: usize, cx: &Cx) -> String {
        if i == r.where_clauses.len() {
            return self.rule_finish(m, r, cx);
        }
        let caps = cx.scope.clone();
        let tail = Self::tail_vars(&caps, cx);
        let mut sig = vec![KSort::Val];
        sig.extend(Self::tail_sorts(&caps, cx));
        match &r.where_clauses[i] {
            WhereClause::Requires(c) => {
                let v = self.ex(c, cx);
                let rest = self.where_chain(m, r, i + 1, cx);
                let k = format!("Wr'{}", self.fresh());
                self.sym(&k, &sig);
                self.eq(&format!("{k}(Abr(PropNone()), {tail}) => StepStuck() @10"));
                self.eq(&format!(
                    "{k}(Abr(Refused(c)), {tail}) => Abr(Refused(c)) @11"
                ));
                self.eq(&format!("{k}(VBool(true), {tail}) => {rest} @20"));
                self.eq(&format!("{k}(VBool(false), {tail}) => StepStuck() @20"));
                self.eq(&format!(
                    "{k}(v, {tail}) => {} @owise",
                    rf("requires-non-bool")
                ));
                format!("{k}({v}, {tail})")
            }
            WhereClause::Emit(e) => {
                let v = self.ex(e, cx);
                let rest = self.where_chain(m, r, i + 1, cx);
                let mut map = BTreeMap::new();
                map.insert(uv(EV), "VSome(v)".to_owned());
                let rest = super::lower::subst(&rest, &map);
                let k = format!("We'{}", self.fresh());
                self.sym(&k, &sig);
                self.eq(&format!("{k}(Abr(PropNone()), {tail}) => StepStuck() @10"));
                self.eq(&format!(
                    "{k}(Abr(Refused(c)), {tail}) => Abr(Refused(c)) @11"
                ));
                self.eq(&format!(
                    "{k}(Abr(x), {tail}) => {} @12",
                    rf("emit-eval-error")
                ));
                self.eq(&format!("{k}(v, {tail}) => {rest} @20"));
                format!("{k}({v}, {tail})")
            }
            WhereClause::Let(p, e) => {
                let v = self.ex(e, cx);
                let alts = self.pats(&[p], &BTreeSet::new());
                let names = Self::alt_names(&alts);
                let caps: Vec<_> = caps
                    .iter()
                    .filter(|n| !names.contains(n))
                    .cloned()
                    .collect();
                let ncx = cx.with(&names);
                let rest = self.where_chain(m, r, i + 1, &ncx);
                let pre = vec![
                    ("Abr(PropNone())".to_owned(), "StepStuck()".to_owned()),
                    ("Abr(Refused(c))".to_owned(), "Abr(Refused(c))".to_owned()),
                    ("Abr(x)".to_owned(), rf("where-let-error")),
                ];
                self.dispatch(
                    "Wl",
                    &[KSort::Val],
                    &[v],
                    &[Arm {
                        alts,
                        body: rest,
                        names,
                    }],
                    &|_| "StepStuck()".to_owned(),
                    &caps,
                    cx,
                    &pre,
                    None,
                )
            }
        }
    }

    fn state_expr(&mut self, m: &CoreMachine, se: &Expr, cx: &Cx) -> String {
        let ml = lit_str(self.ctor_enum(&m.name));
        match se {
            Expr::QualCall {
                op: s, args: None, ..
            } => format!("VCtor({ml}, {}, LNil())", lit_str(s)),
            Expr::QualCall {
                op: s,
                args: Some(es),
                ..
            } => {
                let items: Vec<String> = es
                    .iter()
                    .zip(m.state_tuple(s))
                    .map(|(e, t)| {
                        let v = self.ex(e, cx);
                        self.co(t, &v)
                    })
                    .collect();
                format!("WCtor({ml}, {}, {})", lit_str(s), wl(&items))
            }
            Expr::CtorStruct {
                variant: s, fields, ..
            } => {
                let sl = lit_str(s);
                let ml2 = ml.clone();
                self.build_fields(
                    "SS",
                    None,
                    fields,
                    Some(
                        &m.state_fields(s)
                            .iter()
                            .map(|f| (f.name.clone(), f.ty.clone()))
                            .collect(),
                    ),
                    &|c| format!("VCtorS({ml2}, {sl}, {c})"),
                    cx,
                )
            }
            Expr::If {
                cond,
                then_br: then_st,
                else_br: else_st,
                ..
            } => {
                let c = self.ex(cond, cx);
                let caps = cx.scope.clone();
                let t = self.state_expr(m, then_st, cx);
                let e = self.state_expr(m, else_st, cx);
                self.branch(
                    "SIf",
                    &c,
                    &[
                        ("VBool(true)".to_owned(), t),
                        ("VBool(false)".to_owned(), e),
                    ],
                    &rf("if-non-bool"),
                    &caps,
                    cx,
                )
            }
            Expr::Match {
                scrutinee, arms, ..
            } => {
                let v = self.ex(scrutinee, cx);
                let caps = cx.scope.clone();
                let mut out = Vec::new();
                for (p, arm_st) in arms {
                    let alts = self.pats(&[p], &BTreeSet::new());
                    let names = Self::alt_names(&alts);
                    let body = self.state_expr(m, arm_st, &cx.with(&names));
                    out.push(Arm { alts, body, names });
                }
                let fail = rf("non-exhaustive-match");
                self.dispatch(
                    "SMt",
                    &[KSort::Val],
                    &[v],
                    &out,
                    &|_| fail.clone(),
                    &caps,
                    cx,
                    &Self::abr_pre(),
                    None,
                )
            }
            _ => unreachable!("invalid state expression"),
        }
    }

    fn rule_finish(&mut self, m: &CoreMachine, r: &RuleDecl, cx: &Cx) -> String {
        let tps = tapes(m);
        let st = match &r.state_trans {
            Some(t) => self.state_expr(m, &t.to, cx),
            None => uv(SC),
        };
        let mut afters: Vec<(String, String)> = Vec::new();
        for dff in &r.diffs {
            if let Some(a) = &dff.after {
                let v = self.contextual_operand(a, cx);
                let ty = tps
                    .iter()
                    .find(|(n, _)| *n == dff.tape)
                    .map(|(_, t)| t.clone());
                let v = match ty {
                    Some(t) => self.co(&t, &v),
                    None => v,
                };
                afters.push((dff.tape.clone(), v));
            }
        }
        let ret = r.ret_expr.as_ref().map(|e| self.contextual_operand(e, cx));
        let k = format!("Rf'{}", self.fresh());
        let n = 1 + afters.len() + usize::from(ret.is_some());
        let mut sig = vec![KSort::Val; n];
        sig.extend([KSort::Val, KSort::Val]);
        self.sym(&k, &sig);
        let vars: Vec<String> = (0..n).map(|i| format!("a{i}")).collect();
        let mut ready = k.clone();
        for i in 0..n {
            if i != 0 && i % 16 == 0 {
                let next = format!("Rf'{}", self.fresh());
                self.sym(&next, &sig);
                let args = vars.join(", ");
                self.eq(&format!(
                    "{ready}({args}, ev, tc) => {next}({args}, ev, tc) @60"
                ));
                ready = next;
            }
            let code = if i == 0 {
                "state-eval-error"
            } else if i <= afters.len() {
                "after-eval-error"
            } else {
                "ret-eval-error"
            };
            let base = 10 + 3 * (i % 16);
            for (j, (pat, rhs)) in [
                ("Abr(PropNone())".to_owned(), "StepStuck()".to_owned()),
                ("Abr(Refused(c))".to_owned(), "Abr(Refused(c))".to_owned()),
                ("Abr(x)".to_owned(), rf(code)),
            ]
            .into_iter()
            .enumerate()
            {
                let mut l = vars.clone();
                l[i].clone_from(&pat);
                self.eq(&format!(
                    "{ready}({}, ev, tc) => {rhs} @{}",
                    l.join(", "),
                    base + j
                ));
            }
        }
        let olds: Vec<(String, String)> = tps
            .iter()
            .enumerate()
            .map(|(i, (n, _))| (n.clone(), format!("o{i}")))
            .collect();
        let mut news = olds.clone();
        for (j, (tape, _)) in afters.iter().enumerate() {
            if let Some(slot) = news.iter_mut().find(|(n, _)| n == tape) {
                slot.1 = format!("a{}", j + 1);
            }
        }
        self.eq(&format!(
            "{ready}({}, ev, {}) => StepOk({}, a0, ev) @60",
            vars.join(", "),
            chain(&olds),
            chain(&news)
        ));
        let mut args = vec![st];
        args.extend(afters.into_iter().map(|(_, v)| v));
        args.extend(ret);
        format!("{k}({}, {}, {})", args.join(", "), uv(EV), uv(TC))
    }

    /// Hooks, mode check and tape initialisation shared by `M { .. }` and `run M { .. }`.
    ///
    /// `carried` names stay bound as `uv(name)` in the body built by `then`.
    fn machine_prologue(
        &mut self,
        m: &CoreMachine,
        fields: &[(String, Expr)],
        hook_binds: &[HookBind],
        carried: &[String],
        cx: &Cx,
        then: &dyn Fn(&str, &str) -> String,
    ) -> String {
        let mut ments: BTreeSet<String> = carried.iter().cloned().collect();
        for (_, f) in fields {
            ments.extend(super::lower::mentions(f));
        }
        let caps = Self::caps(cx, &ments, &[]);
        let carried_vars = carried
            .iter()
            .map(|c| format!(", {}", uv(c)))
            .collect::<Vec<_>>()
            .concat();
        let hb = self.hook_binds(hook_binds, cx, "HNil()");
        let tps = tapes(m);
        let mut keyed: BTreeMap<String, String> = BTreeMap::new();
        let n = self.fresh();
        let mi = format!("MI'{n}");
        let mt = format!("MT'{n}");
        let mut sig = vec![KSort::Val];
        sig.extend(Self::tail_sorts(&caps, cx));
        self.sym(&mi, &sig);
        let tail = Self::tail_vars(&caps, cx);
        let mut vals = Vec::new();
        for (k, e) in fields {
            let v = self.ex(e, cx);
            let ty = tps.iter().find(|(nm, _)| nm == k).map(|(_, t)| t.clone());
            let v = match ty {
                Some(t) => self.co(&t, &v),
                None => v,
            };
            vals.push((k.clone(), format!("IT({v})")));
        }
        let mut tape_sig = vec![KSort::Val; vals.len()];
        tape_sig.extend([KSort::Val, KSort::Int]);
        tape_sig.extend(vec![KSort::Val; carried.len()]);
        self.sym(&mt, &tape_sig);
        let slots: Vec<String> = (0..vals.len()).map(|i| format!("a{i}")).collect();
        let ready = self.strict_args(&mt, &tape_sig, "", &slots, &format!(", h, d{carried_vars}"));
        for (i, (k, _)) in vals.iter().enumerate() {
            keyed.insert(k.clone(), slots[i].clone());
        }
        let entries: Vec<(String, String)> = keyed.into_iter().collect();
        let init_state = match m.states.first() {
            Some(v) => format!(
                "VCtor({}, {}, LNil())",
                lit_str(self.ctor_enum(&m.name)),
                lit_str(&v.name)
            ),
            None => "VUnit()".to_owned(),
        };
        let body = then(&chain(&entries), &init_state);
        let sep = if slots.is_empty() { "" } else { ", " };
        self.eq(&format!(
            "{ready}({}{sep}h, d{carried_vars}) => {body} @20",
            slots.join(", ")
        ));
        let mut sub = BTreeMap::new();
        sub.insert("h".to_owned(), "h2".to_owned());
        let field_args: Vec<String> = vals
            .iter()
            .map(|(_, v)| super::lower::subst(v, &sub))
            .collect();
        let sep2 = if field_args.is_empty() { "" } else { ", " };
        self.eq(&format!("{mi}(Abr(x), {tail}) => Abr(x) @10"));
        self.eq(&format!(
            "{mi}(h2, {tail}) => {mt}({}{sep2}h2, d{carried_vars}) @20",
            field_args.join(", ")
        ));
        format!("{mi}(HAppend({hb}, h), {tail})")
    }

    /// `M { .. }` / `run M { .. }` / `(run M { .. }).last`.
    pub fn machine_run_expr(&mut self, e: &Expr, last: bool, cx: &Cx) -> String {
        if cx.mode != 2 {
            return rf("machine-run-in-world1");
        }
        let (machine, fields, arms, hook_binds, is_run) = match e {
            Expr::MachineInit {
                machine,
                fields,
                hook_binds,
                ..
            } => (machine, fields, &[][..], hook_binds, false),
            Expr::MachineRun {
                machine,
                fields,
                handle_arms,
                hook_binds,
                ..
            } => (machine, fields, &handle_arms[..], hook_binds, true),
            _ => return "Unsupported(\"machine-expr\")".to_owned(),
        };
        let Some(m) = self
            .core
            .machines
            .iter()
            .find(|m| m.name == *machine)
            .cloned()
        else {
            return rf("unknown-machine");
        };
        let ml = lit_str(&m.name);
        if !is_run {
            return self.machine_prologue(&m, fields, hook_binds, &[], cx, &|t, s| {
                format!("VList(LCons(VStep({ml}, {t}, {s}, VNone()), LNil()))")
            });
        }
        let captured: BTreeSet<String> = arms
            .iter()
            .flat_map(|a| a.captures.iter().map(|x| x.name_hint.clone()))
            .collect();
        let caps = Self::caps(cx, &captured, &[]);
        let lp = if arms.is_empty() {
            Self::loop_name(&m.name, if last { "RunL" } else { "Run" })
        } else {
            let tag = format!("{}{}", if last { "RunL" } else { "Run" }, self.fresh());
            self.gen_loop(&m, Some(arms), last, &tag, &caps)
        };
        let cv = caps
            .iter()
            .map(|c| format!(", {}", uv(c)))
            .collect::<Vec<_>>()
            .concat();
        self.machine_prologue(&m, fields, hook_binds, &caps, cx, &|t, s| {
            if last {
                format!("{lp}({t}, {s}, VNone(), h, d{cv})")
            } else {
                format!("{lp}({t}, {s}, LCons(VStep({ml}, {t}, {s}, VNone()), LNil()), h, d{cv})")
            }
        })
    }

    /// `trace.rule(args)` / `trace.resume()`.
    pub fn method_call_expr(&mut self, e: &Expr, cx: &Cx) -> String {
        let Expr::MethodCall {
            base, method, args, ..
        } = e
        else {
            return "Unsupported(\"method-call\")".to_owned();
        };
        if cx.mode != 2 {
            return rf("machine-run-in-world1");
        }
        let b = self.ex(base, cx);
        let items: Vec<String> = args.iter().map(|a| self.ex(a, cx)).collect();
        let n = self.fresh();
        let mc = format!("MC'{n}");
        let mk = format!("MCK'{n}");
        let mi = format!("MCI'{n}");
        let na = items.len();
        let avars: Vec<String> = (0..na).map(|i| format!("a{i}")).collect();
        let mut sig = vec![KSort::Val];
        sig.extend(vec![KSort::Val; na]);
        sig.extend([KSort::Val, KSort::Int]);
        self.sym(&mc, &sig);
        let mut ksig = vec![KSort::Val, KSort::Val];
        ksig.extend(vec![KSort::Val; na]);
        ksig.extend([KSort::Val, KSort::Int]);
        self.sym(&mk, &ksig);
        self.sym(&mi, &[KSort::Val, KSort::Str, KSort::Val]);
        let asep = if na == 0 {
            String::new()
        } else {
            format!("{}, ", avars.join(", "))
        };
        let mut l0 = vec!["b".to_owned()];
        l0.extend(avars.iter().cloned());
        let ready = self.strict_args(&mc, &sig, "", &l0, ", h, d");
        self.eq(&format!(
            "{ready}(VList(LCons(x, r)), {asep}h, d) => {mk}(LLast(LCons(x, r)), LCons(x, r), {asep}h, d) @20"
        ));
        self.eq(&format!(
            "{ready}({}, h, d) => {} @owise",
            l0.join(", "),
            rf("invalid-trace-method")
        ));
        let machines = self.core.machines.clone();
        for m in &machines {
            let ml = lit_str(&m.name);
            let lhs = format!("{mk}(VStep({ml}, t, s, e), c, {asep}h, d)");
            if method == "resume" && na == 0 {
                let lp = Self::loop_name(&m.name, "Run");
                self.eq(&format!("{lhs} => {lp}(t, s, LRev(c, LNil()), h, d) @20"));
            } else {
                let inv = self.invoke_by_name(m, method, &avars, "t", "s", "h", "d");
                self.eq(&format!("{lhs} => {mi}({inv}, {ml}, c) @20"));
            }
        }
        self.eq(&format!(
            "{mk}(VStep(mn, t, s, e), c, {asep}h, d) => {} @30",
            rf("unknown-machine")
        ));
        self.eq(&format!(
            "{mk}(v, c, {asep}h, d) => {} @owise",
            rf("invalid-trace-method")
        ));
        self.eq(&format!("{mi}(Abr(x), mv, c) => Abr(x) @10"));
        self.eq(&format!(
            "{mi}(StepOk(t2, s2, e2), mn, c) => VList(LApp(c, LCons(VStep(mn, t2, s2, e2), LNil()))) @20"
        ));
        let mut parts = vec![b];
        parts.extend(items);
        parts.push("h".to_owned());
        parts.push("d".to_owned());
        format!("{mc}({})", parts.join(", "))
    }

    /// `KAYO-MACHINE` unit: `MCfg(machine, tapes, state, hooks)` with one ordered `\rewrites`
    /// per machine taking one rule-selection step.
    ///
    /// Every declaration, equation, and rewrite failure is recorded as the lowering error, so a
    /// malformed machine module fails emission instead of silently dropping axioms.
    #[must_use]
    pub fn machine_unit(&mut self) -> Unit {
        self.machine_unit_via(push_machine_step_equations)
    }

    fn machine_unit_via(&mut self, step_equations: StepEquations) -> Unit {
        let mut u = Unit::importing(&self.u);
        let mut first_err: Option<String> = None;
        let mut note = |res: Result<(), String>| {
            if let Err(e) = res {
                first_err.get_or_insert(e);
            }
        };
        let cfg_fields = [KSort::Str, KSort::Val, KSort::Val, KSort::Val];
        note(u.declare("MCfg", &cfg_fields, KSort::Cfg, SymKind::Ctor));
        note(u.declare("MHalt", &cfg_fields, KSort::Cfg, SymKind::Ctor));
        note(u.declare("MErr", &[KSort::Val], KSort::Cfg, SymKind::Ctor));
        for m in &self.core.machines {
            note(u.declare(
                &Self::msym("MStep", &m.name),
                &[KSort::Val, KSort::Str, KSort::Val, KSort::Val, KSort::Val],
                KSort::Cfg,
                SymKind::Func { total: false },
            ));
        }
        for (i, m) in self.core.machines.iter().enumerate() {
            let ms = Self::msym("MStep", &m.name);
            let ml = lit_str(&m.name);
            let pick = Self::pick_call(m, "t", "s", "h", "0");
            note(step_equations(&mut u, &ms));
            note(
                u.rewrite(
                    &format!("MCfg({ml}, t, s, h) ~> {ms}({pick}, {ml}, t, s, h)"),
                    u32::try_from(50 + i).unwrap_or(50),
                )
                .map_err(|e| format!("{e} in rewrite for machine `{}`", m.name)),
            );
        }
        if let Some(e) = first_err {
            self.fail(format!("KAYO-MACHINE: {e}"));
        }
        u
    }
}

type StepEquations = fn(&mut Unit, &str) -> Result<(), String>;

/// The three `MStep` result equations of one machine as typed `(lhs, rhs)` terms.
fn machine_step_equations(ms: &str) -> [(Term, Term); 3] {
    fn v(name: &str) -> Term {
        Term::var(name)
    }
    let step = |first: Term| Term::app(ms, vec![first, v("mn"), v("t"), v("s"), v("h")]);
    [
        (
            step(Term::app("StepOk", vec![v("t2"), v("s2"), v("e2")])),
            Term::app("MCfg", vec![v("mn"), v("t2"), v("s2"), v("h")]),
        ),
        (
            step(Term::app("StepStuck", Vec::new())),
            Term::app("MHalt", vec![v("mn"), v("t"), v("s"), v("h")]),
        ),
        (
            step(Term::app("Abr", vec![v("x")])),
            Term::app("MErr", vec![Term::app("Abr", vec![v("x")])]),
        ),
    ]
}

fn push_machine_step_equations(u: &mut Unit, ms: &str) -> Result<(), String> {
    for (lhs, rhs) in machine_step_equations(ms) {
        u.push_eq_checked(lhs, rhs, None, EqnAttr::Priority(20))?;
    }
    Ok(())
}

#[cfg(test)]
fn machine_step_equation_lines(ms: &str) -> [String; 3] {
    [
        format!("{ms}(StepOk(t2, s2, e2), mn, t, s, h) => MCfg(mn, t2, s2, h) @20"),
        format!("{ms}(StepStuck(), mn, t, s, h) => MHalt(mn, t, s, h) @20"),
        format!("{ms}(Abr(x), mn, t, s, h) => MErr(Abr(x)) @20"),
    ]
}

#[cfg(test)]
fn push_textual_machine_step_equations(u: &mut Unit, ms: &str) -> Result<(), String> {
    for line in machine_step_equation_lines(ms) {
        u.equation(&line)?;
    }
    Ok(())
}

#[cfg(test)]
mod machine_unit_tests {
    use super::super::kdsl::{EqnAttr, Term, Unit};
    use super::super::lower::{KoreProfile, Lowerer};
    use super::super::prelude::prelude_unit;
    use super::{StepEquations, push_machine_step_equations, push_textual_machine_step_equations};
    use kayo_lang_core::lang::core_ir::CoreProgram;
    use std::collections::BTreeMap;

    const MACHINES: &str = r"
        machine Counter {
            tapes { n: Int }
            rule step { n: x => x + 1 } where { requires x < 5; }
        }

        machine Pair {
            tapes { a: Int, b: Int }
            rule bump_a { a: x => x + 1 }
            rule bump_b { b: y => y + 2 }
        }

        test t { 1 }
    ";

    fn lowered(core: &CoreProgram, prelude: &Unit, via: StepEquations) -> (Unit, Option<String>) {
        let mut lw = Lowerer::new(core, prelude, KoreProfile::Default);
        lw.declare_decls();
        lw.lower_machines();
        let mu = lw.machine_unit_via(via);
        (mu, lw.error().cloned())
    }

    #[test]
    fn typed_machine_equations_match_textual_kore() {
        let core = kayo_lang_core::lang::elaborate_spec(MACHINES).expect("machines elaborate");
        assert_eq!(core.machines.len(), 2);
        let prelude = prelude_unit().expect("prelude");
        let (typed, typed_err) = lowered(&core, &prelude, push_machine_step_equations);
        let (textual, textual_err) = lowered(&core, &prelude, push_textual_machine_step_equations);
        assert_eq!(typed_err, None);
        assert_eq!(textual_err, None);
        let body = typed.render_module_body();
        assert_eq!(body, textual.render_module_body());
        assert_eq!(typed.render_rewrites(), textual.render_rewrites());
        assert_eq!(
            typed.to_kore_sentences(None).expect("typed sentences"),
            textual.to_kore_sentences(None).expect("textual sentences")
        );
        assert_eq!(
            typed.to_kore_rewrites().expect("typed rewrites"),
            textual.to_kore_rewrites().expect("textual rewrites")
        );
        assert_eq!(body.matches("axiom{R}").count(), 6);
        assert_eq!(typed.render_rewrites().matches("\\rewrites").count(), 2);
    }

    #[test]
    fn machine_unit_reports_equation_failures() {
        fn bad(u: &mut Unit, ms: &str) -> Result<(), String> {
            u.push_eq_checked(
                Term::app(ms, vec![Term::Int("1".to_owned())]),
                Term::var("x"),
                None,
                EqnAttr::Priority(20),
            )
        }
        let core = kayo_lang_core::lang::elaborate_spec(MACHINES).expect("machines elaborate");
        let prelude = prelude_unit().expect("prelude");
        let (_, err) = lowered(&core, &prelude, bad);
        let err = err.expect("bad equation must surface");
        assert!(err.starts_with("KAYO-MACHINE: "), "{err}");
        assert!(err.contains("MStep'"), "{err}");
    }

    #[test]
    fn machine_unit_keeps_the_first_failure() {
        fn bad(u: &mut Unit, ms: &str) -> Result<(), String> {
            u.push_eq_checked(
                Term::app(ms, vec![Term::var("only")]),
                Term::var("only"),
                None,
                EqnAttr::Priority(250),
            )
        }
        let core = kayo_lang_core::lang::elaborate_spec(MACHINES).expect("machines elaborate");
        let prelude = prelude_unit().expect("prelude");
        let (_, err) = lowered(&core, &prelude, bad);
        let err = err.expect("failure surfaces");
        assert!(err.contains("MStep'Counter"), "{err}");
        assert!(!err.contains("MStep'Pair"), "{err}");
    }

    const ORDERED: &str = r"
        machine Tri {
            tapes { n: Int }
            rule first { n: x => x + 1 } where { requires x < 5; }
            rule poke(v: Int) { n: _ => v }
            rule second { n: x => x + 2 }
            rule third { n: x => x + 3 }
        }

        test t { 1 }
    ";

    fn bind(p: &Term, v: &Term, env: &mut BTreeMap<String, Term>) -> bool {
        match (p, v) {
            (Term::Var(x), _) => {
                if let Some(prev) = env.get(x) {
                    prev == v
                } else {
                    env.insert(x.clone(), v.clone());
                    true
                }
            }
            (Term::App(f, ps), Term::App(g, vs)) => {
                f == g && ps.len() == vs.len() && ps.iter().zip(vs).all(|(p, v)| bind(p, v, env))
            }
            _ => p == v,
        }
    }

    fn instantiate(t: &Term, env: &BTreeMap<String, Term>) -> Term {
        match t {
            Term::Var(x) => env.get(x).cloned().unwrap_or_else(|| t.clone()),
            Term::App(f, args) => {
                Term::App(f.clone(), args.iter().map(|a| instantiate(a, env)).collect())
            }
            other => other.clone(),
        }
    }

    /// Call-by-value evaluation of the emitted equations, with every `R'Tri'i` rule evaluator
    /// replaced by `script(i)` and logged in `calls`.
    struct Cbv<'a> {
        unit: &'a Unit,
        script: &'a dyn Fn(usize) -> Term,
        calls: Vec<usize>,
    }

    impl Cbv<'_> {
        fn eval(&mut self, t: &Term) -> Term {
            let Term::App(head, args) = t else {
                return t.clone();
            };
            let value = Term::App(head.clone(), args.iter().map(|a| self.eval(a)).collect());
            if let Some(idx) = head.strip_prefix("R'Tri'") {
                let idx: usize = idx.parse().expect("rule index");
                self.calls.push(idx);
                return (self.script)(idx);
            }
            let mut eqs = self.unit.test_equations(head);
            if eqs.is_empty() {
                return value;
            }
            eqs.sort_by_key(|(_, _, _, attr)| match attr {
                EqnAttr::Priority(p) => *p,
                EqnAttr::Owise => u32::MAX,
            });
            for (lhs, rhs, guard, _) in eqs {
                assert!(guard.is_none(), "unexpected guard on `{head}`");
                let mut env = BTreeMap::new();
                if bind(lhs, &value, &mut env) {
                    return self.eval(&instantiate(rhs, &env));
                }
            }
            panic!("no `{head}` equation matches {value:?}");
        }
    }

    fn run(unit: &Unit, root: &Term, script: &dyn Fn(usize) -> Term) -> (Term, Vec<usize>) {
        let mut cbv = Cbv {
            unit,
            script,
            calls: Vec::new(),
        };
        let out = cbv.eval(root);
        (out, cbv.calls)
    }

    fn ctor(name: &str, args: Vec<Term>) -> Term {
        Term::app(name, args)
    }

    fn step_ok(tag: &str) -> Term {
        ctor(
            "StepOk",
            vec![
                ctor("VStr", vec![Term::Str(tag.to_owned())]),
                Term::var("s"),
                ctor("VNone", Vec::new()),
            ],
        )
    }

    #[test]
    fn automatic_rule_dispatch_is_lazy_and_ordered() {
        let core = kayo_lang_core::lang::elaborate_spec(ORDERED).expect("machine elaborates");
        let prelude = prelude_unit().expect("prelude");
        let mut lw = Lowerer::new(&core, &prelude, KoreProfile::Default);
        lw.declare_decls();
        lw.lower_machines();
        let mu = lw.machine_unit();
        assert_eq!(lw.error(), None);

        let rewrites = mu.test_rewrites();
        assert_eq!(rewrites.len(), 1);
        let Term::App(step, step_args) = rewrites[0].1 else {
            panic!("machine rewrite RHS is not an application");
        };
        assert_eq!(step, "MStep'Tri");
        let root = &step_args[0];
        let mut root_heads = Vec::new();
        let mut work = vec![root];
        while let Some(t) = work.pop() {
            if let Term::App(f, args) = t {
                root_heads.push(f.as_str());
                work.extend(args);
            }
        }
        assert!(root_heads.contains(&"R'Tri'0"), "{root_heads:?}");
        assert!(
            !root_heads.iter().any(|h| ["R'Tri'1", "R'Tri'2", "R'Tri'3"].contains(h)),
            "only the first automatic rule is an eager argument: {root_heads:?}"
        );

        let stuck = || ctor("StepStuck", Vec::new());
        let abr = |x: Term| ctor("Abr", vec![x]);

        let (out, calls) = run(&lw.u, root, &|i: usize| step_ok(&i.to_string()));
        assert_eq!(out, step_ok("0"));
        assert_eq!(calls, [0], "rule 2 must not be evaluated once rule 1 fires");

        let (out, calls) = run(&lw.u, root, &|i: usize| {
            if i == 0 {
                stuck()
            } else {
                step_ok(&i.to_string())
            }
        });
        assert_eq!(out, step_ok("2"));
        assert_eq!(calls, [0, 2], "a stuck rule 1 falls through to rule 2");

        let (out, calls) = run(&lw.u, root, &|_: usize| stuck());
        assert_eq!(out, stuck());
        assert_eq!(calls, [0, 2, 3], "input rule `poke` never takes part");

        let refused = abr(ctor("Refused", vec![Term::Str("boom".to_owned())]));
        let (out, calls) = run(&lw.u, root, &|i: usize| {
            if i == 0 { refused.clone() } else { stuck() }
        });
        assert_eq!(out, refused);
        assert_eq!(calls, [0], "a refusal short-circuits");

        let prop_none = abr(ctor("PropNone", Vec::new()));
        let (out, calls) = run(&lw.u, root, &|i: usize| {
            if i == 0 { prop_none.clone() } else { stuck() }
        });
        assert_eq!(out, prop_none);
        assert_eq!(calls, [0], "an escaped abrupt value short-circuits as before");

        let requires: Vec<&str> = lw
            .u
            .test_equation_heads()
            .into_iter()
            .filter(|h| h.starts_with("Wr'"))
            .collect();
        assert!(!requires.is_empty());
        for head in requires {
            let (lhs, _, _, _) = lw.u.test_equations(head)[0];
            let Term::App(_, args) = lhs else {
                panic!("equation LHS is not an application");
            };
            let mut probe = args.clone();
            probe[0] = prop_none.clone();
            let (out, calls) = run(&lw.u, &Term::App(head.to_owned(), probe), &|_: usize| {
                stuck()
            });
            assert_eq!(
                out,
                stuck(),
                "`requires` over PropNone makes the rule StepStuck, so dispatch falls through"
            );
            assert!(calls.is_empty());
        }
    }

    #[test]
    fn public_machine_unit_is_error_free_for_valid_machines() {
        let core = kayo_lang_core::lang::elaborate_spec(MACHINES).expect("machines elaborate");
        let prelude = prelude_unit().expect("prelude");
        let mut lw = Lowerer::new(&core, &prelude, KoreProfile::Default);
        lw.declare_decls();
        lw.lower_machines();
        let mu = lw.machine_unit();
        assert_eq!(lw.error(), None);
        assert!(mu.has("MStep'Counter") && mu.has("MStep'Pair"));
    }
}
