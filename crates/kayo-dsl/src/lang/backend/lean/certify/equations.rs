//! Reify the machine's ordered KORE clauses and prove their reduction on typed inputs.

use super::{CoreMachine, Definition, Pattern, Sentence, Sort, esc, lean_ident, lean_str_lit};
use crate::lang::core_ir::{Pat, RuleDecl, TypeExpr};
use std::{collections::BTreeMap, fmt::Write as _};

struct Clause<'a> {
    priority: Option<u32>,
    reduction: bool,
    args: &'a [Pattern],
    rhs: &'a Pattern,
}

struct Group<'a> {
    head: String,
    clauses: Vec<Clause<'a>>,
}

fn application(p: &Pattern) -> Option<(&str, &[Pattern])> {
    match p {
        Pattern::Application { symbol, args, .. } => Some((symbol.as_str(), args)),
        _ => None,
    }
}

fn head(p: &Pattern) -> &str {
    application(p).map_or("", |(name, _)| name)
}

fn branch(f: &str) -> bool {
    matches!(
        f.split_once('\'').map(|p| p.0),
        Some("LblR" | "LblWr" | "LblRf" | "LblWe" | "LblSS" | "LblWl" | "LblSIf" | "LblIf")
    )
}

fn can_refuse(p: &Pattern) -> bool {
    match application(p) {
        Some(("LblBAdd" | "LblBSub" | "LblBMul", _)) => true,
        Some(("LblCo", [_, x])) => can_refuse(x),
        _ => false,
    }
}

// The term model includes every clause. Only the rewrite tactic uses the typed reachability hints.
fn groups<'a>(def: &'a Definition, roots: &[String]) -> Option<Vec<Group<'a>>> {
    let mut table = BTreeMap::<_, Vec<_>>::new();
    for s in def.modules.iter().flat_map(|m| &m.sentences) {
        let Sentence::Axiom {
            pattern,
            attributes,
            ..
        } = s
        else {
            continue;
        };
        let Pattern::Implies { right, .. } = pattern.as_ref() else {
            continue;
        };
        let Pattern::Equals { left, right, .. } = right.as_ref() else {
            continue;
        };
        let Some((name, args)) = application(left) else {
            continue;
        };
        if !branch(name) {
            continue;
        }
        let priority = attributes
            .string_arg("priority")
            .and_then(|n| n.parse().ok());
        table.entry(name).or_default().push(Clause {
            priority,
            reduction: false,
            args,
            rhs: right,
        });
    }
    let mut pending = roots
        .iter()
        .map(|name| (name.as_str(), &[][..]))
        .collect::<Vec<_>>();
    let mut out = Vec::new();
    while let Some((name, inputs)) = pending.pop() {
        let mut clauses = table.remove(name)?;
        let mut total = false;
        for e in &mut clauses {
            e.reduction = (|| {
                if let Some(i) = e.args.iter().position(|p| head(p) == "LblAbr") {
                    return inputs.get(i).is_some_and(can_refuse)
                        && head(e.rhs) == "LblAbr"
                        && application(&e.args[i])
                            .is_some_and(|(_, xs)| head(&xs[0]) == "LblRefused");
                }
                if name.starts_with("LblWr'")
                    || name.starts_with("LblSIf'")
                    || name.starts_with("LblIf'")
                {
                    return head(&e.args[0]) == "LblVBool";
                }
                if e.priority.is_none() {
                    return !total;
                }
                total = e.args.iter().all(irrefutable);
                true
            })();
        }
        if clauses.is_empty() {
            return None;
        }
        clauses.sort_by_key(|c| c.priority.unwrap_or(200));
        for e in &clauses {
            let mut terms = vec![e.rhs];
            while let Some(t) = terms.pop() {
                if let Some((f, args)) = application(t) {
                    if branch(f) {
                        pending.push((f, args));
                    }
                    terms.extend(args);
                }
            }
        }
        out.push(Group {
            head: name.into(),
            clauses,
        });
    }
    Some(out)
}

fn irrefutable(p: &Pattern) -> bool {
    match application(p) {
        Some(("LblFCons", [_, v, t])) => irrefutable(v) && irrefutable(t),
        Some(("LblFNil", _)) => true,
        _ => matches!(p, Pattern::ElementVariable { .. }),
    }
}

#[derive(Default)]
struct Terms {
    vars: BTreeMap<String, usize>,
}

enum Render {
    Syntax,
    Value,
    Prior,
}

impl Terms {
    fn list(&mut self, ps: &[Pattern], mode: &Render) -> Option<String> {
        let items = ps
            .iter()
            .map(|p| self.term(p, mode))
            .collect::<Option<Vec<_>>>()?;
        Some(format!("[{}]", items.join(", ")))
    }

    fn term(&mut self, p: &Pattern, mode: &Render) -> Option<String> {
        let syntax = matches!(mode, Render::Syntax);
        match p {
            Pattern::ElementVariable {
                name,
                sort: Sort::Actual { name: ty, .. },
            } => {
                let key = format!(
                    "{} {}",
                    lean_str_lit(name.as_str()),
                    lean_str_lit(ty.as_str())
                );
                Some(match mode {
                    Render::Syntax => format!(".var {key}"),
                    Render::Prior => format!("(η (EqTerm.key {key}))"),
                    Render::Value => {
                        let n = self.vars.len();
                        format!("x{}", self.vars.entry(key).or_insert(n))
                    }
                })
            }
            Pattern::DomainValue {
                sort: Sort::Actual { name, .. },
                value,
            } => {
                let v = lean_str_lit(value);
                if syntax {
                    return Some(format!(".dv {} {v}", lean_str_lit(name.as_str())));
                }
                Some(match name.as_str() {
                    "SortString" => format!("(strDV {v})"),
                    "SortInt" => format!("(intDV {value})"),
                    "SortBool" => format!("(.dv (.app \"SortBool\" []) {v})"),
                    _ => return None,
                })
            }
            Pattern::Application { symbol, args, .. } => {
                let f = symbol.as_str();
                if syntax {
                    return Some(format!(
                        ".app {} {}",
                        lean_str_lit(f),
                        self.list(args, mode)?
                    ));
                }
                if branch(f) {
                    return Some(format!(
                        "(M.op {} {})",
                        lean_str_lit(f),
                        self.list(args, mode)?
                    ));
                }
                self.builtin(f, args, mode)
            }
            _ => None,
        }
    }

    fn builtin(&mut self, f: &str, args: &[Pattern], mode: &Render) -> Option<String> {
        let lit = |i: usize| match &args[i] {
            Pattern::DomainValue { value, .. } => Some(value.as_str()),
            _ => None,
        };
        let xs = args
            .iter()
            .map(|a| self.term(a, mode))
            .collect::<Option<Vec<_>>>()?;
        let at = |i: usize| &xs[i];
        let name = |i| lit(i).map(lean_str_lit);
        let binary = |op: &str| {
            format!(
                "(valBool (decide (number {} {op} number {})))",
                at(0),
                at(1)
            )
        };
        Some(match f {
            "LblFCons" => format!("(fieldCons {} {} {})", name(0)?, at(1), at(2)),
            "LblFNil" => "fieldNil".into(),
            "LblLNil" => "listNil".into(),
            "LblLCons" | "LblWL" => format!("(listCons {} {})", at(0), at(1)),
            "LblVList" => format!("(valList {})", at(0)),
            "LblVCtor" | "LblVCtorS" => format!(
                "(valCtor{} {} {} {})",
                if f.ends_with('S') { "S" } else { "" },
                name(0)?,
                name(1)?,
                at(2)
            ),
            "LblVBool" => format!("(valBool {})", lit(0)?),
            "LblVInt" => format!("(valInt {} ({} : Nat))", lit(0)?, lit(1)?),
            "LblVNone" => "optNone".into(),
            "LblVSome" => format!("(optSome {})", at(0)),
            "LblStepStuck" => "stepStuck".into(),
            "LblStepOk" => format!("(stepOk {} {} {})", at(0), at(1), at(2)),
            "LblPropNone" => "(ctor \"LblPropNone\" [])".into(),
            "LblRefused" => format!("(ctor \"LblRefused\" [{}])", at(0)),
            "LblAbr" => format!("(abort {})", at(0)),
            "LblTyW" => format!("(ctor \"LblTyW\" [{}])", at(0)),
            "LblCo" => {
                let ("LblTyW", [Pattern::DomainValue { value, .. }]) = application(&args[0])?
                else {
                    return None;
                };
                format!("(coerceInt {} {value})", at(1))
            }
            "LblBGt" => binary(">"),
            "LblBGe" => binary("≥"),
            "LblBLt" => binary("<"),
            "LblBLe" => binary("≤"),
            "LblBEq" => format!("(valBool (equalValue {} {}))", at(0), at(1)),
            "LblBAdd" => format!("(add {} {})", at(0), at(1)),
            "LblBSub" => format!("(sub {} {})", at(0), at(1)),
            "LblBMul" => format!("(mul {} {})", at(0), at(1)),
            "LblQC'U8'wrapping-5f-add" => format!("(wrap [{}])", xs.join(", ")),
            _ => return None,
        })
    }
}

fn mem(i: usize) -> String {
    format!("(by {}left)", "right; ".repeat(i))
}
fn cases(n: usize) -> String {
    format!("rfl{}", " | rfl".repeat(n - 1))
}

fn emit_clause(out: &mut String, group: &Group<'_>, i: usize, j: usize) -> Option<()> {
    let clause = &group.clauses[j];
    let mut terms = Terms::default();
    let args = terms.list(clause.args, &Render::Value)?;
    let binds = (0..terms.vars.len())
        .map(|i| format!("x{i}"))
        .collect::<Vec<_>>()
        .join(" ");
    let rhs = terms.term(clause.rhs, &Render::Value)?;
    let _ = write!(
        out,
        "\ntheorem reduce{i}_{j} {{M : KoreModel}} (sound : EqSound M equations) ({binds} : Pat)"
    );
    let mut misses = Vec::new();
    let clash =
        |prev: &Clause<'_>| head(&clause.args[0]) == "LblVBool" && head(&prev.args[0]) == "LblAbr";
    for (k, prev) in group.clauses.iter().enumerate() {
        if prev.priority.unwrap_or(200) < clause.priority.unwrap_or(200)
            && !clash(prev)
            && !group.head.starts_with("LblIf'")
        {
            let prior = terms.list(prev.args, &Render::Prior)?;
            let _ = write!(out, "\n    (miss{k} : ∀ η : EqTerm.Env, {prior} ≠ {args})");
            misses.push(k);
        }
    }
    let _ = writeln!(
        out,
        " :\n    M.op {} {args} = {rhs} := by",
        lean_str_lit(&group.head)
    );
    let proof = format!(
        "group{i} {} clause{i}_{j} {} {args} rfl",
        mem(i + 1),
        mem(j)
    );
    if clause.priority == group.clauses[0].priority {
        let _ = writeln!(out, "  exact sound.primary {proof} rfl");
    } else {
        let _ = writeln!(
            out,
            "  refine sound.use {proof} ?_\n  intro a ha lt\n  simp only [group{i}, List.mem_cons, List.not_mem_nil, or_false] at ha\n  rcases ha with {}",
            cases(group.clauses.len())
        );
        for k in 0..group.clauses.len() {
            if clash(&group.clauses[k]) {
                out.push_str("  · intro η h; exact abort_bool_clash (List.cons.inj h).1\n");
            } else if group.head.starts_with("LblIf'") && k < j {
                out.push_str("  · intro η h; exact bool_clash (List.cons.inj h).1\n");
            } else if misses.contains(&k) {
                let _ = writeln!(out, "  · exact miss{k}");
            } else {
                out.push_str("  · exact False.elim (by revert lt; decide)\n");
            }
        }
    }
    Some(())
}

fn emit_model(out: &mut String, groups: &[Group<'_>], machine: &str) -> Option<()> {
    out.push_str("theorem abort_bool_clash {p : Pat} {b : Bool} : abort p ≠ valBool b := by simp [abort, valBool, ctor_inj]\n");
    let mut names = vec![format!("mstep \"LblMStep'{machine}\"")];
    for (i, g) in groups.iter().enumerate() {
        let mut clauses = Vec::new();
        for (j, c) in g.clauses.iter().enumerate() {
            let mut t = Terms::default();
            let priority = c
                .priority
                .map_or_else(|| "none".to_string(), |n| format!("some {n}"));
            let args = t.list(c.args, &Render::Syntax)?;
            let rhs = t.term(c.rhs, &Render::Syntax)?;
            let _ = writeln!(
                out,
                "def clause{i}_{j} : EmittedEq :=\n  ⟨{priority}, {args},\n   {rhs}⟩"
            );
            clauses.push(format!("clause{i}_{j}"));
        }
        let _ = writeln!(
            out,
            "def group{i} : EqGroup := ⟨{}, sortVal, [{}]⟩\n",
            lean_str_lit(&g.head),
            clauses.join(", ")
        );
        names.push(format!("group{i}"));
    }
    names.push("pickstep".into());
    let _ = writeln!(
        out,
        "def equations : EmittedEqSet := [{}]\n",
        names.join(", ")
    );
    let _=writeln!(out,"theorem model_sound (ev : KayoBridge.Evaluator) : EqSound (ev.model equations) equations := by
  intro g hg
  simp only [equations, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with {}
  · exact mstep_sound ev (ev.model [{}]) rfl",cases(names.len()),names[1..].join(", "));
    for (i, g) in groups.iter().enumerate() {
        let _ = writeln!(
            out,
            "  · intro e he
    simp only [group{i}, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with {}",
            cases(g.clauses.len())
        );
        for (j, c) in g.clauses.iter().enumerate() {
            let _=writeln!(out,"    · apply models_iff.mpr
      intro ρ active
      change ev.run (ev.model [{}]) (clause{i}_{j}.inputs (ev.model equations) ρ) group{i}.clauses = _
      unfold group{i}",names[i+2..].join(", "));
            for (k, earlier) in g.clauses.iter().enumerate().take(j) {
                out.push_str("      refine (ev.miss ?_).trans ?_\n");
                if c.priority == earlier.priority {
                    out.push_str("      · intro η h; exact bool_clash (List.cons.inj h).1\n");
                } else {
                    let _ = writeln!(
                        out,
                        "      · exact active clause{i}_{k} {} (by decide)",
                        mem(k)
                    );
                }
            }
            out.push_str("      exact (ev.hit rfl).trans rfl\n");
        }
    }
    out.push_str("  · exact pickstep_sound ev (ev.model []) rfl\n\n");
    for (i, g) in groups.iter().enumerate() {
        for j in 0..g.clauses.len() {
            if g.clauses[j].reduction {
                emit_clause(out, g, i, j)?;
            }
        }
    }
    Some(())
}

fn split_pattern(p: &Pat) -> String {
    match p {
        Pat::ListCons { head, tail } => {
            format!("_ | ⟨{}, {}⟩", split_pattern(head), split_pattern(tail))
        }
        Pat::ListSingle(head) => format!("_ | ⟨{}, _ | _⟩", split_pattern(head)),
        Pat::ListEmpty | Pat::Bool(_) => "_ | _".into(),
        Pat::At(_, p) => split_pattern(p),
        _ => "_".into(),
    }
}

fn rule_proof(out: &mut String, m: &CoreMachine, i: usize, r: &RuleDecl, groups: &[Group<'_>]) {
    let name = &m.name;
    let rule = format!("{name}_rule_{}_{i}", lean_ident(&r.name));
    rule_cases(out, m, i, r, &rule);
    let root = format!("LblR'{name}'{i}");
    let mut has_if = false;
    let mut primary = Vec::new();
    let mut conditional = Vec::new();
    let mut intermediate = Vec::new();
    for (n, g) in groups
        .iter()
        .enumerate()
        .skip_while(|(_, g)| g.head != root)
    {
        if g.head != root && g.head.starts_with("LblR'") {
            break;
        }
        has_if |= g.head.starts_with("LblIf'");
        for (j, c) in g.clauses.iter().enumerate() {
            if !c.reduction {
                continue;
            }
            let lemma = format!("reduce{n}_{j} sound");
            if c.priority == g.clauses[0].priority
                || g.head.starts_with("LblIf'")
                || head(&c.args[0]) == "LblVBool"
            {
                primary.push(lemma);
            } else if matches!(
                g.head.split_once('\'').map(|(prefix, _)| prefix),
                Some("LblSS" | "LblWe" | "LblWl")
            ) {
                intermediate.push(lemma);
            } else {
                conditional.push(lemma);
            }
        }
    }
    let simplify_if = if has_if {
        "\n    try simp (config := { decide := true }) only [ite_true, ite_false, bindPure]"
    } else {
        ""
    };
    let mut widths = String::new();
    for width in [8, 16, 32, 64] {
        let _ = write!(
            widths,
            "UInt{width}.lt_iff_toNat_lt, UInt{width}.le_iff_toNat_le, UInt{width}.toNat_ofNat, ← UInt{width}.toNat_inj, "
        );
    }
    let lemmas = primary.join(", ");
    let _ = writeln!(
        out,
        "  all_goals
    simp only [{rule}, bindPure, liftIf, KayoInt.kAdd, KayoInt.kSub, KayoInt.kMul,
      {widths}beq_iff_eq, decide_eq_true_eq]{simplify_if}
    try simp only [Bind.bind, Pure.pure, KayoLift.kLift, UInt64.toNat_ofNat]
    try simp only [{widths}Nat.reducePow, Nat.reduceMod]
    repeat' (split <;> try contradiction)
    all_goals try simp_all only [Nat.zero_add, Nat.add_zero]
    all_goals try omega"
    );
    let simplify = format!("    all_goals
      try simp (disch := omega) only [*, Nat.zero_add, Nat.add_zero, number_int, equal_int, equal_ctor,
        valCtor_eq, true_and, false_and, String.reduceEq, decide_true,
        decide_false, ite_true, ite_false, {lemmas},
        fields, Layout.output, convert, toKore, Function.comp_apply, encodeList, encodeOption,
        add, sub, mul, width_int, limit, co_val, co_lit, co_overflow, co_underflow, ← abort_eq, wrap_add, kayoWrapAddU8,
        UInt8.toNat_add, {widths}Nat.reduceMod, Nat.reducePow,
        UInt16.toNat_ofNat', UInt32.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt, beq_iff_eq]
");
    out.push_str(&simplify);
    let miss = "(intro η; simp [fieldNil, fieldCons, valCtor, valCtorS, valList, listCons, listNil, valBool_inj, ctor_inj, Pat.dv.injEq, strDV_inj, abort, valInt, valUnit, optSome, optNone] <;> (try split) <;> simp [valBool, ctor_inj])";
    for lemma in intermediate {
        let _ = writeln!(
            out,
            "    all_goals try (rw [{lemma}] <;> first | {miss} | skip)"
        );
        out.push_str(&simplify);
    }
    out.push_str("    all_goals\n      first\n      | rfl\n");
    for lemma in conditional {
        let _ = writeln!(out, "      | (rw [{lemma}] <;> solve | rfl | {miss})");
    }
}

fn tree(ids: &[usize], leaf: &impl Fn(usize) -> String, join: &str) -> String {
    if let [i] = ids {
        return leaf(*i);
    }
    let (l, r) = ids.split_at(ids.len() / 2);
    format!("({join} {} {})", tree(l, leaf, join), tree(r, leaf, join))
}

fn check_coverage(def: &Definition, name: &str, groups: &[Group<'_>]) -> Option<String> {
    use crate::lang::backend::symbolic::prelude::{CONSTRUCTOR_FALLBACK, SORTS, prelude_unit};
    let mut runtime = std::collections::BTreeSet::new();
    let mut expected = groups
        .iter()
        .map(|group| (group.head.as_str(), group.clauses.len()))
        .collect::<BTreeMap<_, _>>();
    let step = format!("LblMStep'{name}");
    expected.insert(&step, 3);
    expected.insert("LblPickStep", 3);
    for sentence in def.modules.iter().flat_map(|module| &module.sentences) {
        if let Sentence::Axiom { pattern, .. } = sentence
            && let Some(head) = super::equation_head(pattern)
        {
            if let Some(count) = expected.get_mut(head) {
                *count = count.checked_sub(1)?;
            } else {
                runtime.insert(head.strip_prefix("Lbl")?.to_owned());
            }
        }
    }
    if expected.values().any(|count| *count != 0) {
        return None;
    }
    let mut prelude = prelude_unit().ok()?;
    prelude.equation(CONSTRUCTOR_FALLBACK).ok()?;
    let body = prelude.render_reachable(&runtime);
    let reference = format!("[]\nmodule KAYO-RUNTIME\n{SORTS}{body}endmodule []\n");
    let parsed = kayo_kore::parse_definition(&reference).ok()?;
    let support = |sentence: &Sentence| {
        matches!(sentence, Sentence::Axiom { pattern, .. }
        if super::equation_head(pattern).is_some_and(|h| !expected.contains_key(h)))
    };
    let emitted = def
        .modules
        .iter()
        .flat_map(|m| &m.sentences)
        .filter(|s| support(s));
    let fixed = parsed
        .modules
        .iter()
        .flat_map(|m| &m.sentences)
        .filter(|s| support(s));
    emitted.eq(fixed).then_some(reference)
}

pub(super) fn certificate(m: &CoreMachine, def: &Definition) -> Option<(String, String)> {
    use sha2::{Digest, Sha256};
    let name = &m.name;
    let ids = m
        .rules
        .iter()
        .enumerate()
        .filter(|(_, r)| !r.has_input_parens && r.input.is_none())
        .map(|(i, _)| i)
        .collect::<Vec<_>>();
    if ids.is_empty() || esc(name) != *name {
        return None;
    }
    let roots = (0..m.rules.len())
        .map(|i| format!("LblR'{name}'{i}"))
        .collect::<Vec<_>>();
    let groups = groups(def, &roots)?;
    let runtime = check_coverage(def, name, &groups)?;
    let digest = lean_str_lit(&format!("{:x}", Sha256::digest(runtime.as_bytes())));
    let picker = tree(
        &ids,
        &|i| {
            format!(
                "(.rule {i} fun p z => ∃ s, p = toKore s ∧ matchesResult ({name}_rule_{}_{i} hooks s) z)",
                lean_ident(&m.rules[i].name)
            )
        },
        ".pick",
    );
    let mut out = format!(
        "import Bridge.{name}

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
set_option linter.unusedSimpArgs false
open KayoSpec KayoBridge KoreLean KoreModel
namespace Bridge.{name}.EqCert\n\ndef runtimeDigest : String := {digest}\n\n"
    );
    emit_model(&mut out, &groups, name)?;
    emit_dispatch(&mut out, name, &picker, groups.len());
    for (i, rule) in m.rules.iter().enumerate() {
        rule_proof(&mut out, m, i, rule, &groups);
    }
    let proof = tree(&ids, &|i| format!("(rule{i} sound h s)"), "combine sound");
    let _ = writeln!(
        out,
        r"
theorem equationProof (h : __KayoHooks) :
    EquationProof ({name}StepRel h) rules equations fields (convert ∘ {name}_step_fn h) where
  encode := fun _ => rfl
  spec := by
    intro s u
    apply exists_congr
    intro ev
    rw [show {name}Step h s ev u ↔ {name}_step_fn h s = .ok (u, ev) from
      ⟨{name}_step_complete, {name}_step_sound⟩, Function.comp_apply]
    cases {name}_step_fn h s <;> simp [convert]
  reduce := by
    intro M sound s
    have red := {proof}
    try simp only [assoc] at red
    simp only [Function.comp_apply, {name}_step_fn, last]
    exact red
  dispatch := by left

variable (h : __KayoHooks)
theorem verified : EqVerifiedSimulation model equations ({name}StepRel h) rules :=
  (equationProof h).verified eqSound

theorem forward : ForwardSim ({name}StepRel h) toKore projected := (verified h).forward
theorem backward : BackwardSim ({name}StepRel h) toKore projected := (verified h).backward

theorem arbitrary_length (n : Nat) (s : {name}Cfg) (p : Pat) :
    KoreSteps projected n (toKore s) p ↔ ∃ u, p = toKore u ∧ StepsN ({name}StepRel h) n s u :=
  (verified h).steps

theorem invariant_transfer {{P : {name}Cfg → Prop}} {{s : {name}Cfg}} {{p : Pat}}
    (pres : {name}Preserved h P) (init : P s) (run : KoreStar projected (toKore s) p) :
    ∃ u, p = toKore u ∧ P u := (verified h).invariant pres init run

def inputEdge (s u : {name}Cfg) := ∃ ev, handle s = .ok (some (u, ev))
def combined := model.withInput rules fields inputEdge

theorem withInputs : VerifiedSimulation transition toKore combined := by
  have sim := (equationProof hooks).withInput eqSound inputEdge
  have eq : (fun a b => {name}StepRel hooks a b ∨ (convert ∘ {name}_step_fn hooks) a = .propNone ∧ inputEdge a b) = transition := by
    funext a b
    unfold transition handled inputEdge
    simp only [Function.comp_apply]
    cases {name}_step_fn hooks a <;> simp [convert]
  rw [eq] at sim
  exact sim

end Bridge.{name}.EqCert
"
    );
    Some((out, runtime))
}

fn emit_dispatch(out: &mut String, name: &str, picker: &str, count: usize) {
    let pick_mem = mem(count + 1);
    let _ = writeln!(
        out,
        r#"
def matchesResult {{E : Type}} : KayoRule ({name}Cfg × Option E) → RuleResult → Prop
  | .ok (u, _), z => z = .ok (toKore u)
  | .propNone, _ => False
  | .refused e, z => z = .error e
  | .timeout, z => z = .error "timeout"

def rules : KoreRuleSet := ⟨"{name}", {picker}⟩
def rewrite : Rule := rules.emitted
def profiles : List SymbolDecl := rules.symbols
def model := termModel equations
def projected := model.projected rules

theorem eqSound : EqSound model equations := model_sound _

def fields : Layout {name}Cfg := ⟨fun s => toKore s.tapes, fun s => toKore s.state⟩

def convert {{α : Type}} : KayoRule α → RuleOutcome.KayoRule α
  | .ok a => .ok a
  | .propNone => .propNone
  | .refused e => .refused e
  | .timeout => .timeout

def dispatch {{α : Type}} (a b : KayoRule α) := kayoDispatch a (fun _ => b)

theorem combine {{M : KoreModel}} (sound : EqSound M equations) {{E : Type}} [ToKore E]
    {{a b : KayoRule ({name}Cfg × Option E)}} {{p q : Pat}}
    (ha : p = fields.output (convert a)) (hb : q = fields.output (convert b)) :
    M.op "LblPickStep" [p, q] = fields.output (convert (dispatch a b)) := by
  have mem : pickstep ∈ equations := {pick_mem}
  rw [ha, hb]
  cases a with
  | ok v => cases v; exact pickstep_1_eq sound mem _ _ _ _
  | propNone => exact pickstep_0_eq sound mem _
  | refused | timeout => exact pickstep_2_eq sound mem _ _

theorem assoc {{α : Type}} (a b c : KayoRule α) :
    dispatch (dispatch a b) c = dispatch a (dispatch b c) := by cases a <;> rfl

theorem last {{α : Type}} (a : KayoRule α) : kayoDispatch a (fun _ => .propNone) = a := by
  cases a <;> rfl

theorem valCtor_eq {{a b c d : String}} {{x y : Pat}} :
    valCtor a b x = valCtor c d y ↔ a = c ∧ b = d ∧ x = y := by simp [valCtor, ctor_inj, strDV_inj]
theorem valBool_inj {{a b : Bool}} : valBool a = valBool b ↔ a = b := toKore_inj_iff (α := Bool)
theorem abort_eq (x : Pat) : abort x = ctor "LblAbr" [x] := rfl

theorem liftIf {{α β : Type}} (p : Prop) [Decidable p] (x y : KayoRes α) (k : α → KayoRule β) :
    (KayoLift.kLift (if p then x else y) >>= k) =
      if p then KayoLift.kLift x >>= k else KayoLift.kLift y >>= k := by split <;> rfl

theorem bindPure {{α β : Type}} (x : α) (k : α → KayoRule β) :
    (pure x >>= k) = k x := rfl
"#
    );
}

fn rule_cases(out: &mut String, m: &CoreMachine, i: usize, r: &RuleDecl, rule: &str) {
    let name = &m.name;
    let mut params = String::new();
    let mut args = String::new();
    let mut encoded = String::new();
    for (n, (_, ty)) in r.input.iter().chain(&r.extra_inputs).enumerate() {
        let _ = write!(params, " (arg{n} : {})", super::lean_type(ty));
        let _ = write!(args, " arg{n}");
        let _ = write!(encoded, "{} arg{n}, ", super::encoder(ty));
    }
    let fields = m
        .tapes
        .iter()
        .enumerate()
        .map(|(j, _)| format!("t{j}"))
        .collect::<Vec<_>>()
        .join(", ");
    let _ = writeln!(
        out,
        "
theorem rule{i} {{M : KoreModel}} (sound : EqSound M equations) (h : __KayoHooks) (s : {name}Cfg){params} :
    M.op \"LblR'{name}'{i}\" [toKore s.tapes, toKore s.state, {encoded}hooksNil, intDV 0] =
      fields.output (convert ({rule} h s{args})) := by
  obtain ⟨⟨{fields}⟩, st⟩ := s"
    );
    for (j, t) in m.tapes.iter().enumerate() {
        if matches!(
            t.ty,
            TypeExpr::U64 | TypeExpr::U32 | TypeExpr::U16 | TypeExpr::U8
        ) {
            let _ = writeln!(out, "  have bound{j} := t{j}.toNat_lt");
        }
    }
    if !m.states.is_empty() {
        out.push_str("  cases st\n");
        if let Some(trans) = &r.state_trans {
            let state = crate::lang::core_ir::state_pat_name(&trans.from);
            for v in &m.states {
                if v.name != state {
                    continue;
                }
                if let super::VariantKind::Struct(fs) = &v.kind {
                    let names = (0..fs.len())
                        .map(|n| format!("sv{n}"))
                        .collect::<Vec<_>>()
                        .join(" ");
                    for (n, f) in fs.iter().enumerate() {
                        if matches!(f.ty, TypeExpr::Named(..)) {
                            let _ =
                                writeln!(out, "  all_goals try (rename_i {names}; cases sv{n})");
                        }
                    }
                }
            }
        }
    }
    for (j, t) in m.tapes.iter().enumerate() {
        if let Some(d) = r.diffs.iter().find(|d| d.tape == t.name) {
            match &d.pat {
                Pat::Ctor { .. } | Pat::CtorStruct { .. } => {
                    let _ = writeln!(out, "  all_goals cases t{j}");
                }
                Pat::ListCons { head, .. } | Pat::ListSingle(head)
                    if matches!(**head, Pat::Ctor { .. } | Pat::CtorStruct { .. }) =>
                {
                    let _ = writeln!(
                        out,
                        "  all_goals rcases t{j} with _ | ⟨item{j}, tail{j}⟩\n  all_goals try cases item{j}"
                    );
                }
                p => {
                    let pat = split_pattern(p);
                    if pat != "_" {
                        let _ = writeln!(out, "  all_goals rcases t{j} with {pat}");
                    }
                }
            }
        }
    }
}
