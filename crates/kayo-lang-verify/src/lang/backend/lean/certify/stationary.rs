//! Closed, fixed-input lowering. Every row is a nullary KORE alias. Its
//! right hand side must be the encoding of the Lean machine's initial
//! record or the result of executing the previous record's autonomous step.

use super::{
    CONSTRUCTORS, CoreMachine, Expr, LangError, Pattern, TestDecl, VAL, Val, error, ground,
    lean_str_lit,
};
use std::{collections::BTreeSet, fmt::Write as _};

pub(super) struct Driver {
    pub source: String,
    sentences: String,
    definitions: String,
    nodes: String,
    rows: usize,
}

fn heads<'a>(p: &'a Pattern, used: &mut BTreeSet<&'a str>) {
    if let Pattern::Application { symbol, args, .. } = p {
        used.insert(symbol.as_str());
        for arg in args {
            heads(arg, used);
        }
    }
}

pub(super) fn lower(
    m: &CoreMachine,
    test: &TestDecl,
    rows: &[&Pattern],
    trace: &[Val],
) -> Result<Option<Driver>, LangError> {
    let Expr::MachineRun {
        handle_arms,
        hook_binds,
        ..
    } = &test.body
    else {
        return Ok(None);
    };
    if !handle_arms.is_empty()
        || !hook_binds.is_empty()
        || !test.hook_binds.is_empty()
        || m.rules.iter().any(|r| !r.is_autonomous())
    {
        return Ok(None);
    }

    let mut used = BTreeSet::from(["LblVList", "LblLCons", "LblLNil"]);
    for (p, record) in rows.iter().zip(trace) {
        if kayo_lang_kore::decode::val(p).as_ref().ok() != Some(record) {
            return Err(error("stationary row disagrees with CoreEval"));
        }
        heads(p, &mut used);
    }
    // A stationary module can declare only the value constructors whose
    // profiles were validated in the original symbolic definition.
    if !used.iter().all(|head| {
        CONSTRUCTORS
            .iter()
            .any(|(symbol, _, result)| symbol == head && *result == VAL)
    }) {
        return Ok(None);
    }
    let mut driver = Driver {
        source: "[] module KAYO-SPEC\n".into(),
        sentences: String::new(),
        definitions: String::new(),
        nodes: String::new(),
        rows: rows.len(),
    };
    let symbols = CONSTRUCTORS
        .iter()
        .filter(|(name, _, sort)| *sort == VAL && used.contains(name));
    let sorts = symbols
        .clone()
        .flat_map(|(_, params, _)| params.iter().copied())
        .collect::<BTreeSet<_>>();
    for sort in sorts {
        let _ = writeln!(driver.source, "sort {sort}{{}} []");
        let _ = writeln!(driver.sentences, "  .sortDecl ⟨\"{sort}\", [], false, []⟩,");
    }
    for (name, params, _) in symbols {
        let args = params
            .iter()
            .map(|s| format!("{s}{{}}"))
            .collect::<Vec<_>>();
        let _ = writeln!(
            driver.source,
            "symbol {name}{{}}({}) : SortVal{{}} []",
            args.join(",")
        );
        let sorts = params
            .iter()
            .map(|s| format!(".app \"{s}\" []"))
            .collect::<Vec<_>>();
        let _ = writeln!(
            driver.sentences,
            "  .symbol ⟨\"{name}\", [], [{}], v, false, []⟩,",
            sorts.join(", ")
        );
    }
    let mut list = "LblLNil{}()".to_owned();
    let mut rhs = "listNil".to_owned();
    for (i, p) in rows.iter().enumerate() {
        driver.row(i, p)?;
    }
    for i in (0..rows.len()).rev() {
        list = format!("LblLCons{{}}(LblRow{i}{{}}(),{list})");
        rhs = format!("listCons (ctor \"LblRow{i}\" []) ({rhs})");
    }
    let _ = writeln!(
        driver.source,
        "alias LblTestMain{{}}() : SortVal{{}} where LblTestMain{{}}() := LblVList{{}}({list}) []\nendmodule []"
    );
    let _ = writeln!(driver.definitions, "def mainRhs := valList ({rhs})");
    Ok(Some(driver))
}

impl Driver {
    fn row(&mut self, i: usize, p: &Pattern) -> Result<(), LangError> {
        let _ = writeln!(
            self.source,
            "alias LblRow{i}{{}}() : SortVal{{}} where LblRow{i}{{}}() := {} []",
            p.to_kore_string()
        );
        let _ = writeln!(self.definitions, "def rhs{i} : Pat := {}", ground(p)?);
        let _ = writeln!(
            self.sentences,
            "  .aliasDecl ⟨\"LblRow{i}\", [], [], v, false, []⟩ (ctor \"LblRow{i}\" []) rhs{i},"
        );
        let op = if i == 0 {
            "first".to_owned()
        } else {
            format!("(advance (row {}))", i - 1)
        };
        let _ = writeln!(
            self.nodes,
            r#"    have node{i} : EqReason (Structural.deployed priority) target (ctor "LblRow{i}" []) (toKore (row {i})) :=
      .trans (.alias (s := v) (rhs := rhs{i}) (by rw [decls]; simp [ss]))
        (.compute {op} rfl rfl)"#
        );
        Ok(())
    }

    pub fn certificate(&self, name: &str) -> String {
        let spelling = lean_str_lit(&self.source);
        let defs = &self.definitions;
        let sentences = &self.sentences;
        let nodes = &self.nodes;
        let count = self.rows + 1;
        let unfold = (0..self.rows)
            .map(|i| format!("rhs{i}"))
            .collect::<Vec<_>>()
            .join(", ");
        let chain = (0..self.rows)
            .rev()
            .fold("(.refl listNil)".to_owned(), |tail, i| {
                format!("(.cons node{i} {tail})")
            });
        format!(
            r#"
open KoreLean.Parser KoreLean.Proofs.SourceProof
namespace Stationary
open KayoSpec
set_option maxRecDepth 32768

def v := KSort.app "SortVal" []
def entry := ctor "LblTestMain" []
{defs}
def ss : List Sentence := [
{sentences}  .aliasDecl ⟨"LblTestMain", [], [], v, false, []⟩ entry mainRhs]
def req : Request := ⟨⟨[], [⟨"KAYO-SPEC",ss,[]⟩]⟩,"KAYO-SPEC",entry,strictReadings,[],.auto⟩
def body := include_str "../stationary/trace.kore"
def initial := include_str "../start.kore"
theorem readEntry : Surface.startViews initial = .ok ⟨entry, .ok entry⟩ := by
  kore_views initial using "LblTestMain{{}}()\n"
theorem readBody : Surface.definitionViews body = .ok ⟨req.definition, .ok req.definition⟩ := by
  kore_views body using {spelling}

theorem scopeEq : Signature.ofModule req.definition req.root = Signature.ofSentences ss := by
  simp [req, Signature.ofModule, Definition.scope, KModule.imports, ss]
theorem sigEq : req.signature = {{ Signature.ofSentences ss with writtenStart := some entry, writtenCensus := [], predicateRequires := none }} := by
  rw [Request.signature, scopeEq]
  rfl

theorem valid : P1.Answerable req := by
  apply (P1.refusal_none _).mp
  rw [P1.refusal, P1.definitionChecks, P1.requestChecks, sigEq]
  have unique : P1.uniqueNames req.definition = true := by
    apply (P1.uniqueNames_iff _).mpr
    exact ⟨by decide, by decide, by simp [req, ss, Sentence.params]⟩
  rw [unique]
  have sc := scopeEq
  unfold req at sc
  simp only [req, List.map_cons, List.map_nil, List.all_cons, List.all_nil, sc,
    Signature.axioms, Signature.sentences_ofSentences]
  simp only [ss, v, entry, mainRhs, valList, listCons, listNil, {unfold}, ctor, List.all_cons, List.all_nil,
    P1.declSorts, Sentence.params, P1.patterns, P1.namesOK, P1.patternOK, Pat.every,
    Pat.fold, Pat.foldList, P1.nodeOK, Pat.localSorts, Signature.sortOK, KSort.fold,
    KSort.foldList, Std.HashMap.contains_eq_isSome_getElem?, P1.argumentsOK, List.zip, List.zipWith,
    P1.aliasOK, P1.aliasOKWith, Signature.result?, Signature.profile?,
    Signature.lookup_symbol, Signature.lookup_sort]
  rw [P1.firstFailure_none]
  simp only [P1.Passes, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true]
  repeat' first | rfl | constructor
theorem readOK : RuleAliases.read body "KAYO-SPEC" initial strictReadings =
    .ok (.accepted req req) := by
  have accept := accepted readBody readEntry valid (by rfl) (by rfl) (by rfl)
  rw [RuleAliases.read, show surfaceRequest body "KAYO-SPEC" initial strictReadings = _ from accept]
  have clear : P1.survivors (P1.aliasDependencies ss) (P1.aliasDependencies ss).length = [] := by
    change P1.survivors (P1.aliasDependencies ss) {count} = _
    simp only [P1.survivors, survivorLookup]
    rfl
  have acyclic : Alias.acyclic ss = true := by simp only [Alias.acyclic, clear]; rfl
  have survive : RuleAliases.surviving req = true := by
    simp only [RuleAliases.surviving, sigEq, Signature.sentences_ofSentences, acyclic]
    rfl
  have elabOK : RuleAliases.elaborate (RuleAliases.theoryInput body req) = .ok req := by
    have active : RuleAliases.theoryInput body req = req := by
      simp only [RuleAliases.theoryInput, Alias.active, req, clear]
      rfl
    rw [active]
    have prot : Alias.protectedRules req = true := by
      simp only [Alias.protectedRules, req, List.flatMap_cons, List.flatMap_nil, List.append_nil, acyclic]
      rfl
    rw [RuleAliases.elaborate, ite_eq_left prot, RuleAliases.elaborateModule,
      show Alias.eliminate? req = some req from rfl]
    simp only [show Alias.contained req = true from rfl, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, show Alias.expandRules? req = some req from rfl, survive, (P1.refusal_none req).mpr valid]
  simp only [elabOK]
  rfl

def target := {{ req with evalMode := .cbv }}

def first : Option {name}StepRec :=
  match setup with
  | .ok (_, tapes, _) => ({name}_init_trace tapes).head?
  | _ => none

def advance (r : {name}StepRec) : Option {name}StepRec :=
  match {name}_step_fn hooks ⟨r.tapes, r.state⟩ with
  | .ok (c, ev) => some ⟨c.tapes, c.state, ev⟩
  | _ => none

end Stationary

open Stationary

theorem p2_closed (priority : Choice → Formula → Option Nat) :
    ∃ x y, SourceRequest body "KAYO-SPEC" initial strictReadings x ∧ P1.Answerable y ∧
      (RuleAliases.written body x).meaning = some y ∧
      Writable {{ y with evalMode := .cbv }} [valList (encodeList toKore trace)] ∧
      P2 (Structural.deployed priority) {{ y with evalMode := .cbv }} [valList (encodeList toKore trace)] := by
  rw [trace_encodes]
  refine ⟨req, req, sourceStationary (s := v) priority readOK ?_ ?_ ?_ ?_⟩
  · change req.signature.result? (.app ⟨"LblTestMain", []⟩ []) = _
    rw [Signature.result?, Signature.profile?, sigEq, Signature.lookup_symbol]
    rfl
  · rw [Signature.rules, Signature.axioms, sigEq, Signature.sentences_ofSentences]
    rfl
  · apply (writable_iff _ _).mp
    change writable req [expectedTracePat] = true
    simp only [writable, List.all_cons, expectedTracePat, ctor, P1.patternOK, Pat.every,
      Pat.fold, Pat.foldList, P1.nodeOK, Pat.localSorts, Signature.sortOK, P1.argumentsOK, List.zip, List.zipWith, Signature.result?, Signature.profile?,
      sigEq, Signature.lookup_symbol, Signature.lookup_sort]
    rfl
  · have decls : target.signature.sentences = ss := by
      change req.signature.sentences = _
      rw [sigEq, Signature.sentences_ofSentences]
{nodes}    have proof : EqReason (Structural.deployed priority) target entry (valList (encodeList toKore trace)) :=
      .trans (.alias (s := v) (rhs := mainRhs) (by rw [decls]; simp [ss, entry]))
        (.list {chain})
    rw [← trace_encodes]
    exact proof.sound

"#
        )
    }
}
