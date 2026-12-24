import Proofs.Definition
import Proofs.Told

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open KayoSpec
namespace KoreProofs

theorem norm_pat_shape {fuel : Nat} {p q : KorePattern}
    (h : __kayo_fn_norm_pat_fuel fuel p = .ok q) : ∃ n, NormalAt (fun _ => True) n q :=
  norm_pat_out h ((litsAt_of_forall (fun _ _ _ => trivial) fuel).1 p)

theorem norm_pat_normalizes {fuel : Nat} {p q : KorePattern}
    (h : __kayo_fn_norm_pat_fuel fuel p = .ok q) (hl : LitsAt (PrintsTo LitFixed) fuel p) :
    ∃ n, NormalAt LitFixed n q :=
  norm_pat_out h hl

theorem norm_pat_idempotent {fuel : Nat} {p q : KorePattern}
    (h : __kayo_fn_norm_pat_fuel fuel p = .ok q) (hl : LitsAt (PrintsTo LitFixed) fuel p) :
    ∃ n, ∀ m, n ≤ m → __kayo_fn_norm_pat_fuel m q = .ok q := by
  obtain ⟨n, hn⟩ := norm_pat_normalizes h hl
  exact ⟨n, fun m hm => norm_pat_fixed hn hm⟩

theorem inert_of_normalAt {n : Nat} {p : KorePattern} (h : NormalAt LitFixed n p)
    (hn : n ≤ defaultFuel) : Inert p :=
  normalAt_le hn h

theorem inertApp_of_normalAppAt {n : Nat} {a : KoreApp} (h : NormalAppAt LitFixed n a)
    (hn : n ≤ defaultFuel) : InertApp a :=
  normalAppAt_le hn h

theorem ruling_norm_pat {α : Type} {p : KorePattern} (h : Inert p)
    (ruling : KorePattern → Outcome α) : (__kayo_fn_norm_pat p >>= ruling) = ruling p := by
  rw [norm_pat_inert h]; rfl

theorem ruling_norm_sentences {α : Type} {ss : List KoreSentence}
    (hss : ∀ s ∈ ss, InertSentence s) (hlen : ss.length < 2 ^ 64)
    (ruling : List KoreSentence → Outcome α) :
    (__kayo_fn_norm_sentences ss >>= ruling) = ruling ss := by
  rw [norm_sentences_inert hss hlen]; rfl

theorem ruling_norm_modules {α : Type} {mods : List KoreModule}
    (h : ∀ m ∈ mods, InertModule m) (ruling : List KoreModule → Outcome α) :
    (__kayo_fn_norm_modules mods >>= ruling) = ruling mods := by
  rw [norm_modules_inert h]; rfl

theorem off_form_norm_pat {p : KorePattern} (h : Inert p) :
    (__kayo_fn_norm_pat p >>= __kayo_fn_off_form) = __kayo_fn_off_form p :=
  ruling_norm_pat h _

theorem told_norm_sentences {ss : List KoreSentence} (hss : ∀ s ∈ ss, InertSentence s)
    (hlen : ss.length < 2 ^ 64) (e : KoreEnd) :
    (__kayo_fn_norm_sentences ss >>= fun ns => __kayo_fn_told ns e) = __kayo_fn_told ss e :=
  ruling_norm_sentences hss hlen _

theorem priority_off_form_norm_modules {mods : List KoreModule}
    (h : ∀ m ∈ mods, InertModule m) (root : String) :
    (__kayo_fn_norm_modules mods >>= fun ms => __kayo_fn_priority_off_form ms root)
      = __kayo_fn_priority_off_form mods root :=
  ruling_norm_modules h _

theorem told_insert_inert {s : KoreSentence} (hs : ToldInert s) (a b : List KoreSentence)
    (e : KoreEnd) : __kayo_fn_told (a ++ s :: b) e = __kayo_fn_told (a ++ b) e :=
  told_skip hs a b e

theorem told_norm_insert_inert {s : KoreSentence} (hs : ToldInert s) (a b : List KoreSentence)
    (hss : ∀ x ∈ a ++ s :: b, InertSentence x) (hlen : (a ++ s :: b).length < 2 ^ 64)
    (e : KoreEnd) :
    (__kayo_fn_norm_sentences (a ++ s :: b) >>= fun ns => __kayo_fn_told ns e)
      = (__kayo_fn_norm_sentences (a ++ b) >>= fun ns => __kayo_fn_told ns e) := by
  have hss' : ∀ x ∈ a ++ b, InertSentence x := fun x hx => hss x (by
    rcases List.mem_append.1 hx with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hlen' : (a ++ b).length < 2 ^ 64 := by
    simp only [List.length_append, List.length_cons] at hlen ⊢; omega
  rw [told_norm_sentences hss hlen, told_norm_sentences hss' hlen', told_insert_inert hs]

section Examples

def exSort : KoreSort := .App "SortK" []

def exVarX : KorePattern := .ElemVar (.ElemVar "X" exSort)

def exVarY : KorePattern := .ElemVar (.ElemVar "Y" exSort)

def exRule : KorePattern :=
  .Rewrites exSort (.And exSort [.App (.App "a" [] [exVarX]), .Top exSort])
    (.App (.App "b" [] [.Dv exSort "\"ab\""]))

def exSortDecl : KoreSentence := .SortDecl "SortK" [] []

def exRuleAxiom : KoreSentence := .Axiom [] exRule []

def exDistinct : KorePattern := .Equals exSort exSort exVarX exVarY

def exDistinctAxiom : KoreSentence := .Axiom [] exDistinct []

def exDistinctSimplification : KoreSentence :=
  .Axiom [] exDistinct [.App "simplification" [] []]

def exModule : KoreModule := .Module "M" [exSortDecl, exRuleAxiom] []

def exPriorityEnd : KoreEnd := .Open ["kk:t409-priority-not-numeral"]

theorem exLit_fixed : LitFixed "\"ab\"" := by
  show __kayo_fn_print_lit _ = _
  decide

theorem exRule_normal : NormalAt LitFixed 5 exRule := by
  simp [exRule, exVarX, NormalAt, NormalAppAt, exLit_fixed]

theorem exRule_inert : Inert exRule := inert_of_normalAt exRule_normal (by decide)

theorem exSortDecl_inert : InertSentence exSortDecl := by
  simp [exSortDecl, InertSentence, InertAttrs]

theorem exRuleAxiom_inert : InertSentence exRuleAxiom :=
  ⟨exRule_inert, fun _ h => nomatch h⟩

theorem exModule_inert : InertModule exModule := by
  refine ⟨fun s hs => ?_, by decide, fun _ h => nomatch h⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact exSortDecl_inert
  · exact exRuleAxiom_inert

example : __kayo_fn_norm_pat exRule = .ok exRule := norm_pat_inert exRule_inert

example : __kayo_fn_norm_pat exRule = .ok exRule := by rfl

example : __kayo_fn_norm_modules [exModule] = .ok [exModule] :=
  norm_modules_inert (fun m hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    exact hm ▸ exModule_inert)

example : (__kayo_fn_norm_pat exRule >>= __kayo_fn_off_form) = .ok false := by
  rw [off_form_norm_pat exRule_inert]; rfl

example : ¬ LitFixed "ab" := by
  show ¬ __kayo_fn_print_lit _ = _
  decide

example (n : Nat) : ¬ NormalAt LitFixed n (.And exSort [exVarX]) := by
  cases n <;> simp [NormalAt]

example (n : Nat) : ¬ NormalAt LitFixed n (.LeftAssoc (.App "f" [] [exVarX, exVarY])) := by
  cases n <;> simp [NormalAt]

example : __kayo_fn_norm_pat (.And exSort [exVarX]) = .ok (.And exSort [exVarX, .Top exSort]) := by
  rfl

example : __kayo_fn_norm_pat (.And exSort [exVarX]) ≠ .ok (.And exSort [exVarX]) := by
  intro h
  rw [show __kayo_fn_norm_pat (.And exSort [exVarX]) = .ok (.And exSort [exVarX, .Top exSort])
    from rfl] at h
  cases h

example : NormalAt LitFixed 2 (.Not exSort (.Top exSort)) ∧
    __kayo_fn_norm_pat_fuel 1 (.Not exSort (.Top exSort)) = .timeout :=
  ⟨by simp [NormalAt], rfl⟩

def exChain : KorePattern := .RightAssoc (.App "f" [] [exVarX, .StrLit "ab", exVarY])

def exChainNormal : KorePattern :=
  .App (.App "f" [] [exVarX, .App (.App "f" [] [.StrLit "\"\"", exVarY])])

theorem exChain_norm : __kayo_fn_norm_pat_fuel 2 exChain = .ok exChainNormal := by rfl

theorem exChain_lits : LitsAt (PrintsTo LitFixed) 2 exChain := by
  have hprint : __kayo_fn_print_lit "ab" = .ok "\"\"" := by decide
  have hfixed : __kayo_fn_print_lit "\"\"" = .ok "\"\"" := by decide
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · trivial
  · intro s hs
    rw [hprint] at hs
    cases hs
    exact hfixed
  · trivial

example : ∃ n, ∀ m, n ≤ m → __kayo_fn_norm_pat_fuel m exChainNormal = .ok exChainNormal :=
  norm_pat_idempotent exChain_norm exChain_lits

example : __kayo_fn_norm_pat exChain ≠ .ok exChain := by
  rw [show __kayo_fn_norm_pat exChain = .ok exChainNormal from rfl]
  intro h
  cases h

theorem exSortDecl_toldInert : ToldInert exSortDecl := trivial

theorem exDistinctSimplification_toldInert : ToldInert exDistinctSimplification := by
  show __kayo_fn_simplification_attr _ = _
  rfl

theorem exDistinctAxiom_not_toldInert : ¬ ToldInert exDistinctAxiom := by
  show ¬ __kayo_fn_simplification_attr _ = _
  decide

example : __kayo_fn_told [exSortDecl, exRuleAxiom] exPriorityEnd
    = __kayo_fn_told [exRuleAxiom] exPriorityEnd :=
  told_insert_inert exSortDecl_toldInert [] [exRuleAxiom] exPriorityEnd

example : __kayo_fn_told [exRuleAxiom, exDistinctSimplification] exPriorityEnd
    = __kayo_fn_told [exRuleAxiom] exPriorityEnd :=
  told_insert_inert exDistinctSimplification_toldInert [exRuleAxiom] [] exPriorityEnd

example : __kayo_fn_told [exRuleAxiom] exPriorityEnd = .ok exPriorityEnd := by rfl

example : __kayo_fn_told [exRuleAxiom, exDistinctAxiom] exPriorityEnd
    = .ok (.Unsupported "priority-classes-undecided") := by rfl

example : __kayo_fn_told ([exRuleAxiom] ++ exDistinctAxiom :: []) exPriorityEnd
    ≠ __kayo_fn_told ([exRuleAxiom] ++ []) exPriorityEnd := by
  rw [show __kayo_fn_told ([exRuleAxiom] ++ exDistinctAxiom :: []) exPriorityEnd
      = .ok (.Unsupported "priority-classes-undecided") from rfl,
    show __kayo_fn_told ([exRuleAxiom] ++ []) exPriorityEnd = .ok exPriorityEnd from rfl]
  intro h
  cases h

example : (__kayo_fn_norm_sentences [exSortDecl, exRuleAxiom] >>= fun ns =>
      __kayo_fn_told ns exPriorityEnd)
    = (__kayo_fn_norm_sentences [exRuleAxiom] >>= fun ns => __kayo_fn_told ns exPriorityEnd) :=
  told_norm_insert_inert exSortDecl_toldInert [] [exRuleAxiom]
    (fun x hx => by
      simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact exSortDecl_inert
      · exact exRuleAxiom_inert)
    (by decide) exPriorityEnd

end Examples

/--
info: 'KoreProofs.norm_pat_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms norm_pat_fixed
/--
info: 'KoreProofs.norm_app_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms norm_app_fixed
/--
info: 'KoreProofs.norm_pat_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms norm_pat_shape
/--
info: 'KoreProofs.norm_pat_normalizes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms norm_pat_normalizes
/--
info: 'KoreProofs.norm_pat_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms norm_pat_idempotent
/--
info: 'KoreProofs.norm_sentence_inert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms norm_sentence_inert
/--
info: 'KoreProofs.norm_sentences_inert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms norm_sentences_inert
/--
info: 'KoreProofs.norm_modules_inert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms norm_modules_inert
/--
info: 'KoreProofs.ruling_norm_pat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ruling_norm_pat
/--
info: 'KoreProofs.ruling_norm_sentences' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ruling_norm_sentences
/--
info: 'KoreProofs.ruling_norm_modules' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ruling_norm_modules
/--
info: 'KoreProofs.off_form_norm_pat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms off_form_norm_pat
/--
info: 'KoreProofs.told_norm_sentences' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms told_norm_sentences
/--
info: 'KoreProofs.priority_off_form_norm_modules' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms priority_off_form_norm_modules
/--
info: 'KoreProofs.told_insert_inert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms told_insert_inert
/--
info: 'KoreProofs.told_norm_insert_inert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms told_norm_insert_inert

end KoreProofs
