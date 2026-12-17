import KoreLean.Proofs.ValiditySpecAlias

namespace KoreLean.P1.Spec

/-- Each condition is stated on the source text, independently of the
    signature indexes and the Boolean implementation of the condition. -/
structure Requirement where
  code : String
  holds : Prop

def Satisfied (rs : List Requirement) : Prop := ∀ r ∈ rs, r.holds

def Rejects : List Requirement → String → Prop
  | [], _ => False
  | r :: rs, id => (¬ r.holds ∧ r.code = id) ∨ (r.holds ∧ Rejects rs id)

/-- Reflection of a later condition may rely on earlier conditions.
    In particular, signature lookup is complete only after the name
    and ordering checks have succeeded. -/
inductive Reflects : List Check → List Requirement → Prop where
  | nil : Reflects [] []
  | cons {code ok P cs rs} : (ok = true ↔ P) → (P → Reflects cs rs) →
      Reflects (⟨code, ok⟩ :: cs) (⟨code, P⟩ :: rs)

namespace Reflects

variable {cs cs' : List Check} {rs rs' : List Requirement}

theorem passes (h : Reflects cs rs) : Passes cs ↔ Satisfied rs := by
  induction h with
  | nil => simp [Passes, Satisfied]
  | cons check _ ih =>
    rw [Passes, Satisfied, List.forall_mem_cons, List.forall_mem_cons]
    constructor
    · rintro ⟨ok, rest⟩
      have proof := check.mp ok
      exact ⟨proof, (ih proof).mp rest⟩
    · rintro ⟨proof, rest⟩
      exact ⟨check.mpr proof, (ih proof).mpr rest⟩

theorem rejects (h : Reflects cs rs) (id : String) :
    firstFailure cs = some id ↔ Rejects rs id := by
  induction h with
  | nil => simp [firstFailure, Rejects]
  | @cons code ok P cs rs check _ ih =>
    by_cases b : ok = true
    · have yes := check.mp b
      simp [firstFailure, Rejects, b, yes, ih yes]
    · have no : ¬ P := fun p => b (check.mpr p)
      simp [firstFailure, Rejects, b, no]

theorem append (h : Reflects cs rs) (next : Satisfied rs → Reflects cs' rs') :
    Reflects (cs ++ cs') (rs ++ rs') := by
  induction h with
  | nil => exact next (by simp [Satisfied])
  | cons check _ ih =>
    refine .cons check (fun yes => ih yes ?_)
    intro tail
    apply next
    rw [Satisfied, List.forall_mem_cons]
    exact ⟨yes, tail⟩

end Reflects

def BoundSentence (s : Sentence) : Prop :=
  (∀ t ∈ declSorts s, Parameters s.params t) ∧
  (∀ p ∈ patterns s, BoundPattern s.params p) ∧
  match s with
  | .aliasDecl _ lhs _ => BoundPattern s.params lhs
  | _ => True

def Throughout (d : Definition) (rule : Context → Sentence → Prop) : Prop :=
  ∀ m ∈ d.modules, ∀ s ∈ m.sentences, rule (d.Visible m.name) s

def Bindings (d : Definition) : Prop := ∀ m ∈ d.modules, ∀ s ∈ m.sentences, BoundSentence s

def SortDeclarations (d : Definition) : Prop :=
  Throughout d fun V s => ∀ t ∈ declSorts s, WellSorted V s.params t

def References (d : Definition) : Prop :=
  Throughout d fun V s => ∀ p ∈ patterns s, Everywhere (NameRule V) p

def Applications (d : Definition) : Prop :=
  Throughout d fun V s => ∀ p ∈ patterns s, Everywhere (TypingRule V s.params) p

def definitionRules (d : Definition) : List Requirement :=
  [⟨"kore:empty-definition", d.modules ≠ []⟩,
   ⟨"kk:t414-duplicate-declaration", Distinct d⟩,
   ⟨"kk:t418-variable-binding", Bindings d⟩,
   ⟨"kk:t415-import-order", InOrder [] d.modules⟩,
   ⟨"kk:t416-undeclared-in-scope", SortDeclarations d⟩,
   ⟨"kk:t417-undeclared-use", References d⟩,
   ⟨"kk:t412-ill-sorted-application", Applications d⟩,
   ⟨"kk:t751-string-literal-pattern", Throughout d fun _ s =>
      ∀ d l str, s ≠ .aliasDecl d l (.lit str)⟩,
   ⟨"kk:t419-alias-sentence", Throughout d AliasRule⟩]

theorem bound_iff (s : Sentence) : bound s = true ↔ BoundSentence s := by
  cases s <;> simp only [bound, BoundSentence, Bool.and_eq_true, List.all_eq_true,
    paramsOK_iff, bindingOK_iff, and_assoc]

private def acrossCheck (d : Definition) (test : Signature → Sentence → Bool) :=
  (d.modules.map fun m => (Signature.ofModule d m.name, m.sentences)).all fun pair =>
    pair.2.all (test pair.1)

private theorem across_iff {d : Definition} (names : Distinct d) (order : InOrder [] d.modules)
    (test : Signature → Sentence → Bool) (rule : Context → Sentence → Prop)
    (h : ∀ (sig : Signature) (V : Context), sig.Presents V → ∀ s, test sig s = true ↔ rule V s) :
    acrossCheck d test = true ↔ Throughout d rule := by
  simp only [acrossCheck, List.all_eq_true, List.forall_mem_map, Throughout]
  refine forall_congr' fun m => forall_congr' fun _ => forall_congr' fun s => forall_congr' fun _ => ?_
  exact h _ _ (Signature.presents_ofModule names order m.name) s

theorem reflectsDefinition (d : Definition) : Reflects (definitionChecks d) (definitionRules d) := by
  unfold definitionChecks definitionRules
  refine .cons (by simp) fun _ => .cons (uniqueNames_iff d) fun names =>
    .cons ?_ fun _ => .cons (importsOK_iff _ _) fun order => .cons ?_ fun _ =>
    .cons ?_ fun _ => .cons ?_ fun _ => .cons ?_ fun _ => .cons ?_ fun _ => .nil
  · simp only [List.all_eq_true, Bindings, bound_iff]
  · refine across_iff names order (fun sig s => (declSorts s).all (sig.sortOK s.params))
      (fun V s => ∀ t ∈ declSorts s, WellSorted V s.params t) ?_
    intro sig V pr s
    simp only [List.all_eq_true, sortOK_iff pr]
  · refine across_iff names order (fun sig s => (patterns s).all (namesOK sig))
      (fun V s => ∀ p ∈ patterns s, Everywhere (NameRule V) p) ?_
    intro sig V pr s
    simp only [List.all_eq_true, namesOK_iff pr]
  · refine across_iff names order (fun sig s => (patterns s).all (Pat.every (nodeOK sig s.params)))
      (fun V s => ∀ p ∈ patterns s, Everywhere (TypingRule V s.params) p) ?_
    intro sig V pr s
    simp only [List.all_eq_true, every_iff (nodeOK_iff pr s.params)]
  · apply across_iff names order (fun _ => aliasBodyOK)
    intro _ _ _ s
    cases s with
    | aliasDecl _ _ rhs => cases rhs <;> simp [aliasBodyOK]
    | _ => simp [aliasBodyOK]
  · exact across_iff names order aliasOK AliasRule (fun _ _ pr => aliasOK_iff pr)

end KoreLean.P1.Spec
