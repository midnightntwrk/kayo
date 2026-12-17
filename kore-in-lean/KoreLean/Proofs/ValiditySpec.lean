import KoreLean.Proofs.ValiditySpecChecks

namespace KoreLean.P1.Spec

/-- Source validity, parameterized only by the KORE definition. -/
structure WellFormed (d : Definition) : Prop where
  nonempty : d.modules ≠ []
  distinct : Distinct d
  bindings : Bindings d
  order : InOrder [] d.modules
  sorts : SortDeclarations d
  references : References d
  applications : Applications d
  literals : Throughout d fun _ s => ∀ d l str, s ≠ .aliasDecl d l (.lit str)
  aliases : Throughout d AliasRule

theorem unhooked_domain_iff (d : SortDecl) (plain : d.hooked = false)
    (noHook : hookForm d.attrs = false) :
    domainMarked d = true ↔ Pat.app ⟨"hasDomainValues",[]⟩ [] ∈ d.attrs := by
  simp [domainMarked,plain,noHook,hasDomainValues,SortDecl.hasDomainValues]

def HasRoot (x : Request) : Prop := ∃ m ∈ x.definition.modules, m.name = x.root

def AxiomsSorted (x : Request) : Prop :=
  ∀ f, x.definition.Visible x.root (.ax f) → theoryBody f = true →
    ∃ s, Result (x.definition.Visible x.root) f.body s

def StartTyped (x : Request) : Prop := ∃ s, Typed (x.definition.Visible x.root) [] x.start s

def Walk (ds : Dependencies) : Nat → String → Prop
  | 0, name => ∃ row ∈ ds, row.1 = name
  | n+1, name => ∃ row ∈ ds, (∃ next ∈ row.2, Walk ds n next) ∧ row.1 = name

theorem survivors_iff (ds : Dependencies) (n : Nat) (name : String) :
    name ∈ survivors ds n ↔ Walk ds n name := by
  induction n generalizing name with
  | zero => simp only [survivors, List.mem_map, Walk]
  | succ n ih =>
    simp only [survivors, List.mem_map, List.mem_filter, List.any_eq_true,
      Std.HashSet.contains_ofList, List.contains_iff_mem, ih, Walk, and_assoc]

def FiniteExpansion (x : Request) : Prop :=
  let ds := dependencies x.signature
  x.readings.lookup "recursive-alias-application" = some "undefined" →
    ∀ p ∈ x.start :: ((x.signature.axioms.filter theoryBody).map Formula.body),
      ∀ name ∈ references p, ¬ Walk ds ds.length name

theorem terminating_iff (x : Request) : terminating x x.signature = true ↔ FiniteExpansion x := by
  simp only [terminating, FiniteExpansion, Bool.or_eq_true, bne_iff_ne,
    List.isEmpty_iff, List.all_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    List.contains_iff_mem, ← survivors_iff]
  generalize survivors _ _ = ns
  by_cases mode : x.readings.lookup "recursive-alias-application" = some "undefined" <;>
    cases ns <;> simp [mode]

structure Admissible (x : Request) : Prop where
  text : WellFormed x.definition
  root : HasRoot x
  axioms : AxiomsSorted x
  start : StartTyped x
  expansion : FiniteExpansion x
  priorities : PriorityPair.differs x x.signature = false
  domain : domainOK x = true

def requestRules (x : Request) : List Requirement :=
  [⟨"kk:t462-requested-module-absent", HasRoot x⟩,
   ⟨"kk:t751-string-literal-pattern", AxiomsSorted x⟩,
   ⟨"kk:t463-start-not-valid-pattern", StartTyped x⟩,
   ⟨"kk:t481-recursive-alias", FiniteExpansion x⟩,
   ⟨"kk:t409-priority-not-numeral", PriorityPair.differs x x.signature = false⟩,
   ⟨Point.outside.entry, domainOK x = true⟩]

def Reason (x : Request) : String → Prop :=
  Rejects (definitionRules x.definition ++ requestRules x)

theorem definitionRules_iff (d : Definition) : Satisfied (definitionRules d) ↔ WellFormed d := by
  simp only [Satisfied, definitionRules, List.forall_mem_cons,
    iff_true_intro (List.forall_mem_nil Requirement.holds), and_true]
  constructor
  · rintro ⟨ne, nd, bindings, order, sorts, refs, apps, literals, aliases⟩
    exact ⟨ne, nd, bindings, order, sorts, refs, apps, literals, aliases⟩
  · intro h
    exact ⟨h.nonempty, h.distinct, h.bindings, h.order, h.sorts, h.references, h.applications, h.literals, h.aliases⟩

theorem valid_iff (d : Definition) : Valid d ↔ WellFormed d :=
  (definitionChecks_iff d).symm.trans ((reflectsDefinition d).passes.trans (definitionRules_iff d))

theorem validate_correct (d : Definition) : validate d = true ↔ WellFormed d :=
  (validate_iff d).trans (valid_iff d)

theorem WellFormed.presents {d : Definition} (h : WellFormed d) (root : String) :
    (Signature.ofModule d root).Presents (d.Visible root) :=
  Signature.presents_ofModule h.distinct h.order root

theorem WellFormed.requestPresents {d : Definition} (h : WellFormed d) (x : Request)
    (eq : d = x.definition := by rfl) : x.signature.Presents (d.Visible x.root) := by
  subst d
  have pr := h.presents x.root
  exact ⟨pr.text,pr.sort,pr.symbol⟩

theorem reflectsRequest (x : Request) (h : WellFormed x.definition) :
    Reflects (requestChecks x) (requestRules x) := by
  have pr : x.signature.Presents (x.definition.Visible x.root) := h.requestPresents x
  unfold requestChecks requestRules
  refine .cons ?_ fun _ => .cons ?_ fun _ => .cons (typed_iff pr [] x.start) fun _ =>
    .cons (terminating_iff x) fun _ => .cons (by simp) fun _ => .cons Iff.rfl fun _ => .nil
  · simp only [HasRoot, List.any_eq_true, beq_iff_eq]
  · simp only [AxiomsSorted, List.all_eq_true, List.mem_filter, and_imp, Signature.mem_axioms, pr.text, hasResult_iff pr]

theorem request_iff (x : Request) (h : WellFormed x.definition) :
    Passes (requestChecks x) ↔ HasRoot x ∧ AxiomsSorted x ∧ StartTyped x ∧
      FiniteExpansion x ∧ PriorityPair.differs x x.signature = false ∧ domainOK x = true := by
  rw [(reflectsRequest x h).passes]
  simp only [Satisfied, requestRules, List.forall_mem_cons,
    iff_true_intro (List.forall_mem_nil Requirement.holds), and_true]

theorem answerable_iff (x : Request) : Answerable x ↔ Admissible x := by
  rw [Answerable, valid_iff]
  constructor
  · rintro ⟨text, request⟩
    obtain ⟨root, axioms, start, expansion, priorities, domain⟩ := (request_iff x text).mp request
    exact ⟨text, root, axioms, start, expansion, priorities, domain⟩
  · intro h
    exact ⟨h.text, (request_iff x h.text).mpr
      ⟨h.root, h.axioms, h.start, h.expansion, h.priorities, h.domain⟩⟩

theorem refusal_none_iff (x : Request) : refusal x = none ↔ Admissible x :=
  (refusal_none x).trans (answerable_iff x)

theorem refusal_some_iff (x : Request) (id : String) : refusal x = some id ↔ Reason x id :=
  ((reflectsDefinition x.definition).append (fun pass =>
    reflectsRequest x ((definitionRules_iff _).mp pass))).rejects id

instance (d : Definition) : Decidable (WellFormed d) :=
  decidable_of_iff (validate d = true) (validate_correct d)

instance (x : Request) : Decidable (Admissible x) :=
  decidable_of_iff (refusal x = none) (refusal_none_iff x)

instance (x : Request) (id : String) : Decidable (Reason x id) :=
  decidable_of_iff (refusal x = some id) (refusal_some_iff x id)

end KoreLean.P1.Spec
