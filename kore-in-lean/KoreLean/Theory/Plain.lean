import KoreLean.Theory

/-! Consequences of checking every sentence in the selected signature. -/

namespace KoreLean

variable {sig : Signature} {f : Formula}

theorem Signature.axiom_occurs (hf : f ∈ sig.axioms) : Sentence.ax f ∈ sig.sentences := by
  unfold Signature.axioms at hf
  obtain ⟨sentence, hs, eq⟩ := List.mem_filterMap.mp hf
  cases sentence with
  | ax a =>
    have same : a = f := Option.some.inj eq
    subst a
    exact hs
  | _ => change (none : Option Formula) = some f at eq; cases eq

theorem unopposed_axiom (h : unopposed sig = true) (hf : f ∈ sig.axioms) :
    plainRule f = true ∧ hasAttr f.conventions "subsort" = false := by
  unfold unopposed at h
  have rule := List.all_eq_true.mp h _ (Signature.axiom_occurs hf)
  change (plainRule f && !hasAttr f.conventions "subsort"
      && !(hasAttr f.conventions "overload" || hasOverload f.conventions)) = true at rule
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at rule
  exact rule.1

theorem unopposed_no_assertion (h : unopposed sig = true) (hf : f ∈ sig.axioms) :
    asserted f = false := by
  have rule := (unopposed_axiom h hf).1
  cases body : f.body with
  | bin op _ _ _ =>
    cases op <;> simp [plainRule, asserted, body, isRule] at rule ⊢
  | _ => simp [plainRule, body] at rule

theorem unopposed_no_alias (h : unopposed sig = true) (d : SymbolDecl) (l r : Pat) :
    Sentence.aliasDecl d l r ∉ sig.sentences := by
  intro mem
  unfold unopposed at h
  exact Bool.false_ne_true (List.all_eq_true.mp h _ mem)

theorem unopposed_no_below (h : unopposed sig = true) {a b : KSort} :
    ¬ Below sig a b := by
  intro below
  induction below with
  | trans _ _ ih _ => exact ih
  | edge edge =>
    obtain ⟨g, hg, s, t, attr, _⟩ := edge
    have present : hasAttr g.conventions "subsort" = true := by
      unfold hasAttr
      exact List.any_eq_true.mpr ⟨_, attr, by simp⟩
    rw [(unopposed_axiom h hg).2] at present
    contradiction

/-- A clear signature meets the t396 default premise at each constructor,
    one whose law attribute is not in its declared form included. Its
    term model satisfies the attribute laws with that premise inhabited. -/
theorem OrdinaryConstructor.of_clear (h : unopposed sig = true) {d : SymbolDecl} {op : Operation}
    (decl : Declared sig d op) (mark : bare d.attrs "constructor" = true) :
    OrdinaryConstructor sig op := by
  have source : Sentence.symbol d ∈ sig.sentences := by
    obtain ⟨s, hs, eq⟩ := List.mem_filterMap.mp decl.1
    cases s with
    | symbol a => exact (Option.some.inj eq) ▸ hs
    | _ => contradiction
  have ok := List.all_eq_true.mp h _ source
  change (!lawForm d && !d.hooked && (!hasAttr d.attrs "sortInjection" && (!bare d.attrs "constructor" || stableConstructor d))) = true at ok
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
  have none {small big : String} : ¬ OverloadEdge sig small big := by
    rintro ⟨g, hg, attr⟩
    have rule := List.all_eq_true.mp h _ (Signature.axiom_occurs hg)
    change (plainRule g && !hasAttr g.conventions "subsort"
      && !(hasAttr g.conventions "overload" || hasOverload g.conventions)) = true at rule
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at rule
    have empty : overloadPairs g = [] := by
      simpa [hasOverload, overloadPairs] using rule.2.2
    rw [empty] at attr
    contradiction
  exact ⟨⟨d, decl, mark, ok.1.1⟩, fun _ => ⟨none, none⟩⟩

theorem ConstructorAt.of_clear {c : Choice} {f : Operation} (clear : unopposed sig = true)
    (ctor : isConstructor sig f) : ConstructorAt sig c f := by
  obtain ⟨d,decl,mark⟩ := ctor
  have source : Sentence.symbol d ∈ sig.sentences := by
    obtain ⟨s, hs, eq⟩ := List.mem_filterMap.mp decl.1
    cases s with
    | symbol a => exact (Option.some.inj eq) ▸ hs
    | _ => contradiction
  have ok := List.all_eq_true.mp clear _ source
  have yes := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).2
  exact ⟨d,decl,stableConstructor.sound (by simpa [mark] using yes) c⟩

end KoreLean
