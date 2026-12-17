import KoreLean.Proofs.RuleAliases
import KoreLean.Proofs.Diagnostic.Ends

namespace KoreLean.Parser.RuleAliases

def written (text : String) (x : Request) : Alias.Written := ⟨x,singletons text⟩

private theorem selected_rules {x y : Request} (ok : expandRules? x = some y) :
    Alias.ruleImage x = y := by
  unfold Alias.ruleImage
  unfold expandRules? at ok
  split at ok
  next m one =>
    dsimp only at ok ⊢
    split at ok
    · contradiction
    cases test : m.sentences.any (fun s => (rule? m.sentences (aliases m.sentences).length s).isSome) <;>
      simp only [test, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at ok ⊢ <;>
      split at ok <;> first | contradiction | exact Option.some.inj ok
  next several =>
    dsimp only at ok
    split at ok
    · contradiction
    exact Option.some.inj ok

theorem meaning {text root start : String} {rs : Readings} {x y : Request}
    (ok : read text root start rs = .ok (.accepted x y)) :
    (written text x).meaning = some y := by
  unfold read at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  next z out =>
    split at ok
    · cases Except.ok.inj ok
    cases Except.ok.inj ok
    unfold elaborate at out
    split at out
    case isFalse => contradiction
    unfold elaborateModule at out
    split at out
    · contradiction
    next mid elim =>
      split at out
      · contradiction
      split at out
      · contradiction
      next result expand =>
        split at out
        · contradiction
        split at out
        · contradiction
        cases Except.ok.inj out
        change (eliminate? (theoryInput text x)).map Alias.ruleImage = _
        rw [elim, Option.map_some, selected_rules expand]
  all_goals cases Except.ok.inj ok

theorem transfer {text root start : String} {rs : Readings} {x y : Request}
    (ok : read text root start rs = .ok (.accepted x y)) (std : Standard) :
    ((written text x).hasModel std ↔ P3 std y) ∧
    (∀ f s a b, (written text x).transition std f s a b ↔
      f.Realizes std y ∧ f.Transition s a b) ∧
    (∀ fs, (written text x).finals std fs ↔ P2 std y fs) :=
  ⟨Alias.models (meaning ok), Alias.transitions (meaning ok), Alias.finals (meaning ok)⟩

theorem empty_argument {u : Var} {σ : SortEnv} {M : Model} {ρ : Valuation M}
    (set : u.isSet = true) (empty : ∀ z, ¬ρ.sets u z)
    {ps : List Pat} (mem : .var u ∈ ps) (vs : List M.Val) : ¬M.denoteArgs σ ρ ps vs := by
  induction ps generalizing vs with
  | nil => contradiction
  | cons p ps ih =>
    rintro ⟨a,as,_,ha,rest⟩
    rcases List.mem_cons.mp mem with rfl | later
    · exact empty a (by simpa [Model.denote,set] using ha)
    · exact ih later as rest

theorem set_source_no_model {std : Standard} {x : Request} {u : Var} {d : SymbolDecl}
    {h : Head} {t : KSort} {ps : List Pat} {q : Pat} (set : u.isSet = true)
    (mem : .var u ∈ ps)
    (decl : Sentence.aliasDecl d (.app h ps) (.bin .rewrites t (.var u) q) ∈ x.signature.sentences)
    {σ : SortEnv} (ground : GroundEnv x.signature d.params σ)
    (valid : x.signature.sortOK [] (t.subst σ) = true) : ¬P3 std x := by
  rintro ⟨M,c,k,_,law⟩
  obtain ⟨z,hz⟩ := law.text.sorted.nonempty _ valid
  obtain ⟨ρ,sorted⟩ := Exec.valuation_exists law.text.sorted σ z
  let η : Valuation M := ⟨ρ.elem,fun _ _ => False⟩
  have good : η.Sorted x.signature σ := fun v hv => ⟨(sorted v hv).1,fun _ h => False.elim h⟩
  have hit : M.denote σ η (.bin .rewrites t (.var u) q) z :=
    ⟨hz,fun h => False.elim (by simp [Model.denote,set,η] at h)⟩
  obtain ⟨vs,args,_⟩ := (law.text.aliases _ _ _ decl σ ground η good z).mpr hit
  exact empty_argument (ρ := η) set (fun _ => id) mem vs args

/-- A set formal anywhere makes the left side empty. An element
source fails away from its assigned value, so the rewrite holds there. -/
theorem set_formal_no_model_of_pair {std : Standard} {x : Request} {u v : Var}
    {d : SymbolDecl} {h : Head} {t : KSort} {ps : List Pat} {q : Pat}
    (set : u.isSet = true) (mem : .var u ∈ ps) (element : v.isSet = false)
    (decl : Sentence.aliasDecl d (.app h ps) (.bin .rewrites t (.var v) q) ∈ x.signature.sentences)
    {σ : SortEnv} (ground : GroundEnv x.signature d.params σ)
    (pair : ∀ f : Frame, f.Realizes std x →
      ∃ a b, f.M.carrier (t.subst σ) a ∧ f.M.carrier (t.subst σ) b ∧ a ≠ b) :
    ¬P3 std x := by
  rintro ⟨M,c,k,ext,law⟩
  obtain ⟨a,b,ha,hb,ne⟩ := pair ⟨std,x.signature,c,M,k⟩ ⟨rfl,rfl,ext,law⟩
  obtain ⟨ρ,sorted⟩ := Exec.valuation_exists law.text.sorted σ a
  let η : Valuation M := ⟨ρ.elem,fun _ _ => False⟩
  have good : η.Sorted x.signature σ := fun w hw => ⟨(sorted w hw).1,fun _ h => False.elim h⟩
  have outside : ∃ z, M.carrier (t.subst σ) z ∧ z ≠ η.elem v := by
    by_cases eq : a = η.elem v
    · exact ⟨b,hb,eq ▸ Ne.symm ne⟩
    exact ⟨a,ha,eq⟩
  obtain ⟨z,hz,away⟩ := outside
  have hit : M.denote σ η (.bin .rewrites t (.var v) q) z :=
    ⟨hz,fun h => False.elim (away (by simpa [Model.denote,element] using h))⟩
  obtain ⟨vs,args,_⟩ := (law.text.aliases _ _ _ decl σ ground η good z).mpr hit
  exact empty_argument (ρ := η) set (fun _ => id) mem vs args

def singleton : Model where
  Val := Unit
  carrier _ _ := True
  rel _ _ _ := False
  token _ _ _ := False
  step _ _ _ := False

theorem set_target_counterexample (sig : Signature) (d : SymbolDecl) (h : Head) (t : KSort)
    (x u : Var) (element : x.isSet = false) :
    singleton.Defines sig d (.app h [.var x,.var u]) (.bin .rewrites t (.var x) (.var u)) := by
  intro σ _ ρ _ z
  constructor
  · rintro ⟨_,_,bad⟩
    contradiction
  · rintro ⟨_,step⟩
    have here : singleton.denote σ ρ (.var x) z := by
      rw [Model.denote, element]
      exact Subsingleton.elim (α := Unit) _ _
    obtain ⟨_,bad,_⟩ := step here
    contradiction

end KoreLean.Parser.RuleAliases
