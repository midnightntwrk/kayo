import KoreLean.Interpreter.Facts
import KoreLean.Proofs.Scope.Lookup

namespace KoreLean.Exec.Equation

private theorem added {α : Type} {m : Std.HashMap String (List α)} {key name : String} {a b : α}
    (mem : a ∈ (m.insert key (b :: m.getD key [])).getD name []) :
    a = b ∨ a ∈ m.getD name [] := by
  rw [Std.HashMap.getD_insert] at mem
  split at mem
  · rename_i same
    have eq := eq_of_beq same
    subst key
    exact List.mem_cons.mp mem
  · exact .inr mem

private theorem added_when {α : Type} {m : Std.HashMap String (List α)} {key name : String}
    {a b : α} {check : Bool}
    (mem : a ∈ (if check then m.insert key (b :: m.getD key []) else m).getD name []) :
    a = b ∨ a ∈ m.getD name [] := by
  split at mem
  · exact added mem
  · exact .inr mem

variable {name : String} {eqn : Equation} {sig : Signature} {rs : Readings}
  {q : Priority.Consult}

private theorem from_sentences (blocked : Std.HashSet String) (ss : List Sentence) (m : Index)
    (mem : eqn ∈ (ss.foldr (indexStep q blocked) m).getD name []) :
    (∃ s ∈ ss, candidate? q s = some eqn) ∨ eqn ∈ m.getD name [] := by
  induction ss with
  | nil => exact .inr mem
  | cons s ss ih =>
    have step : candidate? q s = some eqn ∨
        eqn ∈ (ss.foldr (indexStep q blocked) m).getD name [] := by
      rw [List.foldr_cons, indexStep] at mem
      cases chosen : candidate? q s with
      | none =>
        rw [chosen] at mem
        exact .inr mem
      | some v =>
        simp only [chosen] at mem
        split at mem
        · exact .inr mem
        · rcases added mem with rfl | old
          · first | exact .inl rfl | exact .inl chosen
          · exact .inr old
    rcases step with hit | old
    · exact .inl ⟨s, .head _, hit⟩
    · rcases ih old with ⟨t, ht, found⟩ | base
      · exact .inl ⟨t, .tail _ ht, found⟩
      · exact .inr base

private theorem from_inserted (blocked : Std.HashSet String) (es : List Equation) (m : Index)
    (mem : eqn ∈ (es.foldr (insertEquation blocked) m).getD name []) :
    eqn ∈ es ∨ eqn ∈ m.getD name [] := by
  induction es with
  | nil => exact .inr mem
  | cons e es ih =>
    rw [List.foldr_cons, insertEquation] at mem
    dsimp only at mem
    split at mem
    · rcases ih mem with hit | base
      · exact .inl (.tail _ hit)
      · exact .inr base
    · rcases added mem with rfl | old
      · exact .inl (.head _)
      · rcases ih old with hit | base
        · exact .inl (.tail _ hit)
        · exact .inr base

private theorem from_derived (groups : EquationOrder.Families) (blocked : Std.HashSet String)
    (ss : List Sentence)
    (mem : eqn ∈ (ss.foldr (derivedStep sig rs groups blocked) {}).getD name []) :
    ∃ f, Sentence.ax f ∈ ss ∧ EquationOrder.usable rs groups (.ax f) = true ∧
      eqn ∈ derived sig (selected rs) f := by
  induction ss with
  | nil => simp [Std.HashMap.getD_empty] at mem
  | cons s ss ih =>
    rw [List.foldr_cons] at mem
    cases s with
    | ax f =>
      rw [derivedStep] at mem
      split at mem
      · rename_i ok
        rcases from_inserted blocked _ _ mem with hit | old
        · exact ⟨f, .head _, (Bool.and_eq_true_iff.mp ok).1, hit⟩
        · obtain ⟨g, hg, safe, found⟩ := ih old
          exact ⟨g, .tail _ hg, safe, found⟩
      · obtain ⟨g, hg, safe, found⟩ := ih mem
        exact ⟨g, .tail _ hg, safe, found⟩
    | _ =>
      simp only [derivedStep] at mem
      obtain ⟨g, hg, safe, found⟩ := ih mem
      exact ⟨g, .tail _ hg, safe, found⟩

theorem index_origin {entries : List Equation}
    (found : (semanticIndex sig rs (EquationOrder.families sig))[name]? = some entries) (mem : eqn ∈ entries) :
    (∃ f ∈ Units.laws sig, P1.patternOK sig f.params f.body = true ∧
      candidate? (selected rs) (.ax f) = some eqn) ∨
    (∃ s ∈ sig.sentences, retain (CellErratum.plan sig) s = true ∧ ∃ prepared,
      EquationOrder.prepare? sig rs (EquationOrder.families sig) s = some prepared ∧
      candidate? (selected rs) prepared = some eqn) ∨
    ∃ f, Sentence.ax f ∈ sig.sentences ∧ retain (CellErratum.plan sig) (.ax f) = true ∧
      EquationOrder.usable rs (EquationOrder.families sig) (.ax f) = true ∧
      eqn ∈ derived sig (selected rs) f := by
  have hit : eqn ∈ (semanticIndex sig rs (EquationOrder.families sig)).getD name [] := by
    rw [Std.HashMap.getD_eq_getD_getElem?, found]
    exact mem
  unfold semanticIndex at hit
  rcases from_sentences _ _ _ hit with ⟨prepared, seen, picked⟩ | base
  · rcases List.mem_append.mp seen with added | written
    · obtain ⟨f, mem, rfl⟩ := List.mem_map.mp added
      obtain ⟨source, checked⟩ := List.mem_filter.mp mem
      exact .inl ⟨f, source, checked, picked⟩
    · obtain ⟨s, mem, compiled⟩ := List.mem_filterMap.mp written
      obtain ⟨mem, _⟩ := List.mem_filter.mp mem
      obtain ⟨source, kept⟩ := List.mem_filter.mp mem
      exact .inr (.inl ⟨s, source, kept, prepared, compiled, picked⟩)
  · obtain ⟨f, seen, safe, picked⟩ := from_derived _ _ _ base
    obtain ⟨source, kept⟩ := List.mem_filter.mp seen
    exact .inr (.inr ⟨f, source, kept, safe, picked⟩)

variable {small : String}

def overloadOptions (sig : Signature) (q : Priority.Consult) (f : Formula) : List Equation :=
  (candidate? q (.ax f)).toList ++ derived sig q f ++ mirrored sig q f

private theorem overload_push {m : OverloadIndex} {f : Formula}
    (hit : (small, eqn) ∈ (overloadStep sig q m f).getD name []) :
    eqn ∈ overloadOptions sig q f ∨ (small, eqn) ∈ m.getD name [] := by
  unfold overloadStep at hit
  split at hit
  · rename_i small' big _
    dsimp only at hit
    split at hit
    · rename_i v found
      rcases added hit with eq | old
      · have same : eqn = v := congrArg Prod.snd eq
        subst eqn
        exact .inl (List.mem_of_find?_eq_some found)
      · exact .inr old
    · exact .inr hit
  · exact .inr hit

private theorem from_axioms (fs : List Formula) (m : OverloadIndex)
    (hit : (small, eqn) ∈ (fs.foldl (overloadStep sig q) m).getD name []) :
    (small, eqn) ∈ m.getD name [] ∨ ∃ f ∈ fs, eqn ∈ overloadOptions sig q f := by
  induction fs generalizing m with
  | nil => exact .inl hit
  | cons f fs ih =>
    rcases ih (overloadStep sig q m f) hit with step | ⟨g, hg, picked⟩
    · rcases overload_push step with picked | old
      · exact .inr ⟨f, .head _, picked⟩
      · exact .inl old
    · exact .inr ⟨g, .tail _ hg, picked⟩

theorem overload_origin {entries : List (String × Equation)}
    (found : (overloadIndex sig rs)[name]? = some entries) (mem : (small, eqn) ∈ entries) :
    ∃ f ∈ sig.axioms, CellErratum.retained sig f = true ∧ EquationOrder.direct rs (EquationOrder.families sig) f = true ∧
      eqn ∈ overloadOptions sig (selected rs) f := by
  have hit : (small, eqn) ∈ (overloadIndex sig rs).getD name [] := by
    rw [Std.HashMap.getD_eq_getD_getElem?, found]
    exact mem
  unfold overloadIndex buildOverloads at hit
  rcases from_axioms _ {} hit with bad | ⟨f, seen, picked⟩
  · rw [Std.HashMap.getD_empty] at bad
    exact False.elim (List.not_mem_nil bad)
  · obtain ⟨source, safe⟩ := List.mem_filter.mp seen
    obtain ⟨kept, direct⟩ := Bool.and_eq_true_iff.mp safe
    exact ⟨f, source, kept, direct, picked⟩

end KoreLean.Exec.Equation
