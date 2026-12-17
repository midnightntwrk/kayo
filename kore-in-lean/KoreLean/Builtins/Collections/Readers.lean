import KoreLean.Builtins.Collections.Items
import KoreLean.Builtins.Bytes

namespace KoreLean.Builtin.Collections

theorem Items.reflect_at {M : Model} {ρ : Valuation M} {accept cmp}
    (a : Items M ρ accept cmp) {p q : Pat} {b : Bool}
    (hp : accept p = true) (hq : accept q = true) (test : cmp p q = some b)
    {x y : M.Val} (hx : IsItem ρ p x) (hy : IsItem ρ q y) :
    b = true ↔ x = y := by
  rw [hx.unique (a.isItem hp), hy.unique (a.isItem hq)]
  exact a.reflects _ _ hp hq _ test

namespace Reader

def combine (a b : Reader) : Reader where
  accept := fun sig rs p => a.accept sig rs p || b.accept sig rs p
  compare := fun sig rs p q =>
    if p = q then some true
    else if a.accept sig rs p = true ∧ a.accept sig rs q = true then a.compare sig rs p q
    else if b.accept sig rs p = true ∧ b.accept sig rs q = true then b.compare sig rs p q
    else none
  spec := fun sig c M => a.spec sig c M ∧ b.spec sig c M

theorem combine_sound {a b : Reader} (sa : a.Sound) (sb : b.Sound) :
    (a.combine b).Sound := by
  intro sig rs c ext M sorted laws ρ typed
  change a.spec sig c M ∧ b.spec sig c M at laws
  obtain ⟨left⟩ := sa sig rs c ext M sorted laws.1 ρ typed
  obtain ⟨right⟩ := sb sig rs c ext M sorted laws.2 ρ typed
  apply evidence
  · intro p hp
    change (a.accept sig rs p || b.accept sig rs p) = true at hp
    rw [Bool.or_eq_true] at hp
    exact hp.elim (fun h => ⟨_, left.isItem h⟩) (fun h => ⟨_, right.isItem h⟩)
  · intro p q answer test x y hx hy
    simp only [combine] at test
    split at test
    next same =>
      subst q
      exact ⟨fun _ => hx.unique hy, fun _ => (Option.some.inj test).symm⟩
    next =>
      split at test
      next both => exact left.reflect_at both.1 both.2 test hx hy
      next =>
        split at test
        next both => exact right.reflect_at both.1 both.2 test hx hy
        next => contradiction

def variables : Reader where
  accept := fun sig _ p => match p with
    | .var x => decide (x.isSet = false ∧ x.ty = item ∧ sig.sortOK [] item = true)
    | _ => false
  compare := fun _ _ _ _ => none
  spec := fun _ _ _ => True

theorem variables_sound : variables.Sound := by
  intro sig rs c ext M sorted laws ρ typed
  apply evidence
  · intro p hp
    cases p with
    | var x =>
      simp only [variables, decide_eq_true_eq] at hp
      obtain ⟨elem, ty, valid⟩ := hp
      have eq : x.ty.subst KSort.var = item := (KSort.subst_id _).trans ty
      have s : sig.sortOK [] (x.ty.subst KSort.var) = true := by rw [eq]; exact valid
      have value := (typed x s).1
      rw [eq] at value
      exact ⟨_, value, fun z => (Model.elem_iff elem).trans eq_comm⟩
    | _ => contradiction
  · intro p q b test
    contradiction

def boolCodec : Literal.Codec booleans where
  read := Scalar.bool?
  write := fun b => toString (b : Bool)
  parsed := fun _ _ h => .bool h
  written := fun b => .printBool b

def stringCodec : Literal.Codec strings where
  read := some
  write := id
  parsed := by
    intro t x h
    have eq : t = x := Option.some.inj h
    subst x
    exact .text t
  written := fun s => .text s

def standard : Reader :=
  variables.combine ((injected Bytes.intCodec).combine
    ((injected boolCodec).combine (injected stringCodec)))

theorem standard_sound : standard.Sound :=
  combine_sound variables_sound (combine_sound (injected_sound Bytes.intCodec)
    (combine_sound (injected_sound boolCodec) (injected_sound stringCodec)))

end Reader
end KoreLean.Builtin.Collections
