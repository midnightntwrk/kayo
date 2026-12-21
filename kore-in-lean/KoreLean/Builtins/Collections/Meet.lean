import KoreLean.Builtins.Collections.Meet.Sound
import KoreLean.Builtins.Collections

/-! The meet entry answers `concat(unit, p ∧ q)` for a written closed
    collection `q`. The unit operand keeps the query apart from every
    ordinary collection term, and the answer never leaves the region of `q`. -/

namespace KoreLean.Builtin.Collections.Meet

theorem good_iff {M : Model} {k : Kind} {r : Roles} {xs : Rows M.Val} :
    Good M ⟨k, r, item, item⟩ xs ↔ Ready k (M.carrier item) xs ∧ Valid k xs := by
  refine and_congr_left fun _ => forall_congr' fun e => imp_congr_right fun _ => ?_
  change M.carrier item e.1 ∧ (if k = .map then M.carrier item e.2 else e.1 = e.2) ↔ _
  by_cases map : k = .map
  · rw [ite_eq_left map]
    exact ⟨fun h => ⟨h.1, h.2, fun other => absurd map other⟩, fun h => ⟨h.1, h.2.1⟩⟩
  · rw [ite_eq_right map]
    exact ⟨fun h => ⟨h.1, h.2 ▸ h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2.2 map⟩⟩

/-- The library algebra at the item sort. -/
def Spec.ofAlgebra {M : Model} {k : Kind} {r : Roles} (A : Algebra M k r) :
    Spec M ⟨k, r, Collections.item, Collections.item⟩ where
  pack := A.pack
  permute := fun list xs ys good perm =>
    A.permute list xs ys (good_iff.mp good).1 (good_iff.mp good).2 perm
  unit := A.unit
  single := A.single
  binding := A.binding
  join := fun xs ys gx gy =>
    A.join xs ys (good_iff.mp gx).1 (good_iff.mp gy).1 (good_iff.mp gx).2 (good_iff.mp gy).2
  generated := fun z typed =>
    (A.generated z typed).elim fun xs h => ⟨xs, good_iff.mpr ⟨h.1, h.2.1⟩, h.2.2⟩
  faithful := fun xs ys gx gy =>
    A.faithful xs ys (good_iff.mp gx).1 (good_iff.mp gx).2 (good_iff.mp gy).1 (good_iff.mp gy).2

/-- A set or map above this size is left to the symbolic path. -/
def width : Nat := 12

def run (u : Runtime) (k : Kind) (c : Call) : Result :=
  match c.args with
  | [.app unit [], .bin .conj s p q] =>
    match roles? u.sig k s with
    | none => .unknown
    | some r =>
      let f : Shape := ⟨k, r, item, item⟩
      match read k r u.accept q with
      | none => .unknown
      | some rows =>
        if c.op.head = r.concat ∧ unit = r.unit ∧ q = write k r rows ∧
            status k u.cmp rows = some true ∧ (k = .list ∨ rows.length ≤ width) ∧
            u.sig.profile? r.elem = some (f.elemArgs, r.sort) ∧
            u.sig.profile? r.concat = some ([r.sort, r.sort], r.sort) ∧
            u.sig.result? p = some r.sort ∧ p.every (P1.nodeOK u.sig []) = true ∧
            u.sig.result? q = some r.sort ∧ q.every (P1.nodeOK u.sig []) = true then
          match f.solveBounded reach p rows with
          | some sols => .value (render r.sort q sols)
          | none => .unknown
        else .unknown
  | _ => .unknown

variable {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M} {c : Call}

theorem reading (a : Items M ρ u.accept u.cmp) {k : Kind} {r : Roles} {rows : Rows Pat}
    (ready : Ready k (fun q => u.accept q = true) rows)
    (valid : Valid k (liftRows a.value rows)) :
    Reading M ρ ⟨k, r, item, item⟩ a.value rows := by
  refine ⟨?_, valid⟩
  intro e he
  obtain ⟨left, right, same⟩ := ready e he
  refine ⟨a.exactValue _ left, a.exactValue _ right, ⟨a.typed _ left, ?_⟩, same⟩
  change if k = .map then M.carrier item (a.value e.2) else a.value e.1 = a.value e.2
  split
  · exact a.typed _ right
  next other => exact congrArg a.value (same other)

theorem run_correct (b : Basis u choice M ρ c)
    (hm : M.Sorted u.sig) (hρ : ρ.Sorted u.sig KSort.var) (k : Kind) :
    CorrectResult M ρ c (run u k c) := by
  unfold run
  split
  next unit s p q args =>
    cases role : roles? u.sig k s with
    | none => exact True.intro
    | some r =>
      obtain ⟨known, _⟩ := roles_sound role
      simp only
      cases found : read k r u.accept q with
      | none => exact True.intro
      | some rows =>
        simp only
        split
        next ok =>
          obtain ⟨head, rfl, rfl, valid, _, elemP, concatP, outP, nodesP, outQ, nodesQ⟩ := ok
          obtain ⟨g⟩ := b.laws.ops role
          let A := Spec.ofAlgebra g.toAlgebra
          obtain ⟨ready, _⟩ := read_sound g.toAlgebra b.atoms found
          have fine := reading (r := r) b.atoms ready ((status_sound b.atoms ready valid).mp rfl)
          split
          next sols bounded =>
            have whole := Shape.solveBounded_exact bounded
            subst whole
            change SameRegion (M.denotes ρ (.app c.op.head c.args)) _
            rw [args, head]
            exact A.meet hm hρ elemP concatP fine _ outP nodesP
              (hm.of_every _ _ nodesQ outQ ρ hρ)
          next => exact True.intro
        next => exact True.intro
  next => exact True.intro

def host (reader : Reader) : Host := fun sig rs c =>
  let u : Runtime := ⟨sig, rs, reader.accept sig rs, reader.compare sig rs, reader.index sig rs⟩
  if c.key = "LIST.concat" then run u .list c
  else if c.key = "SET.concat" then run u .set c
  else if c.key = "MAP.concat" then run u .map c
  else .unknown

def plugin (reader : Reader) : Plugin :=
  ⟨fun sig choice M => Collections.Laws sig choice M ∧ reader.spec sig choice M, host reader⟩

theorem plugin_sound {reader : Reader} (sound : reader.Sound) : (plugin reader).Sound := by
  intro sig rs choice ext M sorted spec h ps c ok ρ typed
  change Collections.Laws sig choice M ∧ reader.spec sig choice M at spec
  obtain ⟨atoms⟩ := sound sig rs choice ext M sorted spec.2 ρ typed
  let u : Runtime := ⟨sig, rs, reader.accept sig rs, reader.compare sig rs, reader.index sig rs⟩
  have b : Basis u choice M ρ c :=
    ⟨spec.1, ext, atoms, CheckedCall.of_call spec.1.index ok⟩
  change CorrectResult M ρ c (host reader sig rs c)
  unfold host
  split
  · exact run_correct b sorted typed .list
  · split
    · exact run_correct b sorted typed .set
    · split
      · exact run_correct b sorted typed .map
      · exact True.intro

end KoreLean.Builtin.Collections.Meet
