import KoreLean.Schemas.Slots
import KoreLean.Proofs.Monotone.Polarity

namespace KoreLean.Schemas

def hole (x : Var) (up : Bool) : Pat := if up then .top x.ty else .bot x.ty

def plugging (x : Var) (up : Bool) : Var → Option Pat :=
  fun y => if y = x then some (hole x up) else none

def plug (x : Var) (up : Bool) (p : Pat) : Pat := p.subst KSort.var (plugging x up)

def Instance.plug (i : Instance) (x : Var) (up : Bool) : Instance :=
  ⟨i.source, i.sort, Schemas.plug x up i.lhs, Schemas.plug x up i.rhs, Schemas.plug x up i.blocker,
    i.pick⟩

def Instance.permits (i : Instance) (x : Var) (up : Bool) : Bool :=
  (i.lhs.polarity x).permits up && (i.rhs.polarity x).permits up &&
    (i.blocker.polarity x).permits up

def fill : Nat → Instance → Instance
  | 0, i => i
  | n + 1, i =>
    match i.freeVars.find? Var.isSet with
    | none => i
    | some x =>
      if i.permits x true then fill n (i.plug x true)
      else if i.permits x false then fill n (i.plug x false)
      else i

def settle (rs : Readings) (i : Instance) : Instance :=
  if rs.lookup "rewrite-free-set-variable" == some "model-condition" then
    fill i.freeVars.length i
  else i

inductive Fills : Instance → Instance → Prop
  | same (i : Instance) : Fills i i
  | step {i j : Instance} (x : Var) (up : Bool) (free : x ∈ i.freeVars) (set : x.isSet = true)
      (ok : i.permits x up = true) (rest : Fills (i.plug x up) j) : Fills i j

theorem fill_fills (n : Nat) (i : Instance) : Fills i (fill n i) := by
  induction n generalizing i with
  | zero => exact .same i
  | succ n ih =>
    unfold fill
    split
    · exact .same i
    next x found =>
      have free := List.mem_of_find?_eq_some found
      have set := List.find?_some found
      split
      next up => exact .step x true free set up (ih _)
      next =>
        split
        next down => exact .step x false free set down (ih _)
        next => exact .same i

theorem settle_fills (rs : Readings) (i : Instance) : Fills i (settle rs i) := by
  unfold settle
  split
  · exact fill_fills _ i
  · exact .same i

theorem Fills.source {i j : Instance} (h : Fills i j) : j.source = i.source := by
  induction h with
  | same => rfl
  | step _ _ _ _ _ _ ih => exact ih

theorem Fills.sort {i j : Instance} (h : Fills i j) : j.sort = i.sort := by
  induction h with
  | same => rfl
  | step _ _ _ _ _ _ ih => exact ih

theorem Fills.pick {i j : Instance} (h : Fills i j) : j.pick = i.pick := by
  induction h with
  | same => rfl
  | step _ _ _ _ _ _ ih => exact ih

theorem Fills.env {i j : Instance} (h : Fills i j) : j.env = i.env := by
  unfold Instance.env
  rw [h.pick, h.sort, h.source]

theorem Fills.fits {i j : Instance} (h : Fills i j) (σ : SortEnv) : j.Fits σ ↔ i.Fits σ := by
  unfold Instance.Fits
  rw [h.env, h.source]

end KoreLean.Schemas
