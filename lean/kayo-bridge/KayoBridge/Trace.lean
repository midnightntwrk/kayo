import KayoBridge.Machine
import KayoBridge.Model

namespace KayoBridge.Trace
open KoreLean KoreLean.Bridge

variable {n : Nat}

def next (i : Fin (n + 1)) : Option (Fin (n + 1)) :=
  if h : i.val < n then some ⟨i.val + 1, by omega⟩ else none

def chart (root : String) (n : Nat) : Chart (Fin (n + 1)) where
  root := root
  states := List.finRange (n + 1)
  complete := List.mem_finRange
  label := fun i => ("LblTrace" ++ root) ++ i.val.repr
  distinct := fun {_ _} h => Fin.ext (Nat.repr_injective ((String.append_right_inj ("LblTrace" ++ root)).mp h))
  start := 0
  next := next

variable {root : String} {i j : Fin (n + 1)}

theorem edge (h : (chart root n).view.step i j) :
    ∃ k : Fin n, i = k.castSucc ∧ j = k.succ := by
  change next i = some j at h
  unfold next at h
  split at h
  · next lt => exact ⟨⟨i, lt⟩, rfl, (Option.some.inj h).symm⟩
  · contradiction

theorem preserved {α : Type} {R : α → α → Prop} {I : α → Prop}
    (read : Fin (n + 1) → α) (steps : ∀ k : Fin n, R (read k.castSucc) (read k.succ))
    (pres : KayoSpec.Preserved R I) :
    KayoSpec.Preserved (chart root n).view.step (I ∘ read) := by
  intro a b h
  obtain ⟨k, rfl, rfl⟩ := edge h
  exact pres (steps k)

theorem duration (root : String) (n t : Nat) :
    Duration Model.standard (chart root n).request t ↔ t = n := by
  let m := chart root n
  let rank := fun k : Fin (n + 1) => n - k.val
  have unit : ∀ a b, m.view.step a b → rank a = rank b + 1 := by
    intro a b h
    obtain ⟨k, rfl, rfl⟩ := edge h
    simp only [rank, Fin.val_castSucc, Fin.val_succ]
    omega
  have advance (a : Fin (n + 1)) (lt : a.val < n) : ∃ b, m.view.step a b :=
    ⟨⟨a.val + 1, by omega⟩, show next a = _ from dite_eq_left lt⟩
  have stop : ∀ a, KayoSpec.Terminal m.view.step a → rank a = 0 := by
    intro a h
    by_cases lt : a.val < n
    · obtain ⟨b, e⟩ := advance a lt
      exact False.elim (h e)
    · exact Nat.sub_eq_zero_of_le (Nat.le_of_not_gt lt)
  have progress : KayoSpec.Progress m.view.step (fun _ => True) (KayoSpec.Terminal m.view.step) := by
    intro a _
    by_cases lt : a.val < n
    · exact .inr (advance a lt)
    · left
      intro b h
      obtain ⟨k, rfl, _⟩ := edge h
      exact lt k.isLt
  exact transfer_termination_duration m.checked.client m.checked.hasStart rank unit stop
    (finish_of_progress (rank := rank) (by intro a b h; rw [unit a b h]; exact Nat.lt_succ_self _) progress
      (fun _ _ _ _ => trivial) trivial) t

/-- Generic bounded run-trace replay used to certify every adjacent pair of a trace in `O(1)`
proof-term size without per-step `Fin.cases` expansion (`CA-09`).
`stepOut c = some (some (nxt, ev))` encodes a rule step, `some none` encodes no rule enabled
(`.propNone`), and `none` stops replay. -/
def replayTrace {Cfg Ev StepRec : Type}
    (cfgOf : StepRec → Cfg)
    (mkRec : Cfg → Option Ev → StepRec)
    (stepOut : Cfg → Option (Option (Cfg × Option Ev)))
    (handleOut : Cfg → Option (Cfg × Option Ev)) :
    Nat → StepRec → List StepRec
  | 0, cur => [cur]
  | n + 1, cur =>
    match stepOut (cfgOf cur) with
    | some (some (nxt, ev)) =>
      cur :: replayTrace cfgOf mkRec stepOut handleOut n (mkRec nxt ev)
    | some none =>
      match handleOut (cfgOf cur) with
      | some (nxt, ev) =>
        cur :: replayTrace cfgOf mkRec stepOut handleOut n (mkRec nxt ev)
      | none => [cur]
    | none => [cur]

theorem replayTrace_head {Cfg Ev StepRec : Type}
    (cfgOf : StepRec → Cfg)
    (mkRec : Cfg → Option Ev → StepRec)
    (stepOut : Cfg → Option (Option (Cfg × Option Ev)))
    (handleOut : Cfg → Option (Cfg × Option Ev))
    (n : Nat) (cur : StepRec) :
    ∃ rest, replayTrace cfgOf mkRec stepOut handleOut n cur = cur :: rest := by
  cases n with
  | zero => exact ⟨[], rfl⟩
  | succ k =>
    unfold replayTrace
    cases stepOut (cfgOf cur) with
    | none => exact ⟨[], rfl⟩
    | some opt =>
      cases opt with
      | some pair => exact ⟨_, rfl⟩
      | none =>
        cases handleOut (cfgOf cur) with
        | none => exact ⟨[], rfl⟩
        | some pair => exact ⟨_, rfl⟩

theorem replayTrace_steps {Cfg Ev StepRec : Type}
    (cfgOf : StepRec → Cfg)
    (mkRec : Cfg → Option Ev → StepRec)
    (cfg_mkRec : ∀ c ev, cfgOf (mkRec c ev) = c)
    (stepOut : Cfg → Option (Option (Cfg × Option Ev)))
    (handleOut : Cfg → Option (Cfg × Option Ev))
    (rel : Cfg → Cfg → Prop)
    (stepSound : ∀ {a b ev}, stepOut a = some (some (b, ev)) → rel a b)
    (handleSound : ∀ {a b ev}, stepOut a = some none → handleOut a = some (b, ev) → rel a b) :
    ∀ {n : Nat} {cur : StepRec} {tr : List StepRec},
      replayTrace cfgOf mkRec stepOut handleOut n cur = tr →
      ∀ (i : Nat) (h : i + 1 < tr.length),
        rel (cfgOf (tr.get ⟨i, Nat.lt_of_succ_lt h⟩)) (cfgOf (tr.get ⟨i + 1, h⟩)) := by
  intro n
  induction n with
  | zero =>
    intro cur tr h i hi
    subst h
    simp [replayTrace] at hi
  | succ k ih =>
    intro cur tr h i hi
    dsimp only [replayTrace] at h
    cases hst : stepOut (cfgOf cur) with
    | none =>
      simp only [hst] at h
      subst h
      simp at hi
    | some opt =>
      cases opt with
      | some pair =>
        rcases pair with ⟨nxt, ev⟩
        simp only [hst] at h
        subst h
        cases i with
        | zero =>
          obtain ⟨rest, hrest⟩ := replayTrace_head cfgOf mkRec stepOut handleOut k (mkRec nxt ev)
          simp only [hrest, List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ]
          simpa [cfg_mkRec] using stepSound hst
        | succ j =>
          exact ih rfl j (Nat.lt_of_succ_lt_succ hi)
      | none =>
        simp only [hst] at h
        cases hh : handleOut (cfgOf cur) with
        | none =>
          simp only [hh] at h
          subst h
          simp at hi
        | some pair =>
          rcases pair with ⟨nxt, ev⟩
          simp only [hh] at h
          subst h
          cases i with
          | zero =>
            obtain ⟨rest, hrest⟩ := replayTrace_head cfgOf mkRec stepOut handleOut k (mkRec nxt ev)
            simp only [hrest, List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ]
            simpa [cfg_mkRec] using handleSound hst hh
          | succ j =>
            exact ih rfl j (Nat.lt_of_succ_lt_succ hi)

end KayoBridge.Trace
