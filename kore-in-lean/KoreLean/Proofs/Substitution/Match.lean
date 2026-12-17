import KoreLean.Interpreter.Equations
import KoreLean.Proofs.Substitution.Closed

/-! The equation matcher only needs congruence. Reconstruction is preserved
by later bindings, so a variable may occur more than once across arguments. -/

namespace KoreLean.Exec

namespace Bindings

def Extends (out env : Bindings) : Prop :=
  ∀ x v, env.lookup x = some v → out.lookup x = some v

def Checked (one : Pat → Bool) (env : Bindings) : Prop :=
  ∀ x v, env.lookup x = some v → x.isSet = false ∧ one v = true ∧ v.closed = true

variable {one : Pat → Bool} {env out more : Bindings} {x : Var} {v : Pat}

theorem Extends.refl (env : Bindings) : Extends env env := fun _ _ h => h

theorem Extends.trans (h : Extends more out) (g : Extends out env) : Extends more env :=
  fun x v hv => h x v (g x v hv)

theorem Extends.cons (miss : env.lookup x = none) (v : Pat) :
    Extends ((x, v) :: env) env := by
  intro y p hp
  by_cases eq : y = x
  · subst y
    rw [miss] at hp
    contradiction
  · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr eq]
    exact hp

theorem Checked.nil (one : Pat → Bool) : Checked one [] := by
  intro x v h
  contradiction

theorem Checked.cons (h : Checked one env) (hx : x.isSet = false)
    (hv : one v = true) (closed : v.closed = true) : Checked one ((x, v) :: env) := by
  intro y p hp
  by_cases eq : y = x
  · subst y
    rw [List.lookup_cons_self, Option.some.injEq] at hp
    subst p
    exact ⟨hx, hv, closed⟩
  · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr eq] at hp
    exact h y p hp

theorem Checked.closed (h : Checked one env) : Pat.ClosedRange (fun x => env.lookup x) :=
  fun x v hv => (h x v hv).2.2

end Bindings

open Bindings

private theorem matchUnchanged {one : Pat → Bool} {env out : Bindings} {p q : Pat}
    (ok : Checked one env)
    (hit : (if p == q && p.closed then some env else none) = some out) :
    Checked one out ∧ Extends out env ∧
      ∀ more, Extends more out → p.subst KSort.var (fun x => more.lookup x) = q := by
  split at hit
  next h =>
    obtain ⟨eq, closed⟩ := Bool.and_eq_true_iff.mp h
    have same := eq_of_beq eq
    subst q
    have sameEnv := Option.some.inj hit
    subst out
    exact ⟨ok, Extends.refl _, fun _ _ => Pat.subst_closed _ closed⟩
  next => contradiction

mutual
  theorem matchEquation_spec (one : Pat → Bool) (env : Bindings) (p q : Pat)
      (out : Bindings) (ok : Checked one env) (hit : matchEquation one env p q = some out) :
      Checked one out ∧ Extends out env ∧
        ∀ more, Extends more out → p.subst KSort.var (fun x => more.lookup x) = q := by
    cases p with
    | var x =>
      rw [matchEquation] at hit
      cases allowed : (!x.isSet && one q && q.closed) with
      | false =>
        rw [allowed] at hit
        change (none : Option Bindings) = some out at hit
        contradiction
      | true =>
        rw [allowed] at hit
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at allowed
        cases old : env.lookup x with
        | none =>
          rw [old] at hit
          have eq : (x, q) :: env = out := Option.some.inj hit
          subst out
          refine ⟨ok.cons allowed.1.1 allowed.1.2 allowed.2, Extends.cons old q, ?_⟩
          intro more ext
          simp only [Pat.subst, ext x q List.lookup_cons_self, Option.getD]
        | some v =>
          rw [old] at hit
          change (if v == q then some env else none) = some out at hit
          split at hit
          next hv =>
            have same := eq_of_beq hv
            subst v
            have eq := Option.some.inj hit
            subst out
            refine ⟨ok, Extends.refl _, ?_⟩
            intro more ext
            simp only [Pat.subst, ext x q old, Option.getD]
          next => contradiction
    | app h ps =>
      cases q with
      | app g qs =>
        rw [matchEquation] at hit
        split at hit
        next eq =>
          have same := eq_of_beq eq
          subst g
          obtain ⟨checked, ext, reconstruct⟩ :=
            matchEquationArgs_spec one env ps qs out ok hit
          refine ⟨checked, ext, ?_⟩
          intro more larger
          rw [Pat.subst, Head.subst_id, reconstruct more larger]
        next => contradiction
      | _ =>
        simp only [matchEquation] at hit
        exact matchUnchanged ok hit
    | _ =>
      simp only [matchEquation] at hit
      exact matchUnchanged ok hit

  theorem matchEquationArgs_spec (one : Pat → Bool) (env : Bindings) (ps qs : List Pat)
      (out : Bindings) (ok : Checked one env)
      (hit : matchEquationArgs one env ps qs = some out) :
      Checked one out ∧ Extends out env ∧
        ∀ more, Extends more out → Pat.substList KSort.var (fun x => more.lookup x) ps = qs := by
    cases ps with
    | nil =>
      cases qs with
      | nil =>
        have eq : env = out := Option.some.inj hit
        subst out
        exact ⟨ok, Extends.refl _, fun _ _ => rfl⟩
      | cons _ _ => simp [matchEquationArgs] at hit
    | cons p ps =>
      cases qs with
      | nil => simp [matchEquationArgs] at hit
      | cons q qs =>
        rw [matchEquationArgs] at hit
        change (matchEquation one env p q).bind
          (fun tmp => matchEquationArgs one tmp ps qs) = some out at hit
        obtain ⟨tmp, hdHit, tlHit⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨mid, first, headOk⟩ := matchEquation_spec one env p q tmp ok hdHit
        obtain ⟨checked, last, rest⟩ := matchEquationArgs_spec one tmp ps qs out mid tlHit
        refine ⟨checked, last.trans first, ?_⟩
        intro more larger
        rw [Pat.substList, headOk more (larger.trans last), rest more larger]
end

theorem matchEquation_reconstruct {one : Pat → Bool} {env : Bindings} {h : Head}
    {ps qs : List Pat} (hit : matchEquationArgs one [] ps qs = some env) :
    Checked one env ∧
      (Pat.app h ps).subst KSort.var (fun x => env.lookup x) = .app h qs := by
  obtain ⟨ok, _, subst⟩ := matchEquationArgs_spec one [] ps qs env (Checked.nil one) hit
  refine ⟨ok, ?_⟩
  rw [Pat.subst, Head.subst_id, subst env (Extends.refl _)]

mutual
  /-- A hint need not reconstruct the value. Its bindings are checked
      and extend the earlier ones, which is all a premise check uses. -/
  theorem matchHint_spec (one : Pat → Bool) (env : Bindings) (p q : Pat)
      (out : Bindings) (ok : Checked one env) (hit : matchHint one env p q = some out) :
      Checked one out ∧ Extends out env := by
    cases p with
    | bin op s a b =>
      cases op with
      | conj =>
        rw [matchHint] at hit
        obtain ⟨tmp, left, right⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨mid, first⟩ := matchHint_spec one env a q tmp ok left
        obtain ⟨checked, last⟩ := matchHint_spec one tmp b q out mid right
        exact ⟨checked, last.trans first⟩
      | _ =>
        simp only [matchHint] at hit
        obtain ⟨checked, ext, _⟩ := matchEquation_spec one env _ q out ok hit
        exact ⟨checked, ext⟩
    | app h ps =>
      cases q with
      | app g qs =>
        rw [matchHint] at hit
        split at hit
        next => exact matchHintArgs_spec one env ps qs out ok hit
        next => contradiction
      | _ =>
        simp only [matchHint] at hit
        obtain ⟨checked, ext, _⟩ := matchEquation_spec one env _ _ out ok hit
        exact ⟨checked, ext⟩
    | _ =>
      simp only [matchHint] at hit
      obtain ⟨checked, ext, _⟩ := matchEquation_spec one env _ q out ok hit
      exact ⟨checked, ext⟩

  theorem matchHintArgs_spec (one : Pat → Bool) (env : Bindings) (ps qs : List Pat)
      (out : Bindings) (ok : Checked one env)
      (hit : matchHintArgs one env ps qs = some out) :
      Checked one out ∧ Extends out env := by
    cases ps with
    | nil =>
      cases qs with
      | nil =>
        have eq : env = out := Option.some.inj hit
        subst out
        exact ⟨ok, Extends.refl _⟩
      | cons _ _ => simp [matchHintArgs] at hit
    | cons p ps =>
      cases qs with
      | nil => simp [matchHintArgs] at hit
      | cons q qs =>
        rw [matchHintArgs] at hit
        obtain ⟨tmp, head, tail⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨mid, first⟩ := matchHint_spec one env p q tmp ok head
        obtain ⟨checked, last⟩ := matchHintArgs_spec one tmp ps qs out mid tail
        exact ⟨checked, last.trans first⟩
end

end KoreLean.Exec
