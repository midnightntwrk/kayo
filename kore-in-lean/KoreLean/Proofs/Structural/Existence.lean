import KoreLean.Proofs.Backend
import KoreLean.Rulings.Existence
import KoreLean.Backend.Runtime

namespace KoreLean.Rulings.Existence
open Exec

variable {sig : Signature} {op : Operation} {M : Model}
  {x : Request} {std : Standard} {w : Frame} {ρ : Valuation w.M} {host : Builtin.Host}

theorem instance_sound (model : M.Sorted sig) {f : Formula}
    (fact : factAxiom sig f = true → M.Satisfies sig f)
    (ok : instanceAt sig op f = true) : M.Total op := by
  unfold instanceAt at ok
  dsimp only at ok
  split at ok
  next t v s u _ g ps _ =>
    split at ok
    next vs found =>
      simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,List.all_eq_true,
        decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨⟨⟨⟨active,ground⟩,ty⟩,kind⟩,elem⟩,fresh⟩,shape⟩,eq⟩ := ok
      have result : sig.result? f.body = some t := by rw [shape]; rfl
      have sat := Written.holds_at (fact active) result (σ := KSort.inst f.params
        (op.result :: op.head.sorts)) ground
      rw [shape] at sat
      have law := Written.functional sat (h := g) (vs := vs) (.inl ⟨rfl,rfl⟩)
        ty model kind elem fresh
      rw [eq] at law
      exact law.1
    next => contradiction
  next => contradiction

theorem total (valid : P1.Answerable x) (hw : w.Realizes std x)
    (prof : Written.Profiled x.signature op)
    (ok : ((Context.make x host).total op.head || schema (Context.make x host) op.head) = true) :
    w.M.Total op := by
  rcases Bool.or_eq_true_iff.mp ok with plain|written
  · rw [← hw.2.1] at prof
    exact Context.total_sound (host := host) valid hw prof plain
  let b := Written.Indexed.of_frame valid hw
  unfold schema at written
  have out : (Context.make x host).sig.profile? op.head = some (op.args,op.result) := prof.1
  rw [out] at written
  obtain ⟨_,g,mem,found⟩ := (by simpa only [Bool.and_eq_true,Option.any_some,List.any_eq_true]
    using written : (!op.head.sorts.isEmpty) = true ∧
      ∃ g ∈ (Context.make x host).sig.axioms, instanceAt (Context.make x host).sig op g = true)
  exact instance_sound b.sorted (b.axioms g mem) found

theorem inhabited (support : Backend.runtime.Supports std)
    (valid : P1.Answerable x) (hw : w.Realizes std x) (sorted : ρ.Sorted x.signature KSort.var)
    {p : Pat} (typed : p.every (P1.nodeOK x.signature []) = true) {fuel : Nat}
    (ok : live (Context.make x (Backend.runtime.host x)) fuel p = true) :
    Inhabits (w.M.denotes ρ p) := by
  have b := Backend.runtime_sound.basis support valid w hw
  induction fuel generalizing p with
  | zero => exact b.inhabited ρ sorted p typed ok
  | succ n ih =>
    simp only [live] at ok
    rcases Bool.or_eq_true_iff.mp ok with plain|app
    · exact b.inhabited ρ sorted p typed plain
    split at app
    next h ps =>
      obtain ⟨ts,s,prof,args,kids⟩ := Context.app_profile typed
      obtain ⟨full,children⟩ := Bool.and_eq_true_iff.mp app
      have each : ∀ q ∈ ps, Inhabits (w.M.denotes ρ q) :=
        fun q m => ih (kids q m) (List.all_eq_true.mp children q m)
      obtain ⟨xs,hx⟩ : Inhabits (w.M.denoteArgs KSort.var ρ ps) := by
        clear args kids typed children ok app
        induction ps with
        | nil => exact ⟨[],rfl⟩
        | cons q qs step =>
          obtain ⟨a,ha⟩ := each q (.head _)
          obtain ⟨as,rest⟩ := step (fun r m => each r (.tail _ m))
          exact ⟨a::as,a,as,rfl,ha,rest⟩
      have tx := b.model.args_of_every _ _ kids args ρ sorted xs hx
      obtain ⟨v,hv⟩ := total (host := Backend.runtime.host x) valid hw prof full xs tx
      exact ⟨v,xs,hx,by rw [Head.subst_id]; exact hv⟩
    next => contradiction

theorem drop_sound (support : Backend.runtime.Supports std)
    (valid : P1.Answerable x) (hw : w.Realizes std x) (sorted : ρ.Sorted x.signature KSort.var)
    {p out : Pat} (ok : drop (Context.make x (Backend.runtime.host x)) p = some out) :
    w.M.denotes ρ p = w.M.denotes ρ out := by
  unfold drop at ok
  split at ok
  next =>
    split at ok
    next good =>
      cases Option.some.inj ok
      simp only [Bool.and_eq_true,beq_iff_eq] at good
      obtain ⟨⟨⟨ty,nodes⟩,typed⟩,live⟩ := good
      have present := inhabited support valid hw sorted typed live
      have b := Backend.runtime_sound.basis support valid w hw
      funext z
      apply propext
      refine ⟨fun h => h.1,fun h => ⟨h,?_,present⟩⟩
      rw [KSort.subst_id]
      exact b.model.of_every _ _ nodes ty ρ sorted z h
    next => contradiction
  next => contradiction

end KoreLean.Rulings.Existence
