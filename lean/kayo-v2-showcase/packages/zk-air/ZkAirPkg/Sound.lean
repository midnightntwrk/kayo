module

public import BatchedRvPkg.Proofs
public import ZkAirPkg.Air

namespace ZkAirPkg

open KayoPrelude CryptoSpec OptIrPkg BatchedRvPkg

variable {H : Hash}

theorem cycle1_next_length {e e' : Emu} {es : List Ev} (h : cycle1 H e = .next e' es) :
    e'.code.length < e.code.length := by
  obtain ⟨code, reg, mem, q⟩ := e
  cases code with
  | nil => cases h
  | cons i rest =>
    simp only [cycle1] at h
    split at h
    · cases h
      simp
    · cases h

theorem cycle2_next_length {e e' : Emu} {es : List Ev} (h : cycle2 H e = .next e' es) :
    e'.code.length < e.code.length := by
  simp only [cycle2] at h
  split at h
  · rename_i e1 es1 h1
    split at h
    · rename_i e2 es2 h2
      cases h
      have := cycle1_next_length h1
      have := cycle1_next_length h2
      omega
    · cases h
  · cases h

theorem air_sound (code : Prog) (q : Req) : ∀ (rows : List Emu) (r : Emu) (t : Obs),
    r.env = q → airEval H (r :: rows) = some t →
    ∃ e', (emu H code).EndsWith r t.events (.ret q t.out) e' := by
  intro rows
  induction rows with
  | nil =>
    intro r t hq h
    simp only [airEval] at h
    split at h
    · rename_i o es hc
      cases h
      exact ⟨r, .ofTerm (.ret (S := emu H code) ⟨hq.symm, hc⟩)⟩
    · cases h
  | cons r' rest ih =>
    intro r t hq h
    simp only [airEval] at h
    split at h
    · rename_i r'' es hc
      split at h
      · rename_i heq
        subst heq
        cases ht : airEval H (r'' :: rest) with
        | none =>
          rw [ht] at h
          cases h
        | some t' =>
          rw [ht] at h
          cases h
          obtain ⟨e', he⟩ := ih r'' t' ((cycle2_env hc).trans hq) ht
          exact ⟨e', .prepend (.single (S := emu H code) hc) he⟩
      · cases h
    · cases h

theorem air_complete : ∀ (n : Nat) (e : Emu), e.code.length ≤ n →
    ∃ rows t, airEval H (e :: rows) = some t := by
  intro n
  induction n with
  | zero =>
    intro e hn
    cases hc : cycle2 H e with
    | done o es => exact ⟨[], ⟨es, o⟩, by simp [airEval, hc]⟩
    | next e' es =>
      have := cycle2_next_length hc
      omega
  | succ n ih =>
    intro e hn
    cases hc : cycle2 H e with
    | done o es => exact ⟨[], ⟨es, o⟩, by simp [airEval, hc]⟩
    | next e' es =>
      have := cycle2_next_length hc
      obtain ⟨rows, t, ht⟩ := ih e' (by omega)
      exact ⟨e' :: rows, ⟨es ++ t.events, t.out⟩, by simp [airEval, hc, ht]⟩

theorem valOf_lt (o : Out UInt16) : valOf o < 65536 := by
  cases o with
  | ok v =>
    have := UInt16.toNat_lt v
    simp only [valOf]
    omega
  | fail c => simp [valOf]
  | stuck => simp [valOf]
  | undef l => simp [valOf]

theorem out_ext {a b : Out UInt16} (hs : shapeOf a = shapeOf b) (hv : valOf a = valOf b) :
    a = b := by
  cases a <;> cases b <;> simp_all [shapeOf, Out.map, valOf, UInt16.toNat_inj]

theorem verify_sound (hfri : FriFoldingPremise) (hro : HashROPremise H) {α : Nat}
    (hα : α % p ≠ 0) {q : Req} {π : Proof} (h : verify H α q π = true) :
    airEval H (boot q :: π.rows) = some π.claim := by
  obtain ⟨rows, ⟨ce, co⟩⟩ := π
  unfold verify at h
  split at h
  · cases h
  · rename_i t ht
    obtain ⟨te, to⟩ := t
    simp only [Bool.and_eq_true, foldCheck, beq_iff_eq, transcript] at h
    obtain ⟨hT, he, hf⟩ := h
    have hinj := hro _ _ (of_decide_eq_true hT)
    injection hinj with hev hsh
    have ho := hfri α _ _ hα he hf
    have hlt : absDiff (valOf co) (valOf to) < p := by
      have := valOf_lt co
      have := valOf_lt to
      simp only [absDiff, p]
      omega
    rw [Nat.mod_eq_of_lt hlt] at ho
    have hv : valOf co = valOf to := by
      simp only [absDiff] at ho
      omega
    rw [ht, hev, out_ext hsh hv]

variable (H) in
noncomputable def sim (hfri : FriFoldingPremise) (hro : HashROPremise H) (α : Fin p)
    (hα : α.val ≠ 0) : SimUp (zkAir H α) (batched H) :=
  SimUp.ofClosed
    (R := fun c e => e.env = c.req ∧ ∃ rows, airEval H (e :: rows) = some c.claim)
    (init_sim := by
      intro q s1 h
      obtain ⟨π, hv, rfl⟩ := h
      exact ⟨boot q, rfl, rfl, π.rows,
        verify_sound hfri hro (by rw [Nat.mod_eq_of_lt α.isLt]; exact hα) hv⟩)
    (step_sim := fun _ _ _ _ _ hs => hs.elim)
    (ends_sim := by
      intro s1 es k s1' s2 hR ht
      cases ht with
      | call h => exact h.elim
      | abort h => exact h.elim
      | ret h =>
        rename_i q o
        obtain ⟨req, claim⟩ := s1
        obtain ⟨henv, rows, hr⟩ := hR
        have hq : q = req := h.1
        have hc : claim = ⟨es, o⟩ := h.2
        subst hc
        exact air_sound (opt macProg) q rows s2 _ (henv.trans hq.symm) hr)

public theorem total (H : Hash) (α : Fin p) : (zkAir H α).Total where
  init_total q _ := by
    obtain ⟨rows, t, ht⟩ := air_complete (H := H) _ (boot q) (Nat.le_refl _)
    exact ⟨⟨q, t⟩, ⟨rows, t⟩, by simp [verify, ht, foldCheck, absDiff], rfl⟩
  progress s _ := .inr ⟨s.claim.events, .ret s.req s.claim.out, s, .ret ⟨rfl, rfl⟩⟩
  receptive _ _ q := q.elim

theorem count_zero_le (n : Nat) :
    (List.finRange n).countP (fun a => decide (a.val = 0)) ≤ 1 := by
  cases n with
  | zero => simp
  | succ n =>
    have h0 : (List.finRange n).countP ((fun a : Fin (n + 1) => decide (a.val = 0)) ∘ Fin.succ)
        = 0 := by
      rw [List.countP_eq_zero]
      intro a _
      simpa using Fin.succ_ne_zero a
    rw [List.finRange_succ, List.countP_cons, List.countP_map, h0]
    simp

theorem holds_unit (n : Nat) [NeZero n] (hn : 0 < n) :
    ErrBound.Holds ⟨1, n, hn⟩ (badCount (fun α : Fin n => decide (α.val = 0)))
      (sampleSize (Fin n)) := by
  show badCount (fun α : Fin n => decide (α.val = 0)) * n ≤ 1 * sampleSize (Fin n)
  have h1 : badCount (fun α : Fin n => decide (α.val = 0)) ≤ 1 := count_zero_le n
  have h2 : sampleSize (Fin n) = n := List.length_finRange
  rw [h2]
  exact Nat.mul_le_mul_right n h1

public theorem sound_assuming (h_fri : FriFoldingPremise) (H : Hash) (h_ro : HashROPremise H) :
    ProbRef ε (zkAir H) (fun _ => batched H) :=
  ⟨fun α => decide (α.val = 0), fun α hα =>
    ⟨total H α, fun _ h => h, ⟨sim H h_fri h_ro α (of_decide_eq_false hα)⟩⟩, holds_unit p ε.den_pos⟩

public theorem e2e_assuming (h_fri : FriFoldingPremise) (H : Hash) (h_ro : HashROPremise H) :
    ProbRef ε (zkAir H) (fun _ => (stage0 H).absorbUB (· = divZeroCode)) :=
  ((sound_assuming h_fri H h_ro).trans
    (((BatchedRvPkg.refines_optIR H).trans (OptIrPkg.refines_stage0 H)).toProbRef (Fin p))).mono
    (ErrBound.add_zero_le ε)

end ZkAirPkg
