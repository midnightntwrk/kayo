import Proofs.Pattern

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open KayoSpec
namespace KoreProofs

def Inert (p : KorePattern) : Prop := NormalAt LitFixed defaultFuel p

def InertApp (a : KoreApp) : Prop := NormalAppAt LitFixed defaultFuel a

def InertAttrs (attrs : List KoreApp) : Prop := ∀ a ∈ attrs, InertApp a

def InertSentence : KoreSentence → Prop
  | .Import _ attrs | .SortDecl _ _ attrs | .HookedSortDecl _ _ attrs | .SymbolDecl _ _ _ attrs
  | .HookedSymbolDecl _ _ _ attrs => InertAttrs attrs
  | .AliasDecl _ _ _ l p attrs => InertApp l ∧ Inert p ∧ InertAttrs attrs
  | .Axiom _ p attrs | .Claim _ p attrs => Inert p ∧ InertAttrs attrs

def InertModule : KoreModule → Prop
  | .Module _ ss attrs => (∀ s ∈ ss, InertSentence s) ∧ ss.length < 2 ^ 64 ∧ InertAttrs attrs

theorem norm_pat_inert {p : KorePattern} (h : Inert p) : __kayo_fn_norm_pat p = .ok p :=
  norm_pat_fixed h (Nat.le_refl _)

theorem norm_app_inert {a : KoreApp} (h : InertApp a) : __kayo_fn_norm_app a = .ok a :=
  norm_app_fixed h (Nat.le_refl _)

theorem norm_attrs_inert {attrs : List KoreApp} (h : InertAttrs attrs) :
    __kayo_fn_norm_attrs attrs = .ok attrs :=
  run_map_fixed (fun a => KayoBody.lift (__kayo_fn_norm_app a)) (fun _ => .timeout) attrs []
    (fun a ha => by rw [KayoProg.run_lift]; exact norm_app_inert (h a ha))

theorem norm_sentence_inert {s : KoreSentence} (h : InertSentence s) :
    __kayo_fn_norm_sentence s = .ok s := by
  cases s <;> simp only [InertSentence] at h
  all_goals first
    | simp only [__kayo_fn_norm_sentence, KayoProg.run_bind, KayoProg.run_pure, KayoProg.run_lift,
        norm_attrs_inert h]
    | simp only [__kayo_fn_norm_sentence, KayoProg.run_bind, KayoProg.run_pure, KayoProg.run_lift,
        norm_pat_inert h.1, norm_attrs_inert h.2]
    | simp only [__kayo_fn_norm_sentence, KayoProg.run_bind, KayoProg.run_pure, KayoProg.run_lift,
        norm_app_inert h.1, norm_pat_inert h.2.1, norm_attrs_inert h.2.2]

theorem norm_sentences_measure {ss : List KoreSentence} (hlen : ss.length < 2 ^ 64) :
    (UInt64.ofNat ss.length).toNat = ss.length ∧
    KayoMeasure.kMeasure (UInt64.ofNat ss.length) = (ss.length : Int) := by
  have hto : (UInt64.ofNat ss.length).toNat = ss.length := UInt64.toNat_ofNat_of_lt' hlen
  refine ⟨hto, ?_⟩
  show Int.ofNat (UInt64.ofNat ss.length).toNat = _
  rw [hto]; rfl

theorem norm_sentences_prev {ss : List KoreSentence} {prev : Option Int}
    (hprev : ∀ n, prev = some n → (ss.length : Int) < n) :
    prev.any (fun n => decide ((ss.length : Int) ≥ n)) = false := by
  cases prev with
  | none => rfl
  | some n => have := hprev n rfl; simp [Option.any]; omega

theorem norm_sentences_small (f : kayo_norm_sentencesIn → Outcome kayo_norm_sentencesOut)
    (ss : List KoreSentence) (prev : Option Int) (hss : ∀ s ∈ ss, InertSentence s)
    (hlen : ss.length < 2 ^ 64) (hk : ss.length ≤ 8)
    (hprev : ∀ n, prev = some n → (ss.length : Int) < n) :
    KayoProg.run (__kayo_body_norm_sentences ss prev) f = .ok ss := by
  obtain ⟨hto, hdec⟩ := norm_sentences_measure hlen
  have hneg : ¬ ((ss.length : Int) < 0) := by omega
  have hany := norm_sentences_prev hprev
  have h8 : UInt64.ofNat ss.length ≤ 8 := by
    rw [UInt64.le_iff_toNat_le, hto]; exact hk
  simp only [__kayo_body_norm_sentences, KayoProg.run_bind, KayoProg.run_pure, hdec, hneg, hany,
    h8, ↓reduceIte, decide_true, Bool.false_eq_true]
  exact run_map_fixed (fun s => KayoBody.lift (__kayo_fn_norm_sentence s)) _ ss []
    (fun s hs => by rw [KayoProg.run_lift]; exact norm_sentence_inert (hss s hs))

theorem norm_sentences_worker_inert (k : Nat) :
    ∀ (ss : List KoreSentence) (prev : Option Int), (∀ s ∈ ss, InertSentence s) →
      ss.length < 2 ^ 64 → ss.length ≤ 8 * 2 ^ k → (∀ n, prev = some n → (ss.length : Int) < n) →
      __kayo_worker_norm_sentences (k + 1) ss prev = .ok ss := by
  induction k with
  | zero =>
    intro ss prev hss hlen hk hprev
    rw [norm_sentences_succ]
    exact norm_sentences_small _ ss prev hss hlen (by simpa using hk) hprev
  | succ k ih =>
    intro ss prev hss hlen hk hprev
    rw [norm_sentences_succ]
    by_cases hsmall : ss.length ≤ 8
    · exact norm_sentences_small _ ss prev hss hlen hsmall hprev
    · obtain ⟨hto, hdec⟩ := norm_sentences_measure hlen
      have hneg : ¬ ((ss.length : Int) < 0) := by omega
      have hany := norm_sentences_prev hprev
      have h8 : ¬ (UInt64.ofNat ss.length ≤ 8) := by
        rw [UInt64.le_iff_toNat_le, hto]; exact hsmall
      have hdiv : KayoInt.kDiv (UInt64.ofNat ss.length) (2 : UInt64)
          = .ok (UInt64.ofNat ss.length / 2) := rfl
      have hhalf : (UInt64.ofNat ss.length / 2).toNat = ss.length / 2 := by
        rw [UInt64.toNat_div, hto]; rfl
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ' ..
      have htake := ih (ss.take (ss.length / 2)) (some (ss.length : Int))
        (fun s hs => hss s (List.mem_of_mem_take hs))
        (by rw [List.length_take]; omega) (by rw [List.length_take]; omega)
        (fun n hn => by cases hn; rw [List.length_take]; omega)
      have hdrop := ih (ss.drop (ss.length / 2)) (some (ss.length : Int))
        (fun s hs => hss s (List.mem_of_mem_drop hs))
        (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
        (fun n hn => by cases hn; rw [List.length_drop]; omega)
      simp only [__kayo_body_norm_sentences, KayoProg.run_bind, KayoProg.run_pure,
        KayoProg.run_kLift, norm_sentences_request_run, hdec, hneg, hany, h8, hdiv, kayoListTake,
        kayoListDrop, hhalf, htake, hdrop, ↓reduceIte, decide_false, Bool.false_eq_true,
        List.take_append_drop]

set_option exponentiation.threshold 4096 in
theorem norm_sentences_inert {ss : List KoreSentence} (hss : ∀ s ∈ ss, InertSentence s)
    (hlen : ss.length < 2 ^ 64) : __kayo_fn_norm_sentences ss = .ok ss :=
  norm_sentences_worker_inert 4095 ss none hss hlen
    (Nat.le_trans (Nat.le_of_lt hlen)
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by decide : 64 ≤ 4095))
        (Nat.le_mul_of_pos_left _ (by decide))))
    (fun _ h => nomatch h)

theorem norm_modules_inert {mods : List KoreModule} (h : ∀ m ∈ mods, InertModule m) :
    __kayo_fn_norm_modules mods = .ok mods := by
  simp only [__kayo_fn_norm_modules, KayoProg.run_bind, KayoProg.run_pure]
  refine run_map_fixed _ _ mods [] (fun m hm => ?_)
  cases m with
  | Module n ss attrs =>
    obtain ⟨hss, hlen, hattrs⟩ := h _ hm
    simp only [KayoProg.run_bind, KayoProg.run_pure, KayoProg.run_lift,
      norm_sentences_inert hss hlen, norm_attrs_inert hattrs]

end KoreProofs
