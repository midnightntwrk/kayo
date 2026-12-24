module
public import Spec.Normalize

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem norm_sentences_zero (ss : (List KoreSentence)) (__prev : Option Int) :
    __kayo_worker_norm_sentences 0 ss __prev = .timeout := rfl

theorem norm_sentences_raw_succ (__k : Nat) (ss : (List KoreSentence)) (__prev : Option Int) :
    runFuel kayo_norm_sentences_step (__k + 1) (.call_norm_sentences ss __prev) =
      tagOutcome kayo_norm_sentencesOut.ret_norm_sentences (KayoProg.run (__kayo_body_norm_sentences ss __prev) (runFuel kayo_norm_sentences_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_norm_sentences ss __prev) (runFuel kayo_norm_sentences_step __k) kayo_norm_sentencesOut.ret_norm_sentences

theorem norm_sentences_succ (__k : Nat) (ss : (List KoreSentence)) (__prev : Option Int) :
    __kayo_worker_norm_sentences (__k + 1) ss __prev = KayoProg.run (__kayo_body_norm_sentences ss __prev) (runFuel kayo_norm_sentences_step __k) := by
  unfold __kayo_worker_norm_sentences
  rw [norm_sentences_raw_succ]
  cases KayoProg.run (__kayo_body_norm_sentences ss __prev) (runFuel kayo_norm_sentences_step __k) <;> rfl

theorem norm_sentences_dispatch (__k : Nat) (ss : (List KoreSentence)) (__prev : Option Int) :
    runFuel kayo_norm_sentences_step __k (.call_norm_sentences ss __prev) = tagOutcome kayo_norm_sentencesOut.ret_norm_sentences (__kayo_worker_norm_sentences __k ss __prev) := by
  cases __k with
  | zero => rfl
  | succ k => rw [norm_sentences_raw_succ, norm_sentences_succ]

theorem norm_sentences_return_tag (__k : Nat) (ss : (List KoreSentence)) (__prev : Option Int) (__out : kayo_norm_sentencesOut)
    (__h : runFuel kayo_norm_sentences_step __k (.call_norm_sentences ss __prev) = .ok __out) :
    ∃ __v : (List KoreSentence), __out = .ret_norm_sentences __v ∧ __kayo_worker_norm_sentences __k ss __prev = .ok __v := by
  rw [norm_sentences_dispatch] at __h
  cases __r : __kayo_worker_norm_sentences __k ss __prev <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem norm_sentences_request_eval {ε : Type} (__k : Nat) (ss : (List KoreSentence)) (__prev : Option Int) :
    KayoProg.eval (__kayo_req_norm_sentences (ε := ε) ss __prev) (runFuel kayo_norm_sentences_step __k) =
      match __kayo_worker_norm_sentences __k ss __prev with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_norm_sentences KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, norm_sentences_dispatch]
  cases __kayo_worker_norm_sentences __k ss __prev <;> rfl

theorem norm_sentences_request_run (__k : Nat) (ss : (List KoreSentence)) (__prev : Option Int) :
    KayoProg.run (__kayo_req_norm_sentences (ε := Empty) ss __prev) (runFuel kayo_norm_sentences_step __k) = __kayo_worker_norm_sentences __k ss __prev := by
  unfold KayoProg.run
  rw [norm_sentences_request_eval]
  cases __kayo_worker_norm_sentences __k ss __prev <;> rfl


end KayoSpec
