import MiniKSpec

open KayoSpec
namespace KayoLangProofs

section
open KayoSpec.MiniKSpec

theorem minik_substitution_iff (pat subj rhs result : KAst) :
    __kayo_fn_match_and_subst pat subj rhs = some result ↔
    ∃ x, pat = .Add (.Var x) (.Lit 0) ∧ subj = .Add result (.Lit 0) ∧ rhs = .Var x := by
  constructor
  · unfold __kayo_fn_match_and_subst
    intro hit
    split at hit <;> try contradiction
    split at hit <;> try contradiction
    split at hit <;> try contradiction
    rename_i same
    cases eq_of_beq same
    cases hit
    rename_i pair
    exact ⟨_, (Prod.mk.inj pair).1, (Prod.mk.inj pair).2, rfl⟩
  · rintro ⟨x, rfl, rfl, rfl⟩
    simp [__kayo_fn_match_and_subst]

def minik_remaining (c : MiniKCompilerCfg) : Nat :=
  c.tapes.src_rules.length + (if c.tapes.rewritten then 0 else 1)

theorem minik_step (hooks : __KayoHooks) (a b : MiniKCompilerCfg)
    (step : MiniKCompilerStepRel hooks a b) :
    minik_remaining b + 1 = minik_remaining a ∧
    (a.tapes.kore_out = a.tapes.parsed_rules.map __kayo_fn_emit_kore_term →
     b.tapes.kore_out = b.tapes.parsed_rules.map __kayo_fn_emit_kore_term) := by
  obtain ⟨ev, fired⟩ := step
  cases fired
  rename_i ha
  cases ha
  case' skip_compile_rule_0 _ next =>
    cases next
    case skip_apply_k_rule_1 _ impossible => cases impossible
  all_goals
    rename_i hit
    dsimp only [MiniKSpec.KayoStepOut.toRule, MiniKCompiler_rule_compile_rule_0,
      MiniKCompiler_rule_apply_k_rule_1, Bind.bind, pure, MiniKSpec.KayoRule.unwrap] at hit
    repeat split at hit
    all_goals cases hit <;> simp_all [minik_remaining, Nat.add_right_comm]

theorem minik_kore_preserved (hooks : __KayoHooks) (a b : MiniKCompilerCfg)
    (steps : MiniKCompilerStar hooks a b)
    (init : a.tapes.kore_out = a.tapes.parsed_rules.map __kayo_fn_emit_kore_term) :
    b.tapes.kore_out = b.tapes.parsed_rules.map __kayo_fn_emit_kore_term := by
  exact steps.preserved (I := fun c => c.tapes.kore_out =
    c.tapes.parsed_rules.map __kayo_fn_emit_kore_term)
    (fun x y step => (minik_step hooks x y step).2) init

theorem minik_trace_length (hooks : __KayoHooks) (a b : MiniKCompilerCfg) (n : Nat)
    (steps : StepsN (MiniKCompilerStepRel hooks) n a b) :
    minik_remaining b + n = minik_remaining a := by
  induction steps with
  | zero => rfl
  | succ step _ ih => rw [← Nat.add_assoc, ih, (minik_step hooks _ _ step).1]

end
end KayoLangProofs
