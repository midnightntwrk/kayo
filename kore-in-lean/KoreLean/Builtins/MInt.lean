import KoreLean.Builtins.MInt.Numeric

/-! MINT, catalogue snapshot stage1-kore-in-k-freeze. Per-instance positive answers
    use canonical unsigned tokens. Integer conversion and unequal-width
    round are distinct from literal parsing and width resolution. -/

namespace KoreLean.Builtin

namespace MInt

def Runtime.run (u : Runtime) (c : Call) : Result :=
  if c.key = "MINT.integer" then u.integer c
  else if c.key = "MINT.round" then u.round c
  else match Binary.tags.find? (fun op => c.key == op.key) with
  | some op => u.binary op c
  | none => match Compare.tags.find? (fun op => c.key == op.key) with
    | some op => u.compare op c
    | none => match Unary.tags.find? (fun op => c.key == op.key) with
      | some op => u.unary op c
      | none => match Observe.tags.find? (fun op => c.key == op.key) with
        | some op => u.observe op c
        | none => .unknown

theorem Runtime.run_correct {u : Runtime} {choice : Choice} {M : Model} {c : Call}
    {ρ : Valuation M} (b : Basis u choice M c) : CorrectResult M ρ c (u.run c) := by
  unfold run
  split
  next key => exact integer_correct b key
  next =>
    split
    next key => exact round_correct b key
    next =>
      cases binary : Binary.tags.find? (fun op => c.key == op.key) with
      | some op =>
        have matched := List.find?_some binary
        exact binary_correct (op := op) b (eq_of_beq matched)
      | none =>
        cases comparison : Compare.tags.find? (fun op => c.key == op.key) with
        | some op =>
          have matched := List.find?_some comparison
          exact compare_correct (op := op) b (eq_of_beq matched)
        | none =>
          cases unary : Unary.tags.find? (fun op => c.key == op.key) with
          | some op =>
            have matched := List.find?_some unary
            exact unary_correct (op := op) b (eq_of_beq matched)
          | none =>
            cases observation : Observe.tags.find? (fun op => c.key == op.key) with
            | some op =>
              have matched := List.find?_some observation
              exact observe_correct (op := op) b (eq_of_beq matched)
            | none => exact True.intro

end MInt

def mintHost : Host := fun sig rs c =>
  if c.key.startsWith "MINT." then MInt.Runtime.run ⟨sig,rs⟩ c else .unknown

def mintPlugin : Plugin := ⟨MInt.Laws, mintHost⟩

theorem mintPlugin_sound : mintPlugin.Sound := by
  intro sig rs choice ext M sorted laws h ps c ok ρ typed
  change MInt.Laws sig choice M at laws
  have b : MInt.Basis ⟨sig,rs⟩ choice M c :=
    ⟨laws, ext, CheckedCall.of_call laws.index ok⟩
  change CorrectResult M ρ c (mintHost sig rs c)
  unfold mintHost
  split
  · exact MInt.Runtime.run_correct b
  · exact True.intro

end KoreLean.Builtin
