import KoreLean.Builtins.WordBytes.Measure
import KoreLean.Builtins.WordBytes.Edit

namespace KoreLean.Builtin

namespace WordBytes

def edits : List Edit := [.update,.substr,.pad .left,.pad .right]

def run (u : MInt.Runtime) (call : Call) : Result :=
  if call.key = "MINT.MInt2bytes" then convert u call
  else if call.key = "BYTES.lengthMInt" then length u call
  else if call.key = "BYTES.getMInt" then get u call
  else if call.key = "BYTES.replaceAtMInt" then replace u call
  else
    match edits.find? (fun op => call.key == op.key) with
    | none => .unknown
    | some op => edit op u call

theorem run_correct {u : MInt.Runtime} {c : Choice} {M : Model} {ρ : Valuation M} {call : Call}
    (b : MInt.Basis u c M call) (laws : Laws u.sig c M) :
    CorrectResult M ρ call (run u call) := by
  unfold run
  split
  next key => exact convert_correct b laws key
  next =>
    split
    next key => exact length_correct b laws key
    next =>
      split
      next key => exact get_correct b laws key
      next =>
        split
        next key => exact replace_correct b laws key
        next =>
          cases found : edits.find? (fun op => call.key == op.key) with
          | none => exact True.intro
          | some op =>
            have matched := List.find?_some found
            exact edit_correct op b laws (eq_of_beq matched)

end WordBytes

def wordBytesPlugin : Plugin := ⟨WordBytes.Laws,fun sig rs => WordBytes.run ⟨sig,rs⟩⟩

theorem wordBytesPlugin_sound : wordBytesPlugin.Sound := by
  intro sig rs c ext M sorted laws h ps call ok ρ typed
  change WordBytes.Laws sig c M at laws
  have b : MInt.Basis ⟨sig,rs⟩ c M call :=
    ⟨laws.basic,ext,CheckedCall.of_call laws.basic.index ok⟩
  exact WordBytes.run_correct b laws

end KoreLean.Builtin
