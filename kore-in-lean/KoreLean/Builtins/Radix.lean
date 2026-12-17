import KoreLean.Builtins.Radix.Format

namespace KoreLean.Builtin

namespace Radix

open Collections.Reader (stringCodec)

abbrev input : Literal.Profile := .cons strings Text.num
abbrev output : Literal.Profile := .cons integers Text.num

def readRule : Text.Rule input integers :=
  ⟨"STRING.string2base",fun _ a out => ∀ x, out = some x ↔ Reads a.2.1 a.1 x⟩

def readAnswer (rs : Readings) (a : input.Args) : readRule.Answer rs a :=
  some ⟨parse a.2.1 a.1,fun _ _ => parse_iff _ _⟩

def writeRule : Text.Rule output strings :=
  ⟨"STRING.base2string",fun c a out =>
    match out with
    | some s => Writes c a.2.1 a.1 s
    | none => ¬ Legal a.2.1⟩

/-- A candidate produced by the division loop is checked independently
    against the positional specification. A failed check declines the
    call. Only a radix outside 2–36 establishes an empty relation. -/
def writeAnswer (rs : Readings) (a : output.Args) : writeRule.Answer rs a :=
  let r : Int := a.2.1
  let x : Int := a.1
  if good : Legal r then
    let s := format r x (rs.contains (letterCase.key,"uppercase"))
    if ok : parse r s = some x ∧ Canonical x s.toList ∧ Admitted rs s then
      some ⟨some s,fun _ ext => certified ext ok.1 ok.2.1 ok.2.2⟩
    else none
  else some ⟨none,fun _ _ => good⟩

structure Laws (sig : Signature) (c : Choice) (M : Model) : Prop where
  index : HookIndex sig
  ints : Interprets integers sig M
  texts : Interprets strings sig M
  stringBase : readRule.Law sig c M
  baseString : writeRule.Law sig c M

def entries : List (Text.Entry Laws) :=
  [readRule.entry (T := Laws) (.cons stringCodec Text.intArg) Bytes.intCodec readAnswer
    (fun _ _ _ h => ⟨h.stringBase,⟨h.texts,h.ints,trivial⟩,h.ints⟩),
   writeRule.entry (T := Laws) (.cons Bytes.intCodec Text.intArg) stringCodec writeAnswer
    (fun _ _ _ h => ⟨h.baseString,⟨h.ints,h.ints,trivial⟩,h.texts⟩)]

end Radix

def radixPlugin : Plugin := ⟨Radix.Laws,Text.dispatch Radix.entries⟩

theorem radixPlugin_sound : radixPlugin.Sound :=
  Text.dispatch_sound (T := Radix.Laws) (fun _ _ _ h => h.index) Radix.entries

end KoreLean.Builtin
