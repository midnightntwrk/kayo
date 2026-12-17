import KoreLean.Builtins.Text.Rule

namespace KoreLean.Builtin.Text

open Literal (Profile Decoder Codec)

abbrev str : Profile := .cons strings .nil
abbrev num : Profile := .cons integers .nil
abbrev pair : Profile := .cons strings str
abbrev substring : Profile := .cons strings (.cons integers num)
abbrev searching : Profile := .cons strings (.cons strings num)

def lengthRule : Rule str integers :=
  ⟨"STRING.length", fun _ a out => out = some (Int.ofNat a.1.toList.length)⟩

def lengthAnswer (rs : Readings) (a : str.Args) : lengthRule.Answer rs a :=
  some ⟨some (Int.ofNat a.1.length), fun _ _ => by
    change some (Int.ofNat a.1.length) = some (Int.ofNat a.1.toList.length)
    rw [String.length_toList]⟩

def findRule : Rule searching integers :=
  ⟨"STRING.find", fun _ a out => ∃ i, Find a.1 a.2.1 a.2.2.1 i ∧ out = some i⟩

def findAnswer (rs : Readings) (a : searching.Args) : findRule.Answer rs a :=
  some ⟨some (find a.1 a.2.1 a.2.2.1), fun _ _ => ⟨_,find_sound _ _ _,rfl⟩⟩

def ordRule : Rule str integers :=
  ⟨"STRING.ord", fun _ a out =>
    match out with
    | some i => ∃ c : Char, a.1.toList = [c] ∧ i = Int.ofNat c.toNat
    | none => a.1.toList.length ≠ 1⟩

def ordAnswer (rs : Readings) (a : str.Args) : ordRule.Answer rs a :=
  match eq : a.1.toList with
  | [] => some ⟨none, fun _ _ => by change a.1.toList.length ≠ 1; rw [eq]; decide⟩
  | [c] => some ⟨some (Int.ofNat c.toNat), fun _ _ => ⟨c,eq,rfl⟩⟩
  | _ :: _ :: _ => some ⟨none, fun _ _ => by
    change a.1.toList.length ≠ 1
    rw [eq]
    simp⟩

def surrogates : Point :=
  ⟨"string-surrogate-code-points","kk:t802-string-surrogate-characters"⟩

def chrRule : Rule num strings :=
  ⟨"STRING.chr", fun choice a out =>
    match out with
    | some s => ∃ c : Char, a.1 = Int.ofNat c.toNat ∧ s.toList = [c]
    | none => a.1 < 0 ∨ a.1 > 1114111 ∨
        (55296 ≤ a.1 ∧ a.1 ≤ 57343 ∧ choice surrogates.key = "scalar-values-only")⟩

def chrAnswer (rs : Readings) (a : num.Args) : chrRule.Answer rs a :=
  if bad : a.1 < 0 ∨ a.1 > 1114111 then
    some ⟨none, fun _ _ => bad.elim Or.inl (fun h => Or.inr (Or.inl h))⟩
  else if gap : 55296 ≤ a.1 ∧ a.1 ≤ 57343 ∧ (surrogates.key,"scalar-values-only") ∈ rs then
    some ⟨none, fun _ ext =>
      Or.inr (Or.inr ⟨gap.1, gap.2.1, ext _ _ gap.2.2⟩)⟩
  else
    let c := Char.ofNat a.1.toNat
    if valid : a.1 = Int.ofNat c.toNat then
      some ⟨some (String.singleton c), fun _ _ => ⟨c, valid, String.toList_singleton _⟩⟩
    else none

/-- t466 settles off-syntax absence and the absence of leading zeros
    in the decimal output. The input language accepts noncanonical forms. -/
def stringIntRule : Rule str integers :=
  ⟨"STRING.string2int", fun _ a out => ∀ i, out = some i ↔ integers.literal a.1 i⟩

def stringIntAnswer (rs : Readings) (a : str.Args) : stringIntRule.Answer rs a :=
  some ⟨intToken? a.1, fun _ _ _ => Iff.rfl⟩

/-- t529 (3). A literal of the sort is the integer it writes under every
    reading. Off the literals the readings part, and the graph states nothing. -/
def tokenIntRule : Rule str integers :=
  ⟨"STRING.string2token", fun _ a out => ∃ i, integers.literal a.1 i ∧ out = some i⟩

def tokenIntAnswer (rs : Readings) (a : str.Args) : tokenIntRule.Answer rs a :=
  match found : intToken? a.1 with
  | some i => some ⟨some i, fun _ _ => ⟨i,found,rfl⟩⟩
  | none => none

def intStringRule : Rule num strings :=
  ⟨"STRING.int2string", fun _ a out => out = some (Int.repr a.1)⟩

def intStringAnswer (rs : Readings) (a : num.Args) : intStringRule.Answer rs a :=
  some ⟨some (toString (a.1 : Int)), fun _ _ => congrArg some Int.toString_eq_repr⟩

inductive Comparison where
  | ne | lt | le | gt | ge

def Comparison.key : Comparison → String
  | .ne => "STRING.ne"
  | .lt => "STRING.lt"
  | .le => "STRING.le"
  | .gt => "STRING.gt"
  | .ge => "STRING.ge"

abbrev Lex (s t : String) := List.Lex (fun c d : Char => c.toNat < d.toNat) s.toList t.toList

def Comparison.holds (op : Comparison) (x y : String) : Prop :=
  match op with
  | .ne => x ≠ y
  | .lt => Lex x y
  | .le => Lex x y ∨ x = y
  | .gt => Lex y x
  | .ge => Lex y x ∨ x = y

instance (op : Comparison) (x y : String) : Decidable (op.holds x y) := by
  cases op <;> unfold Comparison.holds <;> infer_instance

def compareRule (op : Comparison) : Rule pair booleans :=
  ⟨op.key, fun _ a out => ∃ b, out = some b ∧ (b = true ↔ op.holds a.1 a.2.1)⟩

def compareAnswer (op : Comparison) (rs : Readings) (a : pair.Args) :
    (compareRule op).Answer rs a :=
  some ⟨some (decide (op.holds a.1 a.2.1)), fun _ _ =>
    ⟨_, rfl, by rw [decide_eq_true_eq]⟩⟩

end KoreLean.Builtin.Text
