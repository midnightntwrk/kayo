import KoreLean.Builtins.Text.Operations

namespace KoreLean.Builtin.Text

def reversed : Point := ⟨"substr-start-after-end","kk:t170-substr-invalid-indices"⟩
def emptyRange : Point := ⟨"substr-empty-range-inside","kk:t171-substr-empty-range"⟩
def past : Point := ⟨"substr-end-past-length","kk:t182-substr-past-length"⟩
def negative : Point := ⟨"substr-negative-start","kk:t183-substr-negative-start"⟩

/-- t171 states the empty edges of nonempty strings independently of
    the reading at interior equal indices. -/
abbrev Slice (allow : Point → String → Prop) (n i j : Int) : Prop :=
  (0 ≤ i ∧ i < j ∧ j ≤ n) ∨
  (i = j ∧ 0 < n ∧ (i = 0 ∨ i = n)) ∨
  (j < i ∧ allow reversed "empty-string") ∨
  (i = j ∧ allow emptyRange "empty-range") ∨
  (i < j ∧ i < 0 ∧ allow negative "characters-in-range") ∨
  (i < j ∧ 0 ≤ i ∧ n < j ∧ allow past "characters-in-range")

theorem slice_sound {rs : Readings} {c : Choice} (ext : ExtendsReadings c rs)
    {n i j : Int} (h : Slice (fun p v => (p.key,v) ∈ rs) n i j) :
    Slice (fun p v => c p.key = v) n i j := by
  rcases h with valid | edge | ⟨lt,sel⟩ | ⟨eq,sel⟩ | ⟨lt,neg,sel⟩ | ⟨lt,pos,gt,sel⟩
  · exact Or.inl valid
  · exact Or.inr (Or.inl edge)
  · exact Or.inr (Or.inr (Or.inl ⟨lt,ext _ _ sel⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨eq,ext _ _ sel⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨lt,neg,ext _ _ sel⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨lt,pos,gt,ext _ _ sel⟩))))

def SliceResult (choice : Choice) (s : String) (i j : Int) : Option String → Prop
  | some out =>
    Slice (fun p v => choice p.key = v) (Int.ofNat s.length) i j ∧
    out.toList = (s.toList.drop i.toNat).take (j.toNat - i.toNat)
  | none => i = j ∧ 0 < i ∧ i < Int.ofNat s.length ∧ choice emptyRange.key = "prose-holds"

def sliceRule : Rule substring strings :=
  ⟨"STRING.substr", fun choice a => SliceResult choice a.1 a.2.1 a.2.2.1⟩

set_option synthInstance.maxSize 256 in
def sliceAnswer (rs : Readings) (a : substring.Args) : sliceRule.Answer rs a :=
  let s : String := a.1
  let i : Int := a.2.1
  let j : Int := a.2.2.1
  if active : Slice (fun p v => (p.key,v) ∈ rs) (Int.ofNat s.length) i j then
    let chars := (s.toList.drop i.toNat).take (j.toNat - i.toNat)
    some ⟨some (String.ofList chars), fun _ ext => ⟨slice_sound ext active, String.toList_ofList⟩⟩
  else if bad : i = j ∧ 0 < i ∧ i < Int.ofNat s.length ∧
      (emptyRange.key,"prose-holds") ∈ rs then
    some ⟨none, fun _ ext => ⟨bad.1,bad.2.1,bad.2.2.1,ext _ _ bad.2.2.2⟩⟩
  else none

end KoreLean.Builtin.Text
