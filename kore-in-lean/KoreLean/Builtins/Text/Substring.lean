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

private theorem charBound (xs : List Char) : xs.length ≤ (String.ofList xs).utf8ByteSize := by
  induction xs with
  | nil => simp
  | cons c cs ih =>
    rw [List.length_cons, String.ofList_cons, String.utf8ByteSize_append, String.utf8ByteSize_singleton]
    have := c.utf8Size_pos
    omega

/-- If the byte and character counts agree, every prefix has the same
    property. The two byte offsets then identify the exact character slice. -/
private def substringAt (s : String) (i n : Nat) :
    {out : String // out.toList = (s.toList.drop i).take n} :=
  if h : s.utf8ByteSize = s.length ∧ i + n ≤ s.length then by
    let a := s.toList.take i
    let b := (s.toList.drop i).take n
    let c := (s.toList.drop i).drop n
    have split : s = String.ofList a ++ (String.ofList b ++ String.ofList c) := by
      simp only [a,b,c, ← String.ofList_append, List.take_append_drop, String.ofList_toList]
    have sizes : (String.ofList a).utf8ByteSize = i ∧ (String.ofList b).utf8ByteSize = n := by
      have sum := h.1
      conv at sum => lhs; rw [split, String.utf8ByteSize_append, String.utf8ByteSize_append]
      have ha := charBound a
      have hb := charBound b
      have hc := charBound c
      simp only [a,b,c,List.length_take,List.length_drop,String.length_toList] at ha hb hc sum ⊢
      omega
    have lo : String.Pos.Raw.IsValid s ⟨i⟩ :=
      String.Pos.Raw.isValid_iff_exists_append.mpr ⟨_,_,split, by simp [String.Pos.Raw.ext_iff, sizes.1]⟩
    have hi : String.Pos.Raw.IsValid s ⟨i + n⟩ :=
      String.Pos.Raw.isValid_iff_exists_append.mpr ⟨_,_,split.trans (String.append_assoc ..).symm,
        by simp [String.Pos.Raw.ext_iff, sizes.1, sizes.2]⟩
    refine ⟨s.extract ⟨⟨i⟩,lo⟩ ⟨⟨i + n⟩,hi⟩, ?_⟩
    suffices s.extract ⟨⟨i⟩,lo⟩ ⟨⟨i + n⟩,hi⟩ = String.ofList b by rw [this, String.toList_ofList]
    apply String.toByteArray_inj.mp
    change s.toByteArray.extract i (i + n) = _
    rw [split, String.toByteArray_append, String.toByteArray_append]
    exact (ByteArray.extract_append_size_add' (i := 0) (by rw [String.size_toByteArray, sizes.1])).trans
      (ByteArray.extract_append_eq_left (by rw [String.size_toByteArray, sizes.2]))
  else ⟨((s.drop i).take n).copy, by rw [String.Slice.toList_copy_take, String.toList_copy_drop]⟩

set_option synthInstance.maxSize 256 in
def sliceAnswer (rs : Readings) (a : substring.Args) : sliceRule.Answer rs a :=
  let s : String := a.1
  let i : Int := a.2.1
  let j : Int := a.2.2.1
  if active : Slice (fun p v => (p.key,v) ∈ rs) (Int.ofNat s.length) i j then
    let out := substringAt s i.toNat (j.toNat - i.toNat)
    some ⟨some out.val, fun _ ext => ⟨slice_sound ext active, out.property⟩⟩
  else if bad : i = j ∧ 0 < i ∧ i < Int.ofNat s.length ∧
      (emptyRange.key,"prose-holds") ∈ rs then
    some ⟨none, fun _ ext => ⟨bad.1,bad.2.1,bad.2.2.1,ext _ _ bad.2.2.2⟩⟩
  else none

end KoreLean.Builtin.Text
