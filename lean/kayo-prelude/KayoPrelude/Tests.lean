import KayoPrelude.Collections
import KayoPrelude.Float
import KayoPrelude.Fuel
import KayoPrelude.Machine

namespace KayoSpec.Tests

set_option maxRecDepth 8192

example : LawfulBEq KayoU256 := inferInstance
example : (Outcome.timeout >>= fun n : Nat => .ok (n + 1)) = .timeout := rfl
example : (Outcome.refused "x" >>= fun n : Nat => .ok (n + 1)) = .refused "x" := rfl
example (x : KayoRes Nat) : (do let a ← x; pure a) = x := by simp
example (x : KayoErr String Nat) : (do let a ← x; pure a) = x := by simp
example : kayoFinishOpt (kayoUnwrapOpt none) = .ok (none : Option Nat) := rfl
example : kayoFinishErr (kayoUnwrapErr (.error 1)) = .ok (.error 1 : Except Nat Bool) := rfl

example (xs : List Nat) (f : Nat → KayoRes (Option String)) :
    kayoFilterMapGather xs f = xs.filterMapM f := kayoFilterMapGather_eq xs f

#guard kayoFilterMapGather [] (fun x : Nat => KayoRes.ok (some x)) == .ok []
#guard kayoFilterMapGather [1, 2, 3] (fun _ => KayoRes.ok (none : Option Nat)) == .ok []
#guard kayoFilterMapGather [1, 2, 3] (fun x => KayoRes.ok (some (x + 1))) == .ok [2, 3, 4]
#guard kayoFilterMapGather [1, 2, 3, 1] (fun x =>
  KayoRes.ok (if x == 2 then none else some x)) == .ok [1, 3, 1]
#guard kayoFilterMapGather [1, 2, 3] (fun x =>
  if x == 1 then KayoRes.ok (some x) else .refused (toString x)) == .refused "2"
#guard kayoFilterMapGather [1, 2] (fun x =>
  if x == 1 then KayoOpt.propNone else .refused "late") == (KayoOpt.propNone : KayoOpt (List Nat))
#guard kayoFilterMapGather [1, 2] (fun x =>
  KayoErr.propErr x) == (KayoErr.propErr 1 : KayoErr Nat (List Nat))
#guard (kayoFilterMapGather [1, 2, 3] (fun x => do
  return some (← KayoProg.request x)) : KayoProg Nat Nat Unit (List Nat)).eval
    (fun x => .ok (x + 1)) matches .ok (.ok [2, 3, 4])
#guard (kayoFilterMapGather [1, 2] (fun x => do
  return some (← KayoProg.request x)) : KayoProg Nat Nat Unit (List Nat)).eval
    (fun x => if x == 1 then .timeout else .refused "late") matches .timeout

example (xs : List String) : KayoSet.allUniqueStrings xs = KayoSet.uniqueGo ∅ xs :=
  congrFun KayoSet.allUniqueStrings_eq_fast xs

#guard KayoSet.allUniqueStrings []
#guard KayoSet.allUniqueStrings ["β", "", "a", "A", "界"]
#guard !KayoSet.allUniqueStrings ["β", "", "a", "β"]
#guard !KayoSet.allUniqueStrings ["", ""]
#guard KayoSet.allUniqueStrings ((List.range 512).map toString)

example : FuelMono (runFuel (fun _ n => Outcome.ok (n + 1 : Nat))) :=
  runFuel_mono_of_step_mono _ (fun _ _ _ _ _ => rfl)

example (a b : UInt8) (h : a.toNat + b.toNat ≤ 255) :
    KayoInt.kAdd a b = .ok (UInt8.ofNat (a.toNat + b.toNat)) := (u8_kAdd_ok_iff a b).mpr h

example : KayoInt.kBitAnd (-1 : Int) 1 = 1 := rfl
example : KayoInt.kBitOr (-4 : Int) 1 = -3 := rfl
example : KayoInt.kBitXor (-1 : Int) 1 = -2 := rfl
example : KayoInt.kBitAnd (18446744073709551619 : Int) 18446744073709551621 = 18446744073709551617 := rfl
example : KayoInt.kBitAnd (-18446744073709551617 : Int) 1267650600246676145570412756999 = 1267650600228229401496703205383 := rfl
example : KayoInt.kBitAnd (-18446744073709551617 : Int) (-1267650600228229401496703205376) = (-1267650600228229401496703205376) := rfl
example : KayoInt.kBitOr (18446744073709551616 : Int) 1 = 18446744073709551617 := rfl
example : KayoInt.kBitOr (-1267650600228229401496703205376 : Int) 18446744073709551617 = (-1267650600209782657422993653759) := rfl
example : KayoInt.kBitOr (-1267650600228229401496703205378 : Int) (-18446744073709551621) = (-1) := rfl
example : KayoInt.kBitXor (1267650600228229401496703205377 : Int) 18446744073709551617 = 1267650600246676145570412756992 := rfl
example : KayoInt.kBitXor (-18446744073709551616 : Int) 1267650600228229401496703205379 = (-1267650600246676145570412756989) := rfl
example : KayoInt.kBitXor (-1267650600228229401496703205377 : Int) (-18446744073709551617) = 1267650600246676145570412756992 := rfl
example : KayoInt.kShl (1 : Int) 64 = 18446744073709551616 := rfl
example : KayoInt.kShl (1 : Int) 100 = 1267650600228229401496703205376 := rfl
example : KayoInt.kShl (-3 : Int) 70 = (-3541774862152233910272) := rfl
example : KayoInt.kShl (18446744073709551617 : Int) 1 = 36893488147419103234 := rfl
example : KayoInt.kShr (1267650600228229401496703205376 : Int) 100 = 1 := rfl
example : KayoInt.kShr (-1267650600228229401496703205376 : Int) 70 = (-1073741824) := rfl
example : KayoInt.kShr (-1267650600228229401496703205377 : Int) 100 = (-2) := rfl
example : KayoInt.kShr (-1 : Int) 200 = (-1) := rfl
example : KayoInt.kShl (1 : UInt8) 8 = 0 := rfl
example : KayoInt.kShr (65535 : UInt16) 16 = 0 := rfl
example : KayoInt.kShl (1 : UInt32) 32 = 0 := rfl
example : KayoInt.kShr (1 : UInt64) 64 = 0 := rfl
example : KayoInt.kShl (1 : UInt8) 128 = 0 := rfl
example : kayoI64CheckedAdd (Int64.ofInt 9223372036854775807) 1 = none := rfl
example : kayoI64SaturatingAdd (Int64.ofInt 9223372036854775807) 1 = Int64.ofInt 9223372036854775807 := rfl
example : kayoI64CheckedSub (Int64.ofInt (-9223372036854775808)) 1 = none := rfl
example : kayoI64SaturatingSub (Int64.ofInt (-9223372036854775808)) 1 = Int64.ofInt (-9223372036854775808) := rfl
example : kayoI64CheckedMul (Int64.ofInt (-9223372036854775808)) (Int64.ofInt (-1)) = none := rfl
example : kayoI64SaturatingMul (Int64.ofInt (-9223372036854775808)) (Int64.ofInt (-1)) = Int64.ofInt 9223372036854775807 := rfl
example : KayoInt.kAdd (255 : UInt8) 1 = .refused "int-overflow" := rfl
example : KayoInt.kSub (0 : UInt64) 1 = .refused "int-underflow" := rfl
example : kayoCheckI64 (-9223372036854775808) = .ok (Int64.ofInt (-9223372036854775808)) :=
  (kayoCheckI64_ok_iff _).mpr (by decide)
example : kayoI64Neg (Int64.ofInt (-9223372036854775808)) = .refused "int-overflow" := rfl
example : kayoWrapAddU256 (KayoU256.ofNat KAYO_U256_MAX) 1 = 0 := rfl
example : kayoSatMulU256 (KayoU256.ofNat KAYO_U256_MAX) 2 = KayoU256.ofNat KAYO_U256_MAX := rfl
example (a b : KayoU256) : kayoWrapSubU256 (kayoWrapAddU256 a b) b = a :=
  kayoWrapSub_kayoWrapAdd_u256 a b
example : kayoCheckedMul (16 : UInt8) 16 = none := rfl
example : KayoInt.kRem (-7 : Int) 3 = .ok 2 ∧ KayoInt.kTruncRem (-7 : Int) 3 = .ok (-1) := ⟨rfl, rfl⟩
example : KayoInt.kDiv (-7 : Int) 3 = .ok (-3) ∧ KayoInt.kTruncDiv (-7 : Int) 3 = .ok (-2) := ⟨rfl, rfl⟩
example : KayoInt.kDiv (42 : UInt8) 0 = .refused "div-by-zero" := rfl
example : KayoInt.kRem (42 : UInt8) 0 = .refused "div-by-zero" := rfl
example : kayoCheckedDiv (42 : UInt8) 0 = none := rfl
example : kayoCheckedRem (42 : UInt8) 0 = none := rfl
example : kayoI64CheckedDiv (Int64.ofInt (-9223372036854775808)) (Int64.ofInt (-1)) = none := rfl
example : kayoI64CheckedRem (Int64.ofInt (-9223372036854775808)) (Int64.ofInt (-1)) = some 0 := rfl

example : ((KayoMap.empty.insert none true).insert (some (2 : UInt8)) false).entries =
    [(some 2, false), (none, true)] := rfl

example : ((KayoSet.empty.insert (some (10 : UInt8))).insert (some 2)).elems =
    [some 2, some 10] := rfl

example (m : KayoMap KayoU256 Bool) (k : KayoU256) :
    ((m.insert k true).insert k false).get k = some false := KayoMap.get_insert_self _ _ _

example (m : KayoMap UInt8 Bool) : (m.insert 1 true).get 2 = m.get 2 :=
  KayoMap.get_insert_ne _ _ _ _ (by decide)

example {σ : Type} {R : σ → σ → Prop} {a b c : σ} (h : Diamond R)
    (ab : StepsN R 2 a b) (ac : Star R a c) (hb : Terminal R b) (hc : Terminal R c) : b = c :=
  h.confluent.terminal_unique ab.star ac hb hc

example : KayoBitPattern.bitsNat (-1 : Int64) = 18446744073709551615 := by decide
example : Nat.land (Nat.shiftRight (KayoBitPattern.bitsNat (-1 : Int64)) 56) 255 = 255 := by decide
example : KayoBitPattern.bitsNat (Int64.ofInt (-9223372036854775808)) = 9223372036854775808 := by decide
example : KayoInt.kToNat (-1 : Int64) = 0 := by decide
example : Nat.land (Nat.shiftRight (KayoBitPattern.bitsNat (0xABCD : UInt16)) 4) (2^8 - 1) = 0xBC := by decide
example : Nat.land (Nat.shiftRight (KayoBitPattern.bitsNat (KayoU256.ofNat KAYO_U256_MAX)) 4) (2^252 - 1) =
    2^252 - 1 := by decide

example : kayoParseIntTok "-0x10" = some (-16) := by decide
example : kayoParseIntTok "-0Xf_F" = some (-255) := by decide
example : ["--1", "+-1", "-+1", "0x", "-0x", "0x-1"].all (fun s => (kayoParseIntTok s).isNone) := by decide
example : kayoFieldFirst ([] : List Nat) = .refused "missing-field" := rfl
example : kayoFieldLast ([] : List Nat) = .refused "missing-field" := rfl

example : ¬ FuelLawValid (fun _ => .timeout) := by
  rintro ⟨⟨_, h⟩, _⟩
  cases h

example (c : String) : ¬ FuelLawValid (fun _ => .refused c) := by
  rintro ⟨⟨_, h⟩, _⟩
  cases h

example : ¬ FuelLawValid (fun _ => .ok false) := by
  rintro ⟨⟨_, h⟩, _⟩
  cases h

example : FuelLawValid (fun k => if k = 0 then .timeout else .ok true) := by
  constructor
  · exact ⟨1, rfl⟩
  · intro k
    cases k <;> simp

example : [0x7F800001, 0xFF800001, 0x7FC00001, 0xFFC00001].all
    (fun b => (KayoF32.fromBits b).toBits == 0x7FC00000) := by decide
example : [0x7FF0000000000001, 0xFFF0000000000001, 0x7FF8000000000001, 0xFFF8000000000001].all
    (fun b => (KayoF64.fromBits b).toBits == 0x7FF8000000000000) := by decide
example : KayoF32.nan.ieeeEq KayoF32.nan = false := by decide
example : KayoF64.nan.ieeeEq KayoF64.nan = false := by decide
example : (KayoF32.fromBits 0x80000000).toBits = 0x80000000 := by decide
example : (KayoF64.fromBits 0x8000000000000000).toBits = 0x8000000000000000 := by decide

namespace Countdown

def step (s t : Nat × Bool) : Prop := s.1 ≠ 0 ∧ t = (s.1.pred, s.2)
def eqPub (s t : Nat × Bool) : Prop := s.1 = t.1

theorem deterministic : Deterministic step :=
  fun _ _ _ h k => h.2.trans k.2.symm

theorem lockstep : StepNonInterferent step Prod.fst eqPub where
  obs_eq h := h
  forward := by
    rintro a b _ (h : a.1 = b.1) ⟨pos, rfl⟩
    exact ⟨_, ⟨h ▸ pos, rfl⟩, congrArg Nat.pred h⟩
  backward := by
    rintro a b _ (h : a.1 = b.1) ⟨pos, rfl⟩
    exact ⟨_, ⟨h.symm ▸ pos, rfl⟩, congrArg Nat.pred h⟩

theorem two_steps {n : Nat} {y : Nat × Bool} (run : StepsN step n (2, true) y)
    (done : Terminal step y) : 2 = n ∧ eqPub (0, false) y ∧ 0 = y.1 := by
  have left : StepsN step 2 (2, false) (0, false) :=
    .succ ⟨by decide, rfl⟩ (.succ ⟨by decide, rfl⟩ .zero)
  exact lockstep.same_steps deterministic (a := (2, false)) (b := (2, true)) rfl left
    (fun _ h => h.1 rfl) run done

theorem noninterferent : NonInterferent step Prod.fst eqPub :=
  lockstep.to_noninterferent deterministic

end Countdown

example : kayoTemporalScan [1, 2, 3] (fun _ _ _ => .refused "halt") =
    (.refused "halt" : KayoRes (Option Nat)) := rfl

#guard kayoTemporalScanEndpoints [1, 2, 3] (fun a b =>
  if a == 2 then .ok (some b) else .ok none) == .ok (some 3)
#guard kayoTemporalScanEndpoints [1, 2, 3] (fun a b =>
  if b == 3 then .ok (some a) else .ok none) == .ok (some 1)
#guard kayoTemporalScanEndpoints [1, 2, 3] (fun a b =>
  if b == 2 then .refused "first" else .ok (some a)) == .refused "first"
#guard kayoTemporalScanEndpoints [1, 2, 3] (fun _ _ => .refused "halt") ==
  (.refused "halt" : KayoRes (Option Nat))

/-- info: "timeout" -/
#guard_msgs in
#reduce kayoFormatOutcome (.timeout : Outcome Nat)

/-- info: some 42 -/
#guard_msgs in
#reduce (KayoMap.empty.insert (1 : UInt8) 42).get 1

/-- info: KayoRes.ok (some 2) -/
#guard_msgs in
#reduce kayoTemporalScan [0, 1, 2, 3] (fun a m b =>
  if a == 1 && b == 3 then .ok m.head? else .ok none)

/-- info: some (Int.negSucc 99) -/
#guard_msgs in
#reduce kayoParseIntTok "-1_00"

/-- info: true -/
#guard_msgs in
#reduce KayoCanon.kCanon ((KayoMap.empty.insert (10 : UInt8) true).insert 2 false) ==
  "map({int(2) => bool(false), int(10) => bool(true)})"

/-- info: true -/
#guard_msgs in
#reduce KayoCanon.kCanon ((KayoSet.empty.insert (2 : UInt8)).insert 10) ==
  "set({int(2), int(10)})"

/-- info: true -/
#guard_msgs in
#reduce KayoCanon.kCanon ((KayoMap.empty.insert (2 : Nat) true).insert 10 false) ==
  "map({int(2) => bool(true), int(10) => bool(false)})"

/-- info: true -/
#guard_msgs in
#reduce KayoCanon.kCanon (KayoBytes.fromList [0, 127, 255]) == "bytes([0, 127, 255])"

/-- info: true -/
#guard_msgs in
#reduce kayoFormatRes (.ok (some (true, [(-7 : Int)]))) ==
  "finished:some(tuple(bool(true), list([int(-7)])))"

/-- info: true -/
#guard_msgs in
#reduce KayoCanon.kCanon (.error "a\n\t\r\\\"界" : Except String Unit) ==
  "err(str(\"a\\n\\t\\r\\\\\\\"界\"))"

/-- info: true -/
#guard_msgs in
#reduce (KayoU256.fromHex "0xF_f").map KayoU256.toHex ==
  some "00000000000000000000000000000000000000000000000000000000000000ff"

/-- info: true -/
#guard_msgs in
#reduce (KayoBytes.fromU256Be 255).toU256Be == 255

/-- info: true -/
#guard_msgs in
#reduce kayoStrSlice "北a" 0 3 == "北" && kayoStrSlice "北a" 1 3 == ""

#guard kayoStrByteAt "" 0 == none
#guard kayoStrByteAt (String.ofList ['a', Char.ofNat 0]) 1 == some 0
#guard ([0, 1, 2, 3] : List UInt64).map (kayoStrByteAt "北") ==
  [some 0xE5, some 0x8C, some 0x97, none]
#guard kayoStrByteAt "北" 0xFFFFFFFFFFFFFFFF == none
#guard (KayoBytes.fromList ([255] ++ List.replicate 31 0 ++ [13])).toU256Be == 13
#guard kayoCtz 0#0 == 0#0 && kayoCtz 0#8 == 8#8 && kayoCtz 0x80#8 == 7#8
#guard kayoPopcnt 0#0 == 0#0 && kayoPopcnt 0x83#8 == 3#8
#guard (KayoF32.fromBits 0x80000000).ieeeLe (KayoF32.fromBits 0)
#guard !(KayoF32.nan.ieeeLe KayoF32.nan)
#guard (KayoF64.fromBits 0).ieeeLe (KayoF64.fromBits 0x8000000000000000)
#guard !((KayoF64.fromBits 0).ieeeLe KayoF64.nan)

end KayoSpec.Tests
