import Spec
import KayoPlausible

open KayoSpec KayoPlausible

namespace Obligations

instance : Arbitrary Unit := ⟨pure ()⟩
instance : Shrinkable Unit := ⟨fun _ => []⟩
instance : Arbitrary KayoBytes := ⟨KayoBytes.mk <$> arbitrary⟩
instance : Shrinkable KayoBytes := ⟨fun b => (shrink b.data).map KayoBytes.mk⟩
instance : Arbitrary KayoU256 :=
  ⟨KayoU256.ofNat <$> Gen.oneOf arbitrary [pure KAYO_U256_MAX, Gen.chooseNat 0 KAYO_U256_MAX]⟩
instance : Shrinkable KayoU256 := ⟨fun n => (shrink n.val).map KayoU256.ofNat⟩
instance : Arbitrary KayoF32 :=
  ⟨KayoF32.fromBits <$> Gen.oneOf arbitrary
    [pure 0, pure 0x80000000, pure 0x3F800000, pure 0xBF800000,
     pure 0x7F800000, pure 0xFF800000, pure 0x7FC00000]⟩
instance : Shrinkable KayoF32 :=
  ⟨fun x => (shrink x.toBits).map KayoF32.fromBits⟩
instance : Arbitrary KayoF64 :=
  ⟨KayoF64.fromBits <$> Gen.oneOf arbitrary
    [pure 0, pure 0x8000000000000000, pure 0x3FF0000000000000, pure 0xBFF0000000000000,
     pure 0x7FF0000000000000, pure 0xFFF0000000000000, pure 0x7FF8000000000000]⟩
instance : Shrinkable KayoF64 :=
  ⟨fun x => (shrink x.toBits).map KayoF64.fromBits⟩
instance {α : Type} [Arbitrary α] [KayoKeyOrd α] [BEq α] : Arbitrary (KayoSet α) :=
  ⟨(fun xs => List.foldl KayoSet.insert KayoSet.empty xs) <$> arbitrary⟩
instance {α : Type} [Shrinkable α] [KayoKeyOrd α] [BEq α] : Shrinkable (KayoSet α) :=
  ⟨fun xs => (shrink xs.elems).map (List.foldl KayoSet.insert KayoSet.empty)⟩
instance {α β : Type} [Arbitrary α] [Arbitrary β] [KayoKeyOrd α] [BEq α] :
    Arbitrary (KayoMap α β) :=
  ⟨(fun xs => List.foldl (fun m p => m.insert p.1 p.2) (KayoMap.empty : KayoMap α β)
     (xs : List (α × β))) <$> arbitrary⟩
instance {α β : Type} [Shrinkable α] [Shrinkable β] [KayoKeyOrd α] [BEq α] :
    Shrinkable (KayoMap α β) :=
  ⟨fun m => (shrink m.entries).map (List.foldl (fun acc p => acc.insert p.1 p.2) KayoMap.empty)⟩

instance (b : Option Bool) : Testable b :=
  ⟨⟨Unit, pure (some ()), fun _ => [], fun _ => b, fun _ => ""⟩⟩

def verdict : Outcome Bool → Option Bool
  | .ok b => some b
  | .refused "hook-unbound" => none
  | .refused _ => some false
  | .timeout => none
