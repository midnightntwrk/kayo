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
