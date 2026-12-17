import KoreLean.Proofs.Primitive.Attributes
import KoreLean.Builtins.Arithmetic

namespace KoreLean.IntegerModel

open Builtin

abbrev Declarations := Primitive.Declarations .integer
abbrev declarationShape := Primitive.declarationShape .integer
abbrev Steps := KSort → Int → Int → Prop
abbrev Other := Head → List Int → Int

/-- Hooked operations use exact unbounded integers. The arbitrary zero
    covers arities or keys never constrained by the recognized laws. -/
def evaluate : String → List Int → Int
  | "INT.add", [x,y] => x + y
  | "INT.sub", [x,y] => x - y
  | "INT.mul", [x,y] => x * y
  | "INT.max", [x,y] => max x y
  | "INT.min", [x,y] => min x y
  | "INT.abs", [x] => Int.ofNat x.natAbs
  | "INT.not", [x] => ~~~x
  | "INT.and", [x,y] => Arithmetic.Bits.band.eval x y
  | "INT.or", [x,y] => Arithmetic.Bits.bor.eval x y
  | "INT.xor", [x,y] => Arithmetic.Bits.bxor.eval x y
  | _, _ => 0

def call (other : Other) (sig : Signature) (h : Head) (xs : List Int) : Int :=
  match Primitive.keyOf sig h with
  | some key => evaluate key xs
  | none => other h xs

def algebra (other : Other) (sig : Signature) (R : Steps) : Model where
  Val := Int
  carrier := fun _ _ => True
  rel := fun h xs z => call other sig h xs = z
  token := fun _ t z => intToken? t = some z
  step := R

variable {sig : Signature} {R : Steps} {s : KSort} {other : Other}

def representation (other : Other) (sig : Signature) (R : Steps) (s : KSort) :
    Representation integers (algebra other sig R) s where
  encode := fun x => x
  injective := fun _ _ eq => eq
  carrier := fun z => ⟨fun _ => ⟨z,rfl⟩,fun _ => True.intro⟩
  tokens := by
    intro t _ z
    change intToken? t = some z ↔ ∃ x : Int, intToken? t = some x ∧ x = z
    constructor
    · exact fun eq => ⟨z,eq,rfl⟩
    · rintro ⟨x,eq,rfl⟩
      exact eq

theorem canonical (r : Representation integers (algebra other sig R) s) :
    r = representation other sig R s :=
  Representation.unique Bytes.intCodec r _

theorem ints : Interprets integers sig (algebra other sig R) :=
  fun s _ _ => ⟨representation other sig R s⟩

theorem sorted : (algebra other sig R).Sorted sig where
  nonempty := fun _ _ => ⟨(0 : Int),True.intro⟩
  symbols := fun _ _ _ _ _ _ _ _ _ => True.intro
  tokens := fun _ _ _ _ _ => True.intro
  steps := fun _ _ _ _ => ⟨True.intro,True.intro⟩

theorem functional (f : Operation) : (algebra other sig R).Functional f :=
  ⟨fun xs _ => ⟨call other sig f.head xs,rfl⟩,fun _ _ _ _ hy hz => Eq.trans (Eq.symm hy) hz⟩

theorem attributes (a : Declarations sig) (c : Choice) :
    AttributeLaws sig c (algebra other sig R) :=
  a.attributes c functional

end KoreLean.IntegerModel
