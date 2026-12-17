import KoreLean.Proofs.Boolean.Profile
import KoreLean.Proofs.Primitive.Attributes

namespace KoreLean.BooleanModel

open Builtin

/-- A completion of the required graphs. Unmarked symbols and
    applications outside the required arities can be constant here. -/
def evaluate : Option String → List Bool → Bool
  | some "BOOL.not", [x] => !x
  | some "BOOL.and", [x,y] | some "BOOL.andThen", [x,y] => x && y
  | some "BOOL.or", [x,y] | some "BOOL.orElse", [x,y] => x || y
  | some "BOOL.xor", [x,y] | some "BOOL.ne", [x,y] | some "KEQUAL.ne", [x,y] => x != y
  | some "BOOL.eq", [x,y] | some "KEQUAL.eq", [x,y] => x == y
  | some "BOOL.implies", [x,y] => !x || y
  | some "KEQUAL.ite", [x,y,z] => if x then y else z
  | _, _ => false

/-- A client controls unmarked heads. All marked operations retain
    their prescribed graphs, including at polymorphic instances. -/
structure Dispatch where
  call : Head → Option String → List Bool → Bool
  hooked : ∀ h k xs, call h (some k) xs = evaluate (some k) xs

def Dispatch.standard : Dispatch :=
  ⟨fun _ key xs => evaluate key xs,fun _ _ _ => rfl⟩

def Dispatch.custom (user : Head → List Bool → Bool) : Dispatch where
  call := fun h key xs =>
    match key with
    | some k => evaluate (some k) xs
    | none => user h xs
  hooked := fun _ _ _ => rfl

abbrev Steps := KSort → Bool → Bool → Prop

/-- The same two points can be shared across carriers. The signature
    determines each head's graph via its declaration. Priority and
    rule enablement will determine the transition relation separately. -/
def algebraWith (D : Dispatch) (sig : Signature) (R : Steps) : Model where
  Val := Bool
  carrier := fun _ _ => True
  rel := fun h xs z => D.call h (keyOf sig h) xs = z
  token := fun _ t z => t = toString z
  step := R

def algebra (sig : Signature) (R : Steps) : Model :=
  algebraWith .standard sig R

variable {sig : Signature} {R : Steps} {s : KSort} {f : Operation} {D : Dispatch}

theorem custom_rel (user : Head → List Bool → Bool) {h : Head}
    (unmarked : keyOf sig h = none) (xs : List Bool) (z : Bool) :
    (algebraWith (.custom user) sig R).rel h xs z ↔ user h xs = z := by
  change (Dispatch.custom user).call h (keyOf sig h) xs = z ↔ _
  rw [unmarked] <;> rfl

def representationWith (D : Dispatch) (sig : Signature) (R : Steps) (s : KSort) :
    Representation booleans (algebraWith D sig R) s where
  encode := fun x => x
  injective := fun _ _ eq => eq
  carrier := fun z => ⟨fun _ => ⟨z,rfl⟩,fun _ => True.intro⟩
  tokens := by
    intro t _ z
    change t = @toString Bool _ z ↔ ∃ x : Bool, t = toString x ∧ x = z
    constructor
    · exact fun eq => ⟨z,eq,rfl⟩
    · rintro ⟨x,eq,rfl⟩
      exact eq

def representation (sig : Signature) (R : Steps) (s : KSort) :
    Representation booleans (algebra sig R) s :=
  representationWith .standard sig R s

theorem canonicalWith (r : Representation booleans (algebraWith D sig R) s) :
    r = representationWith D sig R s :=
  Representation.unique Collections.Reader.boolCodec r _

theorem boolsWith : Interprets booleans sig (algebraWith D sig R) :=
  fun s _ _ => ⟨representationWith D sig R s⟩

theorem sortedWith : (algebraWith D sig R).Sorted sig where
  nonempty := fun _ _ => ⟨false,True.intro⟩
  symbols := fun _ _ _ _ _ _ _ _ _ => True.intro
  tokens := fun _ _ _ _ _ => True.intro
  steps := fun _ _ _ _ => ⟨True.intro,True.intro⟩

theorem functionalWith (f : Operation) : (algebraWith D sig R).Functional f :=
  ⟨fun xs _ => ⟨D.call f.head (keyOf sig f.head) xs,rfl⟩,
   fun _ _ _ _ hy hz => Eq.trans (Eq.symm hy) hz⟩

theorem Declarations.noConstructor (a : Declarations sig) (ctor : isConstructor sig f) : False :=
  a.primitive.noConstructor ctor

theorem Declarations.attributesWith (a : Declarations sig) (c : Choice) :
    AttributeLaws sig c (algebraWith D sig R) :=
  a.primitive.attributes c functionalWith

theorem Declarations.attributes (a : Declarations sig) (c : Choice) :
    AttributeLaws sig c (algebra sig R) :=
  a.attributesWith (D := .standard) (R := R) c

theorem canonical (r : Representation booleans (algebra sig R) s) :
    r = representation sig R s :=
  canonicalWith (D := .standard) (R := R) r

theorem bools : Interprets booleans sig (algebra sig R) := boolsWith (D := .standard) (R := R)

theorem sorted : (algebra sig R).Sorted sig := sortedWith (D := .standard) (R := R)

theorem functional (f : Operation) : (algebra sig R).Functional f :=
  functionalWith (D := .standard) (R := R) f

end KoreLean.BooleanModel
