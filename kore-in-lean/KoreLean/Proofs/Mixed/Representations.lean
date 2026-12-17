import KoreLean.Proofs.Mixed.Algebra

namespace KoreLean.MixedModel

open Builtin

variable {sig : Signature} {R : Steps} {s : KSort} {other : Other}

def intRep (other : Other) (R : Steps) (domain : domainName? sig s = some integers.hook) :
    Representation integers (algebra other sig R) s where
  encode := fun x => x
  injective := fun _ _ eq => eq
  carrier := fun z => ⟨fun _ => ⟨z,rfl⟩,fun _ => int_sorted domain z⟩
  tokens := by
    intro t _ z
    change token sig s t z ↔ ∃ n : Int, intToken? t = some n ∧ n = z
    unfold token
    rw [integer domain]
    constructor
    · exact fun eq => ⟨z,eq,rfl⟩
    · rintro ⟨n,eq,rfl⟩
      exact eq

def boolRep (other : Other) (R : Steps) (domain : domainName? sig s = some booleans.hook) :
    Representation booleans (algebra other sig R) s where
  encode := bit
  injective := bit_injective
  carrier := by
    intro z
    change carrier sig s z ↔ ∃ b, bit b = z
    unfold carrier
    rw [ite_eq_left (boolean domain)]
  tokens := by
    intro t _ z
    change token sig s t z ↔ ∃ b, t = toString b ∧ bit b = z
    unfold token
    rw [ite_eq_left (boolean domain)]

theorem int_canonical (domain : domainName? sig s = some integers.hook)
    (r : Representation integers (algebra other sig R) s) : r = intRep other R domain :=
  Representation.unique Bytes.intCodec r _

theorem bool_canonical (domain : domainName? sig s = some booleans.hook)
    (r : Representation booleans (algebra other sig R) s) : r = boolRep other R domain :=
  Representation.unique Collections.Reader.boolCodec r _

theorem ints : Interprets integers sig (algebra other sig R) :=
  fun _ _ domain => ⟨intRep other R domain⟩

theorem bools : Interprets booleans sig (algebra other sig R) :=
  fun _ _ domain => ⟨boolRep other R domain⟩

end KoreLean.MixedModel
