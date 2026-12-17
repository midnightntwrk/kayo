import KoreLean.Proofs.Primitive.Attributes
import KoreLean.Proofs.ValiditySpecInstantiation

namespace KoreLean.Primitive.Declarations

variable {kind : Kind} {sig : Signature} {d : SymbolDecl} {f : Operation}

theorem profile (a : Declarations kind sig) (decl : Declared sig d f) :
    sig.profile? f.head = some (f.args,f.result) := by
  obtain ⟨_,pr⟩ := a.presents
  have mem := (pr.text _).mp (Signature.mem_declarations.mp decl.1)
  have name := congrArg (fun o : Operation => o.head.name) decl.2.2.2
  apply (P1.Spec.profile_iff pr _ _ _).mpr
  refine ⟨d,⟨.inl mem,name.symm⟩,decl.2.1.symm,?_,?_⟩
  · rw [KSort.substList_map]
    exact (congrArg Operation.args decl.2.2.2).symm
  · exact (congrArg Operation.result decl.2.2.2).symm

end KoreLean.Primitive.Declarations

namespace KoreLean.MixedModel

open Builtin

abbrev Declarations := Primitive.Declarations .mixed
abbrev declarationShape := Primitive.declarationShape .mixed
abbrev Steps := KSort → Int → Int → Prop

def bit (b : Bool) : Int := if b then 1 else 0
def unpack (v : Int) : Bool := v == 1

theorem unpack_bit (b : Bool) : unpack (bit b) = b := by cases b <;> decide

theorem bit_injective (x y : Bool) (eq : bit x = bit y) : x = y := by
  rw [← unpack_bit x,← unpack_bit y,eq]

def isBool (sig : Signature) (s : KSort) : Bool := domainName? sig s == some booleans.hook

/-- Sort carriers need not be pairwise disjoint. Sharing 0 and 1
    between Int and Bool still requires distinct token languages. -/
def carrier (sig : Signature) (s : KSort) (x : Int) : Prop :=
  if isBool sig s then ∃ b, bit b = x else True

def token (sig : Signature) (s : KSort) (t : String) (x : Int) : Prop :=
  if isBool sig s then ∃ b, t = toString b ∧ bit b = x else intToken? t = some x

/-- Totalize operations at unspecified profiles. On all values already
    in the declared result carrier, this projection is the identity. -/
def project (sig : Signature) (s : KSort) (x : Int) : Int :=
  if isBool sig s then bit (unpack x) else x

variable {sig : Signature} {s : KSort} {x : Int} {t : String}

theorem boolean (domain : domainName? sig s = some booleans.hook) : isBool sig s = true :=
  beq_of_eq domain

theorem integer (domain : domainName? sig s = some integers.hook) : isBool sig s = false := by
  rw [isBool,domain] <;> decide

theorem zero (sig : Signature) (s : KSort) : carrier sig s 0 := by
  unfold carrier
  split
  · exact ⟨false,rfl⟩
  · exact trivial

theorem token_sorted (v : token sig s t x) : carrier sig s x := by
  unfold carrier
  unfold token at v
  split
  next positive =>
    rw [ite_eq_left positive] at v
    obtain ⟨b,_,eq⟩ := v
    exact ⟨b,eq⟩
  next => exact trivial

theorem project_sorted (sig : Signature) (s : KSort) (x : Int) :
    carrier sig s (project sig s x) := by
  by_cases ok : isBool sig s = true
  · rw [carrier,project,ite_eq_left ok,ite_eq_left ok]
    exact ⟨unpack x,rfl⟩
  · rw [carrier,ite_eq_right ok]
    exact trivial

theorem project_fixed (typed : carrier sig s x) : project sig s x = x := by
  unfold project
  split
  next positive =>
    rw [carrier,ite_eq_left positive] at typed
    obtain ⟨b,rfl⟩ := typed
    exact congrArg bit (unpack_bit b)
  next => rfl

theorem bit_sorted (domain : domainName? sig s = some booleans.hook) (b : Bool) :
    carrier sig s (bit b) := by
  rw [carrier,ite_eq_left (boolean domain)]
  exact ⟨b,rfl⟩

theorem int_sorted (domain : domainName? sig s = some integers.hook) (n : Int) :
    carrier sig s n := by
  simp [carrier,integer domain]

end KoreLean.MixedModel
