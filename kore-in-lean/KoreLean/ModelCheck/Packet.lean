import KoreLean.ModelCheck.Generated
import KoreLean.Builtins.Coherence

namespace KoreLean.PacketModel

open Builtin

def marks : List (Option String) :=
  [none, some integers.hook, some booleans.hook, some strings.hook]

def shape (sig : Signature) : Bool :=
  sig.sentences.all fun
    | .sortDecl d =>
      decide (hookName? d.attrs ∈ marks ∧ Text.hookless sig (.app d.name []) = false ∧
        (hookName? d.attrs = none ∨ d.hooked = true))
    | .symbol d =>
      decide (d.params = [] ∧ bare d.attrs "constructor" = true ∧
        hookName? d.attrs = none ∧ domainName? sig (d.operation []).result = none)
    | _ => true

def scalarSort (sig : Signature) (s : KSort) : Bool :=
  domainName? sig s == some integers.hook || domainName? sig s == some booleans.hook ||
    domainName? sig s == some strings.hook

def initial (sig : Signature) : List KSort :=
  (sig.sentences.filterMap fun
    | .sortDecl d => some (KSort.app d.name [])
    | _ => none).filter (scalarSort sig)

def derive (sig : Signature) : Nat → List KSort
  | 0 => initial sig
  | n + 1 => GeneratedModel.round sig (derive sig n)

def deriveFast (sig : Signature) (n : Nat) : List KSort :=
  GeneratedModel.untilStable (GeneratedModel.round sig) n (initial sig)

@[csimp] theorem derive_eq_fast : derive = deriveFast := by
  funext sig n
  rw [deriveFast, GeneratedModel.untilStable_eq]
  induction n with
  | zero => rfl
  | succ n ih => rw [derive, Nat.repeat, ih]

def seeds (sig : Signature) : Bool :=
  let known := derive sig sig.declarations.length
  sig.sentences.all fun
    | .sortDecl d => d.params.isEmpty && known.contains (.app d.name [])
    | _ => true

end KoreLean.PacketModel
