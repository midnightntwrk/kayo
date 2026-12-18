import KoreLean.Rulings.FreeSequence
import KoreLean.Rulings.FreePart
import KoreLean.Builtins.Collections.Operations
import KoreLean.Proofs.Substitution.Denotation

/-! Finals that hold a value no term of the text writes. The reading is
    of the finals alone: one application is named by a variable, and every
    condition its soundness uses is tested here. -/

namespace KoreLean.Rulings.Unwritten

open Builtin Builtin.Collections

mutual
  /-- Every occurrence of one application gives way to another pattern. -/
  def swap (old new : Pat) : Pat → Pat
    | .app h ps => if Pat.app h ps == old then new else .app h (swapList old new ps)
    | .un o s p => .un o s (swap old new p)
    | .bin o s p q => .bin o s (swap old new p) (swap old new q)
    | .bind b s x p => .bind b s x (swap old new p)
    | .test o a s p => .test o a s (swap old new p)
    | .cmp o a s p q => .cmp o a s (swap old new p) (swap old new q)
    | p => p

  def swapList (old new : Pat) : List Pat → List Pat
    | [] => []
    | p :: ps => swap old new p :: swapList old new ps
end

def calls : Pat → List Pat := Pat.fold fun p found =>
  match p with
  | .app .. => p :: found.flatten
  | _ => found.flatten

def writesUnit (s : KSort) (d : SymbolDecl) : Bool :=
  hasHook d.attrs "LIST.unit" && d.args.isEmpty &&
    match d.result with
    | .var n => d.params.contains n
    | t => t == s

def unitless (sig : Signature) (s : KSort) : Bool :=
  sig.declarations.all fun d => !writesUnit s d

/-- LIST.make at length zero, at a list sort the text declares no unit of. -/
def emptyMake (sig : Signature) (accept : Pat → Bool) (p : Pat) : Option KSort :=
  match p with
  | .app h [.dv n text, q] =>
    match sig.result? p with
    | some s =>
      if named sig h [n,item] s "LIST.make" ∧ sig.sortOK [] n = true ∧
          domainName? sig n = some integers.hook ∧ domainName? sig s = some Kind.list.hook ∧
          libraryElement sig .list s = true ∧ unitless sig s = true ∧ intToken? text = some 0 ∧ accept q = true ∧
          p.closed = true ∧ p.binderKinds = true then some s
      else none
    | none => none
  | _ => none

def holder (s : KSort) : Var := ⟨"Unwritten", s, false⟩

/-- The application whose value is unwritten and the finals with a
    variable in its place. -/
structure Reading where
  sort : KSort
  call : Pat
  shape : List Pat
  entry : String

mutual
  def retained (mono : Head → Bool) (v : Var) : Pat → Bool
    | .var x => x == v
    | .app h ps => mono h && retainedArgs mono v ps
    | _ => false

  def retainedArgs (mono : Head → Bool) (v : Var) : List Pat → Bool
    | [] => false
    | p :: ps => retained mono v p || retainedArgs mono v ps
end

def freeSite (sig : Signature) (rs : Readings) (alive : Pat → Bool) (p : Pat) : Option (KSort × String) :=
  match p with
  | .app h [q] =>
    match sig.result? q with
    | some t =>
      if named sig h [t] World.k "FFI.free" = true ∧ h.sorts = [] ∧
          World.functionHead sig h = true ∧ World.domain sig = true ∧
          (World.extension rs = true ∨ World.settled sig "FFI.free" [t] = true) ∧ World.writer sig = false ∧
          q.every (P1.nodeOK sig []) = true ∧ alive q = true ∧
          p.closed = true ∧ p.binderKinds = true then some (World.k,ffiFree)
      else none
    | none => none
  | _ => none

def siteWith (sig : Signature) (rs : Readings) (accept alive : Pat → Bool) (p : Pat) : Option (KSort × String) :=
  match emptyMake sig accept p with
  | some s => some (s,offRange)
  | none => freeSite sig rs alive p

def site (x : Request) := siteWith x.signature x.readings

namespace Reading

def naming (r : Reading) : Var → Option Pat :=
  fun y => if y = holder r.sort then some r.call else none

def checked (x : Request) (accept alive : Pat → Bool) (fs : List Pat) (r : Reading) : Bool :=
  site x accept alive r.call == some (r.sort,r.entry) &&
    (r.shape.map fun g => g.subst KSort.var r.naming) == fs &&
    r.shape.all (fun g => g.binderKinds && g.every (Pat.freshBinder KSort.var)) &&
    r.shape.any fun g => g.freeVars.contains (holder r.sort) &&
      (g.every (P1.nodeOK x.signature []) && (((FreePart.find? x r.sort r.entry (holder r.sort) g r.call).isSome ||
        (FreeSequence.find? x r.sort r.entry (holder r.sort) g r.call).isSome) && alive g))

end Reading

@[noinline] private def scan (sig : Signature) (rs : Readings) (accept alive : Pat → Bool)
    (fs : List Pat) : Option Reading :=
  ((fs.flatMap calls).findSome? fun p =>
    (siteWith sig rs accept alive p).map fun (s,id) =>
      (⟨s, p, fs.map (swap p (.var (holder s))),id⟩ : Reading))

def read (x : Request) (accept alive : Pat → Bool) (fs : List Pat) : Option Reading :=
  (scan x.signature x.readings accept alive fs).filter
    (Reading.checked x accept alive fs)

def unwritten := "unsupported:coll-unwritten"

/-- The sorts whose empty list the finals hold unwritten. -/
def sorts (sig : Signature) (accept : Pat → Bool) (fs : List Pat) : List KSort :=
  ((fs.flatMap calls).filterMap (emptyMake sig accept)).eraseDups

/-- t356 (1): the end holds the empty list of a sort with no unit. A run
    of no step ends at its start as written, whatever the start holds,
    and an end names one sort only. -/
def detect (x : Request) (accept alive : Pat → Bool) (fs : List Pat) : Option End :=
  if fs.contains x.start then none
  else if 2 ≤ (sorts x.signature accept fs).length then some (.unsupported unwritten)
  else (read x accept alive fs).map fun r => .unwritable r.sort r.entry

end KoreLean.Rulings.Unwritten
