import Std

namespace KoreLean

inductive KSort where
  | var (name : String)
  | app (name : String) (args : List KSort)
  deriving Inhabited, Repr

abbrev SortEnv := String → KSort

namespace KSort

/- Lean's derived BEq for nested inductives is partial. Use a transparent
   traversal so certificate equality reduces in the kernel. -/
mutual
  def same : KSort → KSort → Bool
    | .var x, .var y => x == y
    | .app n ss, .app m ts => n == m && sameList ss ts
    | _, _ => false

  def sameList : List KSort → List KSort → Bool
    | [], [] => true
    | s :: ss, t :: ts => same s t && sameList ss ts
    | _, _ => false
end

mutual
  theorem same_iff (a b : KSort) : same a b = true ↔ a = b := by
    cases a with
    | var _ => cases b <;> simp [same]
    | app n xs =>
      have ih := fun ys => sameList_iff xs ys
      cases b <;> simp [same, ih]

  theorem sameList_iff (as' bs : List KSort) : sameList as' bs = true ↔ as' = bs := by
    cases as' with
    | nil => cases bs <;> simp [sameList]
    | cons a tail =>
      have ih := fun b => same_iff a b
      have rest := fun ys => sameList_iff tail ys
      cases bs <;> simp [sameList, ih, rest]
end

def sameShared (p q : KSort) := withPtrEq p q (fun _ => same p q) (same_iff p q).mpr

@[csimp] theorem same_eq_shared : @same = @sameShared := rfl

instance : BEq KSort := ⟨same⟩

instance : LawfulBEq KSort where
  rfl {a} := (same_iff a a).mpr rfl
  eq_of_beq {a b} := (same_iff a b).mp

instance : DecidableEq KSort := instDecidableEqOfLawfulBEq

mutual
  def subst (σ : SortEnv) : KSort → KSort
    | .var n => σ n
    | .app n ss => .app n (substList σ ss)

  def substList (σ : SortEnv) : List KSort → List KSort
    | [] => []
    | s :: ss => subst σ s :: substList σ ss
end

mutual
  def fold {α : Type} (v : String → α) (f : String → List α → α) : KSort → α
    | .var n => v n
    | .app n ss => f n (foldList v f ss)

  def foldList {α : Type} (v : String → α) (f : String → List α → α) : List KSort → List α
    | [] => []
    | s :: ss => fold v f s :: foldList v f ss
end

def ground : KSort → Bool := fold (fun _ => false) (fun _ xs => xs.all id)

def inst (params : List String) (actual : List KSort) : SortEnv :=
  fun n => ((params.zip actual).lookup n).getD (.var n)

end KSort

structure Head where
  name : String
  sorts : List KSort := []
  deriving Inhabited, Repr, DecidableEq

def Head.subst (h : Head) (σ : SortEnv) : Head := ⟨h.name, KSort.substList σ h.sorts⟩

structure Var where
  name : String
  ty : KSort
  isSet : Bool := false
  deriving Inhabited, Repr, DecidableEq

def Var.sameName (x y : Var) : Bool := x.name == y.name && x.isSet == y.isSet

def Var.subst (x : Var) (σ : SortEnv) : Var := { x with ty := x.ty.subst σ }

end KoreLean

namespace KoreLean

inductive Unary where
  | neg | next
  deriving Inhabited, Repr, DecidableEq

inductive Binary where
  | conj | disj | imp | iff | rewrites
  deriving Inhabited, Repr, DecidableEq

inductive Binder where
  | ex | all | mu | nu
  deriving Inhabited, Repr, DecidableEq

def Binder.fixed : Binder → Bool
  | .mu | .nu => true
  | _ => false

inductive TestOp where
  | ceil | floor
  deriving Inhabited, Repr, DecidableEq

inductive CompareOp where
  | eq | mem
  deriving Inhabited, Repr, DecidableEq

/-- The parser expands associative sugar. A fixed point carries its variable's sort. -/
inductive Pat where
  | var (x : Var)
  | lit (text : String)
  | app (head : Head) (args : List Pat)
  | top (ty : KSort)
  | bot (ty : KSort)
  | un (op : Unary) (ty : KSort) (p : Pat)
  | bin (op : Binary) (ty : KSort) (p q : Pat)
  | bind (op : Binder) (ty : KSort) (x : Var) (body : Pat)
  | test (op : TestOp) (arg result : KSort) (p : Pat)
  | cmp (op : CompareOp) (arg result : KSort) (p q : Pat)
  | dv (ty : KSort) (text : String)
  deriving Inhabited, Repr

namespace Pat

mutual
  def same : Pat → Pat → Bool
    | .var x, .var y => x == y
    | .lit x, .lit y => x == y
    | .app f xs, .app g ys => f == g && sameList xs ys
    | .top s, .top t | .bot s, .bot t => s == t
    | .un o s p, .un i t q => o == i && (s == t && same p q)
    | .bin o s p q, .bin i t x y => o == i && (s == t && (same p x && same q y))
    | .bind b s v p, .bind c t w q => b == c && (s == t && (v == w && same p q))
    | .test o a s p, .test i b t q => o == i && (a == b && (s == t && same p q))
    | .cmp o a s p q, .cmp i b t x y =>
      o == i && (a == b && (s == t && (same p x && same q y)))
    | .dv s v, .dv t w => s == t && v == w
    | _, _ => false

  def sameList : List Pat → List Pat → Bool
    | [], [] => true
    | x :: xs, y :: ys => same x y && sameList xs ys
    | _, _ => false
end

mutual
  theorem same_iff (p q : Pat) : same p q = true ↔ p = q := by
    cases p with
    | var _ | lit _ | top _ | bot _ | dv _ _ => cases q <;> simp [same]
    | app _ xs =>
      have ih := fun ys => sameList_iff xs ys
      cases q <;> simp [same, ih]
    | un _ _ a | bind _ _ _ a | test _ _ _ a =>
      have ih := fun b => same_iff a b
      cases q <;> simp [same, ih]
    | bin _ _ a b | cmp _ _ _ a b =>
      have left := fun x => same_iff a x
      have right := fun y => same_iff b y
      cases q <;> simp [same, left, right]

  theorem sameList_iff (xs ys : List Pat) : sameList xs ys = true ↔ xs = ys := by
    cases xs with
    | nil => cases ys <;> simp [sameList]
    | cons a tail =>
      have ih := fun b => same_iff a b
      have rest := fun bs => sameList_iff tail bs
      cases ys <;> simp [sameList, ih, rest]
end

@[inline] private def sharedCheck (p q : Pat) (next : Unit → {b : Bool // b = same p q}) :
    {b : Bool // b = same p q} :=
  ⟨withPtrEq p q (fun _ => (next ()).val)
    (fun eq => (next ()).property.trans ((same_iff p q).mpr eq)), (next ()).property⟩

mutual
  private def sameTree (p q : Pat) : {b : Bool // b = same p q} :=
    sharedCheck p q fun _ =>
      match p, q with
      | .app f xs, .app g ys =>
        ⟨f == g && (sameTrees xs ys).val, by rw [(sameTrees xs ys).property]; rfl⟩
      | a, b => ⟨same a b, rfl⟩
  termination_by structural p
  private def sameTrees (xs ys : List Pat) : {b : Bool // b = sameList xs ys} :=
    match xs, ys with
    | a :: as', b :: bs =>
      ⟨(sameTree a b).val && (sameTrees as' bs).val, by
        rw [(sameTree a b).property, (sameTrees as' bs).property]; rfl⟩
    | [], [] => ⟨true, rfl⟩
    | [], _ :: _ | _ :: _, [] => ⟨false, rfl⟩
  termination_by structural xs
end

def sameShared (p q : Pat) := (sameTree p q).val

@[csimp] theorem same_eq_shared : @same = @sameShared :=
  funext fun p => funext fun q => (sameTree p q).property.symm

instance : BEq Pat := ⟨same⟩

instance : LawfulBEq Pat where
  rfl {a} := (same_iff a a).mpr rfl
  eq_of_beq {a b} := (same_iff a b).mp

instance : DecidableEq Pat := instDecidableEqOfLawfulBEq

/- A bottom-up traversal, also usable with function-valued results for inherited context. -/
mutual
  def fold {α : Type} (f : Pat → List α → α) : Pat → α
    | p@(.app _ ps) => f p (foldList f ps)
    | p@(.un _ _ a) | p@(.bind _ _ _ a) | p@(.test _ _ _ a) => f p [fold f a]
    | p@(.bin _ _ a b) | p@(.cmp _ _ _ a b) => f p [fold f a, fold f b]
    | p => f p []

  def foldList {α : Type} (f : Pat → List α → α) : List Pat → List α
    | [] => []
    | p :: ps => fold f p :: foldList f ps
end

def withChildren (p : Pat) (cs : List Pat) : Pat :=
  match p, cs with
  | .app h _, _ => .app h cs
  | .un op s _, [q] => .un op s q
  | .bin op s _ _, [q,r] => .bin op s q r
  | .bind op s x _, [q] => .bind op s x q
  | .test op a s _, [q] => .test op a s q
  | .cmp op a s _ _, [q,r] => .cmp op a s q r
  | _, _ => p

def every (ok : Pat → Bool) : Pat → Bool :=
  fold fun p xs => ok p && xs.all id

/- Avoid allocating one list of child results per node in whole-term
    checks. Only affirmative checks visit all the children. -/
mutual
  def checkTree (ok : Pat → Bool) (p : Pat) : Bool :=
    ok p && match p with
    | .app _ ps => checkTrees ok ps
    | .un _ _ a | .bind _ _ _ a | .test _ _ _ a => checkTree ok a
    | .bin _ _ a b | .cmp _ _ _ a b => checkTree ok a && checkTree ok b
    | _ => true
  def checkTrees (ok : Pat → Bool) : List Pat → Bool
    | [] => true
    | p :: ps => checkTree ok p && checkTrees ok ps
end

mutual
  theorem checkTree_eq (ok : Pat → Bool) (p : Pat) : checkTree ok p = every ok p := by
    cases p with
    | app _ ps => rw [checkTree, checkTrees_eq, every, fold]
    | un _ _ a | bind _ _ _ a | test _ _ _ a =>
      rw [checkTree, checkTree_eq ok a]
      simp [every,fold]
    | bin _ _ a b | cmp _ _ _ a b =>
      rw [checkTree, checkTree_eq ok a, checkTree_eq ok b]
      simp [every,fold]
    | _ => simp [checkTree, every, fold]
  theorem checkTrees_eq (ok : Pat → Bool) (ps : List Pat) :
      checkTrees ok ps = (foldList (fun p xs => ok p && xs.all id) ps).all id := by
    cases ps with
    | nil => rfl
    | cons p ps =>
      rw [checkTrees, checkTree_eq ok p, checkTrees_eq ok ps]
      rfl
end

@[csimp] theorem every_eq_checkTree : @every = @checkTree :=
  funext fun ok => funext fun p => (checkTree_eq ok p).symm

def freeVars : Pat → List Var :=
  fold fun p xs =>
    match p with
    | .var x => [x]
    | .bind _ _ x _ => xs.flatten.filter (fun y => y != x)
    | _ => xs.flatten

def closed (p : Pat) : Bool := p.freeVars.isEmpty

mutual
  private def closedTree : Pat → Bool
    | .app _ ps => closedTrees ps
    | .un _ _ p | .test _ _ _ p => closedTree p
    | .bin _ _ a b | .cmp _ _ _ a b => closedTree a && closedTree b
    | p => closed p

  private def closedTrees : List Pat → Bool
    | [] => true
    | p :: ps => closedTree p && closedTrees ps
end

mutual
  private theorem closedTree_eq (p : Pat) : closedTree p = closed p := by
    cases p with
    | app h ps => exact closedTrees_eq h ps
    | un _ _ a | test _ _ _ a =>
      simp [closedTree, closedTree_eq a, closed, freeVars, fold]
    | bin _ _ a b | cmp _ _ _ a b =>
      apply Bool.eq_iff_iff.mpr
      simp [closedTree, closedTree_eq a, closedTree_eq b, closed, freeVars, fold]
    | _ => rfl

  private theorem closedTrees_eq (h : Head) (ps : List Pat) :
      closedTrees ps = closed (.app h ps) := by
    cases ps with
    | nil => rfl
    | cons p ps =>
      rw [closedTrees, closedTree_eq p, closedTrees_eq h ps]
      apply Bool.eq_iff_iff.mpr
      simp [closed, freeVars, fold, foldList]
end

@[csimp] private theorem closed_eq_tree : @closed = @closedTree :=
  funext fun p => (closedTree_eq p).symm

mutual
  def finalForm : Pat → Bool
    | .un .next .. | .bin .rewrites .. => false
    | .app _ ps => finalArgs ps
    | .un .neg _ p | .test _ _ _ p => finalForm p
    | .bin _ _ p q | .cmp _ _ _ p q => finalForm p && finalForm q
    | .bind b _ _ p => !b.fixed && finalForm p
    | _ => true

  def finalArgs : List Pat → Bool
    | [] => true
    | p :: ps => finalForm p && finalArgs ps
end

def annotatedSort? : Pat → Option KSort
  | .var x => some x.ty
  | .lit _ | .app .. => none
  | .dv s _ | .top s | .bot s | .un _ s _ | .bin _ s _ _
  | .bind _ s _ _ | .test _ _ s _ | .cmp _ _ s _ _ => some s

mutual
  /-- Simultaneous replacement. Ground values cannot capture a variable.
      For sort instantiation, supply an empty substitution of terms. -/
  def subst (σ : SortEnv) (θ : Var → Option Pat) : Pat → Pat
    | .var x => (θ x).getD (.var (x.subst σ))
    | .lit t => .lit t
    | .app h ps => .app (h.subst σ) (substList σ θ ps)
    | .top s => .top (s.subst σ)
    | .bot s => .bot (s.subst σ)
    | .un o s p => .un o (s.subst σ) (subst σ θ p)
    | .bin o s p q => .bin o (s.subst σ) (subst σ θ p) (subst σ θ q)
    | .bind b s x p =>
      .bind b (s.subst σ) (x.subst σ) (subst σ (fun y => if x == y then none else θ y) p)
    | .test o a s p => .test o (a.subst σ) (s.subst σ) (subst σ θ p)
    | .cmp o a s p q => .cmp o (a.subst σ) (s.subst σ) (subst σ θ p) (subst σ θ q)
    | .dv s t => .dv (s.subst σ) t

  def substList (σ : SortEnv) (θ : Var → Option Pat) : List Pat → List Pat
    | [] => []
    | p :: ps => subst σ θ p :: substList σ θ ps
end

def instantiate (p : Pat) (σ : SortEnv) : Pat := p.subst σ (fun _ => none)

end Pat
end KoreLean

namespace KoreLean

abbrev Attrs := List Pat

def hasAttr (attrs : Attrs) (key : String) : Bool :=
  attrs.any fun
    | .app h _ => h.name == key
    | _ => false

/-- SIMPFORM includes kompile's empty string for an omitted priority. -/
def simplificationAttr (attrs : Attrs) : Bool :=
  attrs.any fun
    | .app ⟨"simplification", []⟩ [] => true
    | .app ⟨"simplification", []⟩ [.lit t] => t.all Char.isDigit
    | _ => false

def Builtin.hookStrings (attrs : Attrs) : List String :=
  attrs.filterMap fun
    | .app ⟨"hook", []⟩ [.lit t] => some t
    | _ => none

def hookForm (attrs : Attrs) : Bool := !(Builtin.hookStrings attrs).isEmpty

def unitForm : Pat → Option String
  | .app ⟨"unit", []⟩ [.app ⟨n, []⟩ []] => some n
  | _ => none

def hasUnit (attrs : Attrs) := !(attrs.filterMap unitForm).isEmpty

def ovlForm : Pat → Option (String × String)
  | .app ⟨"symbol-overload", []⟩ [.app big _, .app small _] => some (small.name, big.name)
  | _ => none

def hasOverload (attrs : Attrs) := !(attrs.filterMap ovlForm).isEmpty

structure SortDecl where
  name : String
  params : List String
  hooked : Bool
  attrs : Attrs
  deriving Inhabited, Repr, BEq

def SortDecl.hasDomainValues (d : SortDecl) : Bool :=
  d.attrs.contains (.app ⟨"hasDomainValues",[]⟩ [])

structure SymbolDecl where
  name : String
  params : List String
  args : List KSort
  result : KSort
  hooked : Bool
  attrs : Attrs
  deriving Inhabited, Repr, DecidableEq

structure Formula where
  params : List String
  body : Pat
  attrs : Attrs
  deriving Inhabited, Repr, BEq, DecidableEq

def Formula.conventions (f : Formula) : Attrs :=
  if simplificationAttr f.attrs then [] else f.attrs

inductive Sentence where
  | imports (name : String) (attrs : Attrs)
  | sortDecl (decl : SortDecl)
  | symbol (decl : SymbolDecl)
  | aliasDecl (decl : SymbolDecl) (lhs rhs : Pat)
  | ax (formula : Formula)
  | claim (formula : Formula)
  deriving Inhabited, Repr, BEq

def Sentence.name? : Sentence → Option String
  | .sortDecl d => some d.name
  | .symbol d | .aliasDecl d .. => some d.name
  | _ => none

def Sentence.params : Sentence → List String
  | .sortDecl d => d.params
  | .symbol d | .aliasDecl d .. => d.params
  | .ax f | .claim f => f.params
  | .imports .. => []

structure KModule where
  name : String
  sentences : List Sentence
  attrs : Attrs
  deriving Inhabited, Repr, BEq

structure Definition where
  attrs : Attrs
  modules : List KModule
  deriving Inhabited, Repr, BEq

end KoreLean
