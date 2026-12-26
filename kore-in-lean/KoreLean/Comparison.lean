import KoreLean.Proofs.OutputSet
import KoreLean.Builtins.Float
import KoreLean.Builtins.MInt.Tokens
import KoreLean.Builtins.Collections.Cells

namespace KoreLean

namespace SameSet

variable {α : Type} {xs ys zs : List α}

theorem refl (xs : List α) : SameSet xs xs := fun _ => Iff.rfl
theorem symm (h : SameSet xs ys) : SameSet ys xs := fun x => (h x).symm
theorem trans (h : SameSet xs ys) (k : SameSet ys zs) : SameSet xs zs :=
  fun x => (h x).trans (k x)

theorem transfer {P : α → Prop} (h : SameSet xs ys) (all : ∀ x ∈ xs, P x) :
    ∀ x ∈ ys, P x := fun x hx => all x ((h x).mpr hx)

end SameSet

namespace End.Agrees

theorem refl (a : End) : a.Agrees a := by
  cases a <;> first | exact SameSet.refl _ | rfl

theorem symm {a b : End} (h : a.Agrees b) : b.Agrees a := by
  cases a <;> cases b <;> unfold End.Agrees at h ⊢ <;>
    first | exact SameSet.symm h | exact Eq.symm h

theorem trans {a b c : End} (ab : a.Agrees b) (bc : b.Agrees c) : a.Agrees c := by
  cases a <;> cases b <;> simp only [End.Agrees, reduceCtorEq] at ab
    <;> try contradiction
  all_goals
    cases c <;> simp only [End.Agrees, reduceCtorEq] at bc ⊢
      <;> first | contradiction | exact SameSet.trans ab bc | exact Eq.trans ab bc

theorem equivalence : Equivalence End.Agrees := ⟨refl, symm, trans⟩

end End.Agrees

theorem Writable.transfer {x : Request} {fs gs : List Pat} (w : Writable x fs)
    (same : SameSet fs gs) : Writable x gs :=
  fun p hp => w p ((same p).mpr hp)

/-- Transport is for the complete classified answer, including every citation.
    It makes no appeal to a canonical enumeration of a K Set. -/
theorem Catalogue.Holds.transfer {k : Catalogue} {x : Request} {a b : End}
    (h : k.Holds x a) (same : a.Agrees b) : k.Holds x b := by
  cases a <;> cases b <;> simp only [End.Agrees, reduceCtorEq] at same
    <;> first | contradiction | exact same ▸ h | skip
  · exact ⟨Writable.transfer h.1 same, P2.of_same_set h.2 same.symm⟩
  · exact ⟨SameSet.transfer same h.1, h.2⟩
  · exact SameSet.transfer same h

theorem Catalogue.holds_iff {k : Catalogue} {x : Request} {a b : End}
    (same : a.Agrees b) : k.Holds x a ↔ k.Holds x b :=
  ⟨fun h => h.transfer same, fun h => h.transfer same.symm⟩

end KoreLean

/-! SCHEMA §2.3. End comparison is request-relative. These transformations
    do not apply to sentences, proof certificates, or execution steps. -/
namespace KoreLean.Comparison
open Builtin

/-- Use the same width as the request and the backend. An otherwise
    printable residue at an unsettled sort stays in its original spelling. -/
private def wordText (x : Request) (sig : Signature) (s : KSort) (text : String) : Option String := do
  let .app _ [.app _ []] := s | none
  let w ← MInt.requestWidth? x.start sig x.readings s
  guard (MInt.agreedWidth? (MInt.unsettled x) sig x.readings s = some w ∧ w ≤ 16384)
  let bits ← MInt.parse? x.readings w text
  let printed := MInt.printWord bits
  guard (MInt.parse? x.readings w printed = some bits)
  return printed

/-- Normalize the exact rational without constructing ten to the written exponent.
    This also handles overflow spellings and formats outside the rounding grid. -/
private def exactDecimal (rs : Readings) (body suffix : String) : Option String := do
  let (form,neg,n,e,places) ← BinaryFloat.decimalParts? body
  guard (form.enabled rs)
  if n = 0 then guard (rs.contains (BinaryFloat.zeroSign.key,"written-sign"))
  let sign := if neg then "-" else ""
  if n = 0 then return sign ++ "0.0" ++ suffix
  let digits := toString n
  let kept := BinaryFloat.trimZeros digits
  let power := e - Int.ofNat places + Int.ofNat (digits.length - kept.length)
  return sign ++ kept ++ ".0e" ++ toString power ++ suffix

/-- Fold finite values only after a round trip at their own format.
    The infinity token is distinct here from an overflowing decimal. -/
private def floatText (rs : Readings) (text : String) : Option String := do
  let (body,f) ← BinaryFloat.suffix? text
  let suffix := s!"p{f.p}x{f.e}"
  match body with
  | "NaN" => return "NaN" ++ suffix
  | "Infinity" | "+Infinity" => return "Infinity" ++ suffix
  | "-Infinity" => return "-Infinity" ++ suffix
  | _ =>
    if let some x := BinaryFloat.parse? rs text then
      if let .finite _ m _ := x.value then
        guard (m ≠ 0 ∨ (BinaryFloat.zeroSign.key,"written-sign") ∈ rs)
        let printed := BinaryFloat.printFloat x
        if BinaryFloat.parse? rs printed = some x then return printed
    exactDecimal rs body suffix

private def literal (x : Request) (sig : Signature) (s : KSort) (t : String) : Pat :=
  .dv s (match domainName? sig s with
    | some "INT.Int" => ((intToken? t).map toString).getD t
    | none => (wordText x sig s t).getD t
    | some "FLOAT.Float" => (floatText x.readings t).getD t
    | _ => t)

private def rebuild : Pat → List Pat → Pat
  | .app h _, ps => .app h ps
  | .un op s _, [p] => .un op s p
  | .bin op s _ _, [p,q] => .bin op s p q
  | .bind op s v _, [p] => .bind op s v p
  | .test op a s _, [p] => .test op a s p
  | .cmp op a s _ _, [p,q] => .cmp op a s p q
  | p, _ => p

private abbrev Rename := List (Var × Var) → StateM (List String) Pat

private def renameNode (p : Pat) (children : List Rename) : Rename := fun env => do
  match p,children with
  | .var v,_ => return .var ((env.lookup v).getD v)
  | .bind op s v _,[body] =>
    let names ← get
    let fresh := {v with name := names.headD v.name}
    set names.tail
    return .bind op s fresh (← body ((v,fresh)::env))
  | _,_ => return rebuild p (← children.mapM (· env))

private def alpha (fixed : List String) (p : Pat) : Pat :=
  let n := p.fold fun t ns => ns.sum + (if t matches .bind .. then 1 else 0)
  if n == 0 then p else
  let names := ((List.range (n + fixed.length)).map (fun i => s!"VarAlpha{i}")).filter
    (fun name => !fixed.contains name)
  ((p.fold renameNode []) names).1

open KoreLean.PatternOrder (alphaKey before)

private def order (env : List Var) (ps : List Pat) (rests := false) : List Pat :=
  let tagged := ps.map fun p =>
    let rest := rests && (p matches .var _)
    ((rest,alphaKey env p),p)
  (tagged.mergeSort (fun a b => if a.1.1 == b.1.1 then !before b.1.2 a.1.2 else b.1.1)).map Prod.snd

private def nest (join : Pat → Pat → Pat) (unit : Pat) : List Pat → Pat
  | [] => unit
  | [p] => p
  | p :: ps => join p (nest join unit ps)

private def operands (op : Binary) (s : KSort) : Pat → List Pat
  | p@(.bin b t l r) =>
    if b == op && t == s then operands op s l ++ operands op s r else [p]
  | p => [p]

private def term : Pat → Bool := Pat.fold fun p children =>
  match p with
  | .app .. => children.all id
  | .var x => !x.isSet
  | .dv .. => true
  | _ => false

private def boolean (env : List Var) (op : Binary) (s : KSort) (args : List Pat) : Pat :=
  let isAnd := op == .conj
  let unit := if isAnd then Pat.top s else Pat.bot s
  let zero := if isAnd then Pat.bot s else Pat.top s
  let ps := (args.flatMap (operands op s)).filter (· != unit)
  if ps.contains zero then zero else
  let terms := ps.filter term
  let kept := ps.filter fun
    | .test .ceil _ _ t => !isAnd || !terms.any (Equality.requiresTerm t)
    | _ => true
  nest (.bin op s) unit (order env kept).eraseDups

private def entries (sig : Signature) (s : KSort) (k : Collections.Kind) (cat : Head) :
    Pat → List Pat
  | p@(.app h []) => if Collections.named sig h [] s (k.tag ++ ".unit") then [] else [p]
  | p@(.app h [l,t]) =>
    if h == cat then entries sig s k cat l ++ entries sig s k cat t else [p]
  | p => [p]

private def collection? (sig : Signature) (rs : Readings) (env : List Var)
    (h : Head) (ps : List Pat) : Option Pat := do
  let (_,s) ← sig.profile? h
  let k ← [Collections.Kind.list,.map,.set].find? fun k =>
    domainName? sig s == some k.hook && Collections.named sig h [s,s] s (k.tag ++ ".concat")
  if !Collections.libraryElement sig k s then
    let cell ← Collections.Cells.shapeFor? sig rs k s
    guard (h == cell.roles.concat)
  let xs := ps.flatMap (entries sig s k h)
  -- After bottom-up normalization an empty result has only unit operands.
  let first ← ps.head?
  return nest (fun a b => .app h [a,b]) first
    (if k = .list then xs else order env xs true)

private def node (x : Request) (sig : Signature) (env : List Var) (p : Pat) (ps : List Pat) : Pat :=
  match rebuild p ps with
  | .dv s t => literal x sig s t
  | a@(.app h [_,_]) => (collection? sig x.readings env h ps).getD a
  | .bin .conj s .. => boolean env .conj s ps
  | .bin .disj s .. => boolean env .disj s ps
  | .un .neg _ (.un .neg _ t) => t
  | .un .neg s (.bot _) => .top s
  | .un .neg s (.top _) => .bot s
  | .cmp .eq a s l r =>
    if l == r then .top s
    else if before (alphaKey env r) (alphaKey env l) then .cmp .eq a s r l
    else .cmp .eq a s l r
  | t => t

mutual
  private def normalize (x : Request) (sig : Signature) (env : List Var) (p : Pat) : Pat :=
    node x sig env p (match p with
      | .app _ ps => normalizeArgs x sig env ps
      | .bind _ _ v a => [normalize x sig (v :: env) a]
      | .un _ _ a | .test _ _ _ a => [normalize x sig env a]
      | .bin _ _ a b | .cmp _ _ _ a b => [normalize x sig env a, normalize x sig env b]
      | _ => [])

  private def normalizeArgs (x : Request) (sig : Signature) (env : List Var) : List Pat → List Pat
    | [] => []
    | p :: ps => normalize x sig env p :: normalizeArgs x sig env ps
end

private def predicate : Pat → Bool
  | .top _ | .bot _ | .test .. | .cmp .. => true
  | .un .neg _ p => predicate p
  | .bin .conj _ p q | .bin .disj _ p q => predicate p && predicate q
  | _ => false

private def existsTerm : Pat → Bool
  | .bind .ex _ _ p => existsTerm p
  | p => term p

private def condition (p : Pat) : Bool :=
  predicate p || match p with
    | .un .neg _ q => existsTerm q
    | _ => false

private def state? (s : KSort) : Pat → Option Pat
  | .bind .ex _ x p => do
    let t ← state? s p
    guard (t.freeVars.contains x)
    return t
  | p => do
    let ps := operands .conj s p
    let [t] := ps.filter term | none
    guard (ps.all fun q => term q || condition q)
    return t

/-- Check sorting and name scope before applying any erasing law. Check
    final shape after splitting disjunctions and dropping bottom. -/
private def normalizeWith? (x : Request) (signature : Thunk Signature) (e : End) : Option End := do
  let .finals fs := e | return e
  let sig := signature.get
  let s ← sig.result? x.start
  let vars := x.start.freeVars
  guard (fs.all fun p => p.finalForm && P1.patternOK sig [] p &&
    sig.result? p == some s && p.freeVars.all vars.contains)
  let fixed := vars.map Var.name
  let parts := fs.flatMap fun p => operands .disj s (normalize x sig [] p)
  let finals := ((parts.filter (· != .bot s)).map (alpha fixed)).eraseDups
  guard (finals.all fun p => (state? s p).isSome)
  return .finals finals

def normalizeEnd? (x : Request) (e : End) : Option End :=
  normalizeWith? x (Thunk.mk fun _ => x.signature) e

def agrees? (x : Request) (a b : End) : Option Bool :=
  let signature := Thunk.mk fun _ => x.signature
  match normalizeWith? x signature a, normalizeWith? x signature b with
  | some l, some r => some (Agreement.agrees l r)
  | _,_ => none

def agrees (x : Request) (a b : End) : Bool :=
  (agrees? x a b).getD false

theorem agrees_iff (x : Request) (a b : End) :
    agrees x a b = true ↔ ∃ l r, normalizeEnd? x a = some l ∧ normalizeEnd? x b = some r ∧
      l.Agrees r := by
  unfold agrees agrees?
  change ((match normalizeEnd? x a, normalizeEnd? x b with
    | some l, some r => some (Agreement.agrees l r)
    | _, _ => none).getD false = true) ↔ _
  cases normalizeEnd? x a <;> cases normalizeEnd? x b <;> simp [Agreement.agrees_iff]

end KoreLean.Comparison
