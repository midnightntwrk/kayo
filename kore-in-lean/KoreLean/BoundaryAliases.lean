import KoreLean.BoundaryRelations
import KoreLean.Theory.CellShape

namespace KoreLean.Boundary

def diagonalBody (a b v : Var) (t : KSort) (body : Pat) : Prop :=
  a ≠ b ∧ a ≠ v ∧ b ≠ v ∧ v.isSet = false ∧
    body = .bind .ex t v (.bin .conj t (.cmp .mem v.ty t (.var a) (.var v))
      (.cmp .eq v.ty t (.var v) (.var b)))

instance (a b v : Var) (t : KSort) (body : Pat) : Decidable (diagonalBody a b v t body) := by
  unfold diagonalBody
  infer_instance

private def rebuild (p : Pat) (cs : List Pat) : Pat :=
  match p, cs with
  | .app h _, _ => .app h cs
  | .un op s _, [q] => .un op s q
  | .bin op s _ _, [q,r] => .bin op s q r
  | .bind op s x _, [q] => .bind op s x q
  | .test op a s _, [q] => .test op a s q
  | .cmp op a s _ _, [q,r] => .cmp op a s q r
  | _, _ => p

private def nodeCount : Pat → Nat := Pat.fold fun _ ns => 1 + ns.sum

private structure Budget where
  remaining : Nat := 1048576
  next : Nat := 0

private abbrev Expansion := StateT Budget Option

private def charge (n : Nat) : Expansion Unit := do
  let b ← get
  guard (n ≤ b.remaining)
  set {b with remaining := b.remaining - n}

private def variables : Pat → List String :=
  Pat.fold fun p ns =>
    match p with
    | .var x | .bind _ _ x _ => x.name :: ns.flatten
    | _ => ns.flatten

private def choose (avoid : List String) (base : String) : Nat → Expansion String
  | 0 => failure
  | k + 1 => do
    let b ← get
    let name := base ++ "'Alias" ++ toString b.next
    set {b with next := b.next + 1}
    if avoid.contains name then choose avoid base k else return name

private abbrev Env := List (Var × Pat)

private def substitute (σ : SortEnv) (free : List Var) (avoid : List String) (p : Pat) :
    Env → Expansion Pat :=
  p.fold fun q (cs : List (Env → Expansion Pat)) env => do
    charge 1
    match q, cs with
    | .var x, _ =>
      if let some replacement := env.lookup x then
        charge (nodeCount replacement)
        return replacement
      return .var (x.subst σ)
    | .bind op s x _, [body] =>
      let inner := env.filter (fun pair => !pair.1.sameName x)
      if !inner.isEmpty && free.any (Var.sameName x) then
        let name ← choose avoid x.name (avoid.length + 1)
        let y : Var := ⟨name, x.ty.subst σ, x.isSet⟩
        return .bind op (s.subst σ) y (← body ((x, .var y) :: inner))
      return .bind op (s.subst σ) (x.subst σ) (← body inner)
    | .app h _, _ => return .app (h.subst σ) (← cs.mapM (fun child => child env))
    | .un op s _, [a] => return .un op (s.subst σ) (← a env)
    | .bin op s _ _, [a,b] => return .bin op (s.subst σ) (← a env) (← b env)
    | .test op u s _, [a] => return .test op (u.subst σ) (s.subst σ) (← a env)
    | .cmp op u s _ _, [a,b] =>
      return .cmp op (u.subst σ) (s.subst σ) (← a env) (← b env)
    | .top s, _ => return .top (s.subst σ)
    | .bot s, _ => return .bot (s.subst σ)
    | .dv s text, _ => return .dv (s.subst σ) text
    | .lit _, _ => return q
    | _, _ => failure

private def instantiate (d : SymbolDecl) (lhs rhs : Pat) (h : Head) (args : List Pat) :
    Expansion Pat := do
  let .app _ vs := lhs | failure
  let xs : List Var ← vs.mapM fun
    | .var x => pure x
    | _ => failure
  guard (xs.length == args.length && d.params.length == h.sorts.length)
  -- Avoid disagreement between full variable identity and a name-only index.
  let keys := xs.map fun x => (x.isSet, x.name)
  guard (keys.eraseDups.length == keys.length)
  let avoid := variables rhs ++ args.flatMap variables
  let free := args.flatMap Pat.freeVars
  modify fun state => {state with next := 0}
  substitute (KSort.inst d.params h.sorts) free avoid rhs (xs.zip args)

def instantiateAlias? (d : SymbolDecl) (lhs rhs : Pat) (h : Head) (args : List Pat) : Option Pat :=
  ((instantiate d lhs rhs h args).run {}).map Prod.fst

abbrev AliasTable := List (String × (SymbolDecl × Pat × Pat))

private def expand (aliases : AliasTable) (strict : Bool) (argumentOK : Pat → Bool) : Nat → Pat → Expansion Pat
  | 0, _ => failure
  | depth + 1, p =>
    p.fold fun q (cs : List (Expansion Pat)) => do
      let args ← cs.mapM id
      if let .app h _ := q then
        if let some (d, lhs, rhs) := aliases.lookup h.name then
          if strict then
            guard (args.all argumentOK)
            let free := args.flatMap Pat.freeVars
            guard (rhs.every fun
              | .bind _ _ v _ => !free.any (Var.sameName v)
              | _ => true)
          let value ← instantiate d lhs rhs h args
          return ← expand aliases strict argumentOK depth value
      charge 1
      return rebuild q args

def expandMacros? (aliases : AliasTable) (p : Pat) (argumentOK : Pat → Bool := fun _ => true) : Option Pat :=
  ((expand aliases true argumentOK (aliases.length + 1) p).run {}).map Prod.fst

/-- Acyclic alias dependencies bound nesting by the number of declarations.
    Charge the whole axiom, including materialized replacements, against the
    compiler reader's node limit. Missing arity and ambiguous keys are unread. -/
def expandBody (aliases : AliasTable) (a : AxiomAt) : Except Reason Pat := do
  if aliases.isEmpty then return a.value.body
  let uses := fun p => (applications p).filterMap fun h =>
    if (aliases.lookup h.name).isSome then some h.name else none
  let direct := uses a.value.body
  if direct.isEmpty then return a.value.body
  let edges := aliases.flatMap fun (n, _, _, rhs) => (uses rhs).map (fun m => (n,m))
  for n in direct do
    for m in n :: targets edges n do
      if (targets edges m).contains m then
        throw ⟨a.site, .recursiveAliasApplied, [m]⟩
  match (expand aliases false (fun _ => true) (aliases.length + 1) a.value.body).run {} with
  | none => throw ⟨a.site, .aliasExpansionUnread, direct⟩
  | some (p, _) => return p

def repairBody (t : Text) (a : AxiomAt) : Except Reason Pat := expandBody t.aliases a

end KoreLean.Boundary

namespace KoreLean.Boundary

private def element? (t : Text) (attrs : Attrs) : Option SymbolDecl := do
  let (_, [.app h _]) ← (attributes attrs "element").head? | none
  t.sole h.name

private def hook? (attrs : Attrs) : Option String := (Builtin.hookStrings attrs).head?

private def sortDecl? (t : Text) (name : String) : Option SortDecl := do
  let [d] := t.sorts.filter (·.name == name) | none
  return d

private def librarySet (t : Text) (name : String) : Bool :=
  match sortDecl? t name with
  | none => false
  | some d =>
    d.params.isEmpty && hook? d.attrs == some "SET.Set" &&
    match element? t d.attrs with
    | some e => e.params.isEmpty && e.args == [.app "SortKItem" []]
    | none => false

private def setRepair? (t : Text) (params : List String) : Pat → Option String
  | .cmp .eq s (.var r) (.app ⟨n, []⟩ [.var a, .var b]) (.var x) => do
    guard (params == [r] && !x.isSet && x == a && x == b && x.ty == s)
    let d ← t.sole n
    guard (d.params.isEmpty && hook? d.attrs == some "SET.concat")
    let .app name [] := d.result | none
    return if librarySet t name then "kk:t35-set-concat-overlap" else "kk:t207-hook-result-sort"
  | _ => none

private def carriesUnit (t : Text) (r : Subsorts) (h : Head) : Bool :=
  match t.sole h.name with
  | none => false
  | some d =>
    h.sorts.isEmpty && d.params.isEmpty && unitShape t r d != .void &&
      hasUnit d.attrs

private def distinctArgs (ps qs : List Pat) : Bool :=
  match elementArgs (ps ++ qs) with
  | none => false
  | some xs => xs.eraseDups.length == xs.length

def unitNoConfusion (t : Text) (r : Subsorts) : Pat → Bool
  | .un .neg s (.bin .conj u (.app h ps) (.app g qs)) =>
    s == u && h.sorts.isEmpty && g.sorts.isEmpty && distinctArgs ps qs &&
      (carriesUnit t r h || carriesUnit t r g)
  | .bin .imp s (.bin .conj u (.app h ps) (.app g qs)) (.app k zs) =>
    s == u && h == g && g == k && carriesUnit t r h && distinctArgs ps qs &&
      ps.length == qs.length && zs.length == ps.length &&
      (zs.zip (ps.zip qs)).all fun
        | (.bin .conj a x y, .var v, w) => a == v.ty && x == .var v && y == w
        | _ => false
  | _ => false

def repair? (t : Text) (r : Subsorts) (params : List String) (body : Pat) : Option String :=
  if params.isEmpty && unitNoConfusion t r body then some "kk:t100-ctor-unit"
  else if (CellErratum.direct? t.sorts t.symbols params body).isSome then some CellErratum.entry
  else setRepair? t params body

end KoreLean.Boundary
