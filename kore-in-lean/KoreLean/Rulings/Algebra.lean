import KoreLean.Rulings.Separation

namespace KoreLean.Rulings.Algebra
open Exec Exec.Refute

def diagonal (ctx : Context) (s : KSort) : Pat → Pat
  | p@(.app h [a,b]) =>
    if a == b && marked ctx.sig s h "idem" && value ctx s a && vertex ctx s p then a else p
  | p => p

def permute (ctx : Context) (s : KSort) : Pat → Pat → Bool
  | .app h [a,b], q =>
    marked ctx.sig s h "comm" && checkedAt ctx s a && checkedAt ctx s b &&
    (q == cell h b a || match a with
      | .app g [x,y] => g == h && q == cell h y (cell h b x) &&
        marked ctx.sig s h "assoc" && checkedAt ctx s x && checkedAt ctx s y &&
        checkedAt ctx s (cell h y b)
      | _ => false)
  | _,_ => false

def congruent (ctx : Context) (s : KSort) : Nat → Pat → Pat → Bool
  | 0,p,q => permute ctx s p q
  | n+1,p,q => permute ctx s p q || match p,q with
    | .app g [a],.app h [b] => g == h && congruent ctx s n a b
    | _,_ => false

def across (ctx : Context) (s : KSort) (p : Pat) (f : Formula) : Option Pat := do
  let .cmp .eq _ _ l r := f.body | none
  let a := diagonal ctx s l
  let b := diagonal ctx s r
  guard (a = p ∨ b = p)
  guard (stated ctx s (.cmp .eq s s l r))
  return if a = p then b else a

def link (ctx : Context) (s : KSort) (p : Pat) :=
  p :: ctx.normalize p :: ctx.sig.axioms.filterMap (across ctx s p)

def conflict (ctx : Context) (s : KSort) (p q : Pat) :=
  Conflict.incompatible ctx p q || (vertex ctx s p && stated ctx s (.un .neg s (.bin .conj s p q)))

/-- A common endpoint alone does not justify citing t406. Require an
    actual idempotence step if the two paths meet without a permutation. -/
def idempotentStep (ctx : Context) (s : KSort) (p q : Pat) :=
  ctx.sig.axioms.any fun f => match f.body with
    | .cmp .eq _ _ l r =>
      (diagonal ctx s l != l || diagonal ctx s r != r) && across ctx s p f == some q
    | _ => false

def clash (ctx : Context) (s : KSort) (p q : Pat) :=
  checkedAt ctx s p && checkedAt ctx s q && conflict ctx s p q &&
    (link ctx s p).any fun a => (link ctx s q).any fun b =>
      if a == b then idempotentStep ctx s p a || idempotentStep ctx s q b
      else congruent ctx s 2 a b

def collision (ctx : Context) (s : KSort) (a b : Pat) (h : Head) :=
  vertex ctx s a && vertex ctx s b && Conflict.disjoint ctx a b &&
    ctx.injective h && ctx.sig.profile? h == some ([s,s],s) && h.sorts.all (ctx.sig.sortOK []) &&
    ((marked ctx.sig s h "comm" && vertex ctx s (cell h a b)) ||
     (marked ctx.sig s h "assoc" && ctx.singleton a && vertex ctx s (cell h a a) && vertex ctx s (cell h a b) &&
      vertex ctx s (cell h (cell h a a) b) && vertex ctx s (cell h (cell h a b) b)))

def observation (ctx : Context) (p : Pat) :=
  ctx.simplify (ctx.equationRoot (ctx.checkGuard {} 256 2) 256 p)

def observed (ctx : Context) (s : KSort) (p q : Pat) :=
  ctx.sig.declarations.any fun d =>
    d.args == [s] && d.params.isEmpty &&
      let f := fun a => Pat.app ⟨d.name,[]⟩ [a]
      let x := f p
      let y := f q
      checkedAt ctx s x && checkedAt ctx s y &&
        Conflict.incompatible ctx (observation ctx x) (observation ctx y) && congruent ctx s 2 x y

def project (ctx : Context) (s : KSort) (p q : Pat) :=
  observed ctx s p q || ctx.sig.declarations.any fun g =>
    g.args == [s] && g.params.isEmpty && g.result == s &&
      observed ctx s (.app ⟨g.name,[]⟩ [p]) (.app ⟨g.name,[]⟩ [q])

def terms (ctx : Context) (s : KSort) :=
  let cs := (constants ctx.sig).filter fun p => ctx.sig.result? p == some s
  let raw := ctx.sig.axioms.flatMap fun f => match f.body with
    | .un .neg _ (.bin .conj _ p q) => [p,q]
    | _ => []
  (cs ++ raw.filter Pat.closed).eraseDups

inductive Step where
  | equation
  | diagonalInstance (i : Instance)
  | injective (h : Head)
  | observation (h : Head)
  | overload (first second : Instance)

structure Witness where
  sort : KSort
  left : Pat
  right : Pat
  step : Step

def diagonalInstances (ctx : Context) (s : KSort) (ps : List Pat) : List Witness :=
  ps.flatMap fun p => ctx.sig.axioms.filterMap fun f => do
    let .cmp .eq _ _ _ _ := f.body | none
    let vars := (f.body.instantiate fun _ => s).freeVars.eraseDups
    guard (!vars.isEmpty && vars.all (elemVar s))
    let i : Instance := ⟨f,s,vars.map (·,p),none⟩
    let .cmp .eq _ _ l r := i.pattern | none
    return ⟨s,l,r,.diagonalInstance i⟩

def overloads (ctx : Context) : List Witness :=
  ctx.sig.axioms.flatMap fun f =>
    match f.body with
    | .cmp .eq s _ (.app g _) (.app h [.var x,.var y]) =>
      if !(overloadPairs f).contains (h.name,g.name) || !ctx.injective h ||
          !marked ctx.sig s g "comm" || x.ty != y.ty then [] else
      let ps := terms ctx x.ty
      ps.flatMap fun a => ps.map fun b =>
        let inst := fun p q => Instance.mk f s [(x,p),(y,q)] none
        ⟨s,cell h a b,cell h b a,.overload (inst a b) (inst b a)⟩
    | _ => []

def candidates (ctx : Context) : List Witness :=
  let ds := ctx.sig.declarations.filter fun d =>
    Entry.algebraic d.attrs && d.args == [d.result,d.result]
  overloads ctx ++ (ds.map SymbolDecl.result).eraseDups.flatMap fun s =>
    let ps := terms ctx s
    let steps := Step.equation :: ds.flatMap fun d =>
      let h := Head.mk d.name []
      if d.result != s then []
      else if bare d.attrs "comm" then [.injective h,.observation h]
      else if bare d.attrs "assoc" then [.injective h]
      else []
    let extra := if ds.any (fun d => d.result == s && bare d.attrs "idem") then
      diagonalInstances ctx s ps else []
    extra ++ (ps.flatMap fun a => ps.flatMap fun b => steps.map fun step => ⟨s,a,b,step⟩)

def supports (ctx : Context) (w : Witness) :=
  match w.step with
  | .equation => clash ctx w.sort w.left w.right
  | .diagonalInstance i =>
    let a := diagonal ctx w.sort w.left
    let b := diagonal ctx w.sort w.right
    (a != w.left || b != w.right) && checkedAt ctx w.sort a && checkedAt ctx w.sort b &&
      Conflict.incompatible ctx a b &&
      i.pattern == Pat.cmp .eq w.sort w.sort w.left w.right && Separation.grounded ctx i
  | .overload i j =>
    match i.pattern,j.pattern with
    | .cmp .eq _ _ a p,.cmp .eq _ _ b q =>
      Separation.grounded ctx i && Separation.grounded ctx j && permute ctx w.sort a b &&
      checkedAt ctx w.sort p && checkedAt ctx w.sort q && Conflict.incompatible ctx p q
    | _,_ => false
  | .injective h => collision ctx w.sort w.left w.right h
  | .observation h => project ctx w.sort (cell h w.left w.right) (cell h w.right w.left)

def withoutReading (ctx : Context) (point : Point) : Context :=
  let rs := ctx.readings.filter fun r => r.1 != point.key
  let rigid := if point.key == Point.constructorMeaning.key then ctx.info.clean else ctx.info.rigid
  let info := {Exec.facts ctx.sig rs with
    unsettled := ctx.info.unsettled, clean := ctx.info.clean, rigid, overloads := ctx.info.overloads}
  {ctx with readings := rs, info}

def withoutAssertions (ctx : Context) : Context :=
  let ss := ctx.sig.sentences.filter fun
    | .ax f => !asserted f
    | _ => true
  let sig := {ctx.sig with sentences := ss, catalog := Signature.index ss}
  let info := {Exec.facts sig ctx.readings with
    unsettled := ctx.info.unsettled, clean := ctx.info.clean
    rigid := ctx.info.rigid, overloads := ctx.info.overloads}
  {ctx with sig, info}

/-- Replay the selected witness while removing each source in turn.
    Keep the original scope of the no-confusion and injectivity defaults. -/
def provenance (ctx : Context) (w : Witness) : List Entry :=
  let unwritten := withoutAssertions ctx
  let written := !supports unwritten w
  let base := if written then ctx else unwritten
  let (reduced, inj) := (Convention.all.filter Convention.isInjectivity).foldl
    (fun (current, entries) kind =>
      let next := kind.point.elim current (withoutReading current)
      if supports next w then (next, entries) else (current, entries ++ [kind.entry]))
    (base, [])
  let ctor := !supports (withoutReading reduced Point.constructorMeaning) w
  [.algebraicLaws] ++ (if written then [.writtenFacts] else []) ++
    inj ++ (if ctor then [.constructorAlone] else [])

def citations (ctx : Context) : Option (List Entry) := do
  guard (ctx.sig.declarations.length ≤ 32 && ctx.sig.axioms.length ≤ 40)
  let w ← (candidates ctx).find? (supports ctx)
  return provenance ctx w

end KoreLean.Rulings.Algebra
