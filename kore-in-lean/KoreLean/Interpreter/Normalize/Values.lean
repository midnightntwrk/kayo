import KoreLean.Builtins.Collections.Meet.Solve
import KoreLean.Builtins.Substitution
import KoreLean.Builtins.BytesCodec
import KoreLean.Builtins.Collections.Spine
import KoreLean.Builtins.Float
import KoreLean.Builtins.MInt.Tokens
import KoreLean.Builtins.Text.TokenSort
import KoreLean.Interpreter.Meter
import KoreLean.Interpreter.SizeTree
import KoreLean.Interpreter.Witness
import KoreLean.Interpreter.Facts
import KoreLean.Validity

namespace KoreLean.Exec

/-- A predicate denotes either its whole result carrier or the empty set.
    Such a condition can be taken outside the image of a closed source. -/
def predicate : Pat → Bool
  | .top _ | .bot _ | .test .. | .cmp .. => true
  | .un .neg _ p => predicate p
  | .bin .rewrites .. => false
  | .bin _ _ p q => predicate p && predicate q
  | .bind .ex _ _ p | .bind .all _ _ p => predicate p
  | _ => false

def isBot : Pat → Bool
  | .bot _ => true
  | _ => false

def isTop : Pat → Bool
  | .top _ => true
  | _ => false

def neg (s : KSort) : Pat → Pat
  | .top _ => .bot s
  | .bot _ => .top s
  | .un .neg _ p => p
  | p => .un .neg s p

def complement (a b : Pat) : Bool :=
  match a, b with
  | .un .neg _ x, y => x == y
  | x, .un .neg _ y => x == y
  | _, _ => false

def conjoin (s : KSort) (a b : Pat) : Pat :=
  if isBot a || isBot b || complement a b then .bot s
  else if isTop a then b
  else if isTop b || a == b || (Plain.alpha (· == ·) a b && a.every EquationOrder.wellBound) then a
  else .bin .conj s a b

def disjoin (s : KSort) (a b : Pat) : Pat :=
  if isTop a || isTop b || complement a b then .top s
  else if isBot a then b
  else if isBot b || a == b then a
  else .bin .disj s a b

namespace Arrange

/-- SCHEMA 2.3's variant ranks, from the least. -/
def rank : Pat → Nat
  | .lit _ => 1
  | .var _ => 2
  | .app .. => 3
  | .top _ => 4
  | .bot _ => 5
  | .bin .conj .. => 6
  | .bin .disj .. => 7
  | .un .neg .. => 8
  | .un .next .. => 9
  | .bin .imp .. => 10
  | .bin .iff .. => 11
  | .bin .rewrites .. => 12
  | .bind .ex .. => 13
  | .bind .all .. => 14
  | .bind .mu .. => 15
  | .bind .nu .. => 16
  | .test .ceil .. => 17
  | .test .floor .. => 18
  | .cmp .eq .. => 19
  | .cmp .mem .. => 20
  | .dv .. => 21

end Arrange

namespace Context

def scalarAt? (name t : String) : Option String :=
  if name = "INT.Int" then (Builtin.intToken? t).bind (fun n => some (toString n))
  else if name = "BOOL.Bool" then
    if t == "true" || t == "false" then some t else none
  else if name = "KVAR.KVar" then if Builtin.Substitution.valid t then some t else none
  else if name = "STRING.String" then some t
  else if name = "BYTES.Bytes" then (Builtin.Bytes.decode t).map Builtin.Bytes.encode
  else none

def scalar? (ctx : Context) (s : KSort) (t : String) : Option String :=
  match Builtin.domainName? ctx.sig s with
  | some name => scalarAt? name t
  | none => if Builtin.Text.distinctTokens ctx.sig ctx.readings s then some t else none

/-- The value a word literal reads at the agreed width of its sort, in
    the one spelling that reads back as that value. -/
def wordKey? (rs : Readings) (w : Nat) (t : String) : Option String :=
  (Builtin.MInt.parse? rs w t).bind fun x =>
    if Builtin.MInt.parse? rs w (Builtin.MInt.printWord x) = some x then
      some (Builtin.MInt.printWord x)
    else none

open Builtin.BinaryFloat in
def floatKey? (rs : Readings) (t : String) : Option String := do
  let x ← parse? rs t
  guard (identified rs x)
  let key := printFloat x
  guard (parse? rs key = some x)
  return key

/-- One key for each value a literal of the sort is read as. A sort
    with an agreed word width reads its literals at that width alone. -/
def literal? (ctx : Context) (s : KSort) (t : String) : Option String :=
  match ctx.wordWidth? s with
  | some w => wordKey? ctx.readings w t
  | none =>
    if Builtin.domainName? ctx.sig s == some "FLOAT.Float" && Builtin.BinaryFloat.observesLiterals ctx.sig
    then floatKey? ctx.readings t else ctx.scalar? s t

def hostSingleton (ctx : Context) (h : Head) (ps : List Pat) : Bool :=
  match Builtin.call? ctx.sig h ps with
  | some c =>
    match ctx.host ctx.sig ctx.readings c with
    | .singleton _ => true
    | _ => false
  | none => false

/-- A word literal admitted at the resolved width of its sort. -/
def wordToken (ctx : Context) (s : KSort) (t : String) : Bool :=
  (ctx.wordWidth? s).any
    (fun w => (Builtin.MInt.parse? ctx.readings w t).isSome)

def knownToken (ctx : Context) (s : KSort) (t : String) : Bool :=
  (ctx.scalar? s t).isSome ||
    (Builtin.domainName? ctx.sig s == some "FLOAT.Float" &&
      (Builtin.BinaryFloat.parse? ctx.readings t).isSome) || ctx.wordToken s t

def literalsKnown (ctx : Context) : Pat → Bool := Pat.every fun
  | .dv s t => ctx.knownToken s t
  | _ => true

/-- A singleton reply certifies the entire application. In particular a
    concrete map needs one check of its spine, not one for each suffix. -/
def singleton (ctx : Context) : Pat → Bool
  | .var x => !x.isSet
  | .dv s t => ctx.knownToken s t
  | .app h ps =>
    (ctx.functional h && ps.all (fun p => ctx.singleton p)) ||
      (ctx.hostSingleton h ps && ctx.literalsKnown (.app h ps) &&
        (Pat.app h ps).every (P1.nodeOK ctx.sig []))
  | _ => false

def uniqueToken := knownToken

def lawTyped (ctx : Context) (s : KSort) (p : Pat) :=
  ctx.sig.result? p == some s && P1.patternOK ctx.sig [] p

/-- A checked instance of a written assertion without an earlier
    competitor. Used for carrier bounds and ground observations. -/
def statedAt (ctx : Context) (s : KSort) (p : Pat) :=
  ctx.sig.sortOK [] s && ctx.sig.axioms.any fun f =>
    asserted f && CellErratum.kept ctx.sig f &&
    EquationOrder.direct ctx.readings (EquationOrder.families ctx.sig) f &&
    P1.patternOK ctx.sig f.params f.body &&
    (ctx.sig.result? f.body).any (fun t => (t.subst fun _ => s) == s) &&
    f.body.instantiate (fun _ => s) == p

private theorem rank_instantiate (p : Pat) (σ : SortEnv) :
    Arrange.rank (p.instantiate σ) = Arrange.rank p := by
  cases p <;> first
    | rfl
    | cases ‹Unary› <;> rfl
    | cases ‹Binary› <;> rfl
    | cases ‹Binder› <;> rfl
    | cases ‹TestOp› <;> rfl
    | cases ‹CompareOp› <;> rfl

def statedAtFast (ctx : Context) (s : KSort) (p : Pat) : Bool :=
  ctx.sig.sortOK [] s &&
    let rank := Arrange.rank p
    let families : Thunk EquationOrder.Families := ⟨fun _ => EquationOrder.families ctx.sig⟩
    let plan : Thunk CellErratum.Plan := ⟨fun _ => CellErratum.plan ctx.sig⟩
    ctx.sig.axioms.any fun f =>
      Arrange.rank f.body == rank && asserted f &&
      (ctx.sig.result? f.body).any (fun t => (t.subst fun _ => s) == s) &&
      f.body.instantiate (fun _ => s) == p &&
      P1.patternOK ctx.sig f.params f.body &&
      (match plan.get.inspect f with | .ok (some _) => false | _ => true) &&
      EquationOrder.direct ctx.readings families.get f

@[csimp] theorem statedAt_eq_fast : @statedAt = @statedAtFast := by
  funext ctx s p
  unfold statedAt statedAtFast
  congr 2
  funext f
  change (_ && CellErratum.kept ctx.sig f && _ && _ && _ &&
      (f.body.instantiate (fun _ => s) == p)) =
    (_ && _ && _ && (f.body.instantiate (fun _ => s) == p) && _ &&
      CellErratum.kept ctx.sig f && _)
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨written, kept⟩, direct⟩, typed⟩, sort⟩, body⟩
    have rank := (rank_instantiate f.body (fun _ => s)).symm.trans (congrArg Arrange.rank body)
    exact ⟨⟨⟨⟨⟨⟨rank, written⟩, sort⟩, body⟩, typed⟩, kept⟩, direct⟩
  · rintro ⟨⟨⟨⟨⟨⟨_, written⟩, sort⟩, body⟩, typed⟩, kept⟩, direct⟩
    exact ⟨⟨⟨⟨⟨written, kept⟩, direct⟩, typed⟩, sort⟩, body⟩

/-- A written sentence equating a closed pattern with the application of
    a unary head at every argument, with the sort of that argument. -/
def constantHead? (ctx : Context) (h : Head) : Option (Pat × KSort) :=
  if ctx.info.collapsible then
    ctx.sig.axioms.findSome? fun f => match f.body with
      | .cmp .eq _ _ l (.app g [.var x]) =>
        match ctx.sig.result? l with
        | some s =>
          if g == h && !x.isSet && l.closed && ctx.lawTyped s l &&
              ctx.lawTyped s (.app g [.var x]) &&
              ctx.statedAt s (.cmp .eq s s l (.app g [.var x])) then some (l,x.ty) else none
        | none => none
      | _ => none
  else none

/-- Each application of the head lies in one constant that has at most
    one value. -/
def constantBound (ctx : Context) (h : Head) : List Pat → Bool
  | [a] => (ctx.constantHead? h).any fun (l,u) =>
    ctx.sig.result? a == some u && match l with
      | .app g [] => ctx.functional g || ctx.isFunction g
      | _ => false
  | _ => false

/-- A partial LIST.getMInt with a disputed literal index can remain
    a residual function application. This never selects an item or establishes
    definedness of either the index or the result. -/
def residualIndex (ctx : Context) (h : Head) (s : KSort) (t : String) : Bool :=
  Builtin.MInt.disputed ctx.sig s t &&
    ctx.declaredWith h (fun d => bare d.attrs "function" && !bare d.attrs "total" &&
      Builtin.hookName? d.attrs == some "LIST.getMInt") &&
    (ctx.sig.profile? h).any (fun
      | ([l,i],out) => i == s && out == Builtin.Collections.item &&
        Builtin.domainName? ctx.sig l == some "LIST.List"
      | _ => false)

mutual
  /-- At most one element for each fixed valuation. A partial function may
      be empty. Conjunction can only narrow a denotation. An existential
      over a singleton body can still have many distinct witnesses. -/
  def bounded (ctx : Context) (residual : Bool) : Pat → Bool
    | .bot _ => true
    | .var x => !x.isSet
    | .dv s t => ctx.uniqueToken s t
    | .app h ps => ctx.constantBound h ps || (ctx.functional h || ctx.isFunction h) &&
      (ctx.boundedArgs residual ps || residual && match ps with
        | [p,.dv s t] => ctx.residualIndex h s t && ctx.bounded residual p
        | _ => false)
    | .bin .conj _ p q => ctx.bounded residual p || ctx.bounded residual q
    | _ => false

  def boundedArgs (ctx : Context) (residual : Bool) : List Pat → Bool
    | [] => true
    | p :: ps => ctx.bounded residual p && ctx.boundedArgs residual ps
end

def atMostOne (ctx : Context) := ctx.bounded false

/-- Only the rule image may retain a disputed partial lookup. Matching,
    simplification and refutation use the ordinary cardinality check. -/
def resultBound (ctx : Context) := ctx.bounded true

def inUnion (p : Pat) : Pat → Bool
  | .bin .disj _ a b => p == a || p == b
  | q => p == q

def foldInhabited (ctx : Context) : Pat → Bool := Pat.fold fun p xs =>
  match p with
  | .top _ => true
  | .var x => !x.isSet
  | .dv s t => ctx.knownToken s t
  | .app h ps => (xs.all id && ctx.total h) || ctx.hostSingleton h ps
  | .bind .ex _ _ _ => xs.all id
  | .bin .disj .. => xs.any id
  | .bin .conj _ a b => xs.all id && (predicate a || predicate b) ||
      (xs.headD false && inUnion a b) || (xs.getD 1 false && inUnion b a)
  | .cmp .eq _ _ a b => a == b
  | .cmp .mem _ _ a b => xs.headD false && inUnion a b
  | .test .ceil .. => xs.all id
  | _ => false

def inhabited := foldInhabited

def cycleBase (ctx : Context) : Pat → Bool
  | .var x => !x.isSet
  | .app h [] => ctx.functional h || ctx.isFunction h
  | _ => false

/-- Descend along an actual argument path. At least one edge must be
    strict. A chain of inclusions alone does not suffice. -/
def belowTerm (ctx : Context) (base : Pat) : Nat → Bool → Pat → Bool
  | 0,strict,p => strict && base == p
  | n+1,strict,p => (strict && base == p) || match p with
    | .app h ps =>
      (ctx.sig.declarations.any fun d => Presentation.generator d && h == ⟨d.name,[]⟩ &&
        ctx.sig.profile? h == some (d.args,d.result) && ps.any (ctx.belowTerm base n true)) ||
      match h,ps with
      | ⟨"inj",[a,b]⟩,[q] =>
        selected ctx.readings Point.cycleInjection == some "injection-inclusion" &&
        ctx.strictlyBelow a b && ctx.sig.profile? (injection a b).head == some ([a],b) &&
          ctx.belowTerm base n strict q
      | _,_ => false
    | _ => false

def diagonalCycle (ctx : Context) (h : Head) : List Pat → List Pat → Bool
  | [.var x,.var y],[p,q] =>
    x == y && !x.isSet && ctx.cycleBase p && ctx.constructorHead h &&
    selected ctx.readings Point.constructorMeaning == some "constructors-unless-equated" &&
    selected ctx.readings Point.finiteTerms == some "generated" &&
    ctx.belowTerm p 8 false q && Presentation.active ctx.sig && Presentation.free ctx.sig &&
    ((OverloadPolicy.edges ctx.sig).isEmpty ||
      (selected ctx.readings Point.overload == some "overload-equal" &&
       selected ctx.readings Point.uncovered == some "meet-closed-family"))
  | _,_ => false

/-- t831. Every possible common source of the two injections is
    separated from the constructor argument by a scoped cast law. -/
def lowerApart (ctx : Context) (h : Head) (ps : List Pat) (g : Head) : Bool :=
  match h,ps,g with
  | ⟨"inj",[a,t]⟩,[.app k _],⟨"inj",[b,u]⟩ =>
    k.name != "inj" && t == u && a != t && b != t && ctx.directInjection h && ctx.directInjection g &&
    (ctx.commonLower a b).any fun sorts => sorts.all fun r =>
      r != a && ctx.sig.sortOK [] r && ctx.sig.sortOK [] a &&
        ctx.castScoped (injection r a).head k
  | _,_,_ => false

/- Positive separation evidence is safe even if either argument denotes nothing. -/
mutual
  def apart (ctx : Context) : Pat → Pat → Bool
    | .bot _, _ | _, .bot _ => true
    | .dv s t, .dv u v =>
      match ctx.literal? s t, ctx.literal? u v with
      | some l, some r => s == u && l != r
      | _, _ => false
    | .app h ps, .app g qs =>
      ctx.separated h g || ctx.lowerApart h ps g || ctx.lowerApart g qs h ||
        (h == g && (ctx.injectiveOn h ps qs && ctx.unrestricted h) && (ctx.apartArgs ps qs || ctx.diagonalCycle h ps qs))
    | .bin .conj _ p q, b => ctx.apart p b || ctx.apart q b
    | .bind .ex _ _ p, b => ctx.apart p b
    | _, _ => false

  def apartArgs (ctx : Context) : List Pat → List Pat → Bool
    | p :: ps, q :: qs => ctx.apart p q || ctx.apartArgs ps qs
    | _, _ => false
end

def both (ctx : Context) (s : KSort) (a b : Pat) : Pat :=
  if ctx.apart a b || ctx.apart b a then .bot s else conjoin s a b

def defined (ctx : Context) (a s : KSort) (p : Pat) : Pat :=
  if isBot p then .bot s
  else if ctx.inhabited p then .top s
  else .test .ceil a s p

def equalTokens? (ctx : Context) : Pat → Pat → Option Bool
  | .dv t x, .dv u y =>
    if t = u then
      match ctx.literal? t x, ctx.literal? t y with
      | some a, some b => some (a == b)
      | _, _ => none
    else none
  | _, _ => none

def comparison (ctx : Context) (op : CompareOp) (a s : KSort) (p q : Pat) : Pat :=
  if op == .mem then ctx.defined a s (ctx.both a p q)
  else if p == q then .top s
  else if (ctx.apart p q || ctx.apart q p) && (ctx.inhabited p || ctx.inhabited q) then .bot s
  else
    match ctx.equalTokens? p q with
    | some true => .top s
    | some false => .bot s
    | none => .cmp op a s p q

/-- The model law for a plugin states equality of denotations. A
    replacement also needs to be sorted and cannot introduce a free
    variable into the scope of an enclosing binder. -/
def retain (ctx : Context) (original replacement : Pat) : Pat :=
  if ctx.sig.result? replacement == ctx.sig.result? original &&
      replacement.every (P1.nodeOK ctx.sig []) &&
      replacement.freeVars.all original.freeVars.contains then replacement
  else original

def applyHead (ctx : Context) (h : Head) (ps : List Pat) : Pat :=
  let raw := Pat.app h ps
  match ctx.sig.profile? h with
  | none => raw
  | some (_, out) =>
    if ps.any isBot then .bot out
    else
      match Builtin.call? ctx.sig h ps with
      | none => raw
      | some call =>
        match ctx.host ctx.sig ctx.readings call with
        | .unknown => raw
        | .undefined => .bot out
        | .value p | .singleton p => ctx.retain raw p

def simplifyRoot (ctx : Context) : Pat → Pat
  | .app h args => ctx.applyHead h args
  | .un .neg s a => neg s a
  | .bin .conj s a b => ctx.both s a b
  | .bin .disj s a b => disjoin s a b
  | .bin .imp s a b => disjoin s (neg s a) b
  | .test .ceil a s x => ctx.defined a s x
  | .cmp o a s x y => ctx.comparison o a s x y
  | .bind .ex s x body =>
    if body.freeVars.contains x then .bind .ex s x body else body
  | .bind .nu s x (.var y) => if x.isSet && y == x && x.ty == s then .top s else .bind .nu s x (.var y)
  | .bind .mu s x (.var y) => if x.isSet && y == x && x.ty == s then .bot s else .bind .mu s x (.var y)
  | p => p

def simplify (ctx : Context) : Pat → Pat := Pat.bottomUp ctx.simplifyRoot

/-- On the true branch of integer equality, the second operand determines
    the element variable. The caller checks closure and singleton evidence. -/
def integerWitness? (ctx : Context) (x : Var) : Pat → Option Pat
  | .bin .conj _ _ (.cmp .eq t _ (.app h [.var y,v]) (.dv u "true")) =>
    if y = x ∧ u = t ∧ ctx.sig.sortOK [] x.ty = true ∧ ctx.sig.sortOK [] t = true ∧
        Builtin.domainName? ctx.sig x.ty = some Builtin.integers.hook ∧
        Builtin.domainName? ctx.sig t = some Builtin.booleans.hook ∧
        Builtin.Collections.named ctx.sig h [x.ty,x.ty] t "INT.eq" = true then some v
    else none
  | _ => none

def witness? (ctx : Context) (x : Var) (p : Pat) : Option Pat :=
  match Witness.forced? x p with
  | none =>
    match ctx.integerWitness? x p with
    | some v => some v
    | none => Witness.injected? ctx.injective x p
  | some v => some v

/-- Re-evaluate the entire body at a forced, typed, closed singleton.
    This also handles an existential inserted by equation exclusion. -/
def instantiateWitness (ctx : Context) (cap : Nat) : Pat → Pat
  | raw@(.bind .ex _ x p) =>
    match ctx.witness? x p with
    | none => raw
    | some v =>
      if !x.isSet && v.closed && ctx.singleton v &&
          ctx.sig.result? v == some x.ty && v.every (P1.nodeOK ctx.sig []) then
        let body := p.subst KSort.var (Witness.assign x v)
        if body.fits cap then ctx.retain raw (ctx.simplify body) else raw
      else raw
  | p => p

/-- Compose only genuine nonidentity casts on both legs of the path. -/
def fuse (ctx : Context) : Pat → Pat
  | raw@(.app ⟨"inj", [u,c]⟩ [.app ⟨"inj", [a,b]⟩ [p]]) =>
    if u == b && a != b && b != c && a != c &&
        ctx.strictlyBelow a b && ctx.strictlyBelow b c &&
        ctx.sig.profile? (injection a b).head == some ([a],b) && ctx.sig.sortOK [] b &&
        ctx.sig.result? p == some a && p.every (P1.nodeOK ctx.sig []) &&
        ctx.sig.profile? (injection a c).head == some ([a],c) &&
        (ctx.info.uniqueCast && uniqueInjection ctx.sig) then
      ctx.retain raw (.app (injection a c).head [p])
    else raw
  | p => p

def castTargets : Pat → List (KSort × KSort) := Pat.fold fun p xs =>
  match p with
  | .app ⟨"inj", [s,t]⟩ _ => (s,t) :: xs.flatten
  | _ => xs.flatten

/-- Expose the intermediate sort requested by a rule. Require a checked
    inverse reduction so the view has precisely the original denotation. -/
def through (ctx : Context) (targets : List (KSort × KSort)) : Pat → Pat
  | raw@(.app ⟨"inj", [a,c]⟩ [v]) =>
    match targets.find? (fun e => e.2 == c) with
    | none => raw
    | some (b,_) =>
      let view := Pat.app (injection b c).head [.app (injection a b).head [v]]
      if b != a && ctx.fuse view == raw &&
          ctx.sig.result? view == ctx.sig.result? raw && view.every (P1.nodeOK ctx.sig []) then
        ctx.retain raw view
      else raw
  | p => p

mutual
  /-- The order a condition is written in: the rank, a symbol's name or a
      literal's text, then the children left to right. -/
  def before : Pat → Pat → Ordering
    | p, q =>
      (compare (Arrange.rank p) (Arrange.rank q)).then <|
      match p, q with
      | .app f ps, .app g qs => (compare f.name g.name).then (befores ps qs)
      | .dv _ a, .dv _ b => compare a b
      | .un _ _ a, .un _ _ b => before a b
      | .bin _ _ a b, .bin _ _ c d => (before a c).then (before b d)
      | .test _ _ _ a, .test _ _ _ b => before a b
      | .cmp _ _ _ a b, .cmp _ _ _ c d => (before a c).then (before b d)
      | _, _ => .eq

  def befores : List Pat → List Pat → Ordering
    | [], [] => .eq
    | [], _ :: _ => .lt
    | _ :: _, [] => .gt
    | p :: ps, q :: qs => (before p q).then (befores ps qs)
end

def ordinaryLaw (ctx : Context) (h : Head) (key : String) :=
  (ctx.info.plain[h.name]?).any fun d => bare d.attrs key && !hookForm d.attrs

def commute (ctx : Context) : Pat → Pat
  | raw@(.app h [x,y]) =>
    match (if ctx.ordinaryLaw h "comm" then ctx.sig.result? raw else none) with
    | some t =>
      if ((x.closed == y.closed && before y x == .lt) || (!x.closed && y.closed)) &&
          Rulings.Algebra.marked ctx.sig t h "comm" && ctx.lawTyped t x && ctx.lawTyped t y then
        ctx.retain raw (.app h [y,x])
      else raw
    | none => raw
  | p => p

def associate (ctx : Context) : Pat → Pat
  | raw@(.app h [.app g [x,y],z]) =>
    match (if ctx.ordinaryLaw h "assoc" then ctx.sig.result? raw else none) with
    | some t =>
      if g == h && !ctx.ordinaryLaw h "comm" && Rulings.Algebra.marked ctx.sig t h "assoc" &&
          ctx.lawTyped t x && ctx.lawTyped t y && ctx.lawTyped t z then
        ctx.retain raw (.app h [x,.app h [y,z]])
      else raw
    | none => raw
  | p => p

def idempotent (ctx : Context) (view : Bool) : Pat → Pat
  | raw@(.app h [x,y]) =>
    match (if ctx.ordinaryLaw h "idem" && (view || ctx.info.functions.contains h || ctx.marked h "functional") then ctx.sig.result? raw else none) with
    | some t =>
      if x == y && Rulings.Algebra.marked ctx.sig t h "idem" && ctx.lawTyped t x &&
          ctx.singleton x && ctx.inhabited raw then ctx.retain raw x
      else raw
    | none => raw
  | p => p

/-- Under a written cover by one singleton constant every singleton of
    that sort denotes the constant's value. -/
def collapseOnly (ctx : Context) : Pat → Pat
  | raw@(.app h args) =>
    match ctx.sig.result? (.app h args) with
    | none => raw
    | some s =>
      match ctx.onlyValue? s with
      | none => raw
      | some c =>
        if raw != c && ctx.singleton c && ctx.singleton raw then ctx.retain raw c else raw
  | q => q

def binderFree : Pat → Bool
  | .bind .. => false
  | _ => true

/-- An open operand may instantiate a projection, including a checked unit
    equation. No binder may intervene between the head and the operand. -/
def projects (ctx : Context) (e : Equation) (raw q : Pat) :=
  match e.rhs with
  | .var x => e.premise.isNone && !x.isSet && ctx.singleton q &&
    ctx.sig.result? q == some x.ty && q.every (P1.nodeOK ctx.sig []) &&
    (Pat.app e.head e.args).every binderFree &&
    (Pat.app e.head e.args).subst KSort.var (Witness.assign x q) == raw
  | _ => false

def projectOperand (ctx : Context) : Pat → Pat
  | raw@(.app h args) =>
    match ctx.info.equations[h.name]? with
    | some es =>
      match args.find? (fun q => es.any (fun e => ctx.projects e raw q)) with
      | some q => ctx.retain raw q
      | none => raw
    | none => raw
  | p => p

def closesAt (ctx : Context) (s : KSort) (e : Pat) (d : SymbolDecl) :=
  !Presentation.generator d || d.result != s ||
    (d.args == [] && e == .app ⟨d.name,[]⟩ []) ||
    (d.args == [s,s] &&
      let cell := Pat.app ⟨d.name,[]⟩ [e,e]
      ctx.lawTyped s cell && ctx.projectOperand cell == e)

def generatesOne (ctx : Context) (s : KSort) (d : SymbolDecl) :=
  let e := Pat.app ⟨d.name,[]⟩ []
  d.result == s && d.params.isEmpty && d.args.isEmpty && stableConstructor d &&
    ctx.singleton e && ctx.lawTyped s e &&
    ctx.sig.declarations.all (ctx.closesAt s e) && Presentation.covered ctx.sig s &&
    Presentation.active ctx.sig &&
    selected ctx.readings Point.constructorMeaning == some "constructors-unless-equated" &&
    selected ctx.readings Point.finiteTerms == some "generated"

/-- Induction on finite construction, including binary unit contractions. -/
def generatedValue (ctx : Context) (p : Pat) : Pat :=
  if ctx.info.checkGeneration && ctx.singleton p then
    match ctx.sig.result? p with
    | some s =>
      match ctx.sig.declarations.find? (ctx.generatesOne s) with
      | some d => ctx.retain p (.app ⟨d.name,[]⟩ [])
      | none => p
    | none => p
  else p

/-- Use the checked, unconditional equation in either direction. The
    member name or the presence of an overload attribute alone suffices
    for neither direction. -/
def atMember (ctx : Context) (up : Bool) (p : Pat) (e : Equation) : Option Pat := do
  guard e.premise.isNone
  let l := Pat.app e.head e.args
  let env ← matchEquation ctx.singleton [] (if up then e.rhs else l) p
  guard (env.all fun (x,q) => ctx.lawTyped x.ty q)
  return (if up then l else e.rhs).subst KSort.var (fun x => env.lookup x)

def members (ctx : Context) (up : Bool) (p : Pat) : List Pat :=
  ctx.info.overloads.flatMap fun (_,n) =>
    ((ctx.info.coercions[n]?).getD []).filterMap fun (_,e) => ctx.atMember up p e

/-- Repeated intersections give the argument back, for any arity and
    association of the conjunction. -/
def repeats (x : Pat) : Pat → Bool
  | .bin .conj _ p q => repeats x p && repeats x q
  | p => p == x

def diagonalViews (ctx : Context) : Pat → List Pat
  | .app h [x,y] =>
    ctx.sig.sentences.flatMap fun sent => match sent with
    | .aliasDecl _ (.app f args) _ =>
      let a := Pat.app f (args.map fun _ => x)
      ((ctx.info.equations[f.name]?).getD []).filterMap fun e =>
        if (ctx.atMember false a e).any (repeats x) then some (.app h [a,y]) else none
    | _ => []
  | _ => []

def variants (ctx : Context) (p : Pat) : List Pat :=
  let expanded := ctx.sig.declarations.flatMap fun d =>
    (d.attrs.filterMap unitForm).filterMap fun n =>
      let t := Pat.app ⟨d.name,[]⟩ [.app ⟨n,[]⟩ [],p]
      if P1.patternOK ctx.sig [] t && ctx.projectOperand t == p then some t else none
  (p :: expanded).flatMap fun t =>
    (t :: ctx.members true t).flatMap fun g =>
      (g :: (match g, ctx.sig.result? g with
        | .app h [x,y], some s =>
          if Rulings.Algebra.marked ctx.sig s h "comm" &&
            ctx.lawTyped s x && ctx.lawTyped s y then [.app h [y,x]] else []
        | _, _ => [])).flatMap fun r =>
          (r :: ctx.members false r).flatMap fun u => u :: ctx.diagonalViews u

def wanted (ctx : Context) (p : Pat) : Bool :=
  ctx.sig.axioms.any fun f => match f.body with
    | .bin .rewrites _ l _ => !l.every fun
      | a@(.app _ (_::_)) => (matchHint ctx.singleton [] a p).isNone
      | _ => true
    | _ => false

def memberView (ctx : Context) (p : Pat) :=
  if !ctx.info.overloads.isEmpty && ctx.info.overloads.length ≤ 8 && p.closed &&
      ctx.sig.declarations.length ≤ 64 &&
      (ctx.sig.declarations.any (fun d => bare d.attrs "comm" ||
        (hasUnit d.attrs && P1.PriorityPair.constant p)) ||
       ctx.sig.axioms.any (fun f => match f.body with
         | .bin .rewrites _ (.app _ args) _ => args.any (· matches .bin .conj ..)
         | _ => false)) &&
      !ctx.wanted p then
    match (ctx.variants p).find? ctx.wanted with
    | some q => ctx.retain p q
    | none => p
  else p

/-- Two unconditional values of calls identified by singleton covers.
    Choose the smaller spelling to keep the matching view directed. -/
def sharedValue (ctx : Context) (p : Pat) :=
  if !ctx.info.equations.isEmpty && ctx.info.plain.size ≤ 48 &&
      ctx.info.equations.toList.any (fun (_,es) => es.length ≥ 2 &&
        es.any fun e => e.premise.isNone && e.rhs == p) && p.closed then
    let key := fun e : Equation => (Pat.app e.head e.args).bottomUp ctx.collapseOnly
    let peers := ctx.info.equations.toList.flatMap fun (_,es) =>
      es.filter fun r => r.premise.isNone && r.rhs.closed && before r.rhs p == .lt &&
        es.any fun e => e.rhs == p && e.premise.isNone && key e == key r
    match peers.head? with
    | some r => ctx.retain p r.rhs
    | none => p
  else p

def collapse (ctx : Context) (p : Pat) :=
  ctx.memberView (ctx.sharedValue (ctx.generatedValue (ctx.collapseOnly (ctx.projectOperand (ctx.commute (ctx.idempotent true (ctx.associate p)))))))

end Context
end KoreLean.Exec
