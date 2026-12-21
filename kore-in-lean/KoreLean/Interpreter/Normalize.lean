import KoreLean.Builtins.Collections.Meet.Solve
import KoreLean.Builtins.Substitution
import KoreLean.Builtins.BytesCodec
import KoreLean.Builtins.Collections.Spine
import KoreLean.Builtins.Float
import KoreLean.Builtins.MInt.Tokens
import KoreLean.Builtins.Text.TokenSort
import KoreLean.Interpreter.Certificate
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

def foldInhabited (ctx : Context) : Pat → Bool := Pat.fold fun p xs =>
  match p with
  | .top _ => true
  | .var x => !x.isSet
  | .dv s t => ctx.knownToken s t
  | .app h ps => xs.all id && (ctx.total h || ctx.hostSingleton h ps)
  | .bind .ex _ _ _ => xs.all id
  | .bin .disj .. => xs.any id
  | _ => false

def inhabited := foldInhabited

/-- The strict fold would otherwise consult the host under a symbolic
    conjunction even though its root can never certify inhabitation. -/
private def quickInhabited (ctx : Context) : Pat → Bool
  | .bin .conj .. => false
  | p => foldInhabited ctx p

@[csimp] private theorem inhabited_eq : @inhabited = @quickInhabited := by
  funext ctx p
  cases p with
  | bin o _ _ _ => cases o <;> rfl
  | _ => rfl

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

/-- Large theories with thousands of compiled function equations benefit
    from evaluating individual ground calls before rebuilding their parents. -/
def groundMode (ctx : Context) : Bool :=
  match ctx.info.evalMode with
  | .auto => decide (ctx.info.equations.size > 256)
  | .cbv => true
  | .step => false

def matchView (ctx : Context) (lhs src : Pat) : Pat :=
  if ctx.groundMode then
    if ctx.apart lhs src then src else src.bottomUp (ctx.through (castTargets lhs))
  else if src.fits 256 then Pat.bottomUp (fun p => ctx.collapse (ctx.through (castTargets lhs) p)) src
  else src

def argumentHint : Pat → Pat
  | .bin .conj _ (.var x) _ | .bin .conj _ _ (.var x) => .var x
  | p => p

/-- A map membership may expose any entry and its complement, including
    an empty complement. These are candidate bindings only. The original
    membership and the equation guard must both hold after substitution. -/
def argumentViews (ctx : Context) (pattern value : Pat) : List Pat := Id.run do
  -- An equation hint should expose only casts with written one-value
  -- evidence. A bare order edge need not license deriving a new witness.
  let direct := if (castTargets pattern).all fun e =>
      ctx.info.functions.contains (injection e.1 e.2).head then
    let view := ctx.matchView pattern value
    if view == value then [value] else [value, view]
  else [value]
  let .app h [_,_] := pattern | return direct
  let some d := ctx.info.plain[h.name]? | return direct
  if Builtin.hookName? d.attrs != some "MAP.concat" then return direct
  let some roles := Builtin.Collections.roles? ctx.sig .map d.result | return direct
  let some rows := Builtin.Collections.read .map roles ctx.singleton value | return direct
  let write := Builtin.Collections.write .map roles
  return rows.zipIdx.map fun (entry,i) => .app h [write [entry], write (rows.eraseIdx i)]

/-- The whole pattern is tried before its bare alias variable. -/
def hintPatterns (pattern : Pat) : List Pat :=
  let short := argumentHint pattern
  if short == pattern then [pattern] else [pattern, short]

def tryHint (ctx : Context) (goal : Pat) (env : Bindings) (pattern value : Pat) :
    Option Bindings := do
  let out ← matchHint ctx.singleton env pattern value
  guard (!isBot (ctx.simplify (goal.subst KSort.var (fun x => out.lookup x))))
  return out

def hint (ctx : Context) (goal : Pat) (env : Bindings) (pattern value : Pat) :
    Option Bindings :=
  (ctx.argumentViews pattern value).findSome? fun view =>
    (hintPatterns pattern).findSome? fun written => ctx.tryHint goal env written view

/-- A premise may name a value that no argument binds. The written term
    under the bindings so far is a candidate for it. -/
def bindWitness (ctx : Context) (env : Bindings) (x : Var) (written : Pat) : Bindings :=
  let v := written.subst KSort.var (fun y => env.lookup y)
  if ctx.sig.result? v == some x.ty && v.every (P1.nodeOK ctx.sig []) then
    (matchEquation ctx.singleton env (.var x) v).getD env
  else env

/-- kompile often introduces fresh formal parameters Xᵢ and writes
    the actual left patterns as membership conjuncts in the premise.
    Infer bindings there. A variable bound by no argument takes the term
    a membership or an equality writes for it. Recheck the entire premise,
    including those conjuncts, after substitution. A failed hint leaves
    the bindings alone. -/
def inferArguments (ctx : Context) (goal : Pat) (env : Bindings) : Pat → Bindings
  | .bin _ _ p q => ctx.inferArguments goal (ctx.inferArguments goal env p) q
  | .cmp .mem _ _ (.var x) pattern =>
    match env.lookup x with
    | none => ctx.bindWitness env x pattern
    | some value => (ctx.hint goal env pattern value).getD env
  | .cmp .mem _ _ pattern (.var x) =>
    match env.lookup x with
    | none => env
    | some value => (ctx.hint goal env pattern value).getD env
  | .cmp .eq _ _ (.var x) value =>
    match env.lookup x with
    | none => ctx.bindWitness env x value
    | some _ => env
  | .cmp .eq _ _ value (.var x) =>
    match env.lookup x with
    | none => ctx.bindWitness env x value
    | some _ => env
  | _ => env

/-- A conjunct may name a value only after a later conjunct binds the
    variables it reads. Repeat the inference while it still adds bindings. -/
def inferRounds (ctx : Context) (goal : Pat) : Nat → Bindings → Bindings
  | 0, env => env
  | n + 1, env =>
    let out := ctx.inferArguments goal env goal
    if out.length == env.length then out else ctx.inferRounds goal n out

def premiseRounds : Nat := 4

def matchCall (ctx : Context) (eqn : Equation) (args : List Pat) : Option Bindings := do
  let env ← matchEquationArgs ctx.singleton [] eqn.args args
  let out := match eqn.premise with
    | none => env
    | some p => ctx.inferRounds p premiseRounds env
  guard (out.all fun pair =>
    ctx.sig.result? pair.2 == some pair.1.ty && pair.2.every (P1.nodeOK ctx.sig []))
  return out

/-- A premise variable that no argument binds is universally quantified,
    so any single value of its sort that satisfies the premise will do. -/
def loose (eqn : Equation) (env : Bindings) : List Var :=
  match eqn.premise with
  | none => []
  | some p => (p.freeVars.filter fun x => !x.isSet && (env.lookup x).isNone).eraseDups

def witnesses (ctx : Context) (args : List Pat) (x : Var) : List Pat :=
  let constants := ctx.sig.declarations.filterMap fun d =>
    if d.params.isEmpty && d.args.isEmpty then some (Pat.app ⟨d.name, []⟩ []) else none
  let parts := args.flatMap (Pat.fold fun p subs => p :: subs.flatten)
  (constants ++ parts).eraseDups.filter fun c =>
    c.closed && ctx.sig.result? c == some x.ty && c.every (P1.nodeOK ctx.sig []) && ctx.singleton c

def complete (ctx : Context) (args : List Pat) : List Var → Bindings → List Bindings
  | [], env => [env]
  | x :: xs, env =>
    if x.isSet || (env.lookup x).isSome then ctx.complete args xs env
    else (ctx.witnesses args x).flatMap fun c => ctx.complete args xs ((x, c) :: env)

def looseLimit : Nat := 2

def callBindings (ctx : Context) (eqn : Equation) (args : List Pat) : List Bindings :=
  match ctx.matchCall eqn args with
  | none => []
  | some env =>
    let xs := loose eqn env
    if xs.isEmpty || xs.length > looseLimit then [env] else ctx.complete args xs env

/-- A successful match gives candidates for substitution. A premise must
    actually reduce to top. Its checker may use fewer resources than the
    enclosing reduction. -/
def acceptPremise (check : Pat → Pat) (cap : Nat) (env : Bindings) : Option Pat → Bool
  | none => true
  | some p =>
    let q := p.subst KSort.var (fun x => env.lookup x)
    q.fits cap && q.closed && isTop (check q)

def reduceEquation? (ctx : Context) (check : Pat → Pat) (cap : Nat)
    (h : Head) (args : List Pat) (eqn : Equation) : Option Pat := do
  guard (h == eqn.head)
  let env ← (ctx.callBindings eqn args).find? fun env => acceptPremise check cap env eqn.premise
  let rhs := eqn.rhs.subst KSort.var (fun x => env.lookup x)
  guard (rhs.fits cap && rhs.closed)
  return ctx.simplify rhs

def reduceOverload? (ctx : Context) (check : Pat → Pat) (cap : Nat)
    (h : Head) (args : List Pat) : Option Pat := do
  let equations ← ctx.info.coercions[h.name]?
  let applicable := equations.filterMap fun pair =>
    (ctx.reduceEquation? check cap h args pair.2).map (fun rhs => (pair.1, rhs))
  let meet ← ctx.overloadMeet? (applicable.map Prod.fst)
  applicable.lookup meet

def termNode : Pat → Bool
  | .app .. | .var _ | .dv .. | .lit _ => true
  | _ => false

def tidy (ctx : Context) (eqn : Equation) : Equation :=
  if eqn.args.all (Pat.every termNode) then eqn
  else
    let args := eqn.args.map ctx.simplify
    if (Pat.app eqn.head args).every binderFree then { eqn with args := args } else eqn

def formalVar? : Pat → Option Var
  | .var x => some x
  | _ => none

/-- An equation without premise, whose arguments are distinct variables
    and whose right side is closed, holds at any arguments of the declared
    sorts, open ones included. An element variable takes a one-element
    argument, and a set variable takes any. -/
def constantCall? (ctx : Context) (h : Head) (args : List Pat) (eqn : Equation) : Option Pat := do
  let xs ← eqn.args.mapM formalVar?
  guard (h == eqn.head && eqn.premise.isNone && eqn.rhs.closed && xs.length == args.length &&
    decide xs.Nodup && (xs.zip args).all fun (x, a) =>
      (x.isSet || ctx.singleton a) && ctx.sig.result? a == some x.ty &&
        a.every (P1.nodeOK ctx.sig []))
  return eqn.rhs

def applyEquation? (ctx : Context) (check : Pat → Pat) (cap : Nat) (h : Head) (args : List Pat)
    (e : Equation) : Option Pat :=
  (ctx.reduceEquation? check cap h args (ctx.tidy e)).orElse fun _ => ctx.constantCall? h args e

/-- Two sorted closed application terms the written equalities make one. -/
def tied (ctx : Context) (p q : Pat) : Bool :=
  !ctx.info.ties.isEmpty && Tie.term p && Tie.term q &&
    (ctx.sig.result? p).isSome && p.every (P1.nodeOK ctx.sig []) &&
    (ctx.sig.result? q).isSome && q.every (P1.nodeOK ctx.sig []) &&
    Tie.normal ctx.sig ctx.info.ties (ctx.info.ties.length + 8) p ==
      Tie.normal ctx.sig ctx.info.ties (ctx.info.ties.length + 8) q

/-- A literal in the spelling its value reads back as. -/
def respell (ctx : Context) : Pat → Pat
  | raw@(.dv s t) =>
    match ctx.literal? s t with
    | some a => if ctx.literal? s a == some a then ctx.retain raw (.dv s a) else raw
    | none => raw
  | p => p

/-- Compare Float data by value while retaining the written tokens for
    output. In particular the comparison distinguishes decimal overflow from infinity. -/
def outputSpelling (ctx : Context) (p : Pat) : Pat :=
  if (match p with
      | .dv s _ => Builtin.domainName? ctx.sig s == some "FLOAT.Float"
      | _ => false) then p else ctx.respell p

/-- Two sorted terms that differ only in the spelling of literal values. -/
def respelled (ctx : Context) (p q : Pat) : Bool :=
  p != q && (ctx.sig.result? p).isSome && p.every (P1.nodeOK ctx.sig []) &&
    (ctx.sig.result? q).isSome && q.every (P1.nodeOK ctx.sig []) &&
    p.bottomUp ctx.respell == q.bottomUp ctx.respell

/-- An indexed equation gives `q` at the sorted call `p`. -/
def stepsTo (ctx : Context) (p q : Pat) : Bool :=
  match p with
  | .app h args =>
    (ctx.sig.result? p).isSome && p.every (P1.nodeOK ctx.sig []) &&
      match ctx.info.equations[h.name]? with
      | some eqns => eqns.any fun e =>
        ctx.applyEquation? ctx.simplify (p.nodeCount + q.nodeCount + 64) h args e == some q
      | none => false
  | _ => false

/-- Two indexed equations give `p` and `q` at one call of closed arguments,
    so both are that call's value, one of them is the other's value, or the
    written equalities make them one. -/
def sameValue (ctx : Context) (p q : Pat) : Bool :=
  let cap := p.nodeCount + q.nodeCount + 64
  ctx.tied p q || ctx.stepsTo p q || ctx.stepsTo q p || ctx.respelled p q ||
    ctx.info.equations.toList.any fun (n, eqns) =>
    eqns.any fun e0 =>
      e0.head.name == n && e0.args.all Pat.closed &&
        (ctx.sig.result? (.app e0.head e0.args)).isSome &&
        (Pat.app e0.head e0.args).every (P1.nodeOK ctx.sig []) &&
        eqns.any (fun e => ctx.applyEquation? ctx.simplify cap e0.head e0.args e == some p) &&
        eqns.any (fun e => ctx.applyEquation? ctx.simplify cap e0.head e0.args e == some q)

/-- Two values of one call share their element where the first has one. -/
def meetValues (ctx : Context) : Pat → Pat
  | raw@(.test .ceil a s (.bin .conj t p q)) =>
    if a == t && ctx.inhabited p && ctx.sameValue p q then .top s else raw
  | p => p

/-- A written equality of two closed terms of one head that is no function
    names neither as the value of the other. It is held by the closure of
    the written equalities and rewrites nothing. -/
def directed (ctx : Context) (h : Head) (e : Equation) : Bool :=
  -- A nullary definition that unconditionally embeds its own call can
  -- only unroll again. Keep the equation available as evidence.
  if e.args.isEmpty && e.premise.isNone &&
      !e.rhs.every (fun p => p != .app e.head []) then false
  else Equation.callable ctx.sig h || !((Tie.sides? e).isSome &&
    match e.rhs with
    | .app g _ => g == e.head
    | _ => false)

def formal? (env : Bindings) : Pat → Option Var
  | .var x => if !x.isSet && (env.lookup x).isNone then some x else none
  | _ => none

/-- Each formal variable takes its argument, and every other written
    argument is left to be met by its value. -/
def bindFormals : List Pat → List Pat → Bindings → Option (Bindings × List (Pat × Pat))
  | [], [], env => some (env, [])
  | p :: ps, v :: vs, env =>
    match formal? env p with
    | some x => bindFormals ps vs ((x, v) :: env)
    | none => (bindFormals ps vs env).map fun out => (out.1, (p, v) :: out.2)
  | _, _, _ => none

/-- Each value is an element of the written argument it stands at. -/
def meets (ctx : Context) (s : KSort) (θ : Var → Option Pat) : List (Pat × Pat) → Option (List Pat)
  | [] => some []
  | pair :: rest => do
    let q := pair.1.subst KSort.var θ
    let a ← ctx.sig.result? pair.2
    guard (ctx.sig.result? q == some a && ctx.atMostOne q && q.every (P1.nodeOK ctx.sig []))
    let tail ← ctx.meets s θ rest
    return .cmp .mem a s pair.2 q :: tail

/-- A pattern that holds only where the equation applies at the call,
    with the value the equation then gives. -/
def applicability? (ctx : Context) (s : KSort) (e : Equation) (vals : List Pat) :
    Option (Pat × Pat) := do
  guard (vals.all fun v => v.closed && ctx.singleton v && v.every (P1.nodeOK ctx.sig []))
  let found ← bindFormals e.args vals []
  guard (found.1.all fun pair => ctx.sig.result? pair.2 == some pair.1.ty)
  let θ := fun x => found.1.lookup x
  let rhs := e.rhs.subst KSort.var θ
  guard rhs.closed
  let tests ← ctx.meets s θ found.2
  let premise := (e.premise.map (·.subst KSort.var θ)).getD (.top s)
  guard (predicate premise && ctx.sig.result? premise == some s)
  let body := EquationOrder.conjAll s (tests ++ [premise])
  let test := EquationOrder.close s (EquationOrder.ordered body.freeVars.eraseDups body) body
  guard (ctx.sig.result? test == some s && test.every (P1.nodeOK ctx.sig []))
  return (test, rhs)

/-- The conditions known to hold and to fail on the way to a branch. -/
structure Known where
  yes : List Pat := []
  no : List Pat := []

inductive Discharge where
  | holds
  | fails
  | left (r : Pat)

def Known.holds (k : Known) (s : KSort) : Pat → Bool
  | .top t => t == s
  | .un .neg t p => (t == s && k.no.contains p) || k.yes.contains (.un .neg t p)
  | c => k.yes.contains c

def Known.fails (k : Known) : Pat → Bool
  | .bot _ => true
  | .un .neg t p => k.yes.contains p || k.no.contains (.un .neg t p)
  | c => k.no.contains c

def Known.deny (k : Known) (s : KSort) : Pat → Known
  | .un .neg t p =>
    if t == s then { k with yes := p :: k.yes } else { k with no := .un .neg t p :: k.no }
  | r => { k with no := r :: k.no }

/-- What the known conditions leave of a condition. Only a condition
    found to hold, or left in part, is relied on. -/
def discharge (s : KSort) (k : Known) (q : Pat) : Discharge :=
  let cs := EquationOrder.conjuncts q
  if cs.any k.fails then .fails
  else
    let rs := cs.filter (!k.holds s ·)
    if rs.isEmpty then .holds
    else if k.fails (EquationOrder.conjAll s rs) then .fails
    else .left (EquationOrder.conjAll s rs)

mutual
  /-- The term stands in the pattern under applications alone. -/
  def standsIn (q : Pat) : Pat → Bool
    | p@(.app _ ps) => p == q || standsInArgs q ps
    | p => p == q

  def standsInArgs (q : Pat) : List Pat → Bool
    | [] => false
    | p :: ps => standsIn q p || standsInArgs q ps
end

/-- A predicate of tests and comparisons read at another result sort. -/
def resort (s : KSort) : Pat → Pat
  | .top _ => .top s
  | .bot _ => .bot s
  | .test o a _ p => .test o a s p
  | .cmp o a _ p q => .cmp o a s p q
  | .un .neg _ p => .un .neg s (resort s p)
  | .bin .conj _ p q => .bin .conj s (resort s p) (resort s q)
  | p => p

def resortable : Pat → Bool
  | .top _ | .bot _ | .test .. | .cmp .. => true
  | .un .neg _ p => resortable p
  | .bin .conj _ p q => resortable p && resortable q
  | _ => false

/-- A meet of two patterns, with its sorts. -/
def termMeet? : Pat → Option (KSort × KSort × Pat × Pat)
  | .test .ceil u a (.bin .conj _ p v) => some (u,a,p,v)
  | _ => none

/-- The first meet among the conjuncts, with the conjuncts beside it. -/
def firstMeet : List Pat → Option (KSort × KSort × Pat × Pat × List Pat)
  | [] => none
  | c :: cs =>
    match termMeet? c with
    | some (u,a,p,v) => some (u,a,p,v,cs)
    | none => (firstMeet cs).map fun (u,a,p,v,rest) => (u,a,p,v,c :: rest)

/-- The definedness of a term standing in either side of the meet. -/
def absorbed (p v : Pat) : Pat → Bool
  | .test .ceil _ _ q => standsIn q p || standsIn q v
  | _ => false

/-- The first meet written at its own sort with the other conditions
    beside it. The definedness of a term standing in the meet is not
    written. -/
def meetBase (ctx : Context) (a : KSort) (φ : Pat) : Option (KSort × Pat) :=
  match firstMeet (EquationOrder.conjuncts φ) with
  | some (u,t,p,v,rest) =>
    if t == a && ctx.sig.sortOK [] a && ctx.lawTyped u p && ctx.lawTyped u v &&
        rest.all (fun c => resortable c && ctx.lawTyped a c) then
      some (u,.bin .conj u p (EquationOrder.conjAll u
        (v :: (rest.filter (!absorbed p v ·)).map (resort u))))
    else none
  | none => none

/-- W2 at an equation, under the binders of the condition. -/
def meetBody (ctx : Context) (a : KSort) : Pat → Option (KSort × Pat)
  | .bind .ex _ x φ => (meetBody ctx a φ).map fun (u,ψ) => (u,.bind .ex u x ψ)
  | φ => ctx.meetBase a φ

/-- The other of two patterns, one of which is the call. -/
def beside? (call a b : Pat) : Option Pat :=
  if a == call then some b else if b == call then some a else none

/-- A call at a bound variable that meets the same call at a closed
    argument and a second closed pattern. The call has at most one value,
    so the two closed patterns meet, and the closed argument is a witness. -/
def witnessCore (ctx : Context) (u : KSort) (x : Var) (a b : Pat) (k : KSort) (c d : Pat) :
    Option Pat :=
  match a, b with
  | .app h [.var y], .app g [w] =>
    match beside? (.app h [.var y]) c d with
    | some v =>
      if y == x && g == h && !x.isSet && k == u && (Pat.app g [w]).closed && v.closed &&
          ctx.atMostOne (.app h [.var y]) && ctx.lawTyped u (.app h [.var y]) &&
          ctx.lawTyped u (.app g [w]) && ctx.lawTyped x.ty w && ctx.lawTyped u v then
        some (.bin .conj u (.app g [w]) v)
      else none
    | none => none
  | _, _ => none

def witnessed (ctx : Context) (u : KSort) : Pat → Option Pat
  | .bind .ex _ x (.bin .conj _ a (.bin .conj _ b (.test .ceil _ k (.bin .conj _ c d)))) =>
    match ctx.witnessCore u x a b k c d with
    | some r => some r
    | none => ctx.witnessCore u x b a k c d
  | _ => none

/-- A condition an equation applies on is the meet of its first argument
    with the argument's pattern, at the argument's sort. -/
def writtenMeet (ctx : Context) (s : KSort) : Pat → Pat
  | raw@(.test .ceil a t body) =>
    match ctx.meetBody a body with
    | some (u,ψ) =>
      let r := Pat.test .ceil u t ((ctx.witnessed u ψ).getD ψ)
      if ctx.sig.result? r == some s && r.every (P1.nodeOK ctx.sig []) then r else raw
    | none => raw
  | p => p

/-- A condition quantified over its own variables, written as one test. -/
def wrap (ctx : Context) (s : KSort) : Pat → Pat
  | .bind .ex t x p =>
    if t == s && predicate p then ctx.writtenMeet s (.test .ceil s s (.bind .ex t x p))
    else .bind .ex t x p
  | p => p

def present (ctx : Context) (s : KSort) : Pat → Pat
  | .bin .conj t a b => .bin .conj t (present ctx s a) (present ctx s b)
  | .un .neg t a => .un .neg t (present ctx s a)
  | p => ctx.wrap s p

def branch (ctx : Context) (s : KSort) (rhs q : Pat) : Pat :=
  if isTop q then rhs else .bin .conj s rhs (ctx.present s q)

/-- The equations in their order. One that applies on a condition not yet
    decided gives its value under that condition, and the later ones are
    read where the condition fails. -/
def splitWalk (ctx : Context) (check : Pat → Pat) (s : KSort) (vals : List Pat) :
    List Equation → Known → List Pat → Option (List Pat)
  | [], _, _ => none
  | e :: es, known, acc =>
    match ctx.applicability? s e vals with
    | none => none
    | some (a, rhs) =>
      match discharge s known (check a) with
      | .fails => splitWalk ctx check s vals es known acc
      | .holds => some (acc ++ [ctx.branch s rhs (check a)])
      | .left r =>
        splitWalk ctx check s vals es (known.deny s r) (acc ++ [ctx.branch s rhs (check a)])

def disjAll (s : KSort) : List Pat → Pat
  | [] => .bot s
  | [p] => p
  | p :: ps => .bin .disj s p (disjAll s ps)

/-- A call none of whose equations applies outright is the union of the
    values its equations give, each under the condition it applies on,
    when those conditions leave no case out. -/
def splitCall (ctx : Context) (check : Pat → Pat) (h : Head) (args : List Pat)
    (eqns : List Equation) : Option Pat := do
  let s ← ctx.sig.result? (.app h args)
  guard (eqns.all fun e => e.head == h)
  let branches ← ctx.splitWalk check s args eqns {} []
  return disjAll s branches

/-- An equality with its lesser side first and a conjunction with its
    operands in order. -/
def arrange : Pat → Pat
  | .cmp .eq a t l r => if before r l == .lt then .cmp .eq a t r l else .cmp .eq a t l r
  | .un .neg t p => .un .neg t (arrange p)
  | .bin .conj t a b =>
    EquationOrder.conjAll t ((EquationOrder.conjuncts (.bin .conj t (arrange a) (arrange b))).mergeSort
      fun x y => before x y != .gt)
  | p => p

def arranged (ctx : Context) (s : KSort) (q : Pat) : Pat :=
  let r := arrange q
  if ctx.sig.result? r == some s && r.every (P1.nodeOK ctx.sig []) then r else q

def literalsApart (ctx : Context) : Pat → Pat → Bool
  | .dv s a, .dv t b => ctx.apart (.dv s a) (.dv t b)
  | _, _ => false

/-- Two equalities of one term with two literals that are apart. -/
def equatedApart (ctx : Context) : Pat → Pat → Bool
  | .cmp .eq _ _ a b, .cmp .eq _ _ c d =>
    (a == c && ctx.literalsApart b d) || (b == d && ctx.literalsApart a c) ||
      (a == d && ctx.literalsApart b c) || (b == c && ctx.literalsApart a d)
  | _, _ => false

def Known.failsWith (ctx : Context) (k : Known) : Pat → Bool
  | .bot _ => true
  | .un .neg t p => k.yes.contains p || k.no.contains (.un .neg t p)
  | c => k.no.contains c || k.yes.any (ctx.equatedApart · c)

def Known.accept (k : Known) (r : Pat) : Known :=
  { k with yes := EquationOrder.conjuncts r ++ k.yes }

/-- What the known conditions leave of a condition, where two equalities
    of one term with literals apart also count as failing. -/
def dischargeWith (ctx : Context) (s : KSort) (k : Known) (q : Pat) : Discharge :=
  let cs := EquationOrder.conjuncts q
  if cs.any (k.failsWith ctx) then .fails
  else
    let rs := cs.filter (!k.holds s ·)
    if rs.isEmpty then .holds
    else if k.failsWith ctx (EquationOrder.conjAll s rs) then .fails
    else .left (EquationOrder.conjAll s rs)

/-- The condition of a case with the conditions that hold beside it,
    each written once. -/
def beside (ctx : Context) (s : KSort) (c : Pat) (more : List Pat) : Pat :=
  let cs := EquationOrder.conjuncts c
  let extra := (more.filter (!cs.contains ·)).eraseDups
  let q := EquationOrder.conjAll s (extra ++ cs)
  if !extra.isEmpty && ctx.sig.result? q == some s && q.every (P1.nodeOK ctx.sig []) then q else c

/-- The condition an equation applies on at the call, read at the sort
    of the state and written in order. -/
def caseTest? (ctx : Context) (check : Pat → Pat) (a s : KSort) (vals : List Pat) (e : Equation) :
    Option (Pat × Pat) :=
  match ctx.applicability? a e vals with
  | none => none
  | some (test, rhs) =>
    let c := check test
    if resortable c && ctx.sig.result? (resort s c) == some s &&
        (resort s c).every (P1.nodeOK ctx.sig []) then
      some (ctx.writtenMeet s (ctx.arranged s (resort s c)), rhs)
    else none

/-- The conditions of the later equations whose values are apart from
    this one, where the known conditions leave them undecided: no element
    of the call is where both hold. -/
def exclusions (ctx : Context) (check : Pat → Pat) (a s : KSort) (vals : List Pat) (known : Known)
    (rhs : Pat) : List Equation → List Pat
  | [] => []
  | e :: es =>
    let rest := exclusions ctx check a s vals known rhs es
    match ctx.caseTest? check a s vals e with
    | some (c, other) =>
      if (ctx.apart rhs other || ctx.apart other rhs) && (ctx.inhabited rhs || ctx.inhabited other) then
        match ctx.dischargeWith s known c with
        | .left r => .un .neg s r :: rest
        | _ => rest
      else rest
    | none => rest

/-- A conjunction of equalities of closed terms. -/
def closedEqualities (q : Pat) : Bool :=
  (EquationOrder.conjuncts q).all fun
    | .cmp .eq _ _ l r => l.closed && r.closed
    | _ => false

/-- The conditions found to fail since the walk began, each written as
    failing. -/
def Known.path (k : Known) (s : KSort) (old : Nat) : List Pat :=
  ((k.no.take (k.no.length - old)).reverse).map (.un .neg s ·)

/-- The equations in their order. One that applies on a condition not yet
    decided gives its value under that condition, and the later ones are
    read where the condition fails. Where every condition left is an
    equality of closed terms, the call itself is kept where all fail. -/
def caseWalk (ctx : Context) (check : Pat → Pat) (a s : KSort) (vals : List Pat) (old : Known) :
    List Equation → Known → List (Pat × Pat) → Option (List (Pat × Pat) × Pat)
  | [], known, acc =>
    let path := known.path s old.no.length
    let rest := EquationOrder.conjAll s path
    if !acc.isEmpty && known.yes.length == old.yes.length &&
        (known.no.take (known.no.length - old.no.length)).all closedEqualities &&
        ctx.sig.result? rest == some s && rest.every (P1.nodeOK ctx.sig []) then
      some (acc, rest)
    else none
  | e :: es, known, acc =>
    match ctx.caseTest? check a s vals e with
    | none => none
    | some (c, rhs) =>
      match ctx.dischargeWith s known c with
      | .fails => caseWalk ctx check a s vals old es known acc
      | .holds => none
      | .left r =>
        caseWalk ctx check a s vals old es (known.deny s r)
          (acc ++ [(rhs, ctx.beside s c (known.path s old.no.length ++
            ctx.exclusions check a s vals (known.accept r) rhs es))])

/-- The equalities a premise is left to, when it is left to equalities of
    closed terms alone. -/
def premiseKey (ctx : Context) (check : Pat → Pat) (a s : KSort) (vals : List Pat) (e : Equation) :
    Option (List Pat) :=
  match ctx.caseTest? check a s vals e with
  | some (c, _) => if closedEqualities c then some (EquationOrder.conjuncts c) else none
  | none => none

def keyBefore : Option (List Pat) × Equation → Option (List Pat) × Equation → Bool
  | (some xs, _), (some ys, _) => befores xs ys != .gt
  | _, _ => true

/-- Equations whose premises are left to equalities of closed terms are
    read from the least premise, whatever order they were written in. -/
def caseOrder (ctx : Context) (check : Pat → Pat) (a s : KSort) (vals : List Pat)
    (eqns : List Equation) : List Equation :=
  ((eqns.map fun e => (ctx.premiseKey check a s vals e, e)).mergeSort keyBefore).map (·.2)

/-- The conditions a state is written under, as known to hold or fail. -/
def knownOf : List Pat → Known
  | [] => {}
  | .un .neg _ q :: cs => let k := knownOf cs; { k with no := q :: k.no }
  | c :: cs => let k := knownOf cs; { k with yes := c :: k.yes }

/-- The values the equations of a function give a call they leave to
    conditions, each with its condition at the sort of the state, and the
    condition the call is kept under. -/
def stuckCases? (ctx : Context) (check : Pat → Pat) (s : KSort) (conds : List Pat) :
    Pat → Option (List (Pat × Pat) × Pat)
  | .app h args =>
    match ctx.info.equations[h.name]?, ctx.sig.result? (.app h args) with
    | some eqns, some a =>
      let eqns := eqns.filter (ctx.directed h)
      if Equation.callable ctx.sig h && eqns.all (fun e => e.head == h) &&
          (Pat.app h args).closed && (Pat.app h args).every (P1.nodeOK ctx.sig []) then
        ctx.caseWalk check a s args (knownOf conds) (ctx.caseOrder check a s args eqns) (knownOf conds) []
      else none
    | _, _ => none
  | _ => none

/-- At a function symbol the equations apply in their order. Elsewhere every
    equation is a held written equality, and their values meet order-free. -/
def preserveGeneral (ctx : Context) (h : Head) :=
  ctx.marked h "constructor" && ctx.sig.axioms.any fun f => match f.body with
    | .bin .rewrites _ l _ => !l.every fun
      | .app ⟨"inj",[_,_]⟩ [.var _] => false
      | _ => true
    | _ => false

/-- Embedding through uninterpreted application contexts. A hook or a
    defined symbol can compute away the apparent increase in size. -/
private def embeds (ctx : Context) (arg : Pat) (p : Pat) : Bool :=
  p == arg || match p with
    | .app h ps => !ctx.info.equations.contains h.name && (Builtin.call? ctx.sig h ps).isNone &&
        ps.any (fun q => ctx.embeds arg q)
    | _ => false

private def growingCall (ctx : Context) (h : Head) (args : List Pat) (rhs : Pat)
    (accept : List Pat → Bool) : Bool :=
  !rhs.every fun
    | .app g ps => !(g == h && args != ps && args.length == ps.length &&
        (args.zip ps).all (fun (a,p) => ctx.embeds a p) && accept ps)
    | _ => true

/-- Without rewrite rules a larger spelling of the same set is optional.
    Keep the smaller term when the recursive call would itself expand again.
    Look ahead only after selection, retaining priority and conflict checks. -/
private def expanding (ctx : Context) (check : Pat → Pat) (cap : Nat)
    (h : Head) (args : List Pat) (es : List Equation) (rhs : Pat) : Bool :=
  ctx.growingCall h args rhs fun ps =>
    ctx.sig.rules.isEmpty && Equation.rewritten ctx.sig h &&
      match Equation.uniqueMatch id Equation.rank es (ctx.applyEquation? check cap h ps) with
      | .Unique next => ctx.growingCall h ps next (fun _ => true)
      | .Conflict | .NoMatch => false

def equationRoot (ctx : Context) (check : Pat → Pat) (cap : Nat) : Pat → Pat
  | .app h args =>
    let raw := Pat.app h args
    match ctx.reduceOverload? check cap h args with
    | some narrow => if ctx.preserveGeneral h then raw else ctx.retain raw narrow
    | none =>
      match ctx.info.equations[h.name]? with
      | none => raw
      | some eqns =>
        let eqns := eqns.filter (ctx.directed h)
        let rewritten := Equation.rewritten ctx.sig h
        let found :=
          if rewritten then
            Equation.uniqueMatch id Equation.rank eqns (ctx.applyEquation? check cap h args)
          else Equation.heldChoice ctx.sig (eqns.filterMap fun e =>
            (ctx.applyEquation? check cap h args e).map (Equation.heldKey ctx.sig e, ·))
        match found with
        | .Unique rhs => if ctx.expanding check cap h args eqns rhs then raw else ctx.retain raw rhs
        | .Conflict => raw
        | .NoMatch =>
          if rewritten && Equation.callable ctx.sig h then
            match ctx.splitCall check h args eqns with
            | some rhs => if ctx.expanding check cap h args eqns rhs then raw else ctx.retain raw rhs
            | none => raw
          else raw
  | q => q

/-- Strip a defined base from a same-sort existential test. -/
def projectGuard (ctx : Context) : Pat → Pat
  | raw@(.test .ceil a s (.bin .conj t p q)) =>
    if a == s && t == s && predicate q && ctx.inhabited p then ctx.retain raw q else raw
  | p => p

/-- A factorization through an intermediate sort witnesses membership
    in the existential image, even when the first leg is multivalued. -/
def factors (ctx : Context) (x : Var) : Pat → Pat → Bool
  | p@(.app ⟨"inj",[a,c]⟩ [d]), .app h [.var y] =>
    let v := Pat.app (injection a x.ty).head [d]
    let expanded := Pat.app h [v]
    y == x && !x.isSet && ctx.lawTyped x.ty v && ctx.lawTyped c expanded &&
      ctx.fuse expanded == p
  | .app f [p], .app g [q] => f == g && ctx.factors x p q
  | _,_ => false

def imageMeet (ctx : Context) : Pat → Pat
  | raw@(.bin .conj _ p (.bind .ex _ x q)) =>
    if ctx.factors x p q then ctx.retain raw p else raw
  | raw@(.bin .conj s p (.un .neg _ (.bind .ex _ x q))) =>
    if ctx.factors x p q then ctx.retain raw (.bot s) else raw
  | p => p

/-- An existential passes a condition that does not read its variable, and
    passes inside a definedness test. -/
def narrowScope (ctx : Context) : Pat → Pat
  | raw@(.bind .ex s x (.bin .conj t p q)) =>
    if t == s && !p.freeVars.contains x && (predicate p || (!p.closed && predicate q) || ctx.factors x p q) then
      ctx.retain raw (.bin .conj s p (.bind .ex s x q))
    else if t == s && !q.freeVars.contains x && predicate q then
      ctx.retain raw (.bin .conj s (.bind .ex s x p) q)
    else raw
  | raw@(.bind .ex s x (.test .ceil a t p)) =>
    if t == s then ctx.retain raw (.test .ceil a s (.bind .ex a x p)) else raw
  | p => p

/-- An existential over its own variable is the whole sort, and over a
    meet with it is the other operand. -/
def ownValue (ctx : Context) : Pat → Pat
  | raw@(.bind .ex s x (.var y)) => if y == x && !x.isSet then ctx.retain raw (.top s) else raw
  | raw@(.bind .ex _ x (.bin .conj _ (.var y) q)) =>
    if y == x && !x.isSet && !q.freeVars.contains x then ctx.retain raw q else raw
  | raw@(.bind .ex _ x (.bin .conj _ q (.var y))) =>
    if y == x && !x.isSet && !q.freeVars.contains x then ctx.retain raw q else raw
  | p => p

def literalsIn : Pat → List Pat := Pat.fold fun p children =>
  match p with
  | .dv .. => p :: children.flatten
  | _ => children.flatten

/-- The literals the indexed equations write, and the two a truth value
    is written with. -/
def literals (ctx : Context) (ty : KSort) : List Pat :=
  let written : List Pat := ctx.info.equations.toList.flatMap fun entry =>
    entry.2.flatMap fun (e : Equation) => (e.rhs :: e.args ++ e.premise.toList).flatMap literalsIn
  (written ++ [Pat.dv ty "true", Pat.dv ty "false"]).eraseDups

def nullary (ctx : Context) : List (Pat × KSort) :=
  ctx.sig.declarations.filterMap fun d =>
    if d.params.isEmpty && d.args.isEmpty then some (Pat.app ⟨d.name, []⟩ [], d.result) else none

/-- A symbol of one argument applied to each constant of its argument's
    sort. -/
def unaryOver (ctx : Context) (ty : KSort) : List Pat :=
  ((ctx.sig.declarations.filter fun d =>
    d.params.isEmpty && d.result == ty && d.args.length == 1).flatMap fun d =>
      ctx.nullary.filterMap fun c =>
        if d.args == [c.2] then some (Pat.app ⟨d.name, []⟩ [c.1]) else none).take 16

def constants (ctx : Context) (ty : KSort) : List Pat :=
  (ctx.nullary.map (·.1) ++ ctx.literals ty ++ ctx.unaryOver ty).filter
      fun c => ctx.sig.result? c == some ty && c.every (P1.nodeOK ctx.sig []) &&
        ctx.singleton c && c.closed

/-- A universal over a sort with an element holds nowhere when its body
    is empty. -/
def emptyAll (ctx : Context) : Pat → Pat
  | raw@(.bind .all s _ (.top _)) => ctx.retain raw (.top s)
  | raw@(.bind .all s x (.bot _)) =>
    if !(ctx.constants x.ty).isEmpty then ctx.retain raw (.bot s) else raw
  | p => p

/-- An existential holds wherever its body holds at one constant. -/
def constantWitness (ctx : Context) (cap : Nat) : Pat → Pat
  | raw@(.bind .ex s x p) =>
    if !x.isSet && (ctx.constants x.ty).any (fun c =>
        let body := p.subst KSort.var (Witness.assign x c)
        body.fits cap && isTop (ctx.simplify body)) then ctx.retain raw (.top s)
    else raw
  | p => p

def pairOpen? (x : Var) (p q : Pat) : Option Pat :=
  if p == .var x && !q.freeVars.contains x then some q
  else if q == .var x && !p.freeVars.contains x then some p
  else none

/-- A term a conjunct places the variable in, and whether the conjunct
    is an equality. -/
def forcedOpen? (x : Var) : Pat → Option (Pat × Bool)
  | .cmp .eq _ _ p q => (pairOpen? x p q).map (·, true)
  | .cmp .mem _ _ p q => (pairOpen? x p q).map (·, false)
  | .test .ceil _ _ (.bin .conj _ p q) => (pairOpen? x p q).map (·, false)
  | .bin .conj _ p q =>
    match forcedOpen? x p with
    | none => forcedOpen? x q
    | some v => some v
  | _ => none

/-- An equality needs a term with exactly one value, and a membership
    one with at most one. -/
def oneValue (ctx : Context) (strict : Bool) (v : Pat) : Bool :=
  if strict then ctx.singleton v else ctx.atMostOne v

/-- A body without binders is read at the one value a conjunct gives its
    variable, even when that value has variables of its own. -/
def openWitness (ctx : Context) (cap : Nat) : Pat → Pat
  | raw@(.bind .ex _ x p) =>
    if x.isSet || !p.every binderFree then raw else
    match forcedOpen? x p with
    | none => raw
    | some (v, strict) =>
      if ctx.oneValue strict v && ctx.sig.result? v == some x.ty && v.every (P1.nodeOK ctx.sig []) &&
          v.every binderFree then
        let body := p.subst KSort.var (Witness.assign x v)
        if body.fits cap then ctx.retain raw (ctx.simplify body) else raw
      else raw
  | p => p

def equates (x : Var) (t : Pat) : Pat → Bool
  | .cmp .eq _ _ (.var y) u => (y == x && u == t)
  | .cmp .eq _ _ u (.var y) => (y == x && u == t)
  | .bin .conj _ a b => equates x t a || equates x t b
  | _ => false

def memberOfVar? : Pat → Option (Var × Pat)
  | .test .ceil _ _ (.bin .conj _ (.var x) t) => some (x, t)
  | .test .ceil _ _ (.bin .conj _ t (.var x)) => some (x, t)
  | .cmp .mem _ _ (.var x) t => some (x, t)
  | _ => none

/-- A variable equal to a pattern is one of its elements. -/
def absorb (ctx : Context) : Pat → Pat
  | raw@(.bin .conj _ a b) =>
    if (memberOfVar? a).any (fun (x, t) => !x.isSet && equates x t b) then ctx.retain raw b
    else if (memberOfVar? b).any (fun (x, t) => !x.isSet && equates x t a) then ctx.retain raw a
    else raw
  | p => p

/-- The host's reading of the meet of a collection pattern with a closed
    collection, when it also shows the unit operand leaves that collection
    alone. -/
def hostMeet? (ctx : Context) (s : KSort) (p q : Pat) : Option Pat := do
  let attrs ← Builtin.Collections.attributes? ctx.sig s
  let unit ← Builtin.Collections.reference? attrs "unit"
  let concat ← Builtin.Collections.reference? attrs "concat"
  let probe ← Builtin.call? ctx.sig concat [.app unit [], q]
  let query ← Builtin.call? ctx.sig concat [.app unit [], .bin .conj s p q]
  match ctx.host ctx.sig ctx.readings probe, ctx.host ctx.sig ctx.readings query with
  | .singleton same, .value answer =>
    if same == q && ctx.sig.result? answer == some s && answer.every (P1.nodeOK ctx.sig []) then
      some answer
    else none
  | _, _ => none

def simplifyMeet (ctx : Context) : Pat → Pat
  | .bin o s p q => ctx.simplifyRoot (.bin o s (ctx.simplifyMeet p) (ctx.simplifyMeet q))
  | .test o a s p => ctx.simplifyRoot (.test o a s (ctx.simplifyMeet p))
  | p => p

def meetAnswer (ctx : Context) := if ctx.groundMode then ctx.simplifyMeet else ctx.simplify

/-- The host finds no element of the collection in the pattern. -/
def hostEmpty (ctx : Context) (p q : Pat) : Bool :=
  match ctx.sig.result? q with
  | some s => q.closed && (ctx.hostMeet? s p q).any fun answer => isBot (ctx.meetAnswer answer)
  | none => false

mutual
  /-- Two terms with no common element, by the host's meet of collections
      under the same injective heads. -/
  def clash (ctx : Context) : Pat → Pat → Bool
    | .app h ps, .app g qs =>
      (h == g && ctx.injective h && ctx.clashArgs ps qs) ||
        ctx.hostEmpty (.app h ps) (.app g qs) || ctx.hostEmpty (.app g qs) (.app h ps)
    | _, _ => false

  def clashArgs (ctx : Context) : List Pat → List Pat → Bool
    | p :: ps, q :: qs => ctx.clash p q || ctx.clashArgs ps qs
    | _, _ => false
end

/-- A meet of two terms the host shows to share no element is empty. -/
def meetEmpty (ctx : Context) : Pat → Pat
  | raw@(.bin .conj s p q) => if ctx.clash p q then ctx.retain raw (.bot s) else raw
  | p => p

/-- A term written under one definedness test, with the test taken off. -/
def liftArg? (ctx : Context) : Pat → Option (Pat × KSort × Pat)
  | .bin .conj t a (.test .ceil u v m) =>
    if t == v && ctx.sig.result? a == some t then some (a, u, m) else none
  | _ => none

/-- The first argument written under a definedness test, with the test
    taken off it. -/
def liftArgs (ctx : Context) : List Pat → Option (List Pat × KSort × Pat)
  | [] => none
  | p :: ps =>
    match ctx.liftArg? p with
    | some (a, u, m) => some (a :: ps, u, m)
    | none => (ctx.liftArgs ps).map fun out => (p :: out.1, out.2)

/-- A definedness test on an argument is a test on the whole call. -/
def liftTest (ctx : Context) : Pat → Pat
  | raw@(.app h ps) =>
    match ctx.liftArgs ps, ctx.sig.result? (.app h ps) with
    | some (qs, u, m), some s => ctx.retain raw (.bin .conj s (.app h qs) (.test .ceil u s m))
    | _, _ => raw
  | p => p

def holeVar (a : KSort) : Var := ⟨"%hole", a, false⟩

mutual
  /-- The call with the term read through a variable. -/
  def abstract (t : Pat) (x : Var) : Pat → Pat
    | .app h ps => if Pat.app h ps == t then .var x else .app h (abstractArgs t x ps)
    | p => p

  def abstractArgs (t : Pat) (x : Var) : List Pat → List Pat
    | [] => []
    | p :: ps => abstract t x p :: abstractArgs t x ps
end

mutual
  /-- The variable stands under applications alone. -/
  def strictAt (x : Var) : Pat → Bool
    | .var y => y == x
    | .app _ ps => strictArgs x ps
    | _ => false

  def strictArgs (x : Var) : List Pat → Bool
    | [] => false
    | p :: ps => strictAt x p || strictArgs x ps
end

/-- Compute singleton evidence and partial arguments in one traversal.
    Descend through applications only. A partial call with singleton
    arguments is itself the candidate, in left-to-right order. -/
def partialsArgs (ctx : Context) (ps : List Pat) : List Pat :=
  let visit : Pat → List (Bool × List Pat) → Bool × List Pat := fun p xs =>
    match p with
    | .app h args =>
      if xs.all Prod.fst then
        if ctx.functional h || ctx.hostSingleton h args then (true, [])
        else (false, if ctx.atMostOne p then [p] else [])
      else (false, xs.flatMap Prod.snd)
    | .var .. | .dv .. => (ctx.singleton p, [])
    | _ => (false, [])
  ps.flatMap fun p => (p.fold visit).2

/-- Only a small call is tried, since every attempt reads the whole call. -/
def dropLimit : Nat := 48

/-- The value of the call where it does not depend on the term, under
    the test that the term has a value. -/
def dropAt? (ctx : Context) (cap : Nat) (s : KSort) (raw t : Pat) : Option Pat :=
  match ctx.sig.result? t with
  | none => none
  | some a =>
    let x := holeVar a
    let read := abstract t x raw
    if !raw.freeVars.contains x && read.fits cap && read.every binderFree && strictAt x read &&
        read.subst KSort.var (Witness.assign x t) == raw &&
        ctx.sig.result? read == some s && read.every (P1.nodeOK ctx.sig []) &&
        t.every (P1.nodeOK ctx.sig []) && ctx.atMostOne t &&
        !(ctx.simplify read).freeVars.contains x then
      some (.bin .conj s (ctx.simplify read) (.test .ceil a s t))
    else none

/-- A call whose value does not depend on an argument term with at most
    one value is that value where the term has one. -/
def dropArgument (ctx : Context) (cap : Nat) : Pat → Pat
  | raw@(.app _ ps) =>
    match (if raw.fits dropLimit then ctx.sig.result? raw else none) with
    | none => raw
    | some s =>
      match (ctx.partialsArgs ps).findSome? (ctx.dropAt? cap s raw) with
      | some out => ctx.retain raw out
      | none => raw
  | p => p

/-- A call takes the constructor value its written equalities give it, a
    meet of two equal terms is either of them, and a term outside an equal
    one is empty. -/
def tieRoot (ctx : Context) : Pat → Pat
  | raw@(.bin .conj s p (.un .neg _ q)) => if ctx.tied p q then ctx.retain raw (.bot s) else raw
  | raw@(.bin .conj _ p q) => if p != q && ctx.tied p q then ctx.retain raw p else raw
  | raw@(.app h _) =>
    if !ctx.info.ties.isEmpty && Equation.callable ctx.sig h && Tie.term raw then
      let value := Tie.normal ctx.sig ctx.info.ties (ctx.info.ties.length + 8) raw
      if Equation.ctorOnly ctx.sig value then ctx.retain raw value else raw
    else raw
  | p => p

/-- The variable a premise places in a pattern, written bare or between
    the two `\top` operands the compiler adds. -/
def memberOf? : Pat → Option (Var × Pat)
  | .cmp .mem _ _ (.var x) g => some (x, g)
  | .bin .conj _ (.top _) (.bin .conj _ (.cmp .mem _ _ (.var x) g) (.top _)) => some (x, g)
  | _ => none

def emptySide : Pat → Bool
  | .bot _ => true
  | .bin .conj _ (.bot _) _ => true
  | _ => false

/-- The equation leaves a call of `h` empty at every element the
    generator `c` of the sort `d` produces. -/
def emptyAt (ctx : Context) (h : Head) (d : KSort) (c : Head) (e : Equation) : Bool :=
  e.head == h && emptySide e.rhs &&
    match e.args, e.premise.bind memberOf? with
    | [.var x], some (y, .app g []) =>
      x == y && !x.isSet && x.ty == d && g == c && ctx.sig.profile? c == some ([], d)
    | [.var x], some (y, .app g [.var z]) =>
      x == y && !x.isSet && x.ty == d && g == c && z != x && !z.isSet &&
        ctx.sig.profile? c == some ([z.ty], d)
    | _, _ => false

def generatorList (ctx : Context) (s : KSort) :=
  (ctx.sig.declarations.filter fun d => Presentation.generator d && d.result == s).map
    fun d => Head.mk d.name []

def generatedCover (ctx : Context) (s : KSort) :=
  selected ctx.readings Point.constructorMeaning == some "constructors-unless-equated" &&
  selected ctx.readings Point.finiteTerms == some "generated" &&
  Presentation.active ctx.sig && Presentation.covered ctx.sig s &&
  ctx.sig.declarations.all fun d => !Presentation.generator d ||
    (d.params.isEmpty && ctx.sig.profile? ⟨d.name,[]⟩ == some (d.args,d.result))

def coversAt (ctx : Context) (s : KSort) :=
  if ctx.generatedCover s then (s,ctx.generatorList s) :: ctx.info.covers else ctx.info.covers

/-- A call whose equations leave it empty at every generator of a sort
    with a written cover is empty at every argument of that sort. -/
def emptyCall (ctx : Context) : Pat → Pat
  | raw@(.app h [a]) =>
    match ctx.sig.profile? h, ctx.info.equations[h.name]? with
    | some ([d], out), some eqns =>
      if ctx.sig.result? a == some d && a.every (P1.nodeOK ctx.sig []) &&
          (ctx.coversAt d).any (fun cover => cover.1 == d &&
            cover.2.all fun c => eqns.any (ctx.emptyAt h d c)) then ctx.retain raw (.bot out)
      else raw
    | _, _ => raw
  | p => p

/-- The closed pattern a premise places a variable in, or in the variable. -/
def placed? : Pat → Option Pat
  | .cmp .mem _ _ (.var _) g => some g
  | .cmp .mem _ _ g (.var _) => some g
  | .bin .conj _ (.top _) (.bin .conj _ (.cmp .mem _ _ (.var _) g) (.top _)) => some g
  | .bin .conj _ (.top _) (.bin .conj _ (.cmp .mem _ _ g (.var _)) (.top _)) => some g
  | _ => none

/-- The calls at the closed argument `c` the premises of the indexed
    equations name. -/
def namedCalls (ctx : Context) (c : Pat) : List Pat :=
  if c.closed then
    ctx.info.equations.toList.flatMap fun entry => entry.2.filterMap fun e =>
      match e.args, e.premise.bind placed? with
      | [.var _], some g => if g == c then some (.app e.head [c]) else none
      | _, _ => none
  else []

/-- One or two indexed equations give `q` from a named call that has an
    element. -/
def valueOf (ctx : Context) (c q : Pat) : Bool :=
  (ctx.namedCalls c).any fun p =>
    ctx.inhabited p && p.every (P1.nodeOK ctx.sig []) &&
      (ctx.stepsTo p q || (ctx.namedCalls c).any fun r => ctx.stepsTo p r && ctx.stepsTo r q)

/-- A term has a value only where each term under its applications has
    one. -/
def ownDefined (ctx : Context) : Pat → Pat
  | raw@(.bin .conj _ p (.test .ceil _ _ q)) => if standsIn q p then ctx.retain raw p else raw
  | p => p

/-- The value of a call with an element has that element. -/
def definedValue (ctx : Context) : Pat → Pat
  | raw@(.test .ceil _ s (.app h [c])) =>
    if ctx.valueOf c (.app h [c]) then ctx.retain raw (.top s) else raw
  | p => p

/-- An equivalence of one side with itself is the whole sort, and with
    the empty set it is the complement of the other side. A universal
    test of the whole sort holds, and one of a complement of a side with
    an element fails. -/
def topSingleton (ctx : Context) (a : KSort) (p q : Pat) : Bool :=
  p == .top a && ctx.singleton q &&
    (ctx.sig.boolSort a || Builtin.domainName? ctx.sig a == some "STRING.String")

def logicRoot (ctx : Context) : Pat → Pat
  | raw@(.cmp .eq a s p q) =>
    if ctx.topSingleton a p q || ctx.topSingleton a q p then ctx.retain raw (.bot s) else raw
  | raw@(.un .neg s p) =>
    if let some t := Plain.boolFlip? ctx.sig.boolSort s p then ctx.retain raw (.dv s t) else raw
  | raw@(.bin .conj _ p q) =>
    if Plain.absorbs .disj p q then ctx.retain raw p
    else if Plain.absorbs .disj q p then ctx.retain raw q else raw
  | raw@(.bin .disj _ p q) =>
    if Plain.absorbs .conj p q then ctx.retain raw p
    else if Plain.absorbs .conj q p then ctx.retain raw q else raw
  | raw@(.bin .iff s p q) =>
    if p == q then ctx.retain raw (.top s)
    else if isBot p then ctx.retain raw (.un .neg s q)
    else if isBot q then ctx.retain raw (.un .neg s p)
    else if p == .top s then ctx.retain raw q
    else if q == .top s then ctx.retain raw p
    else raw
  | raw@(.test .floor a s (.top t)) => if t == a then ctx.retain raw (.top s) else raw
  | raw@(.test .floor a s (.un .neg t p)) =>
    if t == a && ctx.inhabited p then ctx.retain raw (.bot s) else raw
  | raw@(.bind .all s _ (.top t)) => if t == s then ctx.retain raw (.top s) else raw
  | p => p

def elementVar : Pat → Bool
  | .var x => !x.isSet
  | _ => false

/-- Two applications of one injective total head share an element exactly
    where their arguments share one. Only a variable argument is read this
    way, since it is then given its value. -/
def meetArgument (ctx : Context) : Pat → Pat
  | raw@(.test .ceil _ s (.bin .conj _ (.app h [p]) (.app g [q]))) =>
    match (if h == g && (elementVar p || elementVar q) && ctx.injective h && ctx.total h then
        ctx.sig.result? p else none) with
    | some u => ctx.retain raw (.test .ceil u s (.bin .conj u p q))
    | none => raw
  | p => p

/-- An application of a total head has a value exactly where its argument
    has one. -/
def definedArgument (ctx : Context) : Pat → Pat
  | raw@(.test .ceil _ s (.app h [p])) =>
    match (if ctx.total h then ctx.sig.result? p else none) with
    | some u => ctx.retain raw (.test .ceil u s p)
    | none => raw
  | p => p

/-- A negative equality about all arguments also excludes each
    singleton instance. This requires no functionality of the head. -/
def excludedValue (ctx : Context) : Pat → Pat
  | raw@(.cmp .eq a s (.var x) (.app h [p])) =>
    if !x.isSet && x.ty == a && ctx.singleton p &&
        ctx.sig.axioms.any (fun f => match f.body with
          | .un .neg _ (.cmp .eq _ _ (.var u) (.app _ [.var y])) =>
            !u.isSet && !y.isSet && u != y && u.ty == a && ctx.lawTyped y.ty p &&
            ctx.statedAt a (.un .neg a (.cmp .eq a a (.var u) (.app h [.var y])))
          | _ => false) then ctx.retain raw (.bot s) else raw
  | p => p

/-- A closed membership conjunct is unconditional if the premise has a
    witness. Two singleton operands then have the same value. -/
def memberFact (ctx : Context) (p : Pat) (s : KSort) (f : Formula) : Option Pat :=
  match f.body with
  | .bin .imp _ (.cmp .mem _ _ (.var x) a)
      (.bin .conj _ l (.cmp .mem _ _ t q)) =>
    if t == p && !x.isSet && x.ty == s && a.closed && q.closed &&
        ctx.lawTyped s a && ctx.inhabited a && ctx.lawTyped s q && ctx.singleton q &&
        before q p == .lt &&
        ctx.statedAt s (.bin .imp s (.cmp .mem s s (.var x) a)
          (.bin .conj s (l.instantiate fun _ => s) (.cmp .mem s s p q))) then some q else none
  | _ => none

def closedMember (ctx : Context) : Pat → Pat
  | p@(.app h (_::_)) =>
    if ctx.isFunction h && p.closed && ctx.singleton p then
      match ctx.sig.result? p with
      | some s =>
        match ctx.sig.axioms.findSome? (ctx.memberFact p s) with
        | some q => ctx.retain p q
        | none => p
      | none => p
    else p
  | p => p

/-- A hook application equated to a call can supply that call's value.
    Require an actual evaluation to a literal before going backwards. -/
def hookValue (ctx : Context) : Pat → Pat
  | p@(.app h [a@(.dv ..)]) =>
    if ctx.marked h "function" && ctx.info.plain.size ≤ 64 then
      let calls := ctx.info.equations.toList.flatMap fun (_,es) =>
        es.map fun e => Pat.app e.head [a]
      match calls.find? (fun c => ctx.stepsTo c p &&
          match ctx.simplify c with | .dv .. => true | _ => false) with
      | some c => ctx.retain p (ctx.simplify c)
      | none => p
    else p
  | p => p

def atMostTwo (ctx : Context) (s : KSort) :=
  ctx.sig.axioms.any fun f => match f.body with
    | .bind .all _ x (.bind .all _ y (.bind .all _ z _)) =>
      let pair := fun i j => Pat.cmp .eq s s (.var i) (.var j)
      let bound := fun mid => Pat.bind .all s x (.bind .all s y (.bind .all s z
        (.bin .disj s (pair x y) (.bin .disj s mid (pair x z)))))
      x.ty == s && y.ty == s && z.ty == s && !x.isSet && !y.isSet && !z.isSet &&
      x != y && x != z && y != z &&
      (ctx.statedAt s (bound (pair y z)) || ctx.statedAt s (bound (pair z y)))
    | _ => false

def atMostOneSort (ctx : Context) (s : KSort) :=
  ctx.sig.axioms.any fun f => match f.body with
    | .bind .all _ x (.bind .all _ y (.cmp .eq ..)) =>
      x.ty == s && y.ty == s && !x.isSet && !y.isSet && x != y &&
        ctx.statedAt s (.bind .all s x (.bind .all s y (.cmp .eq s s (.var x) (.var y))))
    | _ => false

def throughBound (ctx : Context) (s : KSort) (p q : Pat) (d : SymbolDecl) :=
  let h := Head.mk d.name (if d.params.isEmpty then [] else [s])
  let t := d.result
  ctx.sig.profile? h == some ([s],t) && ctx.injective h &&
    h.sorts.all (ctx.sig.sortOK []) && ctx.atMostOneSort t &&
    ctx.inhabited (.app h [p]) && ctx.inhabited (.app h [q]) &&
    ctx.lawTyped t (.app h [p]) && ctx.lawTyped t (.app h [q])

def coincide (ctx : Context) (s : KSort) (p q : Pat) :=
  (ctx.atMostTwo s && ctx.nullary.any fun (a,_) =>
    ctx.apart p a && ctx.apart a q && ctx.lawTyped s a && ctx.inhabited a) ||
  ctx.sig.declarations.any (ctx.throughBound s p q)

def quantified (sig : Signature) := sig.sentences.any fun
  | .ax ⟨_,.bind .all ..,_⟩ => true | _ => false

def boundedConstant (ctx : Context) : Pat → Pat
  | p@(.app _ []) =>
    if quantified ctx.sig && ctx.singleton p then
      match ctx.sig.result? p with
      | some s =>
        match ctx.nullary.find? (fun (q,t) => t == s && before q p == .lt &&
          !ctx.apart p q && ctx.singleton q && ctx.lawTyped s q && ctx.coincide s p q) with
        | some (q,_) => ctx.retain p q
        | none => p
      | none => p
    else p
  | p => p

/-- A written sentence equating each element of the sort to one closed
    pattern. -/
def collapseSeed (ctx : Context) (s : KSort) : Bool :=
  ctx.sig.axioms.any fun f => match f.body with
    | .cmp .eq _ _ (.var x) c =>
      x.ty == s && !x.isSet && c.closed && ctx.lawTyped s c &&
        ctx.statedAt s (.cmp .eq s s (.var x) c)
    | _ => false

/-- A written sentence equating two element variables of the sort. -/
def equalSeed (ctx : Context) (s : KSort) : Bool :=
  ctx.sig.axioms.any fun f => match f.body with
    | .cmp .eq _ _ (.var x) (.var y) =>
      x != y && x.ty == s && y.ty == s && !x.isSet && !y.isSet &&
        ctx.statedAt s (.cmp .eq s s (.var x) (.var y))
    | _ => false

/-- A written sentence that is one application with at most one value:
    it holds only where that value is the whole carrier. -/
def wholeCall (ctx : Context) (s : KSort) : Bool :=
  ctx.sig.axioms.any fun f => match f.body with
    | p@(.app _ ps) =>
      (simpleVars? ps).isSome && ctx.lawTyped s p && ctx.atMostOne p && ctx.statedAt s p
    | _ => false

/-- The unary heads from the sort, an injection along a written edge
    included, each with its result sort. -/
def unaryFrom (ctx : Context) (s : KSort) : List (Head × KSort) :=
  (ctx.sig.declarations.filterMap fun d =>
    if d.params.isEmpty && d.args == [s] then some (Head.mk d.name [], d.result) else none) ++
  (ctx.info.subsorts.filterMap fun e =>
    if e.1 == s then some ((injection e.1 e.2).head, e.2) else none)

/-- The carrier of the sort has at most one element: a sentence bounds
    it, or a one-to-one head with a value at each argument takes it into
    a sort that has at most one. -/
def oneSort (ctx : Context) : Nat → KSort → Bool
  | 0, _ => false
  | n + 1, s =>
    ctx.equalSeed s || ctx.collapseSeed s || ctx.info.oneSorts.contains s || ctx.atMostOneSort s ||
    (ctx.onlyValue? s).any ctx.singleton || ctx.wholeCall s ||
    (ctx.unaryFrom s).any fun (h,t) =>
      ctx.sig.profile? h == some ([s],t) && h.sorts.all (ctx.sig.sortOK []) &&
        ctx.lawTyped t (.app h [.var (holeVar s)]) &&
        ctx.injective h && ctx.total h && ctx.oneSort n t

def collapseFuel : Nat := 4

/-- Some application under the pattern has a value the host computes
    and no term the host can write for it. -/
def unwritten (ctx : Context) : Pat → Bool := Pat.fold fun p xs =>
  xs.any id || match p with
    | .app h ps => ctx.hostSingleton h ps
    | _ => false

/-- A term with exactly one value in a sort of at most one element is
    the element a constant of that sort names. Only a term over a value
    the host cannot write is named anew; a host call keeps its form. -/
def sortValue (ctx : Context) : Pat → Pat
  | p@(.app _ args) =>
    if ctx.info.collapsible then
      match ctx.sig.result? p with
      | some s =>
        if args.any ctx.unwritten && ctx.oneSort collapseFuel s && ctx.singleton p then
          match ctx.nullary.find? (fun (q,t) => t == s && (!args.isEmpty || before q p == .lt) &&
            !ctx.apart p q && !ctx.apart q p && ctx.singleton q && ctx.lawTyped s q) with
          | some (q,_) => ctx.retain p q
          | none => p
        else p
      | none => p
    else p
  | p => p

/-- The sorts the heads of a pattern are applied at. -/
def headSorts : Pat → List KSort := Pat.fold fun p xs =>
  match p with
  | .app h _ => h.sorts ++ xs.flatten
  | _ => xs.flatten

/-- Two instances of one written equality share one side, and their
    other sides are the two patterns. -/
def twins (ctx : Context) (l r : Pat) : Bool :=
  ctx.info.twinned && ctx.sig.axioms.any fun f =>
    match f.body with
    | .cmp .eq .. =>
      (headSorts l).any fun s => (headSorts r).any fun t =>
        match f.body.instantiate (fun _ => s), f.body.instantiate (fun _ => t) with
        | .cmp .eq a j x u, .cmp .eq c k y v =>
          ((x == y && u == l && v == r) || (u == v && x == l && y == r)) &&
            ctx.statedAt s (.cmp .eq a j x u) && ctx.statedAt t (.cmp .eq c k y v)
        | _, _ => false
    | _ => false

/-- Two patterns one written equality equates with one pattern are equal. -/
def twinEquality (ctx : Context) : Pat → Pat
  | raw@(.cmp .eq _ s l r) => if ctx.twins l r then ctx.retain raw (.top s) else raw
  | p => p

/-- The head's application over a value the host cannot write is the
    constant a sentence equates every application of the head with. -/
def fixedCall (ctx : Context) : Pat → Pat
  | p@(.app h [a]) =>
    if ctx.info.collapsible && ctx.unwritten a && ctx.inhabited a then
      match ctx.constantHead? h with
      | some (l,u) => if ctx.sig.result? a == some u then ctx.retain p l else p
      | none => p
    else p
  | p => p

def counterexample (ctx : Context) : Pat → Pat
  | raw@(.test .floor a s p) =>
    if ctx.nullary.any (fun (q,_) => ctx.lawTyped a q && ctx.inhabited q && ctx.apart p q)
    then ctx.retain raw (.bot s) else raw
  | p => p

/-- Accumulate identities in declaration order. A composition of known
    identities requires two lookups, independent of its expansion size. -/
def identityStep (ctx : Context) (s : KSort) (known : Std.HashSet Head) :
    Sentence → Std.HashSet Head
  | .aliasDecl _ (.app h _) _ =>
    if (ctx.info.equations[h.name]?).any fun es => es.any fun e =>
      e.head == h && e.premise.isNone && match e.args with
        | [.var x] => !x.isSet && x.ty == s &&
          (e.rhs == .var x || match e.rhs with
            | .app f [.app g [.var y]] => y == x && known.contains f && known.contains g
            | _ => false)
        | _ => false
    then known.insert h else known
  | _ => known

def contractIdentity (ctx : Context) : Pat → Pat
  | raw@(.app h [p]) =>
    if ctx.info.equations.contains h.name && ctx.sig.sentences.any (fun sent => match sent with
        | .aliasDecl d .. => d.name == h.name | _ => false) then
      match ctx.sig.result? p with
      | some s =>
        if (ctx.sig.sentences.foldl (ctx.identityStep s) {}).contains h && ctx.lawTyped s p
        then ctx.retain raw p else raw
      | none => raw
    else raw
  | p => p

/-- A nonempty result of a strict application certifies its argument.
    No particular element of that argument has to be named. -/
def liveArgument (ctx : Context) (p : Pat) :=
  ctx.info.equations.toList.any fun (_,es) => es.any fun e =>
    e.args == [p] && e.premise.isNone && ctx.inhabited e.rhs

def constantImage (ctx : Context) : Pat → Pat
  | raw@(.app h [p@(.app _ [])]) =>
    match ctx.info.equations[h.name]? with
    | some es =>
      match es.find? (fun e => e.head == h && e.rhs.closed && match e.args, e.premise with
        | [.var x], some (.top _) => !x.isSet && ctx.lawTyped x.ty p &&
          !ctx.singleton p && ctx.liveArgument p
        | _,_ => false) with
      | some e => ctx.retain raw e.rhs
      | none => raw
    | none => raw
  | p => p

def canonical (ctx : Context) (p : Pat) :=
  if ctx.info.overloads.isEmpty then ctx.commute (ctx.idempotent false (ctx.associate p)) else p

def normalizePass (ctx : Context) (check : Pat → Pat) (cap : Nat) : Pat → Pat :=
  Pat.bottomUp fun p =>
    let p := ctx.boundedConstant (ctx.excludedValue (ctx.closedMember (ctx.hookValue p)))
    let p := ctx.twinEquality (ctx.fixedCall (ctx.sortValue p))
    let p := ctx.outputSpelling (ctx.canonical (ctx.contractIdentity (ctx.counterexample p)))
    let p := ctx.projectGuard (ctx.fuse (ctx.simplifyRoot (ctx.emptyAll (ctx.logicRoot p))))
    let p := ctx.absorb (ctx.meetEmpty (ctx.meetValues (ctx.imageMeet p)))
    let p := ctx.constantWitness cap (ctx.ownValue (ctx.instantiateWitness cap p))
    let p := ctx.equationRoot check cap (ctx.narrowScope (ctx.openWitness cap p))
    let p := ctx.tieRoot (ctx.liftTest (ctx.dropArgument cap p))
    let p := ctx.ownDefined (ctx.definedValue (ctx.emptyCall (ctx.constantImage p)))
    ctx.definedArgument (ctx.meetArgument p)

/-- Interpret a `NormTag` witness tag locally inside one `Pat.bottomUp` pass with
    node `cap` and guard checker `check`. -/
def normalizePassTagged (ctx : Context) (check : Pat → Pat) (cap : Nat)
    (tag : NormTag) : Pat → Pat :=
  match tag with
  | .values =>
    Pat.bottomUp fun p =>
      let p := ctx.boundedConstant (ctx.excludedValue (ctx.closedMember (ctx.hookValue p)))
      ctx.twinEquality (ctx.fixedCall (ctx.sortValue p))
  | .simplifyRoot =>
    Pat.bottomUp fun p =>
      ctx.projectGuard (ctx.fuse (ctx.simplifyRoot (ctx.emptyAll (ctx.logicRoot p))))
  | .equationRoot =>
    Pat.bottomUp fun p =>
      ctx.equationRoot check cap (ctx.narrowScope (ctx.openWitness cap p))
  | .definedAndMeet =>
    Pat.bottomUp fun p =>
      ctx.definedArgument (ctx.meetArgument p)
  | .fullPass =>
    ctx.normalizePass check cap

/-- Premises can themselves call functions. Recursive descent is on a
    separate depth. At depth zero only builtin and logical rules fire. -/
def checkGuard (ctx : Context) (limits : Limits) (cap : Nat) : Nat → Pat → Pat
  | 0, p => ctx.simplify p
  | n + 1, p =>
    let pass := ctx.normalizePass (ctx.checkGuard limits cap n) cap
    (iterate pass cap limits.guardPasses p).term

def normalizeWith (ctx : Context) (limits : Limits) (p : Pat) : Reduction :=
  let cap := p.nodeCount + limits.extraNodes
  let check := ctx.checkGuard limits cap limits.guardDepth
  iterate (ctx.normalizePass check cap) cap limits.passes p

def stateCases? (ctx : Context) (s : KSort) (state : Pat) (conds : List Pat) (call : Pat) :
    Option (List (Pat × Pat) × Pat) :=
  let limits : Limits := {}
  let cap := state.nodeCount + limits.extraNodes
  ctx.stuckCases? (ctx.checkGuard limits cap limits.guardDepth) s conds call

/-- Plain unary calls on canonical literals are already normal in the
    absence of equations and overloads. These recur in each ground row. -/
def plainLiteral (ctx : Context) : Pat → Bool
  | .app h [p@(.dv ..)] =>
    ctx.info.equations.isEmpty && ctx.info.overloads.isEmpty &&
    (ctx.info.plain[h.name]?).any (fun d => !hookForm d.attrs &&
      !hasAttr d.attrs "function" && !bare d.attrs "sortInjection") &&
    ctx.outputSpelling p == p
  | _ => false

mutual
  /-- A successful match is uniform on all elements of the source. Injectivity
      justifies decomposition, and a replacement for an element must be singleton. -/
  def bindTree (ctx : Context) (env : Bindings) : Pat → Pat → Option Bindings
    | .var x, value => do
      guard (!x.isSet && ctx.singleton value)
      match env.lookup x with
      | some old => if old == value then return env else none
      | none => return (x,value) :: env
    | .app h xs, .app g ys => do
      guard (h == g)
      if xs == ys then return env
      guard (ctx.injective h)
      ctx.bindArgs env xs ys
    | .bin .conj _ p q, value => do
      let mid ← ctx.bindTree env p value
      ctx.bindTree mid q value
    | .top _, _ => some env
    | p, q => if p == q then some env else none

  def bindArgs (ctx : Context) (env : Bindings) : List Pat → List Pat → Option Bindings
    | [], [] => some env
    | p :: ps, q :: qs => do
      let env' ← ctx.bindTree env p q
      ctx.bindArgs env' ps qs
    | _, _ => none
end

open Builtin.Collections.Meet (Goal Solution)

def sortRef (ctx : Context) (s : KSort) (name : String) : Option Head :=
  (Builtin.Collections.attributes? ctx.sig s).bind fun attrs =>
    Builtin.Collections.reference? attrs name

/-- Ask the host for the meet of a collection pattern with a closed
    collection. The first call shows that the unit operand leaves the closed
    side alone. Both replies must have exactly the expected form. -/
def meet? (ctx : Context) (s : KSort) (p q : Pat) : Option (List Solution) := do
  let unit ← ctx.sortRef s "unit"
  let concat ← ctx.sortRef s "concat"
  let probe ← Builtin.call? ctx.sig concat [.app unit [], q]
  let query ← Builtin.call? ctx.sig concat [.app unit [], .bin .conj s p q]
  match ctx.host ctx.sig ctx.readings probe, ctx.host ctx.sig ctx.readings query with
  | .singleton same, .value answer =>
    if same = q then Builtin.Collections.Meet.decode s q answer else none
  | _, _ => none

def goalOK (ctx : Context) (g : Goal) : Bool :=
  ctx.sig.result? g.2.1 == some g.1 && g.2.1.every (P1.nodeOK ctx.sig []) &&
    ctx.sig.result? g.2.2 == some g.1 && g.2.2.every (P1.nodeOK ctx.sig []) && g.2.2.closed

def argGoals : List KSort → List Pat → List Pat → Option (List Goal)
  | [], [], [] => some []
  | t :: ts, p :: ps, q :: qs => (argGoals ts ps qs).map fun rest => (t, p, q) :: rest
  | _, _, _ => none

def gather {α : Type} (f : α → Option (List Bindings)) : List α → Option (List Bindings)
  | [] => some []
  | x :: xs => do
    let here ← f x
    let rest ← gather f xs
    return here ++ rest

/-- One goal, with the remaining ones left to the continuation. -/
def solveStep (ctx : Context) (recur : Bindings → List Goal → Option (List Bindings))
    (env : Bindings) (s : KSort) (p q : Pat) (rest : List Goal) : Option (List Bindings) :=
  match ctx.bindTree env p q with
  | some out => recur out rest
  | none =>
    match p, q with
    | .var x, _ =>
      match env.lookup x with
      | some old => recur env ((s, old, q) :: rest)
      | none => none
    | .bin .conj _ a b, _ => recur env ((s, a, q) :: (s, b, q) :: rest)
    | .app h ps, .app g qs =>
      if h == g && ctx.injective h then
        match ctx.sig.profile? h with
        | some (ts, _) =>
          match argGoals ts ps qs with
          | some goals => recur env (goals ++ rest)
          | none => none
        | none => none
      else
        match ctx.meet? s p q with
        | some sols =>
          if sols.all (fun σ => σ.all ctx.goalOK) then
            gather (fun σ => recur env (σ ++ rest)) sols
          else none
        | none => if ctx.apart p q then some [] else none
    | _, _ => if ctx.apart p q then some [] else none

/-- Every binding under which each goal can hold appears in the answer.
    No answer leaves the question open, and an empty one excludes a match. -/
def solve (ctx : Context) : Nat → Bindings → List Goal → Option (List Bindings)
  | _, env, [] => some [env]
  | 0, _, _ :: _ => none
  | fuel + 1, env, g :: rest => ctx.solveStep (ctx.solve fuel) env g.1 g.2.1 g.2.2 rest


def preview (ctx : Context) (pattern value : Pat) : Pat :=
  match pattern, value with
  | .app h [.app k [_,_],_], .app g [x,y] =>
    if h == k && h == g && (ctx.info.plain[h.name]?).bind (Builtin.hookName? ·.attrs) == some "LIST.concat" then
      match y with
      | .app j [z,rest] => if j == h then .app h [.app h [x,z],rest] else value
      | _ => match (ctx.sig.result? value).bind (Builtin.Collections.roles? ctx.sig .list) with
        | some r => .app h [value, .app r.unit []]
        | none => value
    else value
  | .app h [_,_], .app g [_] =>
    if (ctx.info.plain[h.name]?).bind (Builtin.hookName? ·.attrs) == some "LIST.concat" &&
       (ctx.info.plain[g.name]?).bind (Builtin.hookName? ·.attrs) == some "LIST.element" then
      match (ctx.sig.result? value).bind (Builtin.Collections.roles? ctx.sig .list) with
      | some r => .app h [value, .app r.unit []]
      | none => value
    else value
  | .app ⟨"inj",[b,c]⟩ [_], .app ⟨"inj",[a,_]⟩ [v] =>
    if a != b && ctx.info.direct.contains (a,b) then
      .app (injection b c).head [.app (injection a b).head [v]]
    else value
  | _,_ => value

mutual
  def guess (ctx : Context) (env : Bindings) : Pat → Pat → Option Bindings
    | .var x, v =>
      match env.lookup x with
      | some old => if old == v then some env else none
      | none => some ((x,v) :: env)
    | p@(.app h xs), v => do
      let .app g ys := ctx.preview p v | none
      guard (h == g)
      ctx.guessArgs env xs ys
    | .bin .conj _ a b, v => do ctx.guess (← ctx.guess env a v) b v
    | p, q => if p == q then some env else none
  termination_by structural p => p
  def guessArgs (ctx : Context) (env : Bindings) : List Pat → List Pat → Option Bindings
    | [], [] => some env
    | p :: ps, v :: vs => do ctx.guessArgs (← ctx.guess env p v) ps vs
    | _, _ => none
  termination_by structural ps => ps
end

def guessPremise (ctx : Context) (env : Bindings) : Pat → Option Bindings
  | .bin .conj _ p q => do ctx.guessPremise (← ctx.guessPremise env p) q
  | .cmp .mem _ _ (.var x) p => do ctx.guess env p (← env.lookup x)
  | _ => some env

/-- A parent passes the checked argument values down to its premise and
    right side. A hit reuses exactly the same closed singleton. -/
def readyValue (ctx : Context) (p : Pat) : Bool :=
  p.closed && ctx.singleton p && p.every (P1.nodeOK ctx.sig [])

def storedChild (ctx : Context) (v : Pat) : Pat → Bool
  | .app h ps => ps.contains v && (Builtin.call? ctx.sig h ps).isNone
  | _ => false

def checkedValue (ctx : Context) (known : List Pat) (p : Pat) : Bool :=
  known.contains p || known.any (ctx.storedChild p) ||
    match p with
    | .app h ps =>
      if ctx.functional h && P1.nodeOK ctx.sig [] p && (Builtin.call? ctx.sig h ps).isNone
      then ps.all (fun q => ctx.checkedValue known q)
      else ctx.readyValue p
    | _ => ctx.readyValue p

def groundAll (check : Pat → Pat) : Pat → Bool
  | .bin .conj _ p q => isTop (check p) && groundAll check q
  | p => isTop (check p)

def groundPremise (check : Pat → Pat) (cache : List SizeTree) (cap : Nat) (env : Bindings) : Option Pat → Bool
  | none => true
  | some p =>
    let q := p.subst KSort.var (fun x => env.lookup x)
    fitsTemplate cache cap env p && (p.freeVars.all fun x => (env.lookup x).isSome) && groundAll check q

structure GroundFrame where
  values : List Pat := []
  sizes : List SizeTree := []

def expose (ctx : Context) (prior : GroundFrame) : Pat → GroundFrame
  | p@(.app h ps) =>
    if prior.values.contains p && (Builtin.call? ctx.sig h ps).isNone then
      let cs := (prior.sizes.find? (·.term == p)).map SizeTree.children
      ⟨ps ++ prior.values, cs.getD [] ++ prior.sizes⟩
    else prior
  | _ => prior

/-- Follow only the destructuring paths in the matched pattern. A variable
    can stand for an arbitrarily large tail and ends the walk. -/
def unpack (ctx : Context) (prior : GroundFrame) : List Pat → List Pat → GroundFrame
  | .app _ pats :: rest, p@(.app _ ps) :: args =>
    let deeper := ctx.unpack (ctx.expose prior p) pats ps
    ctx.unpack deeper rest args
  | _ :: rest, _ :: args => ctx.unpack prior rest args
  | _, _ => prior
termination_by pats => sizeOf pats

def GroundFrame.bind (prior : GroundFrame) (values : List Pat) (cap : Nat) : GroundFrame :=
  ⟨values, values.filterMap fun p => match p with
    | .app .. => (SizeTree.measure prior.sizes p cap).map Subtype.val
    | _ => none⟩

def groundCall (ctx : Context) (known : GroundFrame) (check : GroundFrame → Pat → Pat) (cap : Nat)
    (h : Head) (args : List Pat) (eqn : Equation) : Option (GroundFrame × Pat) := do
  guard (h == eqn.head)
  let initial ← ctx.guessArgs [] eqn.args args
  guard (ctx.directed h eqn)
  let env ← eqn.premise.elim (some initial) (ctx.guessPremise initial)
  let inst := fun p : Pat => p.subst KSort.var (fun x => env.lookup x)
  guard (inst (.app eqn.head eqn.args) == .app h args)
  let opened := ctx.unpack known eqn.args args
  guard (env.all fun b => !b.1.isSet && ctx.sig.result? b.2 == some b.1.ty &&
    ctx.checkedValue opened.values b.2)
  let done := opened.bind (env.map Prod.snd) cap
  -- An owise premise can repeat a large argument in every alternative.
  -- Bound this expansion separately from the right side.
  guard (groundPremise (check done) done.sizes (cap * 8) env eqn.premise)
  let rhs := inst eqn.rhs
  guard (fitsTemplate done.sizes cap env eqn.rhs &&
    eqn.rhs.freeVars.all fun x => (env.lookup x).isSome)
  return (done,rhs)

/-- Prefer the certified hook result. A host can return a symbolic
    condition which itself has a simpler logical form. -/
def groundHost (ctx : Context) (p : Pat) : Pat :=
  let q := ctx.fuse (ctx.simplifyRoot p)
  if q matches .bin .. then ctx.simplify q else q

def groundRoot (ctx : Context) (known : GroundFrame) (recur : GroundFrame → Pat → Pat) (cap : Nat) : Pat → Pat
  | raw@(.app h args) =>
    let out := ctx.groundHost raw
    if out != raw then out else
      match ctx.info.equations[h.name]? with
      | some eqns =>
        match Equation.uniqueMatch Prod.snd Equation.rank eqns
            (ctx.groundCall known recur cap h args) with
        | .Unique (done,rhs) => recur done rhs
        | _ => raw
      | none => raw
  | raw@(.cmp .mem a s p q) =>
    if p == q && (known.values.contains p || ctx.inhabited p) then .top s
    else if (ctx.sortRef a "unit").isSome && (q matches .app ..) && ctx.hostEmpty q p then .bot s
    else ctx.simplifyRoot raw
  | p => ctx.simplifyRoot p

def descend (f : Pat → Pat) : Pat → Pat
  | .app h ps => .app h (ps.map f)
  | .bind b s x a => .bind b s x (f a)
  | .un o s a => .un o s (f a)
  | .bin o s a b =>
    let x := f a
    let skip := (o == .conj && isBot x) || (o == .disj && isTop x)
    .bin o s x (if skip then b else f b)
  | .test o t s a => .test o t s (f a)
  | .cmp o t s a b => .cmp o t s (f a) (f b)
  | a => a

def castView (ctx : Context) (p q : Pat) : Pat :=
  let targets := castTargets p
  if targets.isEmpty then q else q.bottomUp (ctx.through targets)

def memberships (ctx : Context) : Pat → List Builtin.Collections.Meet.Goal
  | .bin .conj _ a b => ctx.memberships a ++ ctx.memberships b
  | .cmp .mem s _ q p => [(s,p,ctx.castView p q)]
  | _ => []

/-- A counterexample must in particular satisfy those argument
    memberships which bind names appearing in the guard. -/
def relevant (ctx : Context) (cond rest : Pat) :=
  let wanted := cond.freeVars
  (ctx.memberships rest).filter fun g => g.2.1.freeVars.any wanted.contains

def excluded (ctx : Context) (check : List Pat → Pat → Pat) (cap : Nat) (cond rest : Pat) : Bool :=
  if cond.closed then false else
  let goals := ctx.relevant cond rest
  !goals.isEmpty && goals.all ctx.goalOK &&
    (ctx.solve 512 [] goals).any fun outs => outs.all fun env =>
      let c := cond.subst KSort.var (fun x => env.lookup x)
      c.fits cap && c.closed && isBot (check (cond.freeVars.filterMap (fun x => env.lookup x)) c)

def denyCase (ctx : Context) (check : List Pat → Pat → Pat) (cap : Nat) : Pat → Option KSort
  | .bin .conj s a b => if ctx.excluded check cap a b then some s else none
  | _ => none

/-- The outcome of trying a conditional at its condition. A residual
    conditional keeps the condition as evaluated and both branches as written. -/
inductive BranchAttempt where
  | ordinary
  | selected (q : Pat)
  | residual (q : Pat)
  deriving Inhabited, Repr, BEq

/-- Try the condition before expanding either branch. The host must
    still establish the discarded branch's inhabitation. -/
def chooseBranch (ctx : Context) (f : Pat → Pat) : Pat → BranchAttempt
  | .app h [a,b,c] =>
    if (ctx.info.plain[h.name]?).bind (Builtin.hookName? ·.attrs) == some "KEQUAL.ite" then
      let tested := Pat.app h [f a,b,c]
      let q := ctx.simplifyRoot tested
      if q == tested then .residual tested else .selected q
    else .ordinary
  | _ => .ordinary

def spineHead (ctx : Context) : Pat → Option Head
  | .app h [_,_] =>
    match (ctx.info.plain[h.name]?).bind (Builtin.hookName? ·.attrs) with
    | some "LIST.concat" | some "MAP.concat" | some "SET.concat" => some h
    | _ => none
  | _ => none

abbrev GroundFn := Option Head → GroundFrame → Pat → Pat

/-- A residual conditional goes to its root step with the condition
    already evaluated. Neither branch is evaluated before one is selected. -/
def groundBranch (ctx : Context) (cap : Nat) (recur : GroundFn) (deferRoot : Bool)
    (parent : Option Head) (done : GroundFrame) (p : Pat) : BranchAttempt → Pat
  | .selected q => recur none done q
  | .residual q => if deferRoot then q else ctx.groundRoot done (recur none) cap q
  | .ordinary =>
    let spine := ctx.spineHead p
    let q := descend (recur spine done) p
    if deferRoot || (spine.isSome && spine == parent) then q
    else ctx.groundRoot done (recur none) cap q

def groundStep (ctx : Context) (cap : Nat) (recur : GroundFn) (deferRoot : Bool)
    (parent : Option Head) (done : GroundFrame) (p : Pat) : Pat :=
  if done.values.contains p then p
  else match ctx.denyCase (fun vs => recur none {done with values := vs ++ done.values}) cap p with
  | some s => .bot s
  | none =>
    ctx.groundBranch cap recur deferRoot parent done p (ctx.chooseBranch (recur none done) p)

def groundEval (ctx : Context) (cap : Nat) : Nat → GroundFn
  | 0 => fun _ _ p => p
  | n + 1 => ctx.groundStep cap (ctx.groundEval cap n) false

/-- Resume bounded CBV reductions on the residual term. A single nullary
    entry can expand into an arbitrarily long computation. Keep stack depth
    bounded per pass and stop immediately at a fixed point. -/
def groundRounds (ctx : Context) (cap depth : Nat) : Nat → Pat → Pat
  | 0, p => p
  | n+1, p =>
    let q := ctx.groundEval cap depth none {} p
    if q == p then p else ctx.groundRounds cap depth n q

def groundRoundsChecked (ctx : Context) (cap depth : Nat) : Nat → Pat → Option Pat
  | 0, _ => none
  | n+1, p =>
    let q := ctx.groundEval cap depth none {} p
    if q == p then some p else ctx.groundRoundsChecked cap depth n q

abbrev GroundRecur := GroundFrame → Pat → GroundM Pat

def groundAllM (check : Pat → GroundM Pat) : Pat → GroundM Bool
  | .bin .conj _ p q => do
    if isTop (← probe (check p)) then groundAllM check q else return false
  | p => do return isTop (← probe (check p))

def groundPremiseM (check : Pat → GroundM Pat) (cache : List SizeTree) (cap : Nat) (env : Bindings) :
    Option Pat → GroundM Bool
  | none => pure true
  | some p => do
    chargeTerm cap p
    unless fitsTemplate cache cap env p do throw .output
    if p.freeVars.all fun x => (env.lookup x).isSome then
      groundAllM check (p.subst KSort.var (fun x => env.lookup x))
    else return false

def groundCallM (ctx : Context) (known : GroundFrame) (check : GroundRecur) (cap : Nat)
    (h : Head) (args : List Pat) (eqn : Equation) : GroundM (Option (GroundFrame × Pat)) := do
  if !(h == eqn.head) then return none
  let some initial := ctx.guessArgs [] eqn.args args | return none
  if !ctx.directed h eqn then return none
  let some env := eqn.premise.elim (some initial) (ctx.guessPremise initial) | return none
  let inst := fun p : Pat => p.subst KSort.var (fun x => env.lookup x)
  let lhs := Pat.app eqn.head eqn.args
  chargeTerm cap lhs
  let opened := ctx.unpack known eqn.args args
  let done := opened.bind (env.map Prod.snd) cap
  unless fitsTemplate done.sizes cap env lhs do throw .output
  if !(inst lhs == .app h args) then return none
  if !(env.all fun b => !b.1.isSet && ctx.sig.result? b.2 == some b.1.ty &&
      ctx.checkedValue opened.values b.2) then return none
  if !(← groundPremiseM (check done) done.sizes (cap * 8) env eqn.premise) then return none
  chargeTerm cap eqn.rhs
  unless fitsTemplate done.sizes cap env eqn.rhs do throw .output
  if eqn.rhs.freeVars.all fun x => (env.lookup x).isSome then
    return some (done, inst eqn.rhs)
  else return none

def groundRootM (ctx : Context) (known : GroundFrame) (recur : GroundRecur) (cap : Nat) :
    Pat → GroundM Pat
  | raw@(.app h args) => do
    let out := ctx.groundHost raw
    if out != raw then emitGround out else
    match ctx.info.equations[h.name]? with
    | none => return raw
    | some eqns =>
      match ← uniqueMatchM Prod.snd Equation.rank eqns
          (ctx.groundCallM known recur cap h args) with
      | .Unique (done, rhs) => recur done rhs
      | .NoMatch => return raw
      | .Conflict => throw .conflict
  | p => emitGround (ctx.groundRoot known (fun _ => id) cap p)

def descendM (f : Pat → GroundM Pat) :
    Pat → GroundM Pat
  | .app h ps => do
    let qs ← ps.mapM f
    spendOutput 1
    return .app h qs
  | .bind b s x a => do
    let q ← f a
    spendOutput 1
    return .bind b s x q
  | .un o s a => do
    let q ← f a
    spendOutput 1
    return .un o s q
  | .bin o s a b => do
    let x ← f a
    let skip := (o == .conj && isBot x) ||
                (o == .disj && isTop x)
    let y ← if skip then pure b else f b
    spendOutput 1
    return .bin o s x y
  | .test o t s a => do
    let q ← f a
    spendOutput 1
    return .test o t s q
  | .cmp o t s a b => do
    let x ← f a
    let y ← f b
    spendOutput 1
    return .cmp o t s x y
  | p => do
    spendOutput 1
    return p

def allExcludedM (check : List Pat → Pat → GroundM Pat) (cap : Nat) (cond : Pat) :
    List Bindings → GroundM Bool
  | [] => pure true
  | env :: rest => do
    spendWork 1
    let c ← instantiateChecked cap env cond
    if c.fits cap && c.closed then
      let q ← probe (check (cond.freeVars.filterMap (fun x => env.lookup x)) c)
      if isBot q then allExcludedM check cap cond rest else return false
    else return false

def excludedM (ctx : Context) (check : List Pat → Pat → GroundM Pat) (cap : Nat) (cond rest : Pat) :
    GroundM Bool :=
  if cond.closed then pure false else
  let goals := ctx.relevant cond rest
  if !goals.isEmpty && goals.all ctx.goalOK then
    match ctx.solve 512 [] goals with
    | some outs => allExcludedM check cap cond outs
    | none => pure false
  else pure false

def denyCaseM (ctx : Context) (check : List Pat → Pat → GroundM Pat) (cap : Nat) : Pat → GroundM (Option KSort)
  | .bin .conj s a b => do
    return if ← ctx.excludedM check cap a b then some s else none
  | _ => pure none

def chooseBranchM (ctx : Context) (f : Pat → GroundM Pat) : Pat → GroundM BranchAttempt
  | .app h [a,b,c] => do
    if (ctx.info.plain[h.name]?).bind (Builtin.hookName? ·.attrs) == some "KEQUAL.ite" then
      let tested := Pat.app h [← probe (f a),b,c]
      spendOutput 1
      let q := ctx.simplifyRoot tested
      if q == tested then return .residual tested
      spendOutput 1
      return .selected q
    else return .ordinary
  | _ => pure .ordinary

def groundBranchM (ctx : Context) (cap : Nat)
    (eval : Option Head → GroundFrame → Pat → GroundM Pat)
    (parent : Option Head) (done : GroundFrame) (p : Pat) : BranchAttempt → GroundM Pat
  | .selected q => eval none done q
  | .residual q => deferProbe q (ctx.groundRootM done (eval none) cap q)
  | .ordinary => do
    let spine := ctx.spineHead p
    let q ← descendM (eval spine done) p
    if spine.isSome && spine == parent then
      return q
    deferProbe q (ctx.groundRootM done (eval none) cap q)

def groundEvalM (ctx : Context) (cap : Nat) :
    Nat → Option Head → GroundFrame → Pat → GroundM Pat
  | 0, _, _, p => do
    spendWork 1
    modify fun a => { a with truncated := true }
    return p

  | n + 1, parent, done, p => do
    spendWork 1
    if done.values.contains p then return p
    deferProbe p do
      let denied ← ctx.denyCaseM
        (fun vs => ctx.groundEvalM cap n none {done with values := vs ++ done.values})
        cap p

      match denied with
      | some s =>
        spendOutput 1
        return .bot s
      | none =>
        let branch ← ctx.chooseBranchM
          (ctx.groundEvalM cap n none done) p
        ctx.groundBranchM cap (ctx.groundEvalM cap n) parent done p branch

def groundRoundsM (ctx : Context) (cap depth : Nat) :
    Nat → Pat → GroundM Pat
  | 0, _ => throw .rounds
  | n + 1, p => do
    modify fun a => { a with truncated := false }
    let q ← ctx.groundEvalM cap depth none {} p
    unless q.fits cap do
      throw .output
    if q == p then
      if (← get).truncated then
        throw .depth
      return p
    ctx.groundRoundsM cap depth n q

def groundChecked (ctx : Context) (p : Pat) : Option Pat :=
  let l := groundLimits p
  let initial : GroundAllowance :=
    { work := l.work, output := l.output }
  match (ctx.groundRoundsM l.cap l.depth l.rounds p).run initial with
  | .ok (q, _) => some q
  | .error _ => none

/-- How a ground normalization ended. Equations of one rank that give
    different results are kept apart from an allowance that ended. -/
inductive GroundOutcome where
  | stable (p : Pat)
  | conflict
  | exhausted (cut : GroundCut)
  deriving Inhabited, Repr

def groundOutcome (ctx : Context) (p : Pat) : GroundOutcome :=
  let l := groundLimits p
  let initial : GroundAllowance :=
    { work := l.work, output := l.output }
  match (ctx.groundRoundsM l.cap l.depth l.rounds p).run initial with
  | .ok (q, _) => .stable q
  | .error .conflict => .conflict
  | .error cut => .exhausted cut

/-- Checked normalization that reports `none` when an internal evaluation cut
    (ground round cap or non-stable step/node limit) prevented stability. -/
def normalizeChecked (ctx : Context) (p : Pat) : Option Pat :=
  if ctx.groundMode then
    if p.closed then ctx.groundChecked p else some p
  else if ctx.plainLiteral p then some p else
    let r := ctx.normalizeWith {} p
    if r.stop == .stable then some r.term else none

/-- Stepping and replay share one policy. Exhaustion leaves a pattern,
    never a negative conclusion about applicability. A reduction cut off
    before it is stable keeps the pattern as written. -/
def normalize (ctx : Context) (p : Pat) : Pat :=
  (ctx.normalizeChecked p).getD p

end Context
end KoreLean.Exec
