import KoreLean.Builtins.Collections.Spine
import KoreLean.Builtins.Collections.Operations
import KoreLean.Validity

/-! t476, t796. Read ground constructor values into a walk that records its
    free variables. The environment holds the *original* replacement terms.
    A lookup never runs the walk on a replacement. -/

namespace KoreLean.Builtin.Substitution

open Collections (item Named)

def valid (t : String) : Bool :=
  match t.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all fun d => d.isAlphanum || d == '_'

def domain : Domain := ⟨"KVAR.KVar", { t : String // valid t }, fun t v => t = v.val⟩

theorem spells {t : String} (ok : valid t = true) :
    Scalar.Spells domain t ⟨t,ok⟩ :=
  ⟨rfl,fun _ h => Subtype.ext (Eq.symm h)⟩

abbrev Key := KSort × String
abbrev Edges := List (KSort × KSort)

structure Entry where
  key : Key
  value : Pat
  free : List Key

inductive Answer where
  | term (p : Pat)
  | guarded (s : KSort) (p v : Pat)
  | capture
  | uncovered
  deriving DecidableEq

/-- An ill-sorted placement takes precedence over capture in a sibling. -/
def wrap (h : Head) (xs : List Answer) : Answer :=
  if xs.contains .uncovered then .uncovered
  else if xs.contains .capture then .capture
  else .term (.app h (xs.filterMap fun | .term p => some p | _ => none))

def place (edges : Edges) (s : KSort) (p : Pat) : Answer :=
  if s == item then .term p
  else match p with
  | .app ⟨"inj",[a,_]⟩ [q] =>
    if a == s then .term q
    else if (lower edges s).contains a then .term (.app (injection a s).head [q])
    else .uncovered
  | _ => .uncovered

structure Walk where
  free : List Key
  apply : List Entry → List Key → Answer

def occurrence (edges : Edges) (key : Key) (s : KSort) (original : Pat) : Walk :=
  ⟨[key],fun env bound =>
    if bound.contains key then .term original
    else match env.find? (·.key == key) with
    | none => .term original
    | some e =>
      match place edges s e.value with
      | .uncovered => .uncovered
      | result => if e.free.any bound.contains then .capture else result⟩

def constructor (h : Head) (children : List Walk) : Walk :=
  ⟨children.flatMap Walk.free,fun env bound =>
    wrap h (children.map fun a => a.apply env bound)⟩

/-- The binding occurrence stays. Only the final nonterminal gains a binder. -/
def binder (h : Head) (key : Key) (middle : List Walk) (body : Walk) : Walk :=
  ⟨middle.flatMap Walk.free ++ body.free.filter (· != key),fun env bound =>
    wrap h (.term (.dv key.1 key.2) ::
      (middle.map fun a => a.apply env bound) ++ [body.apply env (key :: bound)])⟩

def kvar (sig : Signature) (s : KSort) (t : String) : Bool :=
  domainName? sig s == some domain.hook && valid t

def canonical : Pat → Bool
  | .app ⟨"inj", [_,_]⟩ [.app ⟨"inj", [_,_]⟩ [_]] => false
  | _ => true

def oneValue (rs : Readings) (d : SymbolDecl) : Bool :=
  (bare d.attrs "functional" && rs.contains (Point.functional.key,"functional-axiom")) ||
    (constructorTerm d && rs.contains (Point.cardinality.key,"one-value"))

def walkNode (rs : Readings) (sig : Signature) (edges : Edges) (p : Pat)
    (ws : List (Option Walk)) : Option Walk := do
  let children ← ws.mapM id
  match p with
  | .dv s t =>
    if kvar sig s t then return occurrence edges (s,t) s p
    guard ((match domainName? sig s with
      | some "INT.Int" => (intToken? t).isSome
      | some "BOOL.Bool" => (Scalar.bool? t).isSome
      | some "STRING.String" => true
      | _ => false) : Bool)
    return ⟨[],fun _ _ => .term p⟩
  | .app h ps =>
    match h, ps with
    | ⟨"inj",[a,b]⟩,[q] =>
      guard (canonical p && a != b && (lower edges b).contains a && writtenCast sig a b &&
        sig.profile? h == some ([a],b))
      if let .dv s t := q then
        if s == a && kvar sig s t then return occurrence edges (s,t) b p
      return constructor h children
    | ⟨n,[]⟩,_ =>
      let d ← sig.symbols[n]?
      guard (bare d.attrs "constructor" && oneValue rs d && !lawForm d &&
        !hasAttr d.attrs "function" && !d.hooked && sig.declarations.contains d)
      if bare d.attrs "binder" then
        let .dv s t :: _ ← some ps | none
        guard (kvar sig s t)
        let body :: rest ← some children.tail.reverse | none
        return binder h (s,t) rest.reverse body
      return constructor h children
    | _,_ => none
  | _ => none

def walk? (rs : Readings) (sig : Signature) (edges : Edges) : Pat → Option Walk :=
  Pat.fold (walkNode rs sig edges)

def entry? (rs : Readings) (sig : Signature) (edges : Edges) (pair : Pat × Pat) : Option Entry := do
  let .app ⟨"inj",[s,b]⟩ [.dv a t] := pair.1 | none
  guard (s == a && b == item && kvar sig s t)
  let _ ← walk? rs sig edges pair.1
  let val ← walk? rs sig edges pair.2
  return ⟨(s,t),pair.2,val.free⟩

def variables (sig : Signature) : List KSort := sig.sentences.filterMap fun
  | .sortDecl d =>
    let s := KSort.app d.name []
    if domainName? sig s == some domain.hook then some s else none
  | _ => none

def apart (sig : Signature) (edges : Edges) : Pat → Bool
  | .app ⟨"inj",[a,b]⟩ [_] =>
    b == item && (variables sig).all fun s =>
      (lower edges s).all fun t => !(lower edges a).contains t
  | _ => false

def unused (sig : Signature) (edges : Edges) (s : KSort) : Pat → Pat → Bool
  | .app ⟨"inj",[a,b]⟩ [.dv u x], .app ⟨"inj",[d,e]⟩ [.dv t y] =>
    a == u && d == a && t == a && b == s && e == item && x != y &&
      kvar sig a x && kvar sig a y && a != s && a != item &&
      (lower edges s).contains a && (lower edges item).contains a &&
      writtenCast sig a s && writtenCast sig a item &&
      sig.profile? (injection a s).head == some ([a],s) &&
      sig.profile? (injection a item).head == some ([a],item)
  | _,_ => false

def one := "SUBSTITUTION.substOne"
def many := "SUBSTITUTION.substMany"

/-- The graph is over the standing terms of the arguments. The map case
    requires a single KVar sort and distinct keys before reading a map value. -/
inductive Graph (rs : Readings) (sig : Signature) (edges : Edges) (s : KSort) :
    String → List KSort → List Pat → Answer → Prop where
  | single {p v k w e} : walk? rs sig edges p = some w → entry? rs sig edges (k,v) = some e →
      Graph rs sig edges s one [s,item,item] [p,v,k] (w.apply [e] [])
  | unusedKey {p v k} : unused sig edges s p k = true → v.every canonical = true →
      Graph rs sig edges s one [s,item,item] [p,v,k] (.guarded s p v)
  | wrong {p v k} : apart sig edges k = true → (walk? rs sig edges k).isSome = true →
      Graph rs sig edges s one [s,item,item] [p,v,k] .uncovered
  | simultaneous {p m t w r rows es} : walk? rs sig edges p = some w →
      Collections.roles? sig .map t = some r →
      Collections.read .map r (fun _ => true) m = some rows →
      rows.mapM (entry? rs sig edges) = some es →
      (es.map Entry.key).Nodup → (es.map (·.key.1)).eraseDups.length ≤ 1 →
      Graph rs sig edges s many [s,t] [p,m] (w.apply es [])

def graph? (rs : Readings) (sig : Signature) (edges : Edges) (s : KSort) (key : String)
    (ts : List KSort) (ps : List Pat) :
    Option {a // Graph rs sig edges s key ts ps a} := do
  match hts : ts, hps : ps with
  | [a,b,d], [p,v,k] =>
    if eq : key = one ∧ [a,b,d] = [s,item,item] then
      if wrong : apart sig edges k = true ∧ (walk? rs sig edges k).isSome = true then
        return ⟨.uncovered,by rw [hts,hps,eq.1,eq.2]; exact .wrong wrong.1 wrong.2⟩
      if let some e := (entry? rs sig edges (k,v)).attach then
        let w ← (walk? rs sig edges p).attach
        return ⟨w.val.apply [e.val] [],by rw [hts,hps,eq.1,eq.2]; exact .single w.property e.property⟩
      if keep : unused sig edges s p k = true ∧ v.every canonical = true then
        return ⟨.guarded s p v,by rw [hts,hps,eq.1,eq.2]; exact .unusedKey keep.1 keep.2⟩
      else none
    else none
  | [a,t], [p,m] =>
    if eq : key = many ∧ a = s then
      let w ← (walk? rs sig edges p).attach
      let r ← (Collections.roles? sig .map t).attach
      let rows ← (Collections.read .map r.val (fun _ => true) m).attach
      let es ← (rows.val.mapM (entry? rs sig edges)).attach
      if good : (es.val.map Entry.key).Nodup ∧ (es.val.map (·.key.1)).eraseDups.length ≤ 1 then
        return ⟨w.val.apply es.val [],by
          rw [hts,hps,eq.1,eq.2]
          exact .simultaneous w.property r.property rows.property es.property good.1 good.2⟩
      else none
    else none
  | _,_ => none

def selected (choice : Choice) : Prop :=
  choice "substitution-variable-position" = "variable-last" ∧
  choice "binder-middle-variable-position" = "variable-last" ∧
  choice "substitution-uncovered-argument" = "uncovered-no-value"

def enabled (rs : Readings) : Prop :=
  ("substitution-variable-position","variable-last") ∈ rs ∧
  ("binder-middle-variable-position","variable-last") ∈ rs ∧
  ("substitution-uncovered-argument","uncovered-no-value") ∈ rs

instance (rs : Readings) : Decidable (enabled rs) := by unfold enabled; infer_instance

def edges (sig : Signature) := sig.axioms.flatMap subPairs

def ready (sig : Signature) (h : Head) (s : KSort) (ps : List Pat) : Bool :=
  h.sorts == [s] && uniqueInjection sig &&
    (edges sig).all (fun (a,b) => a.ground && b.ground) &&
    (sig.symbols[h.name]?).any (fun d => bare d.attrs "function") &&
    ps.all (·.every (P1.nodeOK sig []))

/-- A successful walk names its result. Capture determines only cardinality.
    An uncovered argument forbids a result even when another argument is
    partial, so it needs no existence premise for the tuple. -/
def Effect (M : Model) (ρ : Valuation M) (h : Head) (ps : List Pat) : Answer → Prop
  | .guarded s p v => ∃ k, ps = [p,v,k] ∧ Inhabits (M.denotes ρ k) ∧
      Included (M.denotes ρ p) (M.carrier s) ∧
      ∀ i j l, M.denotes ρ p i → M.denotes ρ v j → M.denotes ρ k l →
        ∀ z, M.rel h [i,j,l] z ↔ i = z
  | .uncovered => ∀ xs, M.denoteArgs KSort.var ρ ps xs → ∀ z, ¬ M.rel h xs z
  | a => ∃ xs, (∀ ys, M.denoteArgs KSort.var ρ ps ys ↔ ys = xs) ∧
    ∃ z, (∀ y, M.rel h xs y ↔ y = z) ∧
    ∀ p, a = .term p → ∀ y, M.denotes ρ p y ↔ y = z

def allowsUncovered (sig : Signature) (h : Head) : Bool :=
  (sig.symbols[h.name]?).all fun d => !bare d.attrs "total" && !bare d.attrs "functional"

structure Laws (sig : Signature) (choice : Choice) (M : Model) : Prop where
  tokens : Interprets domain sig M
  substitution : ∀ v, domainName? sig v = some domain.hook → selected choice →
    ∀ h ts s key, Named sig h ts s key → ∀ ps, ready sig h s ps = true →
    ps.map sig.result? = ts.map some →
    ∀ rs, ExtendsReadings choice rs → ∀ a, Graph rs sig (edges sig) s key ts ps a →
    (a = .uncovered → allowsUncovered sig h = true) → ∀ ρ, Effect M ρ h ps a

theorem Laws.absent {sig : Signature} {choice : Choice} {M : Model}
    (no : ∀ s, domainName? sig s ≠ some domain.hook) : Laws sig choice M :=
  ⟨fun s _ h => False.elim (no s h),fun s h => False.elim (no s h)⟩

def result (c : Call) : Answer → Result
  | .term p => .singleton p
  | .guarded s p v => .value (.bin .conj s p (.test .ceil item s v))
  | .capture => .singleton (.app c.op.head c.args)
  | .uncovered => .undefined

def host : Host := fun sig rs c =>
  if c.key == one || c.key == many then
    match (variables sig).head? with
    | some v =>
      if domainName? sig v = some domain.hook ∧ enabled rs ∧ ready sig c.op.head c.op.result c.args = true then
        match graph? rs sig (edges sig) c.op.result c.key c.op.args c.args with
        | some a =>
          if a.val == .uncovered && !allowsUncovered sig c.op.head then .unknown
          else result c a.val
        | none => .unknown
      else .unknown
    | none => .unknown
  else .unknown

def plugin : Plugin := ⟨fun sig choice M => HookIndex sig ∧ Laws sig choice M,host⟩

theorem app {c : Call} {M : Model} {ρ : Valuation M} {xs : List M.Val} {z : M.Val}
    (args : ∀ ys, M.denoteArgs KSort.var ρ c.args ys ↔ ys = xs)
    (rel : ∀ y, M.rel c.op.head xs y ↔ y = z) :
    ∀ y, M.denotes ρ (.app c.op.head c.args) y ↔ y = z := by
  intro y
  rw [Model.denotes,Model.denote,Head.subst_id]
  exact ⟨fun ⟨ys,den,r⟩ => (rel y).mp ((args ys).mp den ▸ r),
    fun e => ⟨xs,(args xs).mpr rfl,(rel y).mpr e⟩⟩

theorem plugin_sound : plugin.Sound := by
  intro sig rs choice ext M sorted spec h ps c ok ρ typed
  change HookIndex sig ∧ Laws sig choice M at spec
  have checked := CheckedCall.of_call spec.1 ok
  change CorrectResult M ρ c (host sig rs c)
  unfold host
  split
  · split
    next v _ =>
      split
      next active =>
        obtain ⟨dom,⟨first,mid,last⟩,good⟩ := active
        split
        next a _ =>
          split
          · exact True.intro
          next hok =>
            have hallow : a.val = .uncovered → allowsUncovered sig c.op.head = true := by
              intro hu
              simp only [hu, beq_self_eq_true, Bool.true_and, Bool.not_eq_true',
                Bool.not_eq_false] at hok
              exact hok
            have effect := spec.2.substitution v dom ⟨ext _ _ first,ext _ _ mid,ext _ _ last⟩
              _ _ _ _ checked.symbol _ good checked.profile rs ext _ a.property hallow ρ
            obtain ⟨a,_⟩ := a
            cases a with
            | uncovered =>
              rintro ⟨z,hz⟩
              rw [Model.denotes,Model.denote,Head.subst_id] at hz
              obtain ⟨xs,den,r⟩ := hz
              exact effect xs den z r
            | guarded s p v =>
              obtain ⟨k,args,⟨l,hl⟩,inside,keep⟩ := effect
              intro z
              rw [args,Model.denotes,Model.denote,Head.subst_id,Model.denotes,Model.denote,
                Model.binary,Model.denote]
              simp only [Model.testRegion,KSort.subst_id]
              constructor
              · rintro ⟨xs,den,rel⟩
                simp only [Model.denoteArgs] at den
                obtain ⟨i,_,rfl,hi,j,_,rfl,hj,m,_,rfl,hm,rfl⟩ := den
                obtain rfl := (keep i j m hi hj hm z).mp rel
                exact ⟨hi,inside i hi,j,hj⟩
              · rintro ⟨hz,_,j,hj⟩
                refine ⟨[z,j,l],?_,(keep z j l hz hj hl z).mpr rfl⟩
                simp only [Model.denoteArgs]
                exact ⟨_,_,rfl,hz,_,_,rfl,hj,_,_,rfl,hl,rfl⟩
            | capture =>
              obtain ⟨_,args,z,rel,_⟩ := effect
              exact ⟨fun _ => Iff.rfl,z,app args rel⟩
            | term p =>
              obtain ⟨_,args,z,rel,value⟩ := effect
              have whole := app (c := c) args rel
              exact ⟨fun y => (whole y).trans (value p rfl y).symm,z,whole⟩
        next => exact True.intro
      next => exact True.intro
    next => exact True.intro
  · exact True.intro

end KoreLean.Builtin.Substitution
