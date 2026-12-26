import KoreLean.Interpreter.Normalize.Values

namespace KoreLean.Exec.Context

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

def appChild (v : Pat) : Pat → Bool
  | .app _ ps => ps.contains v
  | _ => false

def checkedValueWith (ctx : Context) (reuseHooks : Bool) (known : List Pat) (p : Pat) : Bool :=
  known.contains p || known.any (ctx.storedChild p) ||
    if reuseHooks && known.any (appChild p) then ctx.singleton p
    else match p with
    | .app h ps =>
      if ctx.functional h && P1.nodeOK ctx.sig [] p then
        if (Builtin.call? ctx.sig h ps).isNone then
          ps.all (ctx.checkedValueWith reuseHooks known)
        else
          (reuseHooks && ps.any known.contains && ps.all (ctx.checkedValueWith reuseHooks known)) ||
            ctx.readyValue p
      else ctx.readyValue p
    | _ => ctx.readyValue p

def checkedValue (ctx : Context) (known : List Pat) (p : Pat) : Bool :=
  ctx.checkedValueWith false known p

def checkedGroundValue (ctx : Context) (known : List Pat) (p : Pat) : Bool :=
  ctx.checkedValueWith true known p

private theorem app_fold {α : Type} (f : Pat → List α → α) (ps : List Pat) :
    Pat.foldList f ps = ps.map (Pat.fold f) := by
  induction ps <;> simp_all [Pat.foldList]

theorem ready_of_children {ctx : Context} {h : Head} {ps : List Pat}
    (fn : ctx.functional h = true) (node : P1.nodeOK ctx.sig [] (.app h ps) = true)
    (children : ∀ p ∈ ps, ctx.readyValue p = true) : ctx.readyValue (.app h ps) = true := by
  simp only [readyValue, Bool.and_eq_true] at children ⊢
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [Pat.closed, Pat.freeVars, Pat.fold, app_fold, List.isEmpty_iff,
      List.flatten_eq_nil_iff, List.forall_mem_map]
    exact fun p hp => List.isEmpty_iff.mp (children p hp).1.1
  · rw [singleton, fn, Bool.true_and]
    exact Bool.or_eq_true_iff.mpr (.inl (List.all_eq_true.mpr fun p hp => (children p hp).1.2))
  · simp only [Pat.every, Pat.fold, app_fold, node, Bool.true_and, List.all_eq_true,
      List.forall_mem_map, id_eq]
    exact fun p hp => (children p hp).2

/-- Positive evidence is valid even for arbitrary caller frames. A host-only
    singleton need not supply this evidence for any of its children. -/
def Certified (ctx : Context) (p : Pat) : Prop :=
  ctx.readyValue p = true ∧ ∀ known, ctx.checkedGroundValue known p = true

private theorem certifiedApp {ctx : Context} {h : Head} {ps : List Pat}
    (fn : ctx.functional h = true) (node : P1.nodeOK ctx.sig [] (.app h ps) = true)
    (children : ∀ p ∈ ps, ctx.Certified p) : ctx.Certified (.app h ps) := by
  have ready := ready_of_children fn node (fun p hp => (children p hp).1)
  refine ⟨ready, fun known => ?_⟩
  have single := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ready).1).2
  have all : ps.all (ctx.checkedValueWith true known) = true :=
    List.all_eq_true.mpr fun p hp => (children p hp).2 known
  rw [checkedGroundValue, checkedValueWith]
  simp [single, fn, node, all, ready]

structure ValueTests (ctx : Context) (p : Pat) where
  closed : Thunk {b : Bool // b = p.closed}
  single : Thunk {b : Bool // b = ctx.singleton p}

def ValueTests.make (ctx : Context) (p : Pat) : ValueTests ctx p :=
  ⟨.mk fun _ => ⟨p.closed, rfl⟩, .mk fun _ => ⟨ctx.singleton p, rfl⟩⟩

structure ValueSummary (ctx : Context) where
  size : SizeTree
  ready : Bool
  positive : ready = true → ctx.Certified size.term
  tests : Option (ValueTests ctx size.term) := none

def ValueSummary.singleTest {ctx : Context} (s : ValueSummary ctx) :=
  match s.tests with
  | some t => t.single
  | none => (ValueTests.make ctx s.size.term).single

def ValueSummary.closedTest {ctx : Context} (s : ValueSummary ctx) :=
  match s.tests with
  | some t => t.closed
  | none => (ValueTests.make ctx s.size.term).closed

inductive ValueTree (ctx : Context) where
  | node (info : ValueSummary ctx) (children : List (ValueTree ctx))

namespace ValueTree

variable {ctx : Context}

def info : ValueTree ctx → ValueSummary ctx | .node s _ => s
def children : ValueTree ctx → List (ValueTree ctx) | .node _ ts => ts
def term (t : ValueTree ctx) := t.info.size.term
def ready (t : ValueTree ctx) := t.info.ready

def lookup (cache : List (ValueTree ctx)) (p : Pat) : Option (ValueTree ctx) :=
  cache.find? (·.term == p)

theorem lookup_term {cache : List (ValueTree ctx)} {p : Pat} {t : ValueTree ctx}
    (hit : lookup cache p = some t) : t.term = p :=
  eq_of_beq (List.find?_some (p := fun a : ValueTree ctx => a.term == p) hit)

private def possible (ctx : Context) (cs : List (ValueTree ctx)) : Pat → Bool
  | .app h ps => cs.all ready && cs.map term == ps && ctx.functional h &&
      P1.nodeOK ctx.sig [] (.app h ps)
  | p => ctx.readyValue p

private theorem possible_sound (ctx : Context) (cs : List (ValueTree ctx)) (p : Pat) :
    possible ctx cs p = true → ctx.Certified p := by
  cases p with
  | app h ps =>
    simp only [possible, Bool.and_eq_true, beq_iff_eq]
    rintro ⟨⟨⟨good,rfl⟩,fn⟩,node⟩
    apply certifiedApp fn node
    intro q hq
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
    exact t.info.positive (List.all_eq_true.mp good _ ht)
  | _ =>
    intro hp
    simp only [possible] at hp
    refine ⟨hp, fun known => ?_⟩
    have single := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hp).1).2
    simp only [checkedGroundValue, checkedValueWith]
    simp [single, hp]

def ofSize (ctx : Context) (cache : List (ValueTree ctx)) : SizeTree → ValueTree ctx
  | t@(.node p _ _ children) =>
    match lookup cache p with
    | some hit => hit
    | none =>
      let cs := children.map (ofSize ctx cache)
      .node ⟨t, possible ctx cs t.term, possible_sound ctx cs t.term, none⟩ cs

def sizes (cache : List (ValueTree ctx)) := cache.map (·.info.size)

def certify (ctx : Context) (cache : List (ValueTree ctx)) (cap : Nat) (p : Pat) :
    Option (ValueTree ctx) :=
  match lookup cache p with
  | some t => some t
  | none => (SizeTree.measureWith (SizeTree.Lookup.ofList (sizes cache)) p cap).map
      fun t => ofSize ctx cache t.val

/-- Only frame roots need memo cells. Destructuring promotes a child
    when that child becomes a binding in the next frame. -/
def memoize (t : ValueTree ctx) : ValueTree ctx :=
  if t.ready || t.info.tests.isSome then t
  else .node { t.info with tests := some (ValueTests.make ctx t.term) } t.children

def single (ctx : Context) (cache : List (ValueTree ctx)) (p : Pat) : Bool :=
  match lookup cache p with
  | none => ctx.singleton p
  | some t => t.ready || t.info.singleTest.get.val

theorem single_eq (ctx : Context) (cache : List (ValueTree ctx)) (p : Pat) :
    single ctx cache p = ctx.singleton p := by
  unfold single
  split
  · rfl
  next t hit =>
    rw [← lookup_term hit, t.info.singleTest.get.property]
    exact Bool.or_eq_right_iff_imp.mpr fun yes =>
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (t.info.positive yes).1).1).2

def closed (cache : List (ValueTree ctx)) (p : Pat) : Bool :=
  match lookup cache p with
  | none => p.closed
  | some t => t.ready || t.info.closedTest.get.val

theorem closed_eq (cache : List (ValueTree ctx)) (p : Pat) : closed cache p = p.closed := by
  unfold closed
  split
  · rfl
  next t hit =>
    rw [← lookup_term hit, t.info.closedTest.get.property]
    exact Bool.or_eq_right_iff_imp.mpr fun yes =>
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (t.info.positive yes).1).1).1

def readyWith (ctx : Context) (cache : List (ValueTree ctx)) (p : Pat) : Bool :=
  closed cache p && single ctx cache p && p.every (P1.nodeOK ctx.sig [])

theorem readyWith_eq (ctx : Context) (cache : List (ValueTree ctx)) (p : Pat) :
    readyWith ctx cache p = ctx.readyValue p := by
  rw [readyWith, closed_eq, single_eq]; rfl

def check (ctx : Context) (cache : List (ValueTree ctx)) (known : List Pat) (p : Pat) : Bool :=
  known.contains p || (lookup cache p).any ready || known.any (ctx.storedChild p) ||
    if known.any (appChild p) then single ctx cache p
    else match p with
    | .app h ps =>
      if ctx.functional h && P1.nodeOK ctx.sig [] p then
        if (Builtin.call? ctx.sig h ps).isNone then
          ps.all (ctx.checkedValueWith true known)
        else
          (ps.any known.contains && ps.all (ctx.checkedValueWith true known)) ||
            readyWith ctx cache p
      else readyWith ctx cache p
    | _ => readyWith ctx cache p

theorem check_eq (ctx : Context) (cache : List (ValueTree ctx)) (known : List Pat) (p : Pat) :
    check ctx cache known p = ctx.checkedGroundValue known p := by
  have eq : ((lookup cache p).any ready || ctx.checkedGroundValue known p) =
      ctx.checkedGroundValue known p := by
    apply Bool.or_eq_right_iff_imp.mpr
    intro hit
    simp only [Option.any_eq_true] at hit
    obtain ⟨t,ht,yes⟩ := hit
    rw [← lookup_term ht]
    exact (t.info.positive yes).2 known
  refine Eq.trans ?_ eq
  unfold check
  rw [checkedGroundValue, checkedValueWith.eq_def]
  simp only [single_eq, readyWith_eq, Bool.true_and, Bool.or_assoc]
  exact Bool.or_left_comm ..

end ValueTree

structure CertifiedBinding (ctx : Context) where
  variableName : Var
  tree : ValueTree ctx

abbrev Certificates (ctx : Context) := List (CertifiedBinding ctx)

mutual
  def guessCertified (ctx : Context) (acc : Certificates ctx) : Pat → ValueTree ctx → Certificates ctx
    | .var x, t => ⟨x,t⟩ :: acc
    | .app _ [], _ => acc
    | p@(.app _ ps), t =>
      if ctx.preview p t.term == t.term then ctx.guessArgsCertified acc ps t.children else acc
    | .bin .conj _ a b, t => ctx.guessCertified (ctx.guessCertified acc a t) b t
    | _, _ => acc
  termination_by structural p => p

  def guessArgsCertified (ctx : Context) (acc : Certificates ctx) :
      List Pat → List (ValueTree ctx) → Certificates ctx
    | p :: ps, t :: ts => ctx.guessArgsCertified (ctx.guessCertified acc p t) ps ts
    | _, _ => acc
  termination_by structural ps => ps
end

/-- Matching is authoritative. Follow the successful bindings down the
    original tree only while preview preserves its spine. -/
def collectPremise (ctx : Context) (cache : List (ValueTree ctx)) (cap : Nat)
    (env : Bindings) (acc : Certificates ctx) : Pat → Certificates ctx
  | .bin .conj _ a b =>
    ctx.collectPremise cache cap env (ctx.collectPremise cache cap env acc a) b
  | .cmp .mem _ _ (.var x) p =>
    match env.lookup x with
    | none => acc
    | some v =>
      let prior := (acc.map CertifiedBinding.tree) ++ cache
      match ValueTree.certify ctx prior cap v with
      | some t => ctx.guessCertified (⟨x,t⟩ :: acc) p t
      | none => acc
  | _ => acc

def guessPremiseCertified (ctx : Context) (cache : List (ValueTree ctx)) (cap : Nat)
    (initial : Bindings) (premise : Option Pat) : Option (Bindings × Certificates ctx) :=
  (premise.elim (some initial) (ctx.guessPremise initial)).map fun env =>
    (env, premise.elim [] (ctx.collectPremise cache cap env []))

theorem guessPremiseCertified_erase (ctx : Context) (cache : List (ValueTree ctx)) (cap : Nat)
    (initial : Bindings) (premise : Option Pat) :
    (ctx.guessPremiseCertified cache cap initial premise).map Prod.fst =
      premise.elim (some initial) (ctx.guessPremise initial) := by
  simp [guessPremiseCertified, Function.comp_def]


private def Extends (a b : Bindings) := ∀ x v, a.lookup x = some v → b.lookup x = some v

private theorem Extends.trans {a b c : Bindings} (h : Extends a b) (i : Extends b c) : Extends a c :=
  fun x v hx => i x v (h x v hx)

mutual
  private theorem guess_extends (ctx : Context) (a b : Bindings) (p v : Pat)
      (ok : ctx.guess a p v = some b) : Extends a b := by
    rw [guess.eq_def] at ok
    split at ok
    next x =>
      split at ok
      · split at ok
        · cases ok; exact fun _ _ h => h
        · contradiction
      next miss =>
        cases ok
        intro y q h
        by_cases eq : y = x
        · subst y; rw [miss] at h; contradiction
        · simp [List.lookup_cons, show (y == x) = false by simp [eq], h]
    next =>
      split at ok
      · simp only [guard, bind, Option.bind] at ok
        split at ok
        · contradiction
        · exact guessArgs_extends _ _ _ _ _ ok
      · contradiction
    next =>
      obtain ⟨mid,h,i⟩ := Option.bind_eq_some_iff.mp ok
      exact (guess_extends _ _ _ _ _ h).trans (guess_extends _ _ _ _ _ i)
    next =>
      split at ok
      · cases ok; exact fun _ _ h => h
      · contradiction
  termination_by sizeOf p

  private theorem guessArgs_extends (ctx : Context) (a b : Bindings) (ps vs : List Pat)
      (ok : ctx.guessArgs a ps vs = some b) : Extends a b := by
    rw [guessArgs.eq_def] at ok
    split at ok
    · cases ok; exact fun _ _ h => h
    · obtain ⟨mid,h,i⟩ := Option.bind_eq_some_iff.mp ok
      exact (guess_extends _ _ _ _ _ h).trans (guessArgs_extends _ _ _ _ _ i)
    · contradiction
  termination_by sizeOf ps
end

private theorem preview_key (ctx : Context) (h g : Head) (ps qs : List Pat) (v : Pat)
    (ok : ctx.preview (.app h ps) v = .app g qs) (eq : h = g) (k : Dispatch.Key)
    (tag : Dispatch.pattern (.app h ps) = some k) : k = Dispatch.subject [v] := by
  subst g
  unfold Dispatch.pattern at tag
  split at tag <;> try contradiction
  next notBinary he =>
    cases he
    cases tag
    unfold preview at ok
    split at ok
    · next e => cases e; exact False.elim (notBinary _ _ rfl)
    · next e => cases e; exact False.elim (notBinary _ _ rfl)
    · next e => cases e; rfl
    · cases ok; rfl

private theorem guess_key (ctx : Context) (a b : Bindings) (p v : Pat) (k : Dispatch.Key)
    (ok : ctx.guess a p v = some b) (tag : Dispatch.pattern p = some k) :
    k = Dispatch.subject [v] := by
  cases p <;> try contradiction
  case app h ps =>
    rw [guess] at ok
    split at ok
    next g qs e =>
      by_cases h' : h = g
      · exact preview_key ctx h g ps qs v e h' k tag
      · simp [h', guard] at ok; contradiction
    · contradiction
  all_goals
    rw [guess] at ok <;> try (intros; contradiction)
    split at ok
    · next h => cases eq_of_beq h; cases tag; rfl
    · contradiction

private theorem premise_key (ctx : Context) (a b : Bindings) (p : Pat) (x : Var) (v : Pat)
    (bound : a.lookup x = some v) (ok : ctx.guessPremise a p = some b) :
    b.lookup x = some v ∧ (Dispatch.membership x p).all (· == Dispatch.subject [v]) := by
  rw [guessPremise.eq_def] at ok
  rw [Dispatch.membership.eq_def]
  split at ok
  next s l r =>
    obtain ⟨mid,h,i⟩ := Option.bind_eq_some_iff.mp ok
    have first := premise_key ctx a mid l x v bound h
    have second := premise_key ctx mid b r x v first.1 i
    refine ⟨second.1, ?_⟩
    cases e : Dispatch.membership x l <;> simp [e, second.2] at first ⊢
    exact first.2
  next s t y q =>
    obtain ⟨w,h,i⟩ := Option.bind_eq_some_iff.mp ok
    refine ⟨guess_extends _ _ _ _ _ i x v bound, ?_⟩
    by_cases he : x = y
    · subst y
      rw [bound] at h
      cases h
      cases e : Dispatch.pattern q with
      | none => simp [e]
      | some k => simp [e, guess_key _ _ _ _ _ _ i e]
    · simp [he]
  next =>
    cases ok
    next h i => exact ⟨bound, by split <;> first | rfl | exact False.elim (h _ _ _ rfl) | exact False.elim (i _ _ _ _ rfl)⟩
termination_by sizeOf p

theorem dispatch_hit (ctx : Context) (e : Equation) (args : List Pat) (a b : Bindings)
    (initial : ctx.guessArgs [] e.args args = some a)
    (ok : e.premise.elim (some a) (ctx.guessPremise a) = some b) :
    (Dispatch.discriminator e.args e.premise).all (· == Dispatch.subject args) := by
  cases hs : e.args with
  | nil => rfl
  | cons p ps =>
    rw [hs] at initial
    cases args with
    | nil => contradiction
    | cons v vs =>
      rw [guessArgs] at initial
      obtain ⟨mid,h,i⟩ := Option.bind_eq_some_iff.mp initial
      have sub : Dispatch.subject (v :: vs) = Dispatch.subject [v] := by cases v <;> rfl
      rw [sub]
      unfold Dispatch.discriminator
      split
      next x _ eq =>
        cases eq
        rw [guess, List.lookup_nil] at h
        cases h
        have bound := guessArgs_extends _ _ _ _ _ i x v List.lookup_cons_self
        cases hp : e.premise with
        | none => rfl
        | some q =>
          rw [hp] at ok
          exact (premise_key ctx a b q x v bound ok).2
      next y _ _ eq =>
        cases eq
        cases e' : Dispatch.pattern p with
        | none => rfl
        | some k => simp [guess_key _ _ _ _ _ _ h e']
      · rfl


/- Test totality before descending into arguments. A partial collection
    application can establish inhabitation with a single host reply. -/
mutual
  def demandInhabited (ctx : Context) : Pat → Bool
    | .app h ps => (ctx.total h && ctx.demandArgs ps) || ctx.hostSingleton h ps
    | .bind .ex _ _ a | .test .ceil _ _ a => ctx.demandInhabited a
    | .bin .disj _ a b => ctx.demandInhabited a || ctx.demandInhabited b
    | .bin .conj _ a b =>
      ((predicate a || predicate b) && ctx.demandInhabited a && ctx.demandInhabited b) ||
      (inUnion a b && ctx.demandInhabited a) || (inUnion b a && ctx.demandInhabited b)
    | .cmp .eq _ _ a b => a == b
    | .cmp .mem _ _ a b => inUnion a b && ctx.demandInhabited a
    | .top _ => true
    | .var x => !x.isSet
    | .dv s t => ctx.knownToken s t
    | _ => false
  def demandArgs (ctx : Context) : List Pat → Bool
    | [] => true
    | p :: ps => ctx.demandInhabited p && ctx.demandArgs ps
end

mutual
  theorem demandInhabited_eq (ctx : Context) (p : Pat) :
      ctx.demandInhabited p = ctx.inhabited p := by
    cases p with
    | app h ps =>
      rw [demandInhabited, demandArgs_eq, Bool.and_comm]
      unfold inhabited foldInhabited
      rw [Pat.fold, app_fold]
    | bin op _ a b =>
      cases op <;> try rfl
      · rw [demandInhabited, demandInhabited_eq ctx a, demandInhabited_eq ctx b]
        change _ = ((ctx.inhabited a && (ctx.inhabited b && true)) &&
          (predicate a || predicate b) || (ctx.inhabited a && inUnion a b) ||
          (ctx.inhabited b && inUnion b a))
        simp [Bool.and_assoc, Bool.and_comm]
      · rw [demandInhabited, demandInhabited_eq ctx a, demandInhabited_eq ctx b]
        change _ = (ctx.inhabited a || (ctx.inhabited b || false))
        simp
    | cmp op _ _ a b =>
      cases op
      · rfl
      · rw [demandInhabited, demandInhabited_eq ctx a, Bool.and_comm]; rfl
    | bind op _ _ a =>
      cases op <;> try rfl
      rw [demandInhabited, demandInhabited_eq ctx a]
      change _ = (ctx.inhabited a && true)
      simp
    | test op _ _ a =>
      cases op <;> try rfl
      rw [demandInhabited, demandInhabited_eq ctx a]
      change _ = (ctx.inhabited a && true)
      simp
    | un op _ _ => cases op <;> rfl
    | _ => rfl
  termination_by structural p

  theorem demandArgs_eq (ctx : Context) (ps : List Pat) :
      ctx.demandArgs ps = (ps.map ctx.inhabited).all id := by
    cases ps with
    | nil => rfl
    | cons p ps => rw [demandArgs, demandInhabited_eq, demandArgs_eq]; rfl
  termination_by structural ps
end

end KoreLean.Exec.Context

namespace KoreLean.Exec.Context.ValueTree

variable {ctx : Context}

def guardClosed (cache : List (ValueTree ctx)) : Pat → Bool
  | .un _ _ p | .test _ _ _ p => guardClosed cache p
  | .bin _ _ a b | .cmp _ _ _ a b => guardClosed cache a && guardClosed cache b
  | p => closed cache p

theorem guardClosed_eq (cache : List (ValueTree ctx)) (p : Pat) :
    guardClosed cache p = p.closed := by
  cases p with
  | un _ _ q | test _ _ _ q =>
    rw [guardClosed, guardClosed_eq cache q]
    simp [Pat.closed, Pat.freeVars, Pat.fold]
  | bin _ _ q r | cmp _ _ _ q r =>
    rw [guardClosed, guardClosed_eq cache q, guardClosed_eq cache r]
    apply Bool.eq_iff_iff.mpr
    simp [Pat.closed, Pat.freeVars, Pat.fold]
  | _ => exact closed_eq _ _

def inhabited (ctx : Context) (cache : List (ValueTree ctx)) (p : Pat) : Bool :=
  match lookup cache p with
  | none => ctx.demandInhabited p
  | some t => t.ready || t.info.singleTest.get.val || ctx.demandInhabited p

private theorem single_inhabited (ctx : Context) (p : Pat) (h : ctx.singleton p = true) :
    ctx.demandInhabited p = true := by
  cases p with
  | app g ps =>
    rw [singleton] at h
    rw [demandInhabited]
    rcases Bool.or_eq_true_iff.mp h with ht|hh
    · obtain ⟨f,s⟩ := Bool.and_eq_true_iff.mp ht
      have all : ctx.demandArgs ps = true := by
        rw [demandArgs_eq, List.all_eq_true]
        intro x hx
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
        rw [id_eq, ← demandInhabited_eq]
        exact single_inhabited ctx q (List.all_eq_true.mp s _ hq)
      have tot : ctx.total g = true := by
        unfold functional at f
        simp [total, f]
      simp [tot, all]
    · simp [(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hh).1).1]
  | _ => simp [singleton, demandInhabited] at h ⊢ <;> exact h
termination_by sizeOf p
decreasing_by
  have := List.sizeOf_lt_of_mem hq
  subst_vars
  simp
  omega

theorem inhabited_eq (ctx : Context) (cache : List (ValueTree ctx)) (p : Pat) :
    inhabited ctx cache p = ctx.inhabited p := by
  rw [inhabited, ← demandInhabited_eq]
  split
  · rfl
  next t hit =>
    rw [← lookup_term hit, t.info.singleTest.get.property]
    apply Bool.or_eq_right_iff_imp.mpr
    intro h
    apply single_inhabited
    rcases Bool.or_eq_true_iff.mp h with yes | yes
    · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (t.info.positive yes).1).1).2
    · exact yes

end KoreLean.Exec.Context.ValueTree
