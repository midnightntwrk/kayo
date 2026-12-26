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

structure ValueSummary (ctx : Context) where
  size : SizeTree
  ready : Bool
  positive : ready = true → ctx.Certified size.term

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
      .node ⟨t, possible ctx cs t.term, possible_sound ctx cs t.term⟩ cs

def sizes (cache : List (ValueTree ctx)) := cache.map (·.info.size)

def certify (ctx : Context) (cache : List (ValueTree ctx)) (cap : Nat) (p : Pat) :
    Option (ValueTree ctx) :=
  match lookup cache p with
  | some t => some t
  | none => (SizeTree.measureWith (SizeTree.Lookup.ofList (sizes cache)) p cap).map
      fun t => ofSize ctx cache t.val

def check (ctx : Context) (cache : List (ValueTree ctx)) (known : List Pat) (p : Pat) : Bool :=
  (lookup cache p).any ready || ctx.checkedGroundValue known p

theorem check_eq (ctx : Context) (cache : List (ValueTree ctx)) (known : List Pat) (p : Pat) :
    check ctx cache known p = ctx.checkedGroundValue known p := by
  apply Bool.or_eq_right_iff_imp.mpr
  intro hit
  simp only [Option.any_eq_true] at hit
  obtain ⟨t,ht,yes⟩ := hit
  rw [← lookup_term ht]
  exact (t.info.positive yes).2 known

end ValueTree

structure CertifiedBinding (ctx : Context) where
  variableName : Var
  tree : ValueTree ctx

abbrev Certificates (ctx : Context) := List (CertifiedBinding ctx)

mutual
  def guessCertified (ctx : Context) (acc : Certificates ctx) : Pat → ValueTree ctx → Certificates ctx
    | .var x, t => ⟨x,t⟩ :: acc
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

end KoreLean.Exec.Context
