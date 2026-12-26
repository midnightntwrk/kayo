import KoreLean.Signature
import KoreLean.Priority

namespace KoreLean

def Pat.localSorts : Pat → List KSort
  | .app h _ => h.sorts
  | .bind _ s x _ => [s, x.ty]
  | .test _ a s _ | .cmp _ a s _ _ => [a, s]
  | p => p.annotatedSort?.toList

namespace P1

def paramsOK (params : List String) : KSort → Bool :=
  KSort.fold params.contains (fun _ xs => xs.all id)

private def resolves (env : List Var) (x : Var) : Bool :=
  match env.find? (Var.sameName x) with
  | some y => y.ty == x.ty
  | none => true

private def bindingStep (params : List String) (q : Pat)
    (cs : List (List Var → Bool)) (env : List Var) : Bool :=
  q.localSorts.all (paramsOK params) &&
    match q with
    | .var x => resolves env x
    | .bind _ _ x _ => cs.all fun c => c (x :: env)
    | _ => cs.all fun c => c env

/-- An inner binder shadows all uses of the same kind and name for condition 5. -/
def bindingOK (params : List String) (p : Pat) : Bool :=
  p.fold (bindingStep params) []

def namesOK (sig : Signature) : Pat → Bool := Pat.every fun p =>
  p.localSorts.all (KSort.fold (fun _ => true) fun n xs => sig.sorts.contains n && xs.all id) &&
    match p with
    | .app h _ => sig.symbols.contains h.name
    | _ => true

private def paramsFast (params : List String) : KSort → Bool :=
  Signature.checkSort params.contains fun _ _ => true

@[csimp] private theorem paramsOK_eq : @paramsOK = @paramsFast := by
  funext params
  symm
  apply Signature.checkSort_eq
  simp

@[inline] private def allLocalSorts (ok : KSort → Bool) : Pat → Bool
  | .app h _ => h.sorts.all ok
  | .bind _ s x _ => ok s && ok x.ty
  | .test _ a s _ | .cmp _ a s _ _ => ok a && ok s
  | .var x => ok x.ty
  | .lit _ => true
  | .dv s _ | .top s | .bot s | .un _ s _ | .bin _ s _ _ => ok s

private theorem allLocalSorts_eq (ok : KSort → Bool) (p : Pat) :
    allLocalSorts ok p = p.localSorts.all ok := by
  cases p <;> simp [allLocalSorts, Pat.localSorts, Pat.annotatedSort?]

mutual
  private def bindingAt (params : List String) (env : List Var) (p : Pat) : Bool :=
    allLocalSorts (paramsOK params) p && match p with
    | .var x => resolves env x
    | .app _ ps => bindingArgs params env ps
    | .bind _ _ x a => bindingAt params (x :: env) a
    | .un _ _ a | .test _ _ _ a => bindingAt params env a
    | .bin _ _ a b | .cmp _ _ _ a b => bindingAt params env a && bindingAt params env b
    | _ => true

  private def bindingArgs (params : List String) (env : List Var) : List Pat → Bool
    | [] => true
    | p :: ps => bindingAt params env p && bindingArgs params env ps
end

mutual
  private theorem bindingAt_eq (params : List String) (env : List Var) (p : Pat) :
      bindingAt params env p = p.fold (bindingStep params) env := by
    cases p <;> simp [bindingAt, allLocalSorts_eq, bindingAt_eq, bindingArgs_eq,
      Pat.fold, bindingStep]

  private theorem bindingArgs_eq (params : List String) (env : List Var) (ps : List Pat) :
      bindingArgs params env ps = (Pat.foldList (bindingStep params) ps).all (· env) := by
    cases ps <;> simp [bindingArgs, bindingAt_eq, bindingArgs_eq, Pat.foldList]
end

private def bindingFast (params : List String) := bindingAt params []

@[csimp] theorem bindingOK_eq_fast : @bindingOK = @bindingFast := by
  funext params p
  exact (bindingAt_eq params [] p).symm

private def declared (sig : Signature) : KSort → Bool :=
  Signature.checkSort (fun _ => true) fun n _ => sig.sorts.contains n

private def namedNode (sig : Signature) (p : Pat) : Bool :=
  allLocalSorts (declared sig) p &&
    match p with
    | .app h _ => sig.symbols.contains h.name
    | _ => true

private def namesFast (sig : Signature) := Pat.every (namedNode sig)

@[csimp] private theorem namesOK_eq : @namesOK = @namesFast := by
  funext sig
  unfold namesOK namesFast
  congr 1
  funext p
  unfold namedNode declared
  rw [allLocalSorts_eq, Signature.checkSort_eq _ _
    (fun n xs => sig.sorts.contains n && xs.all id) (by intros; rfl)]

def argumentsOK (sig : Signature) (args : List Pat) (tys : List KSort) : Bool :=
  args.length == tys.length && (args.zip tys).all fun pair =>
    sig.result? pair.1 == some pair.2

/-- Check argument types without constructing the zipped list. The two
    exhausted lists also certify the arity. -/
def checkArguments (sig : Signature) : List Pat → List KSort → Bool
  | [], [] => true
  | p :: ps, t :: ts => sig.result? p == some t && checkArguments sig ps ts
  | _, _ => false

@[csimp] theorem argumentsOK_eq_check : @argumentsOK = @checkArguments := by
  funext sig ps
  induction ps with
  | nil => funext ts; cases ts <;> simp [argumentsOK,checkArguments]
  | cons p ps ih =>
    funext ts
    cases ts with
    | nil => simp [argumentsOK,checkArguments]
    | cons t ts =>
      rw [checkArguments, ← ih]
      simp [argumentsOK, Bool.and_left_comm]

def nodeOK (sig : Signature) (params : List String) (p : Pat) : Bool :=
  p.localSorts.all (sig.sortOK params) &&
    match p with
    | .app h args =>
      match sig.profile? h with
      | none => false
      | some (tys, _) => argumentsOK sig args tys
    | .un _ s a | .test _ s _ a => sig.result? a == some s
    | .bin _ s a b | .cmp _ s _ a b => sig.result? a == some s && sig.result? b == some s
    | .bind op s x a =>
      x.isSet == op.fixed && (!op.fixed || x.ty == s) && sig.result? a == some s
    | _ => true

private def nodeFast (sig : Signature) (params : List String) (p : Pat) : Bool :=
  allLocalSorts (sig.sortOK params) p &&
    match p with
    | .app h args =>
      match sig.profile? h with
      | none => false
      | some (tys, _) => argumentsOK sig args tys
    | .un _ s a | .test _ s _ a => sig.result? a == some s
    | .bin _ s a b | .cmp _ s _ a b => sig.result? a == some s && sig.result? b == some s
    | .bind op s x a =>
      x.isSet == op.fixed && (!op.fixed || x.ty == s) && sig.result? a == some s
    | _ => true

@[csimp] private theorem nodeOK_eq : @nodeOK = @nodeFast := by
  funext sig params p
  unfold nodeOK nodeFast
  rw [allLocalSorts_eq]

def patternOK (sig : Signature) (params : List String) (p : Pat) : Bool :=
  bindingOK params p && p.every (nodeOK sig params) && (sig.result? p).isSome

def patterns : Sentence → List Pat
  | .aliasDecl _ _ r => [r]
  | .ax f | .claim f => [f.body]
  | _ => []

def declSorts : Sentence → List KSort
  | .symbol d | .aliasDecl d .. => d.result :: d.args
  | _ => []

def bound (s : Sentence) : Bool :=
  (declSorts s).all (paramsOK s.params) &&
  (patterns s).all (bindingOK s.params) &&
  match s with
  | .aliasDecl _ l _ => bindingOK s.params l
  | _ => true

/-- t419(3), condition 4a, distinguishes formal names. The leading
    at-sign belongs to the set-variable name. Sorts are checked separately
    by 4b and remain part of variable identity for free uses under 4d. -/
def formalName (x : Var) : Bool × String := (x.isSet, x.name)

/-- Share 4a, 4b and 4d with the surface diagnostic pass. Only 4c's
    result-sort comparison can depend on a silent t691 expansion. -/
def aliasOKWith (fits : Pat → KSort → Bool) : Sentence → Bool
  | .aliasDecl d (.app h ps) r =>
    let vs := ps.filterMap fun
      | .var x => some x
      | _ => none
    let names := vs.map formalName
    h.name == d.name && h.sorts == d.params.map KSort.var &&
    vs.length == ps.length && names.eraseDups.length == names.length &&
    vs.map Var.ty == d.args && fits r d.result &&
    r.freeVars.all vs.contains
  | .aliasDecl .. => false
  | _ => true

def aliasOK (sig : Signature) : Sentence → Bool :=
  aliasOKWith (fun r expected => sig.result? r == some expected)

end P1
end KoreLean

/-! t815 under its reading not-valid. Only the two cases the entry
    states are decided here: a FLOAT.Float string that no reading of
    t90 takes for a literal, and a sort with neither a hook nor
    hasDomainValues. t405 settles INT.Int, BOOL.Bool and BYTES.Bytes. -/

namespace KoreLean.P1

namespace FloatText

def unsigned (t : String) : Bool := !t.contains '_' && t.toNat?.isSome

def signed (t : String) : Bool :=
  !t.contains '_' && (t.toInt?.isSome || ((t.dropPrefix? '+').bind (·.toNat?)).isSome)

/-- The text before a precision suffix, when the suffix is well formed. -/
def body? (t : String) : Option String :=
  let lowered := t.map fun c => if c = 'P' then 'p' else if c = 'X' then 'x' else c
  match lowered.splitOn "p" with
  | [s] =>
    if s.endsWith 'f' || s.endsWith 'F' || s.endsWith 'd' || s.endsWith 'D' then
      some (s.dropEnd 1).copy
    else some s
  | [s,format] =>
    match format.splitOn "x" with
    | [p,e] => if unsigned p && unsigned e then some s else none
    | _ => none
  | _ => none

def mantissa? (t : String) : Option String :=
  match (t.map fun c => if c = 'E' then 'e' else c).splitOn "e" with
  | [s] => some s
  | [s,e] => if signed e then some s else none
  | _ => none

/-- Digits with at most one point, after an optional sign and before
    an optional exponent. Both grammars of t90 are covered. -/
def decimal (t : String) : Bool :=
  let unsignedText := if t.startsWith '-' || t.startsWith '+' then (t.drop 1).copy else t
  match mantissa? unsignedText with
  | none => false
  | some m =>
    match m.splitOn "." with
    | [s] => unsigned s
    | [a,b] => unsigned (a ++ b)
    | _ => false

def literal (t : String) : Bool :=
  match body? t with
  | none => false
  | some body =>
    body == "NaN" || body == "Infinity" || body == "+Infinity" || body == "-Infinity" ||
      decimal body

end FloatText

abbrev hasDomainValues := SortDecl.hasDomainValues

def domainMarked (d : SortDecl) : Bool :=
  d.hooked || hookForm d.attrs || hasDomainValues d

/-- Cases (a) and (b) of t815. Every other sort is left to the text. -/
def outsideDomain (sig : Signature) : Pat → Bool
  | .dv (.app n _) t =>
    match sig.sorts[n]? with
    | none => false
    | some d =>
      if Builtin.hookName? d.attrs == some "FLOAT.Float" then
        d.params.isEmpty && !FloatText.literal t
      else !domainMarked d
  | _ => false

def written (x : Request) : List Pat := x.start :: x.signature.sentences.flatMap patterns

def domainOK (x : Request) : Bool :=
  selected x.readings Point.outside != some "not-valid" ||
    (written x).all (Pat.every fun p => !outsideDomain x.signature p)

end KoreLean.P1

namespace KoreLean.P1

def unique (xs : List String) : Bool :=
  (xs.foldl (fun (s : Std.HashSet String) x => s.insert x) {}).size == xs.length

def uniqueNames (d : Definition) : Bool :=
  let ss := d.modules.flatMap KModule.sentences
  unique (d.modules.map KModule.name) && unique (ss.filterMap Sentence.name?) &&
  ss.all fun s => unique s.params

def ordered (seen : List String) (pastImports : Bool) : List Sentence → Bool
  | [] => true
  | .imports n _ :: rest => !pastImports && seen.contains n && ordered seen false rest
  | _ :: rest => ordered seen true rest

def importsOK (seen : List String) : List KModule → Bool
  | [] => true
  | m :: ms => ordered seen false m.sentences && importsOK (m.name :: seen) ms

def aliasBodyOK : Sentence → Bool
  | .aliasDecl _ _ (.lit _) => false
  | _ => true

def theoryBody (f : Formula) : Bool := !simplificationAttr f.attrs

def references : Pat → List String := Pat.fold fun p children =>
  match p with
  | .app h _ => h.name :: children.flatten
  | _ => children.flatten

abbrev Dependencies := List (String × List String)

def aliasDependencies (ss : List Sentence) : Dependencies :=
  ss.filterMap fun
    | .aliasDecl d _ rhs => some (d.name, references rhs)
    | _ => none

def dependencies (sig : Signature) : Dependencies := aliasDependencies sig.sentences

/-- Close a test on alias declarations under callers, one edge per round. -/
def aliasClosure (ss : List Sentence) (test : Pat → Pat → Bool) : Nat → List String
  | 0 => []
  | n+1 =>
    let known := aliasClosure ss test n
    ss.filterMap fun
      | .aliasDecl d lhs rhs =>
        if test lhs rhs || (references rhs).any known.contains then some d.name else none
      | _ => none

/-- Survivors after n rounds start a path of n alias edges.
    A path as long as the alias table must have repeated a name. -/
def survivors (ds : Dependencies) : Nat → List String
  | 0 => ds.map Prod.fst
  | n+1 =>
    let live := Std.HashSet.ofList (survivors ds n)
    (ds.filter fun row => row.2.any live.contains).map Prod.fst

def terminating (x : Request) (sig : Signature) : Bool :=
  let ds := dependencies sig
  let bad := survivors ds ds.length
  x.readings.lookup "recursive-alias-application" != some "undefined" ||
    bad.isEmpty || ((x.start :: ((sig.axioms.filter theoryBody).map Formula.body)).all fun p =>
      (references p).all fun name => !bad.contains name)

namespace PriorityPair

def rule? (f : Formula) : Option (Pat × Pat × Attrs) :=
  match f.body with
  | .bin .rewrites _ p q => some (p, q, f.attrs)
  | _ => none

def constant (p : Pat) : Bool :=
  match p with
  | .app _ [] => true
  | _ => false

def one (p : Pat) (f : Formula) : Bool :=
  match f.body with
  | .bind .ex _ x (.cmp .eq _ _ (.var y) q) => !x.isSet && x == y && p == q
  | _ => false

def disjoint (p q : Pat) (f : Formula) : Bool :=
  match f.body with
  | .un .neg _ (.bin .conj _ a b) => (a == p && b == q) || (a == q && b == p)
  | _ => false

def unstated (a : Attrs) : Bool :=
  (Priority.marks a).any fun p =>
    match Priority.mark Priority.signed p with
    | some n => n < 0
    | none => true

/-- A fork to separate terminal constants distinguishes an unstated
    priority below, at or above its peer. Do not refuse a lone mark,
    unrelated sources, or two orders with the same target. -/
def differs (x : Request) (sig : Signature) : Bool := Id.run do
  if selected x.readings Point.numeral != some "nonnegative-numeral-else-unstated" then
    return false
  let fs := sig.axioms.filter theoryBody
  let [(a,b,r), (a',c,t)] := fs.filterMap rule? | return false
  let known := fun attrs => (Priority.resolve (selected x.readings) .rewrite attrs).isSome
  if !((unstated r && known t) || (unstated t && known r)) then return false
  return a == x.start && a == a' && a != b && a != c && b != c &&
    [a,b,c].all (fun p => constant p && fs.any (one p)) &&
    fs.any (disjoint a b) && fs.any (disjoint a c) && fs.any (disjoint b c)

end PriorityPair

structure Check where
  entry : String
  ok : Bool
  deriving Inhabited, Repr

/-- Check one condition across all modules before reporting the next (t414 §5).
    Keep each index shared across the condition passes. -/
def definitionChecks (d : Definition) : List Check :=
  let scopes := d.modules.map fun m => (Signature.ofModule d m.name, m.sentences)
  let across := fun (p : Signature → Sentence → Bool) =>
    scopes.all fun pair => pair.2.all (p pair.1)
  [⟨"kore:empty-definition", !d.modules.isEmpty⟩,
   ⟨"kk:t414-duplicate-declaration", uniqueNames d⟩,
   ⟨"kk:t418-variable-binding", d.modules.all fun m => m.sentences.all bound⟩,
   ⟨"kk:t415-import-order", importsOK [] d.modules⟩,
   ⟨"kk:t416-undeclared-in-scope", across fun sig s => (declSorts s).all (sig.sortOK s.params)⟩,
   ⟨"kk:t417-undeclared-use", across fun sig s => (patterns s).all (namesOK sig)⟩,
   ⟨"kk:t412-ill-sorted-application", across fun sig s =>
     (patterns s).all (Pat.every (nodeOK sig s.params))⟩,
   ⟨"kk:t751-string-literal-pattern", across fun _ => aliasBodyOK⟩,
   ⟨"kk:t419-alias-sentence", across aliasOK⟩]

private theorem sort_checks (sig : Signature) (params : List String) (s : KSort)
    (h : sig.sortOK params s = true) : paramsOK params s = true ∧ declared sig s = true := by
  rw [paramsOK_eq]
  rw [Signature.sortOK_eq_fast] at h
  induction s using KSort.rec (motive_2 := fun ss =>
      Signature.checkSorts params.contains
        (fun n k => sig.sorts[n]?.any fun d => d.params.length == k) ss = true →
      Signature.checkSorts params.contains (fun _ _ => true) ss = true ∧
      Signature.checkSorts (fun _ => true) (fun n _ => sig.sorts.contains n) ss = true) with
  | var => exact ⟨h, rfl⟩
  | app n ss ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp h
    have named : sig.sorts.contains n = true := by
      rw [Std.HashMap.contains_eq_isSome_getElem?]
      cases e : sig.sorts[n]? <;> simp_all
    exact ⟨(ih tail).1, Bool.and_eq_true_iff.mpr ⟨named, (ih tail).2⟩⟩
  | nil => exact ⟨rfl, rfl⟩
  | cons t ts ih rest =>
    rename_i ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨Bool.and_eq_true_iff.mpr ⟨(ih a).1, (rest b).1⟩,
      Bool.and_eq_true_iff.mpr ⟨(ih a).2, (rest b).2⟩⟩

private theorem local_checks (sig : Signature) (params : List String) (p : Pat)
    (h : allLocalSorts (sig.sortOK params) p = true) :
    allLocalSorts (paramsOK params) p = true ∧ allLocalSorts (declared sig) p = true := by
  simp only [allLocalSorts_eq, List.all_eq_true] at *
  exact ⟨fun s hs => (sort_checks sig params s (h s hs)).1,
    fun s hs => (sort_checks sig params s (h s hs)).2⟩

mutual
  private def inspect (sig : Signature) (params : List String) (env : List Var)
      (expected : Option KSort) (p : Pat) : Bool :=
    allLocalSorts (sig.sortOK params) p &&
    match p with
    | .app h ps =>
      match sig.profile? h with
      | none => false
      | some (tys, result) => expected.all (result == ·) && inspectArgs sig params env ps tys
    | .var x => expected.all (p.annotatedSort? == some ·) && resolves env x
    | .bind op s x a =>
      expected.all (p.annotatedSort? == some ·) && (x.isSet == op.fixed && (!op.fixed || x.ty == s) &&
        inspect sig params (x :: env) (some s) a)
    | .un _ s a | .test _ s _ a => expected.all (p.annotatedSort? == some ·) && inspect sig params env (some s) a
    | .bin _ s a b | .cmp _ s _ a b =>
      expected.all (p.annotatedSort? == some ·) && (inspect sig params env (some s) a && inspect sig params env (some s) b)
    | _ => expected.all (p.annotatedSort? == some ·)

  private def inspectArgs (sig : Signature) (params : List String) (env : List Var) :
      List Pat → List KSort → Bool
    | [], [] => true
    | p :: ps, s :: ss => inspect sig params env (some s) p && inspectArgs sig params env ps ss
    | _, _ => false
end

mutual
  private theorem inspect_ok (sig : Signature) (params : List String) (env : List Var)
      (expected : Option KSort) (p : Pat) (h : inspect sig params env expected p = true) :
      bindingAt params env p = true ∧ p.checkTree (namedNode sig) = true ∧
      p.checkTree (nodeFast sig params) = true ∧ expected.all (sig.result? p == some ·) = true := by
    rw [inspect.eq_def, Bool.and_eq_true] at h
    obtain ⟨ok, children⟩ := h
    obtain ⟨pars, names⟩ := local_checks sig params p ok
    rw [bindingAt.eq_def, Pat.checkTree.eq_def, Pat.checkTree.eq_def]
    rw [namedNode.eq_def, nodeFast.eq_def]
    simp only [ok, pars, names, Bool.true_and]
    cases p with
    | app head ps =>
      cases prof : sig.profile? head with
      | none => simp [prof] at children
      | some pair =>
        obtain ⟨ts,t⟩ := pair
        simp only [prof, Bool.and_eq_true] at children
        have known : sig.symbols.contains head.name = true := by
          rw [Std.HashMap.contains_eq_isSome_getElem?]
          unfold Signature.profile? at prof
          cases e : sig.symbols[head.name]? <;> simp_all
        have args := inspectArgs_ok sig params env ps ts children.2
        cases expected <;> simp_all [Signature.result?]
    | bind op s x a =>
      simp only [Bool.and_eq_true] at children
      have body := inspect_ok sig params (x :: env) (some s) a children.2.2
      simp_all [Signature.result?]
    | un _ s a | test _ s _ a =>
      simp only [Bool.and_eq_true] at children
      have body := inspect_ok sig params env (some s) a children.2
      simp_all [Signature.result?]
    | bin _ s a b | cmp _ s _ a b =>
      simp only [Bool.and_eq_true] at children
      have left := inspect_ok sig params env (some s) a children.2.1
      have right := inspect_ok sig params env (some s) b children.2.2
      simp_all [Signature.result?]
    | _ => simp_all [Signature.result?]

  private theorem inspectArgs_ok (sig : Signature) (params : List String) (env : List Var)
      (ps : List Pat) (ts : List KSort) (h : inspectArgs sig params env ps ts = true) :
      bindingArgs params env ps = true ∧ Pat.checkTrees (namedNode sig) ps = true ∧
      Pat.checkTrees (nodeFast sig params) ps = true ∧ argumentsOK sig ps ts = true := by
    rw [argumentsOK_eq_check]
    cases ps with
    | nil => cases ts <;> simp_all [inspectArgs, bindingArgs, Pat.checkTrees, checkArguments]
    | cons p ps =>
      cases ts with
      | nil => simp [inspectArgs] at h
      | cons t ts =>
        rw [inspectArgs, Bool.and_eq_true] at h
        have head := inspect_ok sig params env (some t) p h.1
        have tail := inspectArgs_ok sig params env ps ts h.2
        simp_all [bindingArgs, Pat.checkTrees, checkArguments, argumentsOK_eq_check]
end

private theorem inspect_pattern (sig : Signature) (params : List String) (p : Pat)
    (h : inspect sig params [] none p = true) :
    bindingOK params p = true ∧ namesOK sig p = true ∧ p.every (nodeOK sig params) = true := by
  obtain ⟨b,n,t,_⟩ := inspect_ok sig params [] none p h
  rw [bindingOK_eq_fast, namesOK_eq, nodeOK_eq, Pat.every_eq_checkTree]
  exact ⟨b, (Pat.checkTree_eq _ _).symm.trans n, t⟩

private def patternFast (sig : Signature) (params : List String) (p : Pat) : Bool :=
  (inspect sig params [] none p || (bindingOK params p && p.every (nodeOK sig params))) &&
    (sig.result? p).isSome

@[csimp] private theorem patternOK_eq : @patternOK = @patternFast := by
  funext sig params p
  unfold patternOK patternFast
  cases h : inspect sig params [] none p with
  | false => rfl
  | true =>
    obtain ⟨b,_,t⟩ := inspect_pattern sig params p h
    rw [b, t]
    rfl

private def inspectSentence (sig : Signature) (s : Sentence) : Bool :=
  (declSorts s).all (paramsOK s.params) &&
    (patterns s).all (inspect sig s.params [] none) &&
    match s with
    | .aliasDecl _ l _ => bindingOK s.params l
    | _ => true

private theorem inspectSentence_ok (sig : Signature) (s : Sentence)
    (h : inspectSentence sig s = true) :
    bound s = true ∧ (patterns s).all (namesOK sig) = true ∧
      (patterns s).all (Pat.every (nodeOK sig s.params)) = true := by
  simp only [inspectSentence, bound, Bool.and_eq_true, List.all_eq_true] at *
  have ok := fun p hp => inspect_pattern sig s.params p (h.1.2 p hp)
  exact ⟨⟨⟨h.1.1, fun p hp => (ok p hp).1⟩, h.2⟩, fun p hp => (ok p hp).2.1,
    fun p hp => (ok p hp).2.2⟩

private def definitionChecksFused (d : Definition) : List Check :=
  let scopes := d.modules.map fun m => (Signature.ofModule d m.name, m.sentences)
  let across := fun (p : Signature → Sentence → Bool) =>
    scopes.all fun pair => pair.2.all (p pair.1)
  let ok := across inspectSentence
  [⟨"kore:empty-definition", !d.modules.isEmpty⟩,
   ⟨"kk:t414-duplicate-declaration", uniqueNames d⟩,
   ⟨"kk:t418-variable-binding", ok || d.modules.all fun m => m.sentences.all bound⟩,
   ⟨"kk:t415-import-order", importsOK [] d.modules⟩,
   ⟨"kk:t416-undeclared-in-scope", across fun sig s => (declSorts s).all (sig.sortOK s.params)⟩,
   ⟨"kk:t417-undeclared-use", ok || across fun sig s => (patterns s).all (namesOK sig)⟩,
   ⟨"kk:t412-ill-sorted-application", ok || across fun sig s =>
     (patterns s).all (Pat.every (nodeOK sig s.params))⟩,
   ⟨"kk:t751-string-literal-pattern", across fun _ => aliasBodyOK⟩,
   ⟨"kk:t419-alias-sentence", across aliasOK⟩]

@[csimp] theorem definitionChecks_eq_fused : @definitionChecks = @definitionChecksFused := by
  funext d
  unfold definitionChecks definitionChecksFused
  dsimp only
  cases h : (d.modules.map fun m => (Signature.ofModule d m.name, m.sentences)).all
      (fun pair => pair.2.all (inspectSentence pair.1)) with
  | false => rfl
  | true =>
    simp only [List.all_eq_true, List.forall_mem_map] at h
    have ok := fun m hm s hs => inspectSentence_ok _ _ (h m hm s hs)
    simp only [Bool.true_or, List.cons.injEq, Check.mk.injEq, true_and, and_true,
      List.all_eq_true, List.forall_mem_map]
    exact ⟨fun m hm s hs => (ok m hm s hs).1,
      fun m hm s hs => List.all_eq_true.mp (ok m hm s hs).2.1, fun m hm s hs => List.all_eq_true.mp (ok m hm s hs).2.2⟩

def requestChecks (x : Request) : List Check :=
  let sig := x.signature
  [⟨"kk:t462-requested-module-absent", x.definition.modules.any fun m => m.name == x.root⟩,
   ⟨"kk:t751-string-literal-pattern", (sig.axioms.filter theoryBody).all fun f => (sig.result? f.body).isSome⟩,
   ⟨"kk:t463-start-not-valid-pattern", patternOK sig [] x.start⟩,
   ⟨"kk:t481-recursive-alias", terminating x sig⟩,
   ⟨"kk:t409-priority-not-numeral", !PriorityPair.differs x sig⟩,
   ⟨Point.outside.entry, domainOK x⟩]

def Passes (cs : List Check) : Prop := ∀ c ∈ cs, c.ok = true

def Across (d : Definition) (P : Signature → Sentence → Prop) : Prop :=
  ∀ m ∈ d.modules, ∀ s ∈ m.sentences, P (Signature.ofModule d m.name) s

/-- The conditions are universal over the text, independent of the choice
    of module to evaluate and of the order in which failures are reported. -/
def Valid (d : Definition) : Prop :=
  d.modules ≠ [] ∧ uniqueNames d = true ∧
  (∀ m ∈ d.modules, ∀ s ∈ m.sentences, bound s = true) ∧
  importsOK [] d.modules = true ∧
  Across d (fun sig s => ∀ t ∈ declSorts s, sig.sortOK s.params t = true) ∧
  Across d (fun sig s => ∀ p ∈ patterns s, namesOK sig p = true) ∧
  Across d (fun sig s => ∀ p ∈ patterns s, p.every (nodeOK sig s.params) = true) ∧
  Across d (fun _ s => aliasBodyOK s = true) ∧
  Across d (fun sig s => aliasOK sig s = true)

def Answerable (x : Request) : Prop := Valid x.definition ∧ Passes (requestChecks x)

def firstFailure : List Check → Option String
  | [] => none
  | c :: cs => if c.ok then firstFailure cs else some c.entry

def refusal (x : Request) : Option String :=
  firstFailure (definitionChecks x.definition ++ requestChecks x)

theorem definitionChecks_iff (d : Definition) : Passes (definitionChecks d) ↔ Valid d := by
  simp only [Passes, definitionChecks, Valid, Across, List.forall_mem_cons,
    List.all_eq_true, List.forall_mem_map]
  simp

theorem firstFailure_none (cs : List Check) : firstFailure cs = none ↔ Passes cs := by
  induction cs with
  | nil => simp [firstFailure, Passes]
  | cons c cs ih =>
    unfold Passes at ih ⊢
    cases h : c.ok <;> simp [firstFailure, h, ih]

inductive First : List Check → String → Prop where
  | here {c : Check} {cs} : c.ok = false → First (c :: cs) c.entry
  | later {c : Check} {cs id} : c.ok = true → First cs id → First (c :: cs) id

theorem firstFailure_some (cs : List Check) (id : String) :
    firstFailure cs = some id ↔ First cs id := by
  constructor
  · induction cs with
    | nil => simp [firstFailure]
    | cons c cs ih =>
      cases h : c.ok with
      | false =>
        intro he
        simp [firstFailure, h] at he
        subst id
        exact .here h
      | true =>
        intro he
        exact .later h (ih (by simpa [firstFailure, h] using he))
  · intro h
    induction h with
    | here hf => simp [firstFailure, hf]
    | later ht _ ih => simp [firstFailure, ht, ih]

theorem refusal_none (x : Request) : refusal x = none ↔ Answerable x := by
  rw [refusal, firstFailure_none, Answerable, ← definitionChecks_iff]
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append_left _ hc),
      fun c hc => h c (List.mem_append_right _ hc)⟩
  · intro h c hc
    cases List.mem_append.mp hc with
    | inl hl => exact h.1 c hl
    | inr hr => exact h.2 c hr

def validate (d : Definition) : Bool := (firstFailure (definitionChecks d)).isNone

theorem validate_iff (d : Definition) : validate d = true ↔ Valid d := by
  rw [validate, Option.isNone_iff_eq_none, firstFailure_none, definitionChecks_iff]

instance (d : Definition) : Decidable (Valid d) :=
  decidable_of_iff (validate d = true) (validate_iff d)

instance (x : Request) : Decidable (Answerable x) :=
  decidable_of_iff (refusal x = none) (refusal_none x)

end KoreLean.P1
