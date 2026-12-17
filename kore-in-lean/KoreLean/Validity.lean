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

/-- An inner binder shadows all uses of the same kind and name for condition 5. -/
def bindingOK (params : List String) (p : Pat) : Bool :=
  let check : Pat → List (List Var → Bool) → List Var → Bool := fun q cs env =>
    q.localSorts.all (paramsOK params) &&
      match q with
      | .var x =>
        match env.find? (Var.sameName x) with
        | some y => y.ty == x.ty
        | none => true
      | .bind _ _ x _ => cs.all fun c => c (x :: env)
      | _ => cs.all fun c => c env
  p.fold check []

def namesOK (sig : Signature) : Pat → Bool := Pat.every fun p =>
  p.localSorts.all (KSort.fold (fun _ => true) fun n xs => sig.sorts.contains n && xs.all id) &&
    match p with
    | .app h _ => sig.symbols.contains h.name
    | _ => true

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
