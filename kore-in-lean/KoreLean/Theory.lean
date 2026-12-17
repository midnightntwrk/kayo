import KoreLean.Theory.Attributes
import KoreLean.BoundaryAliases
import KoreLean.Theory.EquationOrder

namespace KoreLean.Units

/-- t100(2). Each instance uses the same lower sort on the two sides. -/
def pair (d : SymbolDecl) (e : String) (a s : KSort) : List Formula :=
  let x := Pat.var ⟨"K", s, false⟩
  let cast := fun t => if s == t then x else Pat.app (injection s t).head [x]
  let unit := Pat.app ⟨e, []⟩ []
  let operand := cast a
  [[operand, unit], [unit, operand]].map fun args =>
    ⟨["R"], .cmp .eq d.result (.var "R") (.app ⟨d.name, []⟩ args) (cast d.result), []⟩

def through (edges : List (KSort × KSort)) (a r : KSort) : List KSort :=
  if a == r then [a]
  else
    let as' := lower edges a
    let rs := lower edges r
    if as'.contains r || rs.contains a then [] else as'.filter rs.contains

def lawsFor (sig : Signature) (edges : List (KSort × KSort)) (d : SymbolDecl) : List Formula :=
  match d.args, d.attrs.filterMap unitForm with
  | [a,b], [n] =>
    if d.params.isEmpty && a == b && sig.declarations.any (fun e =>
        e.name == n && e.params.isEmpty && e.args.isEmpty && e.result == a) then
      (through edges a d.result).flatMap (pair d n a)
    else []
  | _, _ => []

def laws (sig : Signature) : List Formula :=
  let edges := subsortEdges sig
  (sig.declarations.filter (fun d => hasUnit d.attrs)).flatMap (lawsFor sig edges)

def Holds (sig : Signature) (M : Model) : Prop :=
  ∀ f ∈ laws sig, P1.patternOK sig f.params f.body = true → M.Satisfies sig f

theorem absent {sig : Signature} {M : Model}
    (none : ∀ d ∈ sig.declarations, hasUnit d.attrs = false) : Holds sig M := by
  intro f mem
  obtain ⟨d, hd, _⟩ := List.mem_flatMap.mp mem
  obtain ⟨src, mark⟩ := List.mem_filter.mp hd
  exact False.elim (Bool.false_ne_true ((none d src).symm.trans mark))

/-- The unit convention reads the attribute in its declared form only. -/
theorem lawsFor_formless {sig : Signature} {edges : List (KSort × KSort)} {d : SymbolDecl}
    (none : lawForm d = false) : lawsFor sig edges d = [] := by
  unfold lawsFor
  split
  next a b n _ shape =>
    simp [lawForm, hasUnit, shape] at none
  next => rfl

theorem formless {sig : Signature} {M : Model}
    (none : ∀ d ∈ sig.declarations, lawForm d = false) : Holds sig M := by
  intro f mem
  obtain ⟨d, hd, hit⟩ := List.mem_flatMap.mp mem
  obtain ⟨src, _⟩ := List.mem_filter.mp hd
  rw [lawsFor_formless (none d src)] at hit
  contradiction

theorem of_clear {sig : Signature} {M : Model} (clean : unopposed sig = true) : Holds sig M := by
  apply formless
  intro d hd
  obtain ⟨s, source, eq⟩ := List.mem_filterMap.mp hd
  cases s with
  | symbol a =>
    have same : a = d := Option.some.inj eq
    subst a
    have ok := List.all_eq_true.mp clean _ source
    change (!lawForm d && !d.hooked && (!hasAttr d.attrs "sortInjection" && (!bare d.attrs "constructor" || stableConstructor d))) = true at ok
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
    exact ok.1.1
  | _ => contradiction

end KoreLean.Units

namespace KoreLean.CellErratum

inductive Exclusion where
  | cell (source : Formula) (witness : Witness)
  | repair (source : Formula) (expanded : Pat) (entry : String)
  deriving Repr, Inhabited

def Exclusion.ruling : Exclusion → String
  | .cell .. => entry
  | .repair _ _ key => key

abbrev receipt := Exclusion.cell

structure Plan where
  sorts : List SortDecl
  symbols : List SymbolDecl
  aliases : Boundary.AliasTable
  index : Std.HashMap String SymbolDecl
  edges : List (KSort × KSort)

/-- Declaration and alias resolution use only the selected import closure. -/
def plan (sig : Signature) : Plan :=
  let sorts := sig.sentences.filterMap fun
    | .sortDecl d => some d
    | _ => none
  let aliases := sig.sentences.filterMap fun
    | .aliasDecl d l r => some (d.name, d, l, r)
    | _ => none
  ⟨sorts, sig.declarations, aliases,
    sig.declarations.foldl (fun m d => m.insert d.name d) {},
    subsortEdges sig⟩

def Plan.library (p : Plan) (s : KSort) : Bool :=
  p.sorts.any fun d =>
    s == .app d.name [] && d.params.isEmpty && d.attrs.contains (CellCollection.hook "SET.Set") &&
    d.attrs.any fun
      | .app ⟨"element", []⟩ [.app ⟨name, []⟩ []] =>
        (p.index[name]?).any fun e => e.params.isEmpty && e.result == s &&
          e.args == [CellCollection.item]
      | _ => false

/-- Together t35 and t207 exhaust the homogeneous SET.concat profiles. -/
def Plan.idempotency? (p : Plan) (params : List String) : Pat → Option String
  | .cmp .eq s (.var r) (.app h [.var x, .var y]) (.var z) => do
    guard (params == [r] && !x.isSet && x == y && y == z && x.ty == s)
    let d ← p.symbols.find? (fun d => d.name == h.name)
    guard (d.params.length == h.sorts.length && d.attrs.contains (CellCollection.hook "SET.concat") &&
      decide (d.operation h.sorts = ⟨h, [s,s], s⟩))
    return if p.library s then "kk:t35-set-concat-overlap" else "kk:t207-hook-result-sort"
  | _ => none

/-- At a void profile even a written no-confusion sentence remains a fact.
    At an open profile the erratum can apply without licensing a reduction. -/
def Plan.unitPossible (p : Plan) (h : Head) : Bool :=
  (p.index[h.name]?).any fun d =>
    d.params.isEmpty && (d.attrs.filterMap unitForm).any fun name =>
        (p.index[name]?).any fun e =>
          e.params.isEmpty && e.args.isEmpty && d.args.zipIdx.any fun (a,i) =>
            (lower p.edges a).contains e.result && d.args.zipIdx.any fun (b,j) =>
              i != j && ((lower p.edges b).contains d.result ||
                (lower p.edges b).any (lower p.edges d.result).contains)

def Plan.variables (p : Plan) (s : KSort) (h : Head) (args : List Pat) : Bool :=
  h.sorts.isEmpty && (p.index[h.name]?).any fun d =>
    d.params.isEmpty && d.result == s && (Boundary.elementArgs args).any fun vs =>
      vs.map Var.ty == d.args

def Plan.premise (p : Plan) (s : KSort) (h g : Head) (xs ys : List Pat) : Bool :=
  p.variables s h xs && p.variables s g ys &&
    (xs ++ ys).eraseDups.length == xs.length + ys.length &&
    (p.unitPossible h || p.unitPossible g)

def Plan.unitConflict (p : Plan) : Pat → Bool
  | .un .neg s (.bin .conj u (.app h xs) (.app g ys)) =>
    s == u && p.premise s h g xs ys
  | .bin .imp s (.bin .conj u (.app h xs) (.app g ys)) (.app k zs) =>
    s == u && h == g && g == k && p.premise s h g xs ys &&
      xs.length == ys.length && zs.length == xs.length &&
      (zs.zip (xs.zip ys)).all fun
        | (.bin .conj a x y, .var v, w) => a == v.ty && x == .var v && y == w
        | _ => false
  | _ => false

def possible : Pat → Bool
  | .bin .disj .. | .app .. | .un .neg .. | .cmp .eq .. | .bin .imp _ _ (.app ..) => true
  | _ => false

def Plan.expansion (p : Plan) (f : Formula) : Except Boundary.Reason Pat :=
  Boundary.expandBody p.aliases ⟨⟨"", none⟩, f⟩

def Plan.classify (p : Plan) (f : Formula) (q : Pat) : Option Exclusion :=
  match direct? p.sorts p.symbols f.params q with
  | some w => some (receipt f w)
  | none =>
    if f.params.isEmpty && p.unitConflict q then some (.repair f q "kk:t100-ctor-unit")
    else (p.idempotency? f.params q).map (.repair f q)

def Plan.inspect (p : Plan) (f : Formula) : Except Boundary.Reason (Option Exclusion) :=
  if possible f.body then
    match p.expansion f with
    | .error why => .error why
    | .ok q => .ok (p.classify f q)
  else .ok none

def inspect (sig : Signature) : Formula → Except Boundary.Reason (Option Exclusion) :=
  (plan sig).inspect

/-- The model reader excludes only a confirmed instance. It cannot use
    expansion failure as permission to discard a written sentence. -/
def kept (sig : Signature) (f : Formula) : Bool :=
  match inspect sig f with
  | .ok (some _) => false
  | _ => true

/-- A fact index must positively establish retention. Expansion failure
    is *neither* an exclusion *nor* a certificate of retention. -/
def Plan.retained (p : Plan) (f : Formula) : Bool :=
  match p.inspect f with
  | .ok none => true
  | _ => false

def retained (sig : Signature) (f : Formula) : Bool := (plan sig).retained f

/-- Exclusions retain their source. Likewise keep the input with each
    expansion failure, since the flattened Signature has no source sites. -/
def audit (sig : Signature) : List (Except (Formula × Boundary.Reason) Exclusion) :=
  let p := plan sig
  sig.axioms.filterMap fun f =>
    match p.inspect f with
    | .ok none => none
    | .ok (some e) => some (.ok e)
    | .error why => some (.error (f, why))

variable {sig : Signature} {f : Formula}

theorem kept_of_retained (ok : retained sig f = true) : kept sig f = true := by
  unfold kept
  unfold retained Plan.retained at ok
  change (match inspect sig f with | .ok none => true | _ => false) = true at ok
  cases h : inspect sig f with
  | error _ => rfl
  | ok answer =>
    rw [h] at ok
    cases answer <;> first | rfl | contradiction

end KoreLean.CellErratum

namespace KoreLean

/-- Catalogue-dependent parts of the theory. A deployment supplies these once
    for all inputs. Extra laws may constrain a model but cannot delete axioms. -/
structure Standard where
  admissible : Choice → Prop
  hooks : Signature → Choice → Theory
  conventions : Signature → Choice → Theory
  /-- A standard may determine a priority left unspecified by the marks.
      None leaves it to the interpretation, independently for each axiom. -/
  unresolvedPriority : Choice → Formula → Option Nat

/-- Keep the caller's admissibility and priority policies and impose
    only KoreLean's explicit laws. No additional hook or convention axioms. -/
def Standard.withoutExtras (admitChoice : Choice → Prop)
    (priority : Choice → Formula → Nat) : Standard :=
  ⟨admitChoice, fun _ _ _ => True, fun _ _ _ => True, fun c f => some (priority c f)⟩

def isRule : Pat → Bool
  | .bin .rewrites .. => true
  | _ => false

def asserted (f : Formula) : Bool :=
  !isRule f.body && !simplificationAttr f.attrs

def CellErratum.Plan.fact (p : CellErratum.Plan) (f : Formula) : Bool :=
  asserted f && (p.retained f && (EquationOrder.lhs? f.body).isNone)

/-- A positive fact must survive the compiler repairs. In particular a
    failed alias expansion does not justify indexing a no-junk assertion. -/
def factAxiom (sig : Signature) (f : Formula) : Bool :=
  (CellErratum.plan sig).fact f

/-- Theory before imposing transition closure. A top-level rewrite axiom is read
    by the priority and result restrictions in Rewriting. -/
structure ModelsText (std : Standard) (sig : Signature) (c : Choice)
    (unstated : Formula → Nat) (M : Model) : Prop where
  sorted : M.Sorted sig
  sentences : ∀ f ∈ sig.axioms, asserted f = true → CellErratum.kept sig f = true →
    EquationOrder.Holds sig c (EquationOrder.rank (std.unresolvedPriority c) unstated c) M f
  aliases : ∀ d l r, Sentence.aliasDecl d l r ∈ sig.sentences → M.Defines sig d l r
  attributes : AttributeLaws sig c M
  units : Units.Holds sig M
  injections : M.InjectionLaws sig
  builtin : std.hooks sig c M
  extra : std.conventions sig c M

theorem ModelsText.fact {std : Standard} {sig : Signature} {c : Choice} {M : Model}
    {unstated : Formula → Nat}
    (text : ModelsText std sig c unstated M) (f : Formula) (hf : f ∈ sig.axioms)
    (ha : factAxiom sig f = true) : M.Satisfies sig f := by
  simp only [factAxiom, CellErratum.Plan.fact, Bool.and_eq_true, Option.isNone_iff_eq_none] at ha
  exact (text.sentences f hf ha.1 (CellErratum.kept_of_retained (sig := sig) ha.2.1)).other ha.2.2

theorem written_entails {std : Standard} {sig : Signature} {c : Choice} {f : Formula}
    (unstated : Formula → Nat) (hf : f ∈ sig.axioms) (ha : factAxiom sig f = true) :
    Entails (ModelsText std sig c unstated) (fun M => M.Satisfies sig f) :=
  fun _ h => h.fact f hf ha

end KoreLean
