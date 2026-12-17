import KoreLean.Interpreter.Refute
namespace KoreLean.Rulings.Generation
open Exec Exec.Refute

def generator (sig : Signature) (d : SymbolDecl) :=
  stableConstructor d ||
    (!hasAttr d.attrs "function" && !hookForm d.attrs &&
      (sig.axioms.flatMap overloadPairs).any fun p => d.name == p.1 || d.name == p.2)

def production (sig : Signature) (f : Operation) :=
  ∃ d, Declared sig d f ∧ generator sig d = true

def plain (sig : Signature) :=
  sig.sentences.all fun
    | .sortDecl d => !d.hooked && !hookForm d.attrs && !d.hasDomainValues
    | .ax f => !hasAttr f.conventions "subsort" && !hasAttr f.conventions "overload"
    | .symbol d => !hasAttr d.attrs "overload" && !hasOverload d.attrs
    | .aliasDecl .. => false
    | _ => true

def covered (sig : Signature) (s : KSort) :=
  Anywhere.completeAt sig s && Presentation.unambiguous sig && sig.sortOK [] s && sig.declarations.any fun d =>
    stableConstructor d && (d.operation (List.replicate d.params.length s)).result == s

def generates (c : Choice) :=
  c Point.constructorMeaning.key = "constructors-unless-equated" ∨
  c Point.constructorMeaning.key = "constructors-for-sort"

def free (sig : Signature) (h : Head) :=
  (sig.symbols[h.name]?).any (fun d => constructorTerm d && bare d.attrs "constructor" &&
    !hookForm d.attrs && !lawForm d) &&
  !(sig.axioms.flatMap overloadPairs).any (fun e => e.1 == h.name || e.2 == h.name)

/-- t396 (14) and t710 for signatures without subsorts or domain values.
    A sort at which no constructor states no junk is an unrestricted base. -/
structure Laws (sig : Signature) (c : Choice) (M : Model) : Prop where
  cover : plain sig = true → generates c →
    ∀ s, covered sig s = true → M.NoJunk s (production sig) (fun _ => False)
  finite : plain sig = true → generates c →
    c Point.finiteTerms.key = "generated" → ∀ s, covered sig s = true →
    Included (M.carrier s) (M.Generated (production sig) (fun t _ => covered sig t ≠ true) s)
  instances : plain sig = true → generates c →
    ∀ f g : Operation, sig.profile? f.head = some (f.args,f.result) →
    sig.profile? g.head = some (g.args,g.result) → free sig f.head = true →
    free sig g.head = true → f.head ≠ g.head → f.result = g.result → M.Disjoint f g

def depends (blocked : List KSort) (d : SymbolDecl) :=
  (d.result.ground && !blocked.contains d.result) ||
    d.args.any fun t => t == d.result || (t.ground && blocked.contains t)

def circular (ctx : Context) (blocked : List KSort) :=
  !blocked.isEmpty && blocked.all (covered ctx.sig) &&
    ctx.sig.declarations.all fun d => !generator ctx.sig d || depends blocked d

def sorts (sig : Signature) := sig.sentences.filterMap fun
  | .sortDecl d => if d.params.isEmpty then some (KSort.app d.name []) else none
  | _ => none

def prune (ctx : Context) : Nat → List KSort → List KSort
  | 0, ss => ss
  | n+1, ss =>
    let next := ss.filter fun s => ctx.sig.declarations.all fun d =>
      !generator ctx.sig d || d.result != s || depends ss d
    if next == ss then ss else prune ctx n next

def noBase (ctx : Context) :=
  let possible := (sorts ctx.sig).filter (covered ctx.sig)
  ctx.readings.contains (Point.finiteTerms.key,"generated") &&
    circular ctx (prune ctx possible.length possible)

/-- t396 treats each ground instance as a generator. A written cover
    must account for the full head, including the sort arguments. -/
def omitted (ctx : Context) :=
  ctx.info.covers.any fun (s,hs) =>
    !hs.isEmpty && hs.all (free ctx.sig) && ctx.sig.declarations.any fun d =>
      d.params.length == 1 && constructorTerm d && (sorts ctx.sig).any fun t =>
        let f := d.operation [t]
        free ctx.sig f.head && f.result == s && !hs.contains f.head &&
          f.head.sorts.all (ctx.sig.sortOK []) && f.args.all (ctx.sig.sortOK []) &&
          ctx.sig.profile? f.head == some (f.args,f.result)

def confined (ctx : Context) (s : KSort) (head : Head) :=
  covered ctx.sig s && value ctx s (.app head []) &&
    ctx.sig.declarations.all fun d => !generator ctx.sig d ||
      (d.result.ground && d.result != s) ||
      (d.name == head.name && d.params.isEmpty && d.args.isEmpty && head.sorts.isEmpty)

def different (ctx : Context) (s : KSort) (a b : Pat) :=
  vertex ctx s a && vertex ctx s b && (Conflict.disjoint ctx a b ||
    stated ctx s (.un .neg s (.cmp .eq s s a b)))

def small (ctx : Context) :=
  let cs := constants ctx.sig
  cs.any fun
    | .app h [] => (ctx.sig.result? (.app h [])).any fun s =>
      confined ctx s h && cs.any fun a => cs.any fun b => different ctx s a b
    | _ => false

/-- A written one-value constant that written sentences keep apart from
    every generator of its covered sort. -/
def shut (ctx : Context) (s : KSort) (h : Head) :=
  covered ctx.sig s && ctx.info.functions.contains h &&
    ctx.sig.profile? h == some ([],s) && h.sorts.all (ctx.sig.sortOK []) &&
    ctx.sig.declarations.all fun d => !generator ctx.sig d ||
      (d.result.ground && d.result != s) ||
      (d.params.isEmpty &&
        ctx.sig.profile? (d.operation []).head == some ((d.operation []).args,(d.operation []).result) &&
        (ctx.info.apart.contains ((d.operation []).head,h) ||
          ctx.info.apart.contains (h,(d.operation []).head)))

def excluded (ctx : Context) :=
  (constants ctx.sig).any fun
    | .app h [] => (ctx.sig.result? (.app h [])).any fun s => shut ctx s h
    | _ => false

def eligible (ctx : Context) :=
  plain ctx.sig && ctx.sig.declarations.length ≤ 64 &&
    ctx.sig.declarations.any (fun d => bare d.attrs "constructor") &&
    (ctx.readings.contains (Point.constructorMeaning.key,"constructors-unless-equated") ||
     ctx.readings.contains (Point.constructorMeaning.key,"constructors-for-sort"))

def citations (ctx : Context) : Option (List Entry) :=
  if !eligible ctx then none
  else if noBase ctx then some [.constructorAlone,.finiteTerms]
  else if ctx.sig.rules.isEmpty && (omitted ctx || small ctx || excluded ctx) then
    some [.constructorAlone,.writtenFacts]
  else none

end KoreLean.Rulings.Generation
