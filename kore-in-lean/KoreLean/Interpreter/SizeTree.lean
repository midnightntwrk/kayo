import KoreLean.Interpreter.Rounds
import Std.Data.HashMap.Lemmas

namespace KoreLean.Pat

def argsCount (ps : List Pat) := (foldList (fun _ ns => ns.sum + 1) ps).sum

mutual
  theorem consume_count (p : Pat) (n left : Nat) (ok : p.consume n = some left) :
      p.nodeCount + left = n := by
    cases n with
    | zero => simp [consume] at ok
    | succ n =>
      cases p with
      | app h ps =>
        have ih := consumeArgs_count ps n left ok
        change argsCount ps + 1 + left = n + 1
        omega
      | un _ _ q | test _ _ _ q | bind _ _ _ q =>
        have ih := consume_count q n left ok
        simp [nodeCount, fold] at ih ⊢
        omega
      | bin _ _ q r | cmp _ _ _ q r =>
        rw [consume] at ok
        obtain ⟨k,hq,hr⟩ := Option.bind_eq_some_iff.mp ok
        have a := consume_count q n k hq
        have b := consume_count r k left hr
        simp [nodeCount, fold] at a b ⊢
        omega
      | _ => simp [consume] at ok; simp [nodeCount, fold, ok, Nat.add_comm]
  termination_by structural p
  theorem consumeArgs_count (ps : List Pat) (n left : Nat) (ok : consumeArgs ps n = some left) :
      argsCount ps + left = n := by
    cases ps with
    | nil => simp [consumeArgs] at ok; simp [argsCount, foldList, ok]
    | cons p ps =>
      rw [consumeArgs] at ok
      obtain ⟨k,hp,ht⟩ := Option.bind_eq_some_iff.mp ok
      have a := consume_count p n k hp
      have b := consumeArgs_count ps k left ht
      change (p.nodeCount + argsCount ps) + left = n
      omega
  termination_by structural ps
end

end KoreLean.Pat

namespace KoreLean.Exec.Context

/-- A checked argument can be passed on whole, wrapped in constructors or
    deconstructed by the next equation. Retain its application spine so
    each occurrence still costs its full size against the expansion cap. -/
inductive SizeTree where
  | node (term : Pat) (nodes : Nat) (exactSize : nodes = term.nodeCount) (children : List SizeTree)

namespace SizeTree

def term : SizeTree → Pat | .node p _ _ _ => p
def nodes : SizeTree → Nat | .node _ n _ _ => n
def children : SizeTree → List SizeTree | .node _ _ _ cs => cs

theorem exactSize (t : SizeTree) : t.nodes = t.term.nodeCount := by
  cases t with | node _ _ h _ => exact h

private def key : Nat → Pat → UInt64
  | 0, _ => 0
  | n + 1, .app h ps => (ps.take 4).foldl (fun k p => mixHash k (key n p)) (hash h.name)
  | _, .var x => hash x.name
  | _, .lit t | _, .dv _ t => hash t
  | _, _ => 0

local instance : Hashable Pat := ⟨key 3⟩

def lookup (cache : List SizeTree) (p : Pat) : Option SizeTree :=
  cache.find? (·.term == p)

private def index (cache : List SizeTree) : Std.HashMap Pat SizeTree :=
  cache.foldr (fun t acc => acc.insert t.term t) {}

private theorem index_lookup (cache : List SizeTree) (p : Pat) :
    (index cache)[p]? = lookup cache p := by
  induction cache with
  | nil => simp [index, lookup]
  | cons t ts ih =>
    change ((index ts).insert t.term t)[p]? = (t :: ts).find? (·.term == p)
    rw [Std.HashMap.getElem?_insert, List.find?_cons, ih]
    cases t.term == p <;> rfl

theorem lookup_term {cache : List SizeTree} {p : Pat} {t : SizeTree}
    (hit : lookup cache p = some t) : t.term = p := by
  change cache.find? (·.term == p) = some t at hit
  have matched : (t.term == p) = true := List.find?_some (p := fun x : SizeTree => x.term == p) hit
  exact eq_of_beq matched

abbrev Lookup := { f : Pat → Option SizeTree // ∀ p t, f p = some t → t.term = p }

def Lookup.linear (cache : List SizeTree) : Lookup :=
  ⟨lookup cache, fun _ _ => lookup_term⟩

def Lookup.ofList (cache : List SizeTree) : Lookup :=
  if (cache.drop 8).isEmpty then .linear cache
  else
    let table := index cache
    ⟨fun p => table[p]?, fun p t hit => by
      change (index cache)[p]? = some t at hit
      rw [index_lookup] at hit
      exact lookup_term hit⟩

theorem Lookup.ofList_eq (cache : List SizeTree) : Lookup.ofList cache = Lookup.linear cache := by
  by_cases small : (cache.drop 8).isEmpty = true
  · rw [Lookup.ofList, ite_eq_left small]
  · rw [Lookup.ofList, ite_eq_right small]
    exact Subtype.ext (funext (index_lookup cache))

mutual
  def measureWith (cache : Lookup) (p : Pat) (limit : Nat) :
      Option {t : SizeTree // t.nodes = p.nodeCount ∧ t.nodes ≤ limit} :=
    match p with
    | .app h args =>
      match he : cache.val (.app h args) with
      | some hit =>
        have matched := cache.property _ _ he
        if ok : hit.nodes ≤ limit then
          some ⟨hit, hit.exactSize.trans (congrArg Pat.nodeCount matched), ok⟩
        else none
      | none => do
        if hpos : 0 < limit then
          let ⟨(left,cs),count⟩ ← measureArgsWith cache args (limit - 1)
          have eq : limit - left = (Pat.app h args).nodeCount := by
            change limit - left = Pat.argsCount args + 1
            dsimp at count
            omega
          return ⟨.node (.app h args) (limit - left) eq cs,eq,Nat.sub_le ..⟩
        else none
    | q =>
      match ok : q.consume limit with
      | some left =>
        have eq : limit - left = q.nodeCount := by have := Pat.consume_count q limit left ok; omega
        some ⟨.node q (limit - left) eq [],eq,Nat.sub_le ..⟩
      | none => none
  termination_by structural p

  def measureArgsWith (cache : Lookup) (ps : List Pat) (limit : Nat) :
      Option {res : Nat × List SizeTree // Pat.argsCount ps + res.1 = limit} :=
    match ps with
    | [] => some ⟨(limit, []), Nat.zero_add _⟩
    | p :: rest => do
      let ⟨child,eq,le⟩ ← measureWith cache p limit
      let ⟨(left, cs),count⟩ ← measureArgsWith cache rest (limit - child.nodes)
      return ⟨(left, child :: cs), by
        change p.nodeCount + Pat.argsCount rest + left = limit
        dsimp at count
        omega⟩
  termination_by structural ps
end
def measure (cache : List SizeTree) (p : Pat) (limit : Nat) :
    Option {t : SizeTree // t.nodes = p.nodeCount ∧ t.nodes ≤ limit} :=
  measureWith (Lookup.linear cache) p limit

def measureArgs (cache : List SizeTree) (ps : List Pat) (limit : Nat) :
    Option {res : Nat × List SizeTree // Pat.argsCount ps + res.1 = limit} :=
  measureArgsWith (Lookup.linear cache) ps limit

private def measureIndexed (cache : List SizeTree) := measureWith (Lookup.ofList cache)

@[csimp] private theorem measure_eq_indexed : @measure = @measureIndexed := by
  funext cache p limit
  rw [measureIndexed, Lookup.ofList_eq]
  rfl

private def measureArgsIndexed (cache : List SizeTree) := measureArgsWith (Lookup.ofList cache)

@[csimp] private theorem measureArgs_eq_indexed : @measureArgs = @measureArgsIndexed := by
  funext cache ps limit
  rw [measureArgsIndexed, Lookup.ofList_eq]
  rfl

end SizeTree

end KoreLean.Exec.Context
