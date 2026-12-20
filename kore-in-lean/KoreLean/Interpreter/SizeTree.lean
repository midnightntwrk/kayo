import KoreLean.Interpreter.Rounds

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

mutual
  def measure (cache : List SizeTree) (p : Pat) (limit : Nat) :
      Option {t : SizeTree // t.nodes = p.nodeCount ∧ t.nodes ≤ limit} :=
    match p with
    | .app h args =>
      match he : cache.find? (·.term == Pat.app h args) with
      | some hit =>
        have matched := List.find?_some he
        if ok : hit.nodes ≤ limit then
          some ⟨hit, hit.exactSize.trans (congrArg Pat.nodeCount (eq_of_beq matched)), ok⟩
        else none
      | none => do
        if hpos : 0 < limit then
          let ⟨(left,cs),count⟩ ← measureArgs cache args (limit - 1)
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

  def measureArgs (cache : List SizeTree) (ps : List Pat) (limit : Nat) :
      Option {res : Nat × List SizeTree // Pat.argsCount ps + res.1 = limit} :=
    match ps with
    | [] => some ⟨(limit, []), Nat.zero_add _⟩
    | p :: rest => do
      let ⟨child,eq,le⟩ ← measure cache p limit
      let ⟨(left, cs),count⟩ ← measureArgs cache rest (limit - child.nodes)
      return ⟨(left, child :: cs), by
        change p.nodeCount + Pat.argsCount rest + left = limit
        dsimp at count
        omega⟩
  termination_by structural ps
end
end SizeTree

end KoreLean.Exec.Context
