import KoreLean.Builtins.MInt.Runtime

namespace KoreLean.Builtin.MInt.Runtime

open Collections (Value named_for)

variable {u : Runtime} {choice : Choice} {M : Model} {c : Call} {ρ : Valuation M}

def binary (u : Runtime) (op : Binary) (c : Call) : Result :=
  u.two c fun s _ x y =>
    if c.op.result = s then
      if op.divides = true ∧ y = 0 then
        if (division.key,"no-value") ∈ u.rs then .undefined
        else if (division.key,"modulus-dividend") ∈ u.rs ∧ op.modulus = true then
          emit u.rs s x
        else .unknown
      else emit u.rs s (op.eval x y)
    else .unknown

theorem binary_correct (b : Basis u choice M c) {op : Binary} (key : c.key = op.key) :
    CorrectResult M ρ c (u.binary op c) := by
  unfold binary
  apply two_correct b
  intro s w types g x y vals
  split
  next out =>
    subst s
    have declared := named_for b.checked types rfl key
    split
    next zero =>
      obtain ⟨divides, eq⟩ := zero
      subst y
      split
      next selected =>
        rintro ⟨z,hz⟩
        exact g.zeroDivisor (b.selected _ _ selected) op _ declared divides x z ((vals z).mp hz)
      next =>
        split
        next yes =>
          apply emit_sound b.selected g.rep
          exact fun z => (vals z).trans
            (g.modulusZero (b.selected _ _ yes.1) op _ declared yes.2 x z)
        next => exact True.intro
    next regular =>
      have law := g.binary op _ declared x y regular
      apply emit_sound b.selected g.rep
      exact fun z => (vals z).trans ((law z).trans (singleton (op.graph_iff x y) z))
  next => exact True.intro

def round (u : Runtime) (c : Call) : Result :=
  u.one c fun _ w x =>
    u.withWidth c.op.result fun v =>
      if w ≠ v then emit u.rs c.op.result (x.setWidth v) else .unknown

theorem round_correct (b : Basis u choice M c) (key : c.key = "MINT.round") :
    CorrectResult M ρ c (u.round c) := by
  unfold round
  apply one_correct b
  intro s w types g x vals
  apply withWidth_correct b
  intro v out h
  split
  next unequal =>
    have law := g.round _ _ _ (named_for b.checked types rfl key) out unequal h.rep x
    apply emit_sound b.selected h.rep
    exact fun z => (vals z).trans ((law z).trans (resultBits (BitVec.toNat_setWidth v x) z))
  next => exact True.intro

def integer (u : Runtime) (c : Call) : Result :=
  match c.args with
  | [.dv s t] =>
    if domainName? u.sig s = some integers.hook then
      match intToken? t with
      | some i => u.withWidth c.op.result fun w => emit u.rs c.op.result (BitVec.ofInt w i)
      | none => .unknown
    else .unknown
  | _ => .unknown

theorem integer_correct (b : Basis u choice M c) (key : c.key = "MINT.integer") :
    CorrectResult M ρ c (u.integer c) := by
  unfold integer
  split
  next s t args =>
    split
    next domain =>
      cases token : intToken? t with
      | none => exact True.intro
      | some i =>
        have types := b.checked.unary args
        have good : u.sig.sortOK [] s = true :=
          List.all_eq_true.mp b.checked.operands _ (by rw [types]; simp)
        obtain ⟨ri⟩ := b.laws.ints s good domain
        have val : Value M ρ (.dv s t) (ri.encode i) := (Scalar.Spells.int token).denotes ri ρ
        apply withWidth_correct b
        intro w _ g
        have law := g.integer _ _ (named_for b.checked types rfl key) domain ri i
        apply emit_sound b.selected g.rep
        intro z
        rw [args]
        exact (val.unary _ z).trans ((law z).trans (resultBits (BitVec.toNat_ofInt i) z))
    next => exact True.intro
  next => exact True.intro

end KoreLean.Builtin.MInt.Runtime
