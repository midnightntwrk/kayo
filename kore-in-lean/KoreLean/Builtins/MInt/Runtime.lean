import KoreLean.Builtins.MInt.Graph

namespace KoreLean.Builtin.MInt

open Collections (Value named_for)

structure Runtime where
  sig : Signature
  rs : Readings

structure Basis (u : Runtime) (choice : Choice) (M : Model) (c : Call) : Prop where
  laws : Laws u.sig choice M
  selected : ExtendsReadings choice u.rs
  checked : CheckedCall u.sig c

namespace Runtime

variable {u : Runtime} {choice : Choice} {M : Model} {c : Call} {ρ : Valuation M}

def withWidth (u : Runtime) (s : KSort) (use : Nat → Result) : Result :=
  match executableWidth? u.sig u.rs s with
  | some w => use w
  | none => .unknown

theorem withWidth_correct (b : Basis u choice M c) {s : KSort} {use : Nat → Result}
    (step : ∀ w, Width u.sig choice s w → Operations u.sig choice M s w →
      CorrectResult M ρ c (use w)) : CorrectResult M ρ c (u.withWidth s use) := by
  unfold withWidth
  cases resolution : executableWidth? u.sig u.rs s with
  | none => exact True.intro
  | some w =>
    have width := width_sound b.selected resolution
    obtain ⟨g⟩ := b.laws.instances _ _ width
    exact step w width g

def fromInt (u : Runtime) (s : KSort) (i : Int) : Result :=
  match semanticWidth? u.sig u.rs s with
  | none => .unknown
  | some w =>
    if w ≤ maxWidth then emit u.rs s (BitVec.ofInt w i)
    else match i with
      | .ofNat n => emitSmallUnsigned s w n
      | .negSucc _ => .unknown

theorem fromInt_correct (b : Basis u choice M c) (i : Int)
    (step : ∀ w, ∀ g : Operations u.sig choice M c.op.result w,
      ∀ z, M.denotes ρ (.app c.op.head c.args) z ↔ g.rep.encode (BitVec.ofInt w i) = z) :
    CorrectResult M ρ c (u.fromInt c.op.result i) := by
  unfold fromInt
  split
  · exact True.intro
  next w hw =>
    obtain ⟨g⟩ := b.laws.instances _ _ (semanticWidth_sound b.selected hw)
    split
    · exact emit_sound b.selected g.rep _ (step w g)
    cases i with
    | negSucc => exact True.intro
    | ofNat n =>
      apply emitSmallUnsigned_sound b.selected g.rep
      intro x hx
      have eq : BitVec.ofInt w (n : Int) = x := by
        rw [BitVec.ofInt_natCast, ← BitVec.toNat_inj, BitVec.toNat_ofNat, ← hx,
          Nat.mod_eq_of_lt x.isLt]
      rw [← eq]
      exact step w g

def one (u : Runtime) (c : Call) (use : KSort → (w : Nat) → BitVec w → Result) : Result :=
  match c.args with
  | [.dv s t] => u.withWidth s fun w =>
    match parse? u.rs w t with
    | some x => use s w x
    | none => .unknown
  | _ => .unknown

theorem one_correct (b : Basis u choice M c)
    {use : KSort → (w : Nat) → BitVec w → Result}
    (step : ∀ s w, c.op.args = [s] → ∀ g : Operations u.sig choice M s w,
      ∀ x : BitVec w, SameRegion (M.denotes ρ (.app c.op.head c.args))
        (M.rel c.op.head [g.rep.encode x]) → CorrectResult M ρ c (use s w x)) :
    CorrectResult M ρ c (u.one c use) := by
  unfold one
  split
  next s t args =>
    apply withWidth_correct b
    intro w _ g
    cases parsed : parse? u.rs w t with
    | none => exact True.intro
    | some x =>
      apply step s w (b.checked.unary args) g x
      rw [args]
      have val : Value M ρ (.dv s t) (g.rep.encode x) := (spells b.selected parsed).denotes g.rep ρ
      exact val.unary _
  next => exact True.intro

def two (u : Runtime) (c : Call)
    (use : KSort → (w : Nat) → BitVec w → BitVec w → Result) : Result :=
  match c.args with
  | [.dv s a, .dv t d] =>
    if s = t then u.withWidth s fun w =>
      match parse? u.rs w a, parse? u.rs w d with
      | some x, some y => use s w x y
      | _, _ => .unknown
    else .unknown
  | _ => .unknown

theorem two_correct (b : Basis u choice M c)
    {use : KSort → (w : Nat) → BitVec w → BitVec w → Result}
    (step : ∀ s w, c.op.args = [s,s] → ∀ g : Operations u.sig choice M s w,
      ∀ x y : BitVec w, SameRegion (M.denotes ρ (.app c.op.head c.args))
        (M.rel c.op.head [g.rep.encode x,g.rep.encode y]) → CorrectResult M ρ c (use s w x y)) :
    CorrectResult M ρ c (u.two c use) := by
  unfold two
  split
  next s a t d args =>
    split
    next same =>
      subst t
      apply withWidth_correct b
      intro w _ g
      split
      next x y first second =>
        apply step s w (b.checked.binary args).1 g x y
        rw [args]
        have left : Value M ρ (.dv s a) (g.rep.encode x) :=
          (spells b.selected first).denotes g.rep ρ
        have right : Value M ρ (.dv s d) (g.rep.encode y) :=
          (spells b.selected second).denotes g.rep ρ
        exact left.binary right _
      next => exact True.intro
    next => exact True.intro
  next => exact True.intro

def unary (u : Runtime) (op : Unary) (c : Call) : Result :=
  u.one c fun s _ x =>
    if c.op.result = s then emit u.rs s (op.eval x) else .unknown

theorem unary_correct (b : Basis u choice M c) {op : Unary} (key : c.key = op.key) :
    CorrectResult M ρ c (u.unary op c) := by
  unfold unary
  apply one_correct b
  intro s w types g x vals
  split
  next out =>
    subst s
    have law := g.unary op _ (named_for b.checked types rfl key) x
    apply emit_sound b.selected g.rep
    intro z
    exact (vals z).trans ((law z).trans (singleton (op.graph_iff x) z))
  next => exact True.intro

def observe (u : Runtime) (op : Observe) (c : Call) : Result :=
  if domainName? u.sig c.op.result = some integers.hook then
    u.one c fun _ _ x => .value (.dv c.op.result (toString (op.measure x)))
  else .unknown

theorem observe_correct (b : Basis u choice M c) {op : Observe} (key : c.key = op.key) :
    CorrectResult M ρ c (u.observe op c) := by
  unfold observe
  split
  next domain =>
    obtain ⟨ri⟩ := b.laws.ints _ b.checked.output domain
    apply one_correct b
    intro s w types g x vals
    have law := g.observe op _ _ (named_for b.checked types rfl key) domain ri x
    exact fun z => (vals z).trans ((law z).trans
      ((Scalar.Spells.printInt (op.measure x)).denotes ri ρ z).symm)
  next => exact True.intro

def compare (u : Runtime) (op : Compare) (c : Call) : Result :=
  if domainName? u.sig c.op.result = some booleans.hook then
    u.two c fun _ _ x y => .value (.dv c.op.result (toString (decide (op.holds x y))))
  else .unknown

theorem compare_correct (b : Basis u choice M c) {op : Compare} (key : c.key = op.key) :
    CorrectResult M ρ c (u.compare op c) := by
  unfold compare
  split
  next domain =>
    obtain ⟨rb⟩ := b.laws.bools _ b.checked.output domain
    apply two_correct b
    intro s w types g x y vals
    have law := g.compare op _ _ (named_for b.checked types rfl key) domain rb x y
      (decide (op.holds x y)) (by rw [decide_eq_true_eq])
    exact fun z => (vals z).trans ((law z).trans
      ((Scalar.Spells.printBool (decide (op.holds x y))).denotes rb ρ z).symm)
  next => exact True.intro

end Runtime
end KoreLean.Builtin.MInt
