import KoreLean.Builtins.Equality.Separation
import KoreLean.Builtins.Equality.Conditional
import KoreLean.Builtins.RangeMap.Ranges

namespace KoreLean.Builtin.Equality

open Collections (Value Named named_for)

def kSort : KSort := .app "SortK" []

def name (negated : Bool) : String := if negated then "KEQUAL.ne" else "KEQUAL.eq"

def answer (negated same : Bool) : Bool := if negated then !same else same

/-- t32, t453, t454. Equality is identity of model elements. The
    conditional is polymorphic with one sort shared by both branches
    and the result. All three are strict KORE applications. -/
structure Operations (sig : Signature) (M : Model) : Prop where
  equality : ∀ negated h s, Named sig h [kSort,kSort] s (name negated) →
    domainName? sig s = some booleans.hook →
    ∀ r : Representation booleans M s, ∀ x y, M.carrier kSort x → M.carrier kSort y →
    ∀ same : Bool, (same = true ↔ x = y) →
    ∀ z, M.rel h [x,y] z ↔ r.encode (answer negated same) = z
  branch : ∀ h t s, Named sig h [t,s,s] s "KEQUAL.ite" →
    domainName? sig t = some booleans.hook →
    ∀ r : Representation booleans M t, ∀ (a : Bool) x y, M.carrier s x → M.carrier s y →
    ∀ z, M.rel h [r.encode a,x,y] z ↔ (if a then x else y) = z

namespace Runtime

variable {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M} {c : Call}

def equal (u : Runtime) (negated : Bool) (c : Call) : Result :=
  match c.args with
  | [p,q] =>
    if c.op.args = [kSort,kSort] ∧ domainName? u.sig c.op.result = some booleans.hook ∧
        u.accept kSort p = true ∧ u.accept kSort q = true then
      match u.compare p q with
      | none => .unknown
      | some same => .value (.dv c.op.result (toString (answer negated same)))
    else .unknown
  | _ => .unknown

theorem equal_correct (b : Basis u choice M ρ) (laws : Operations u.sig M)
    (checked : CheckedCall u.sig c) {negated : Bool} (key : c.key = name negated) :
    CorrectResult M ρ c (u.equal negated c) := by
  unfold equal
  split
  next p q args =>
    split
    next yes =>
      obtain ⟨types,out,lp,lq⟩ := yes
      obtain ⟨x,tx,vx⟩ := b.accepted lp
      obtain ⟨y,ty,vy⟩ := b.accepted lq
      obtain ⟨r⟩ := b.laws.scalar.bools _ checked.output out
      cases result : u.compare p q with
      | none => exact True.intro
      | some same =>
        have eq := b.compare lp lq result vx vy
        have value := laws.equality negated _ _ (named_for checked types rfl key) out r x y tx ty same eq
        intro z
        rw [args]
        exact (vx.binary vy _ z).trans ((value z).trans
          ((Scalar.Spells.printBool (answer negated same)).denotes r ρ z).symm)
    next => exact True.intro
  next => exact True.intro

def branchWith (live : Pat → Bool) (u : Runtime) (c : Call) : Result :=
  match c.args with
  | [.dv t text,p,q] =>
    if c.op.args = [t,c.op.result,c.op.result] ∧ domainName? u.sig t = some booleans.hook ∧
        p.every (P1.nodeOK u.sig []) = true ∧ q.every (P1.nodeOK u.sig []) = true then
      match Scalar.bool? text with
      | none => .unknown
      | some a =>
        if live (if a then q else p) || requiresTerm (if a then q else p) (if a then p else q)
        then .value (if a then p else q) else .unknown
    else .unknown
  | _ => .unknown

theorem branchWith_correct {live : Pat → Bool}
    (existsValue : ∀ {p : Pat}, p.every (P1.nodeOK u.sig []) = true →
      live p = true → Inhabits (M.denotes ρ p)) (b : Basis u choice M ρ) (laws : Operations u.sig M)
    (checked : CheckedCall u.sig c) (key : c.key = "KEQUAL.ite") :
    CorrectResult M ρ c (branchWith live u c) := by
  unfold branchWith
  split
  next t text p q args =>
    split
    next yes =>
      obtain ⟨types,domain,lp,lq⟩ := yes
      have profile := checked.profile
      rw [types,args] at profile
      change [some t,u.sig.result? p,u.sig.result? q] =
        [some t,some c.op.result,some c.op.result] at profile
      have tail := (List.cons.inj profile).2
      have sp : u.sig.result? p = some c.op.result := (List.cons.inj tail).1
      have sq : u.sig.result? q = some c.op.result := (List.cons.inj (List.cons.inj tail).2).1
      have hp := b.sorted.of_every _ _ lp sp ρ b.typed
      have hq := b.sorted.of_every _ _ lq sq ρ b.typed
      have good : u.sig.sortOK [] t = true :=
        List.all_eq_true.mp checked.operands t (by rw [types]; simp)
      obtain ⟨r⟩ := b.laws.scalar.bools _ good domain
      cases token : Scalar.bool? text with
      | none => exact True.intro
      | some a =>
        dsimp only
        by_cases ok : (live (if a then q else p) || requiresTerm (if a then q else p) (if a then p else q)) = true
        · rw [ite_eq_left ok]
          have test : Value M ρ (.dv t text) (r.encode a) := (Scalar.Spells.bool token).denotes r ρ
          have law := laws.branch _ _ _ (named_for checked types rfl key) domain r a
          have typed : (if a then q else p).every (P1.nodeOK u.sig []) = true := by
            split <;> assumption
          intro z
          rw [args]
          refine (conditional (a := a) (p := p) (q := q) test hp hq law z).trans
            ⟨And.left, fun hz => ⟨hz, ?_⟩⟩
          rcases Bool.or_eq_true_iff.mp ok with live | sub
          · exact existsValue typed live
          · exact requiresTerm_sound _ sub ⟨z,hz⟩
        · rw [ite_eq_right ok]; exact True.intro
    next => exact True.intro
  next => exact True.intro

def branch (u : Runtime) (c : Call) : Result := branchWith u.populated u c

theorem branch_correct (b : Basis u choice M ρ) (laws : Operations u.sig M)
    (checked : CheckedCall u.sig c) (key : c.key = "KEQUAL.ite") :
    CorrectResult M ρ c (u.branch c) :=
  branchWith_correct (live := u.populated) b.populated b laws checked key

end Runtime
end KoreLean.Builtin.Equality
