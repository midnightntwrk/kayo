import KoreLean.Interpreter.Normalize

namespace KoreLean.Exec.Normalize
open Context

variable {α β : Type} {m : GroundM α} {v : α} {ctx : Context} {cap : Nat}

def Returns (m : GroundM α) (a : GroundAllowance) (v : α) (b : GroundAllowance) : Prop :=
  m.run a = .ok (v, b)

/-- The same pass either blocks a probe or returns with a fixed local
    truncation bit, independently of the caller's remaining budgets. -/
private def Tracks (a : GroundAllowance) (v : α) (cost : Nat) (signal : Option Bool) :
    Except GroundCut (α × GroundAllowance) → Prop
  | .ok (y,b) => y = v ∧ b.work + cost ≤ a.work ∧ b.output ≤ a.output ∧
      ∃ t, signal = some t ∧ b.truncated = (a.truncated || t)
  | .error (.blocked w o) => signal = none ∧ w + cost ≤ a.work ∧ o ≤ a.output
  | .error _ => True

def Refines (m : GroundM α) (v : α) (cost : Nat := 0) : Prop :=
  ∃ signal, ∀ a, Tracks a v cost signal (m.run a)

theorem Refines.returns {k : Nat} {a b : GroundAllowance} {y : α}
    (hm : Refines m v k) (ok : Returns m a y b) :
    y = v ∧ b.work + k ≤ a.work ∧ b.output ≤ a.output := by
  obtain ⟨_, h⟩ := hm
  specialize h a
  rw [ok] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

private theorem ret (v : α) : Refines (pure v) v :=
  ⟨some false, fun _ => ⟨rfl, Nat.le_refl _, Nat.le_refl _, false, rfl, by simp⟩⟩

private theorem Refines.bind {f : α → GroundM β} {w : β} {k : Nat}
    (hm : Refines m v k) (hf : Refines (f v) w) : Refines (m >>= f) w k := by
  obtain ⟨s, hm⟩ := hm
  obtain ⟨t, hf⟩ := hf
  refine ⟨s.bind (fun x => t.map (x || ·)), fun a => ?_⟩
  specialize hm a
  change Tracks _ _ _ _ (m.run a >>= fun z => (f z.1).run z.2)
  cases h : m.run a with
  | error e =>
    rw [h] at hm
    cases e <;> try trivial
    exact ⟨by rw [hm.1]; rfl, hm.2⟩
  | ok z =>
    obtain ⟨x,c⟩ := z
    rw [h] at hm
    obtain ⟨rfl,wc,oc,i,rfl,tc⟩ := hm
    specialize hf c
    change Tracks _ _ _ _ ((f x).run c)
    cases eq : (f x).run c with
    | error e =>
      rw [eq] at hf
      cases e <;> try trivial
      obtain ⟨rfl,hw,ho⟩ := hf
      exact ⟨rfl, by omega, by omega⟩
    | ok z =>
      obtain ⟨y,b⟩ := z
      rw [eq] at hf
      obtain ⟨rfl,hw,ho,j,rfl,tb⟩ := hf
      exact ⟨rfl, by omega, by omega, i || j, rfl, by rw [tb, tc, Bool.or_assoc]⟩

private theorem Refines.free {k : Nat} (h : Refines m v k) : Refines m v := by
  obtain ⟨s,h⟩ := h
  refine ⟨s, fun a => ?_⟩
  specialize h a
  cases eq : m.run a with
  | error e =>
    rw [eq] at h
    cases e <;> try trivial
    obtain ⟨hs,hw,ho⟩ := h
    exact ⟨hs, by omega, ho⟩
  | ok z =>
    obtain ⟨y,b⟩ := z
    rw [eq] at h
    obtain ⟨rfl,hw,rest⟩ := h
    exact ⟨rfl, by omega, rest⟩

private theorem visit : Refines (spendWork 1) () 1 := by
  refine ⟨some false, fun a => ?_⟩
  unfold StateT.run spendWork
  split
  · exact ⟨rfl, by dsimp; omega, Nat.le_refl _, false, rfl, by simp⟩
  · trivial

private theorem output : Refines (spendOutput 1) () := by
  refine ⟨some false, fun a => ?_⟩
  unfold StateT.run spendOutput
  split
  · exact ⟨rfl, Nat.le_refl _, Nat.sub_le .., false, rfl, by simp⟩
  · trivial

private theorem charge (cap : Nat) (p : Pat) : Refines (chargeTerm cap p) () := by
  refine ⟨some false, fun a => ?_⟩
  unfold StateT.run chargeTerm
  dsimp only
  split
  · trivial
  · exact ⟨rfl, Nat.le_refl _, Nat.sub_le .., false, rfl, by simp⟩

private theorem inst (cap : Nat) (env : Bindings) (p : Pat) :
    Refines (instantiateChecked cap env p) (p.subst KSort.var (fun x => env.lookup x)) := by
  refine ⟨some false, fun a => ?_⟩
  unfold StateT.run instantiateChecked
  dsimp only
  split
  · trivial
  · exact ⟨rfl, Nat.le_refl _, Nat.sub_le .., false, rfl, by simp⟩

private theorem Refines.probed {m : GroundM Pat} {v : Pat} (hm : Refines m v) :
    Refines (probe m) v := by
  obtain ⟨s,h⟩ := hm
  refine ⟨s.filter (!·), fun a => ?_⟩
  specialize h {a with truncated := false}
  unfold StateT.run probe
  unfold StateT.run at h
  split
  next e eq =>
    rw [eq] at h
    cases e <;> try trivial
    exact ⟨by rw [h.1]; rfl, h.2⟩
  next q c eq =>
    rw [eq] at h
    obtain ⟨rfl,hw,ho,t,rfl,tc⟩ := h
    simp only [Bool.false_or] at tc
    rw [tc]
    cases t
    · exact ⟨rfl,hw,ho,false,rfl,by simp⟩
    · exact ⟨rfl,hw,ho⟩

private theorem Refines.deferred {m : GroundM Pat} {v : Pat} (hm : Refines m v) (p : Pat) :
    Refines (deferProbe p m) p ∨ Refines (deferProbe p m) v := by
  obtain ⟨s,h⟩ := hm
  cases s with
  | none =>
    left
    refine ⟨some true, fun a => ?_⟩
    specialize h a
    unfold StateT.run deferProbe
    unfold StateT.run at h
    cases eq : m a with
    | error e =>
      rw [eq] at h
      cases e <;> try trivial
      exact ⟨rfl,h.2.1,h.2.2,true,rfl,by simp⟩
    | ok z =>
      obtain ⟨y,b⟩ := z
      rw [eq] at h
      obtain ⟨_,_,_,_,bad,_⟩ := h
      contradiction
  | some t =>
    right
    refine ⟨some t, fun a => ?_⟩
    specialize h a
    unfold StateT.run deferProbe
    unfold StateT.run at h
    cases eq : m a with
    | error e =>
      rw [eq] at h
      cases e <;> try trivial
      cases h.1
    | ok z => rw [eq] at h; exact h

variable {f : Pat → GroundM Pat} {g : Pat → Pat}

private theorem groundAllM_refines (hf : ∀ p, Refines (f p) (g p)) (p : Pat) :
    Refines (groundAllM f p) (groundAll g p) := by
  fun_induction groundAllM f p with
  | case1 s a b ih =>
    rw [groundAll.eq_1]
    refine (hf a).probed.bind ?_
    cases isTop (g a)
    · exact ret _
    · exact ih
  | case2 p h =>
    rw [groundAll.eq_2 _ _ h]; exact (hf _).probed.bind (ret _)

private theorem groundPremiseM_refines (hf : ∀ p, Refines (f p) (g p))
    (cache : List SizeTree) (cap : Nat) (env : Bindings) (p : Option Pat) :
    Refines (groundPremiseM f cache cap env p) (groundPremise g cache cap env p) := by
  cases p with
  | none => exact ret _
  | some p =>
    rw [groundPremiseM, groundPremise]
    refine (charge cap p).bind ?_
    dsimp only
    cases fitsTemplate cache cap env p
    · exact ⟨none, fun _ => True.intro⟩
    cases p.freeVars.all fun x => (env.lookup x).isSome
    · exact ret _
    · exact groundAllM_refines hf _

section
variable {check : GroundRecur} {spec : GroundFrame → Pat → Pat}

private theorem groundCallM_refines (hf : ∀ ds p, Refines (check ds p) (spec ds p))
    (ctx : Context) (known : GroundFrame) (cap : Nat) (h : Head) (args : List Pat) (e : Equation) :
    Refines (ctx.groundCallM known check cap h args e) (ctx.groundCall known spec cap h args e) := by
  unfold groundCallM groundCall
  cases h == e.head
  · exact ret _
  cases ctx.guessArgs [] e.args args with
  | none => exact ret _
  | some initial =>
    cases ctx.directed h e
    · exact ret _
    cases he : e.premise.elim (some initial) (ctx.guessPremise initial) with
    | none => simp only [guard, ↓reduceIte, pure_bind, Option.bind_eq_bind, Option.bind_some, he]; exact ret _
    | some env =>
      simp only [guard, ↓reduceIte, pure_bind, Option.bind_eq_bind, Option.bind_some, he]
      refine (charge cap _).bind ?_
      let opened := ctx.unpack known e.args args
      let done := opened.bind (env.map Prod.snd) cap
      cases fitsTemplate done.sizes cap env (.app e.head e.args)
      · exact ⟨none, fun _ => True.intro⟩
      cases (Pat.subst KSort.var (fun x => env.lookup x) (.app e.head e.args) == .app h args)
      · exact ret _
      cases env.all (fun b => !b.1.isSet && ctx.sig.result? b.2 == some b.1.ty &&
        ctx.checkedValue opened.values b.2)
      · exact ret _
      refine (groundPremiseM_refines (hf done) done.sizes (cap * 8) env e.premise).bind ?_
      cases groundPremise (spec done) done.sizes (cap * 8) env e.premise
      · exact ret _
      refine (charge cap e.rhs).bind ?_
      cases fitsTemplate done.sizes cap env e.rhs
      · exact ⟨none, fun _ => True.intro⟩
      cases e.rhs.freeVars.all fun x => (env.lookup x).isSome <;> exact ret _

private theorem uniqueMatchM_refines {f : α → GroundM (Option β)} {g : α → Option β}
    (key : β → Pat) (rank : α → Option Int) (xs : List α)
    (hf : ∀ x, Refines (f x) (g x)) :
    Refines (uniqueMatchM key rank xs f) (Equation.uniqueMatch key rank xs g) := by
  unfold uniqueMatchM Equation.uniqueMatch
  generalize (none : Option (β × Option Int)) = acc
  induction xs generalizing acc with
  | nil => cases acc <;> exact ret _
  | cons x xs ih =>
    rw [uniqueMatchM.go.eq_def, Equation.uniqueMatch.go.eq_def]
    refine visit.free.bind ?_
    cases acc with
    | none =>
      dsimp only
      refine (hf x).bind ?_
      cases g x <;> exact ih _
    | some pair =>
      obtain ⟨v,r⟩ := pair
      dsimp only
      cases rank x != r
      · refine (hf x).bind ?_
        cases g x with
        | none => exact ih _
        | some u =>
          dsimp only
          cases key u == key v
          · exact ret _
          · exact ih _
      · exact ih _

private theorem emitted (p : Pat) : Refines (emitGround p) p :=
  output.bind (ret _)

private theorem groundRootM_refines (hf : ∀ ds p, Refines (check ds p) (spec ds p))
    (ctx : Context) (known : GroundFrame) (cap : Nat) (p : Pat) :
    Refines (ctx.groundRootM known check cap p) (ctx.groundRoot known spec cap p) := by
  cases p with
  | app h args =>
    rw [groundRootM, groundRoot]
    dsimp only
    split
    · exact emitted _
    cases ctx.info.equations[h.name]? with
    | none => exact ret _
    | some es =>
      refine (uniqueMatchM_refines _ _ _ (groundCallM_refines hf ctx known cap h args)).bind ?_
      dsimp only
      cases Equation.uniqueMatch Prod.snd Equation.rank es
          (ctx.groundCall known spec cap h args) with
      | NoMatch => exact ret _
      | Conflict => exact ⟨none, fun _ => True.intro⟩
      | Unique hit => exact hf _ _
  | cmp op => cases op <;> exact emitted _
  | _ => exact emitted _

end

private theorem mapM_refines (hf : ∀ p, Refines (f p) (g p)) (ps : List Pat) :
    Refines (ps.mapM f) (ps.map g) := by
  induction ps with
  | nil => exact ret _
  | cons p ps ih =>
    rw [List.mapM_cons]
    exact (hf p).bind (ih.bind (ret _))

private theorem descendM_refines (hf : ∀ p, Refines (f p) (g p)) (p : Pat) :
    Refines (descendM f p) (descend g p) := by
  cases p <;> simp only [descendM, descend]
  case app h ps => exact (mapM_refines hf ps).bind (output.bind (ret _))
  case bin o s a b =>
    refine (hf a).bind ?_
    split
    · exact (ret b).bind (output.bind (ret _))
    · exact (hf b).bind (output.bind (ret _))
  case cmp _ _ _ a b => exact (hf a).bind ((hf b).bind (output.bind (ret _)))
  all_goals first | exact (hf _).bind (output.bind (ret _)) | exact output.bind (ret _)

section
variable {check : List Pat → Pat → GroundM Pat} {spec : List Pat → Pat → Pat}

private theorem allExcludedM_refines (hf : ∀ ds p, Refines (check ds p) (spec ds p))
    (cap : Nat) (cond : Pat) (outs : List Bindings) :
    Refines (allExcludedM check cap cond outs) (outs.all fun env =>
      let c := cond.subst KSort.var (fun x => env.lookup x)
      c.fits cap && c.closed && isBot (spec (cond.freeVars.filterMap (fun x => env.lookup x)) c)) := by
  induction outs with
  | nil => exact ret _
  | cons env rest ih =>
    rw [allExcludedM, List.all_cons]
    refine visit.free.bind ((inst cap env cond).bind ?_)
    let c := cond.subst KSort.var (fun x => env.lookup x)
    dsimp only
    cases (c.fits cap && c.closed)
    · exact ret _
    refine (hf _ _).probed.bind ?_
    cases isBot (spec (cond.freeVars.filterMap (fun x => env.lookup x)) c)
    · exact ret _
    · exact ih

private theorem excludedM_refines (hf : ∀ ds p, Refines (check ds p) (spec ds p))
    (ctx : Context) (cap : Nat) (cond rest : Pat) :
    Refines (ctx.excludedM check cap cond rest) (ctx.excluded spec cap cond rest) := by
  unfold excludedM excluded
  split
  · exact ret _
  dsimp only
  split
  next ok =>
    rw [ok]
    cases ctx.solve 512 [] (ctx.relevant cond rest) with
    | none => exact ret _
    | some outs => exact allExcludedM_refines hf _ _ _
  next no => rw [Bool.eq_false_iff.mpr no]; exact ret _

private theorem denyCaseM_refines (hf : ∀ ds p, Refines (check ds p) (spec ds p))
    (ctx : Context) (cap : Nat) (p : Pat) :
    Refines (ctx.denyCaseM check cap p) (ctx.denyCase spec cap p) := by
  unfold denyCaseM denyCase
  split
  · exact (excludedM_refines hf _ _ _ _).bind (ret _)
  · exact ret _

end

private theorem chooseBranchM_refines (hf : ∀ p, Refines (f p) (g p))
    (ctx : Context) (p : Pat) :
    Refines (ctx.chooseBranchM f p) (ctx.chooseBranch g p) := by
  unfold chooseBranchM chooseBranch
  split
  next h a b c =>
    split
    · refine (hf a).probed.bind (output.bind ?_)
      dsimp only
      split
      · exact ret _
      · exact output.bind (ret _)
    · exact ret _
  · exact ret _

/-- Each attempt has its own root step. One deferral flag serves the
    attempt actually taken. -/
private theorem groundBranchM_refines
    {eval : Option Head → GroundFrame → Pat → GroundM Pat} {f : GroundFn}
    (ih : ∀ parent ds p, Refines (eval parent ds p) (f parent ds p) 1)
    (parent : Option Head) (ds : GroundFrame) (p : Pat) (attempt : BranchAttempt) :
    ∃ d, Refines (ctx.groundBranchM cap eval parent ds p attempt)
      (ctx.groundBranch cap f d parent ds p attempt) := by
  have root : ∀ q, ∃ d : Bool, Refines
      (deferProbe q (ctx.groundRootM ds (eval none) cap q))
      (if d then q else ctx.groundRoot ds (f none) cap q) := by
    intro q
    rcases (groundRootM_refines (fun vs r => (ih none vs r).free) ctx ds cap q).deferred q with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  cases attempt with
  | selected q => exact ⟨false, (ih none ds q).free⟩
  | residual q =>
    obtain ⟨d, hr⟩ := root q
    exact ⟨d, hr⟩
  | ordinary =>
    obtain ⟨d, hr⟩ := root (descend (f (ctx.spineHead p) ds) p)
    refine ⟨d, ?_⟩
    simp only [groundBranchM, groundBranch]
    refine (descendM_refines (fun r => (ih (ctx.spineHead p) ds r).free) _).bind ?_
    cases (ctx.spineHead p).isSome && ctx.spineHead p == parent
    · simp only [Bool.or_false]; exact hr
    · simp only [Bool.or_true, ↓reduceIte]; exact ret _

/-- A pass may suspend before a decision or after descending to its arguments. -/
inductive GroundPass (ctx : Context) (cap : Nat) : Nat → GroundFn → Prop
  | zero : GroundPass ctx cap 0 (fun _ _ p => p)
  | step {n : Nat} {f g : GroundFn} (prev : GroundPass ctx cap n f)
      (step : ∀ parent ds p, g parent ds p = p ∨
        ∃ d, g parent ds p = ctx.groundStep cap f d parent ds p) :
      GroundPass ctx cap (n + 1) g

private theorem step_refines {n : Nat} {f : GroundFn}
    (ih : ∀ parent ds p, Refines (ctx.groundEvalM cap n parent ds p) (f parent ds p) 1)
    (parent : Option Head) (ds : GroundFrame) (p : Pat) :
    ∃ y, Refines (ctx.groundEvalM cap (n+1) parent ds p) y 1 ∧
      (y = p ∨ ∃ d, y = ctx.groundStep cap f d parent ds p) := by
  obtain ⟨d, hr⟩ := groundBranchM_refines (ctx := ctx) (cap := cap) ih parent ds p
    (ctx.chooseBranch (f none ds) p)
  rw [groundEvalM]
  by_cases hit : ds.values.contains p
  · simp only [hit, ↓reduceIte]
    exact ⟨p, visit.bind (ret _), .inl rfl⟩
  simp only [hit]
  suffices ∀ m : GroundM Pat, Refines m (ctx.groundStep cap f d parent ds p) →
      ∃ y, Refines (spendWork 1 >>= fun _ => deferProbe p m) y 1 ∧
        (y = p ∨ ∃ d, y = ctx.groundStep cap f d parent ds p) by
    apply this
    simp only [groundStep, hit]
    refine (denyCaseM_refines
      (fun vs r => (ih none {ds with values := vs ++ ds.values} r).free) _ _ _).bind ?_
    split
    · exact output.bind (ret _)
    refine (chooseBranchM_refines (fun r => (ih none ds r).free) _ _).bind ?_
    exact hr
  intro m hm
  rcases hm.deferred p with h | h
  · exact ⟨p, visit.bind h, .inl rfl⟩
  · exact ⟨_, visit.bind h, .inr ⟨d, rfl⟩⟩

theorem groundEvalM_refines (ctx : Context) (cap n : Nat) :
    ∃ f, GroundPass ctx cap n f ∧ ∀ parent ds p,
      Refines (ctx.groundEvalM cap n parent ds p) (f parent ds p) 1 := by
  induction n with
  | zero =>
    refine ⟨_, .zero, fun _ _ p => ?_⟩
    rw [groundEvalM]
    refine visit.bind ?_
    exact ⟨some true, fun a => ⟨rfl, Nat.le_refl _, Nat.le_refl _, true, rfl, by simp⟩⟩
  | succ n ih =>
    obtain ⟨f,pass,ih⟩ := ih
    let g := fun parent ds p => (step_refines ih parent ds p).choose
    have hg := fun parent ds p => (step_refines ih parent ds p).choose_spec
    exact ⟨g, .step pass (fun parent ds p => (hg parent ds p).2),
      fun parent ds p => (hg parent ds p).1⟩

theorem groundEvalM_decreases {n : Nat} {parent : Option Head} {ds : GroundFrame}
    {a b : GroundAllowance} {p q : Pat}
    (h : Returns (ctx.groundEvalM cap n parent ds p) a q b) :
    b.work < a.work ∧ b.output ≤ a.output := by
  obtain ⟨_,_,refines⟩ := groundEvalM_refines ctx cap n
  exact ((refines parent ds p).returns h).2

private theorem Returns.bind {f : α → GroundM β} {a b : GroundAllowance} {y : β}
    (h : Returns (m >>= f) a y b) :
    ∃ x c, Returns m a x c ∧ Returns (f x) c y b := by
  change (m.run a >>= fun z => (f z.1).run z.2) = .ok (y,b) at h
  cases eq : m.run a with
  | error e => rw [eq] at h; cases h
  | ok z => rw [eq] at h; exact ⟨z.1, z.2, eq, h⟩

theorem groundRoundsM_refines {depth rounds : Nat} {a b : GroundAllowance} {p q : Pat}
    {P : Pat → Prop} (hp : P p)
    (step : ∀ f, GroundPass ctx cap depth f → ∀ r, P r → P (f none {} r))
    (h : Returns (ctx.groundRoundsM cap depth rounds p) a q b) :
    P q ∧ b.work < a.work ∧ b.output ≤ a.output ∧ b.truncated = false := by
  induction rounds generalizing p a with
  | zero => cases h
  | succ n ih =>
    rw [groundRoundsM] at h
    obtain ⟨_,_,reset,h⟩ := h.bind
    cases reset
    obtain ⟨r,c,eq,h⟩ := h.bind
    obtain ⟨f,pass,refines⟩ := groundEvalM_refines ctx cap depth
    obtain ⟨val,hw,ho⟩ := (refines none {} p).returns eq
    change c.work < a.work at hw
    change c.output ≤ a.output at ho
    dsimp only at h
    split at h
    case isFalse => cases h
    split at h
    · change Returns (if c.truncated then (do throw GroundCut.depth; pure p) else pure p) c q b at h
      split at h
      · cases h
      next complete =>
        cases h
        exact ⟨hp, hw, ho, Bool.eq_false_iff.mpr complete⟩
    · have hr : P r := val.symm ▸ step f pass p hp
      obtain ⟨hq,hw',ho',done⟩ := ih hr h
      exact ⟨hq, by omega, by omega, done⟩

end KoreLean.Exec.Normalize
