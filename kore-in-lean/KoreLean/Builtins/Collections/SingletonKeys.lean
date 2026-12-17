import KoreLean.Builtins.EmptyArgument
import KoreLean.Builtins.Collections

namespace KoreLean.Builtin.Collections.SingletonKeys

/-- A written cover by one nullary singleton forces every key to agree.
    It says nothing about whether a partial key has a value. -/
def covers (u : Equality.Runtime) (f : Formula) : Bool :=
  match f.body with
  | .bin .disj s (.app h []) (.bot t) =>
    decide (s = item ∧ t = item ∧ f.params = [] ∧
      u.accept item (.app h []) = true) && factAxiom u.sig f
  | _ => false

variable {u : Equality.Runtime} {choice : Choice} {M : Model} {ρ : Valuation M}

theorem unique (b : Equality.Basis u choice M ρ) (facts : EmptyArgument.Facts u.sig M)
    (hit : u.sig.axioms.any (covers u) = true) :
    ∀ i j, M.carrier item i → M.carrier item j → i = j := by
  obtain ⟨f,mem,ok⟩ := List.any_eq_true.mp hit
  unfold covers at ok
  split at ok
  next s h t eq =>
    obtain ⟨test,active⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨rfl,rfl,params,single⟩ := of_decide_eq_true test
    obtain ⟨v,_,value⟩ := b.accepted single
    have all : ∀ i, M.carrier item i → v = i := by
      intro i ti
      have ax := facts f mem active item (by rw [eq]; rfl) KSort.var
        (by rw [params]; intro _ m; cases m) ρ b.typed i ti
      rw [eq,Model.denote,Model.binary] at ax
      rcases ax with val | bot
      · exact (value i).mp val
      · rw [Model.denote] at bot
        contradiction
    exact fun i j ti tj => (all i ti).symm.trans (all j tj)
  next => contradiction

def run (u : Equality.Runtime) (c : Call) : Result :=
  match c.args with
  | [.app e [p],.app d [q]] =>
    match roles? u.sig .set c.op.result with
    | some r =>
      if c.op.head = r.concat ∧ e = r.elem ∧ d = r.elem ∧
          u.sig.result? p = some item ∧ u.sig.result? q = some item ∧
          p.every (P1.nodeOK u.sig []) = true ∧ q.every (P1.nodeOK u.sig []) = true ∧
          u.sig.axioms.any (covers u) = true then .undefined
      else .unknown
    | none => .unknown
  | _ => .unknown

theorem run_sound {c : Call} (b : Equality.Basis u choice M ρ)
    (facts : EmptyArgument.Facts u.sig M) (laws : Laws u.sig choice M) :
    CorrectResult M ρ c (run u c) := by
  unfold run
  split
  next e p d q args =>
    split
    next r role =>
      split
      next ok =>
        obtain ⟨cat,rfl,rfl,sp,sq,hp,hq,hit⟩ := ok
        obtain ⟨g⟩ := laws.ops role
        rintro ⟨z,hz⟩
        rw [args,cat,Model.denotes,Model.app_binary,Head.subst_id] at hz
        obtain ⟨x,y,hx,hy,rel⟩ := hz
        rw [Model.app_unary,Head.subst_id] at hx hy
        obtain ⟨i,vi,ei⟩ := hx
        obtain ⟨j,vj,ej⟩ := hy
        have ti := b.sorted.of_every _ _ hp sp ρ b.typed i vi
        have tj := b.sorted.of_every _ _ hq sq ρ b.typed j vj
        rw [← (g.single (by decide) i ti x).mp ei,← (g.single (by decide) j tj y).mp ej] at rel
        have invalid := ((g.join [(i,i)] [(j,j)] (by simp [Ready,ti]) (by simp [Ready,tj])
          (by simp [Valid]) (by simp [Valid]) z).mp rel).1
        simp [Valid,unique b facts hit i j ti tj] at invalid
      next => exact True.intro
    next => exact True.intro
  next => exact True.intro

def plugin (cache : Equality.Cache) : Plugin where
  spec := fun sig choice M => Equality.Laws cache sig choice M ∧ EmptyArgument.Facts sig M ∧
    Laws sig choice M
  host := fun sig rs c => if c.key == "SET.concat" then run ⟨sig,rs,cache⟩ c else .unknown

theorem plugin_sound (cache : Equality.Cache) : (plugin cache).Sound := by
  intro sig rs choice ext M sorted spec h ps c ok ρ typed
  simp only [plugin] at spec ⊢
  split
  · exact run_sound ⟨ext,spec.1,sorted,typed⟩ spec.2.1 spec.2.2
  · exact True.intro

end KoreLean.Builtin.Collections.SingletonKeys
