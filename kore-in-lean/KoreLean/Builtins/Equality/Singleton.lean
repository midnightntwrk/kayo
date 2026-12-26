import KoreLean.Proofs.ContextSeparation
import KoreLean.Proofs.Normalize.Tokens
import KoreLean.Builtins.Equality.Cache

namespace KoreLean.Builtin.Equality

variable {x : Request} {host : Host} {std : Standard} {w : Frame}

theorem direct_sound (valid : P1.Answerable x) (hw : w.Realizes std x)
    {op : Operation} (typed : Written.Profiled x.signature op)
    (yes : direct (Exec.Context.make x host) op.head = true) :
    w.M.Injective op :=
  Exec.Context.directInjection_sound (host := host) valid hw typed yes

/-- This discharges every head test from P1 and the source theory.
    Changing the selected signature or readings requires a fresh context. -/
theorem Cache.ofContext_sound (valid : P1.Answerable x) (hw : w.Realizes std x) :
    (Cache.ofContext (Exec.Context.make x host)).Sound x.signature w.M := by
  refine ⟨?_,?_,?_,?_,fun _ _ => Exec.Context.strictlyBelow_sound (host := host) valid⟩
  · intro f prof yes
    exact Exec.Context.functional_sound (host := host) valid hw (by rw [hw.2.1]; exact prof) yes
  · intro f prof yes
    exact Exec.Context.injectiveEvidence_sound (host := host) valid hw (by rw [hw.2.1]; exact prof) yes
  · intro f g left right same apart
    exact Exec.Context.separated_sound (host := host) valid hw (by rw [hw.2.1]; exact left)
      (by rw [hw.2.1]; exact right) same apart
  · intro f prof ps qs yes
    exact Exec.Context.injectiveOn_sound (host := host) valid hw (by rw [hw.2.1]; exact prof) yes

open Collections (Value)

structure Runtime where
  sig : Signature
  rs : Readings
  cache : Cache

def Runtime.scalar (u : Runtime) : Exec.Context :=
  ⟨u.sig,u.rs,fun _ _ _ => .unknown,default⟩

def Runtime.single (u : Runtime) : Pat → Bool :=
  Pat.fold fun p children =>
    match p with
    | .var x => !x.isSet
    | .dv s t => (u.scalar.scalar? s t).isSome || (Text.tokensEnabled u.rs && Text.hookless u.sig s)
    | .app h _ => u.cache.one h && children.all id
    | _ => false

def Runtime.accept (u : Runtime) (s : KSort) (p : Pat) : Bool :=
  decide (u.sig.result? p = some s ∧ p.every (P1.nodeOK u.sig []) = true ∧ u.single p = true)

structure Laws (cache : Cache) (sig : Signature) (choice : Choice) (M : Model) : Prop where
  heads : cache.Sound sig M
  scalar : ScalarLaws sig M
  tokens : Text.TokenLaws sig choice M
  vars : Interprets Substitution.domain sig M

structure Basis (u : Runtime) (choice : Choice) (M : Model) (ρ : Valuation M) : Prop where
  selected : ExtendsReadings choice u.rs
  laws : Laws u.cache u.sig choice M
  sorted : M.Sorted u.sig
  typed : ρ.Sorted u.sig KSort.var

variable {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M}

theorem Basis.tokenFacts (b : Basis u choice M ρ) : Exec.TokenFacts u.scalar M :=
  Exec.TokenFacts.of_scalars b.laws.scalar b.laws.tokens b.laws.vars b.selected

mutual
  theorem Basis.value (b : Basis u choice M ρ) {p : Pat}
      (typed : p.every (P1.nodeOK u.sig []) = true) (accepted : u.single p = true) :
      ∃ x, Value M ρ p x := by
    cases p with
    | var x =>
      have elem : x.isSet = false := by simpa [Runtime.single,Pat.fold] using accepted
      exact ⟨ρ.elem x, fun _ => (Model.elem_iff elem).trans eq_comm⟩
    | dv s t =>
      simp only [Runtime.single, Pat.fold] at accepted
      rcases Bool.or_eq_true_iff.mp accepted with scalar | token
      · obtain ⟨x,eq⟩ := b.tokenFacts.typed KSort.var s t typed scalar
        exact ⟨x, fun z => (eq z).trans eq_comm⟩
      · obtain ⟨enabled,sort⟩ := Bool.and_eq_true_iff.mp token
        obtain ⟨g⟩ := b.laws.tokens.token (Text.enabled_sound b.selected enabled) s sort
        exact ⟨_,g.toTokens.denotes ρ t⟩
    | app h ps =>
      obtain ⟨ts,s,profile,args,children⟩ := Exec.Context.app_profile typed
      rw [Runtime.single,Pat.fold] at accepted
      obtain ⟨head,every⟩ := Bool.and_eq_true_iff.mp accepted
      have single : ∀ p ∈ ps, u.single p = true := Exec.Context.all_fold every
      obtain ⟨xs,values⟩ := b.values children single
      have tuple := b.sorted.args_of_every ps ts children args ρ b.typed xs ((values _).mpr rfl)
      have law := b.laws.heads.1 _ profile head
      obtain ⟨x,rel,only⟩ := M.functional_unique law tuple
      refine ⟨x, ?_⟩
      intro z
      rw [Model.denotes,Model.denote,Head.subst_id]
      constructor
      · rintro ⟨ys,hy,hz⟩
        rw [← (values ys).mp hy] at hz
        exact (only z hz).symm
      · rintro rfl
        exact ⟨xs,(values _).mpr rfl,rel⟩
    | _ => simp [Runtime.single, Pat.fold] at accepted

  theorem Basis.values (b : Basis u choice M ρ) {ps : List Pat}
      (typed : ∀ p ∈ ps, p.every (P1.nodeOK u.sig []) = true)
      (accepted : ∀ p ∈ ps, u.single p = true) :
      ∃ xs, ∀ ys, M.denoteArgs KSort.var ρ ps ys ↔ xs = ys := by
    cases ps with
    | nil => exact ⟨[],fun _ => eq_comm⟩
    | cons p ps =>
      obtain ⟨x,value⟩ := b.value (typed p (.head _)) (accepted p (.head _))
      obtain ⟨xs,values⟩ := b.values (ps := ps) (fun a h => typed a (.tail _ h))
        (fun a h => accepted a (.tail _ h))
      refine ⟨x :: xs, ?_⟩
      intro ys
      rw [Model.denoteArgs]
      constructor
      · rintro ⟨z,zs,rfl,hz,hs⟩
        rw [(value z).mp hz, (values zs).mp hs]
      · rintro rfl
        exact ⟨x,xs,rfl,(value _).mpr rfl,(values _).mpr rfl⟩
end

theorem Basis.accepted (b : Basis u choice M ρ) {p : Pat} {s : KSort}
    (ok : u.accept s p = true) : ∃ x, M.carrier s x ∧ Value M ρ p x := by
  obtain ⟨sort,typed,single⟩ := of_decide_eq_true ok
  obtain ⟨x,value⟩ := b.value typed single
  exact ⟨x,b.sorted.of_every p s typed sort ρ b.typed x ((value _).mpr rfl),value⟩

end KoreLean.Builtin.Equality
