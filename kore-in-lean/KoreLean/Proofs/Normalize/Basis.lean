import KoreLean.Proofs.EquationIndex
import KoreLean.Proofs.Normalize.Traversal
import KoreLean.Proofs.Normalize.Tokens
import KoreLean.Proofs.ContextInhabited
import KoreLean.Proofs.ContextSeparation
import KoreLean.Proofs.WrittenEnumeration
import KoreLean.Builtins.Default

namespace KoreLean.Exec.Normalize

open Guards

theorem constantHead {ctx : Context} {h : Head} {l : Pat} {u : KSort} (found : ctx.constantHead? h = some (l,u)) :
    ∃ s x, x.ty = u ∧ x.isSet = false ∧ l.closed = true ∧ ctx.lawTyped s l = true ∧
      ctx.lawTyped s (.app h [.var x]) = true ∧
      ctx.statedAt s (.cmp .eq s s l (.app h [.var x])) = true := by
  unfold Context.constantHead? at found
  split at found
  · obtain ⟨f,_,ok⟩ := List.exists_of_findSome?_eq_some found
    split at ok
    next _ _ k g x _ =>
      split at ok
      next s _ =>
        split at ok
        next checks =>
          cases Option.some.inj ok
          simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at checks
          obtain ⟨⟨⟨⟨⟨gh,nx⟩,closed⟩,tl⟩,tc⟩,law⟩ := checks
          subst gh
          exact ⟨s,x,rfl,nx,closed,tl,tc,law⟩
        next => contradiction
      next => contradiction
    next => contradiction
  · contradiction

/-- Each application of a head a sentence equates with one constant has
    at most one value, whatever its argument denotes. -/
theorem constant_one {ctx : Context} {M : Model} (sorted : M.Sorted ctx.sig)
    (stated : ∀ s p, ctx.statedAt s p = true → ∀ ρ : Valuation M,
      ρ.Sorted ctx.sig KSort.var → Included (M.carrier s) (M.denotes ρ p))
    (single : ∀ op, Written.Profiled ctx.sig op →
      (ctx.functional op.head || ctx.isFunction op.head) = true → M.SingleValued op)
    {ρ : Valuation M} (hρ : ρ.Sorted ctx.sig KSort.var) {h : Head} {ps : List Pat}
    (nodes : (Pat.app h ps).every (P1.nodeOK ctx.sig []) = true)
    (bound : ctx.constantBound h ps = true) :
    AtMostOne (M.denote KSort.var ρ (.app h ps)) := by
  unfold Context.constantBound at bound
  split at bound
  next a =>
    obtain ⟨⟨l,u⟩,found,test⟩ := (Option.any_eq_true _ _).mp bound
    obtain ⟨sort,fn⟩ := Bool.and_eq_true_iff.mp test
    split at fn
    next g =>
      obtain ⟨s,y,ty,ny,closed,tl,tc,law⟩ := constantHead found
      subst ty
      simp only [Context.lawTyped,Bool.and_eq_true,beq_iff_eq] at tl tc
      have hl := Checked.of_patternOK tl.1 tl.2
      have na := ((Pat.every_app_iff _ _ _).mp nodes).2 a (.head _)
      have out : ctx.sig.result? (.app h [a]) = some s := tc.1
      have inside : ∀ z, M.denote KSort.var ρ (.app h [a]) z →
          M.denote KSort.var ρ (.app g []) z := by
        intro z hz
        have cz := sorted.of_every _ s nodes out ρ hρ z hz
        obtain ⟨v,hv,r⟩ := Model.app_unary.mp hz
        have cv := sorted.of_every a y.ty na (eq_of_beq sort) ρ hρ v hv
        have car : M.carrier (y.ty.subst KSort.var) v := by rw [KSort.subst_id]; exact cv
        have eq := (stated _ _ law _ (hρ.put car) z cz).2 z
        rw [Model.denote_closed _ _ ρ (P1.binderKinds_of_nodes hl.2) closed,Model.app_unary] at eq
        exact eq.mpr ⟨v,by simp [Model.denote,ny,Valuation.put],r⟩
      obtain ⟨ts,t,typed,args,children⟩ := Context.app_profile hl.2
      have single := single ⟨g,ts,t⟩ typed fn
      intro p q hp hq
      have gp := inside p hp
      have gq := inside q hq
      rw [Model.denote] at gp gq
      obtain ⟨xs,hx,rx⟩ := gp
      obtain ⟨ys,hy,ry⟩ := gq
      rw [Model.denoteArgs] at hx hy
      subst hx hy
      rw [Head.subst_id] at rx ry
      exact single [] (sorted.args_of_every [] ts children args ρ hρ [] rfl) p q rx ry
    next => contradiction
  next => contradiction

/-- No local equality, rewrite or search result is assumed here. The
    sort premise follows from P1, including instantiated symbol profiles. -/
structure Basis (ctx : Context) (M : Model) : Prop where
  model : M.Sorted ctx.sig
  sort : ∀ s p, Checked ctx.sig [] s p → ctx.sig.sortOK [] s = true
  scalars : Builtin.ScalarLaws ctx.sig M
  tokens : LiteralFacts ctx M
  algebraic : Rulings.Algebra.Laws ctx.sig M
  equations : ∀ (n : String) entries, ctx.info.equations[n]? = some entries →
    ∀ eqn ∈ entries, eqn.Supported ctx.sig M
  coercions : ∀ (n : String) entries, ctx.info.coercions[n]? = some entries →
    ∀ small eqn, (small,eqn) ∈ entries → eqn.Supported ctx.sig M
  stated : ∀ s p, ctx.statedAt s p = true → ∀ ρ : Valuation M, ρ.Sorted ctx.sig KSort.var →
    Included (M.carrier s) (M.denotes ρ p)
  attributes : ∃ c, ExtendsReadings c ctx.readings ∧ AttributeLaws ctx.sig c M
  units : Units.Holds ctx.sig M
  casts : M.InjectionLaws ctx.sig
  below : ∀ a b, ctx.strictlyBelow a b = true → Below ctx.sig a b
  injective : ∀ op, Written.Profiled ctx.sig op → ctx.injective op.head = true → M.Injective op
  one : ∀ ρ : Valuation M, ρ.Sorted ctx.sig KSort.var →
    ValueFacts ctx M KSort.var ρ (fun p => p.every (P1.nodeOK ctx.sig []) = true)
  single : ∀ ρ : Valuation M, ρ.Sorted ctx.sig KSort.var →
    ∀ p, p.every (P1.nodeOK ctx.sig []) = true → ctx.singleton p = true →
      ∃ z, ∀ y, M.denotes ρ p y ↔ y = z
  inhabited : ∀ ρ : Valuation M, ρ.Sorted ctx.sig KSort.var →
    ∀ p, p.every (P1.nodeOK ctx.sig []) = true →
      ctx.inhabited p = true → Inhabits (M.denotes ρ p)
  host : ∀ h ps c, Builtin.call? ctx.sig h ps = some c →
    ∀ ρ : Valuation M, ρ.Sorted ctx.sig KSort.var →
      Builtin.CorrectResult M ρ c (ctx.host ctx.sig ctx.readings c)
  only : ∀ s c, ctx.onlyValue? s = some c → ∀ ρ : Valuation M, ρ.Sorted ctx.sig KSort.var →
    ctx.sig.result? c = some s ∧ c.every (P1.nodeOK ctx.sig []) = true ∧
      ∀ z, M.carrier s z → M.denotes ρ c z
  oneSort : ∀ s ∈ ctx.info.oneSorts, ∀ u v, M.carrier s u → M.carrier s v → u = v

open Builtin.CheckedCall

/-- An actual call uses the original argument list in order. The check on
    the result sort is separate from the model law for the returned value. -/
theorem call_source {h : Head} {ps : List Pat} {sig : Signature} {c : Builtin.Call}
    (ok : Builtin.call? sig h ps = some c) : c.op.head = h ∧ c.args = ps := by
  unfold Builtin.call? at ok
  obtain ⟨d, _, rest⟩ := bind_some ok
  obtain ⟨key, _, rest⟩ := bind_some rest
  obtain ⟨_, rest⟩ := guard_some rest
  obtain ⟨⟨ts, out⟩, _, rest⟩ := bind_some rest
  obtain ⟨_, rest⟩ := guard_some rest
  obtain ⟨_, result⟩ := guard_some rest
  have eq : (⟨key, ⟨h, ts, out⟩, ps⟩ : Builtin.Call) = c := Option.some.inj result
  subst c
  exact ⟨rfl, rfl⟩

namespace Basis

variable {x : Request} {w : Frame} {std : Standard} {plugin : Builtin.Plugin}
  {ctx : Context} {M : Model} {s : KSort} {p : Pat}

theorem of_plugin (valid : P1.Answerable x) (hw : w.Realizes std x)
    (sound : plugin.Sound) (spec : plugin.spec x.signature w.choice w.M)
    (words : Builtin.MInt.Laws x.signature w.choice w.M)
    (floats : Builtin.BinaryFloat.Laws x.signature w.choice w.M)
    (scalars : Builtin.ScalarLaws x.signature w.M)
    (tokens : TokenFacts (Context.make x plugin.host) w.M) :
    Basis (Context.make x plugin.host) w.M := by
  have sorted : w.M.Sorted x.signature := by rw [← hw.2.1]; exact hw.2.2.2.text.sorted
  have scalar : ∀ s t, (Pat.dv s t).every (P1.nodeOK w.sig []) = true →
      (Context.make x plugin.host).knownToken s t = true →
      ∃ z, ∀ y, w.M.token (s.subst KSort.var) t y ↔ y = z := by
    rw [hw.2.1]
    intro s t check read
    rcases Bool.or_eq_true_iff.mp read with rest | word
    · rcases Bool.or_eq_true_iff.mp rest with plain | fp
      · exact tokens.typed KSort.var s t check plain
      · obtain ⟨dom, parsed⟩ := Bool.and_eq_true_iff.mp fp
        obtain ⟨r, _⟩ := floats.models
        obtain ⟨v, found⟩ := Option.isSome_iff_exists.mp parsed
        have ty := P1.checked_local (s := s) check (.head _)
        obtain ⟨z, _, lit⟩ := r.token s ty (eq_of_beq dom) t v
          (Builtin.BinaryFloat.parse_sound hw.2.2.1 found)
        rw [KSort.subst_id]
        exact ⟨z, fun y => (lit y).trans eq_comm⟩
    · obtain ⟨width, resolved, parsed⟩ := (Option.any_eq_true _ _).mp word
      obtain ⟨g⟩ := words.instances _ _ (Builtin.MInt.agreedWidth_sound hw.2.2.1 resolved)
      obtain ⟨value, found⟩ := Option.isSome_iff_exists.mp parsed
      have spell := Builtin.MInt.spells hw.2.2.1 found
      rw [KSort.subst_id]
      exact ⟨g.rep.encode value, fun y =>
        (g.rep.literal_iff spell.valid spell.unique y).trans eq_comm⟩
  have calls : Context.SingleCalls (Context.make x plugin.host) w.M w.sig KSort.var := by
    rw [hw.2.1]
    intro η hη h ps test
    unfold Context.hostSingleton at test
    change (match Builtin.call? x.signature h ps with
      | some c => match plugin.host x.signature x.readings c with
        | .singleton _ => true
        | _ => false
      | none => false) = true at test
    cases found : Builtin.call? x.signature h ps with
    | none => simp [found] at test
    | some c =>
      have correct := sound _ _ _ hw.2.2.1 _ sorted spec h ps c found η hη
      obtain ⟨head, args⟩ := call_source found
      cases res : plugin.host x.signature x.readings c <;> simp [found, res] at test
      rw [res] at correct
      simp only [Builtin.CorrectResult, head, args] at correct
      exact correct.2
  have text := hw.2.2.2.text
  rw [hw.2.1] at text
  have casts := hw.2.2.2.text.injections
  rw [hw.2.1] at casts
  have stated : ∀ s p, (Context.make x plugin.host).statedAt s p = true → ∀ ρ : Valuation w.M,
      ρ.Sorted x.signature KSort.var → Included (w.M.carrier s) (w.M.denotes ρ p) := by
    intro s p h ρ hρ v hz
    obtain ⟨ok,mem⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨f,hf,h⟩ := List.any_eq_true.mp mem
    simp only [Bool.and_eq_true,beq_iff_eq,Option.any_eq_true] at h
    obtain ⟨⟨⟨⟨⟨fact,kept⟩,dir⟩,valid⟩,t,ty,out⟩,rfl⟩ := h
    exact ((text.sentences f hf fact kept).direct hw.2.2.1 dir).instantiate valid ty
      (σ := fun _ => s) (fun _ _ => ok) hρ v (out.symm ▸ hz)
  refine ⟨sorted, ?_, scalars, LiteralFacts.of_domains hw.2.2.1 words floats tokens, text.attributes.algebraic,
    fun _ _ found _ mem => Context.equation_sound valid hw found mem,
    fun _ _ found _ _ mem => Context.coercion_sound valid hw found mem,
    stated, ⟨w.choice,hw.2.2.1,text.attributes⟩, text.units, casts, fun _ _ => Context.strictlyBelow_sound valid,
    fun _ typed check => Context.injective_sound valid hw (by rw [hw.2.1]; exact typed) check,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s p hp
    have pr := valid.1.requestPresents x
    have src := (P1.Spec.answerable_iff x).mp valid
    have rule := (P1.Spec.nodeOK_iff pr [] p).mp (P1.checked_node hp.2)
    have out := (P1.Spec.result_iff pr p s).mp hp.1
    exact (P1.Spec.sortOK_iff pr [] s).mpr (src.text.ground_result rule out)
  · intro ρ hρ
    have hs : ρ.Sorted w.sig KSort.var := by rw [hw.2.1]; exact hρ
    have facts := Context.valueFacts (host := plugin.host) valid hw hs words (by
      intro s t check read
      obtain ⟨_, h⟩ := scalar s t check read
      exact fun a b ha hb => ((h a).mp ha).trans ((h b).mp hb).symm) (by
      intro h ps nodes bound
      rw [hw.2.1] at nodes
      exact constant_one sorted stated
        (fun op typed check => Context.singleValued_sound valid hw (hw.2.1 ▸ typed) check)
        hρ nodes bound)
    rw [hw.2.1] at facts
    exact facts
  · intro ρ hρ p hp check
    have hs : ρ.Sorted w.sig KSort.var := by rw [hw.2.1]; exact hρ
    have nodes : p.every (P1.nodeOK w.sig []) = true := by rw [hw.2.1]; exact hp
    exact Context.singleton_sound valid hw hs calls scalar nodes check
  · intro ρ hρ p hp check
    have hs : ρ.Sorted w.sig KSort.var := by rw [hw.2.1]; exact hρ
    have nodes : p.every (P1.nodeOK w.sig []) = true := by rw [hw.2.1]; exact hp
    exact Context.inhabited_sound valid hw hs calls (fun s t h read => by
      obtain ⟨z, eq⟩ := scalar s t h read
      exact ⟨z, (eq z).mpr rfl⟩) nodes check
  · exact sound x.signature x.readings w.choice hw.2.2.1 w.M sorted spec
  · intro s c found ρ hρ
    have hs : ρ.Sorted w.sig KSort.var := by rw [hw.2.1]; exact hρ
    have only := Context.onlyValue_sound valid hw hs found
    rw [hw.2.1] at only
    exact only
  · intro s mem
    exact (Written.Indexed.of_frame valid hw).oneSort mem

theorem default_host (valid : P1.Answerable x) (hw : w.Realizes std x)
    (laws : Builtin.defaultPlugin.spec x.signature w.choice w.M) :
    Basis (Context.make x Builtin.defaultHost) w.M :=
  of_plugin valid hw Builtin.defaultPlugin_sound laws (Builtin.default_words laws)
    (Builtin.default_floats laws) (Builtin.default_scalars laws)
    (TokenFacts.of_scalars (Builtin.default_scalars laws) (Builtin.default_tokens laws)
      (Builtin.default_vars laws) hw.2.2.1)

theorem atMostOne (b : Basis ctx M) {ρ : Valuation M} (hρ : ρ.Sorted ctx.sig KSort.var)
    (hp : Checked ctx.sig [] s p) (check : ctx.atMostOne p = true) :
    AtMostOne (M.denotes ρ p) :=
  (b.one ρ hρ).one (residual := false) p hp.2 check

theorem sorted (b : Basis ctx M) {ρ : Valuation M} (hρ : ρ.Sorted ctx.sig KSort.var)
    (hp : Checked ctx.sig [] s p) : SortedAt ctx.sig M KSort.var ρ s p :=
  ⟨hp.1, soundSort_of_sorted b.model hρ p hp⟩

theorem child (b : Basis ctx M) {ρ : Valuation M} (hρ : ρ.Sorted ctx.sig KSort.var)
    (hp : Checked ctx.sig [] s p) : NegBody ctx.sig M KSort.var ρ s p := by
  rintro t body rfl
  have eq : t = s := Option.some.inj hp.1
  subst t
  exact b.sorted hρ hp.unary

end Basis
end KoreLean.Exec.Normalize

namespace KoreLean.Exec.Normalize

open Guards
open Builtin.CheckedCall

variable {ctx : Context} {M : Model} {s : KSort} {h : Head} {ps : List Pat}

private theorem args_empty {ρ : Valuation M} (dead : ps.any isBot = true)
    (xs : List M.Val) : ¬ M.denoteArgs KSort.var ρ ps xs := by
  induction ps generalizing xs with
  | nil => contradiction
  | cons a as ih =>
    rw [List.any_cons, Bool.or_eq_true] at dead
    rw [Model.denoteArgs]
    rintro ⟨x, tail, rfl, hx, ht⟩
    exact dead.elim (fun bot => bot_empty bot x hx) (fun rest => ih rest tail ht)

theorem to_bottom {p : Pat} (b : Basis ctx M) (hp : Checked ctx.sig [] s p)
    (empty : ∀ ρ : Valuation M, ρ.Sorted ctx.sig KSort.var → ¬ Inhabits (M.denotes ρ p)) :
    Replaces ctx.sig M s p (.bot s) := by
  refine ⟨(Sweep.Domain.bot (b.sort s p hp)).checked,
    fun _ h => False.elim (List.not_mem_nil h), ?_⟩
  intro ρ sorted
  exact funext fun z => propext ⟨fun hz => False.elim (empty ρ sorted ⟨z, hz⟩), False.elim⟩

theorem to_top {p : Pat} (b : Basis ctx M) (hp : Checked ctx.sig [] s p)
    (full : ∀ ρ : Valuation M, ρ.Sorted ctx.sig KSort.var →
      Included (M.carrier (s.subst KSort.var)) (M.denotes ρ p)) :
    Replaces ctx.sig M s p (.top s) := by
  refine ⟨(Sweep.Domain.top (b.sort s p hp)).checked,
    fun _ h => False.elim (List.not_mem_nil h), ?_⟩
  intro ρ sorted
  exact funext fun z => propext ⟨(b.sorted sorted hp).inside z, full ρ sorted z⟩

theorem applyHead (b : Basis ctx M) (hp : Checked ctx.sig [] s (.app h ps)) :
    Replaces ctx.sig M s (.app h ps) (ctx.applyHead h ps) := by
  obtain ⟨ts, profile, _⟩ := P1.checked_app hp.2 hp.1
  unfold Context.applyHead
  rw [profile]
  dsimp only
  split
  next dead =>
    apply to_bottom b hp
    intro ρ _
    rintro ⟨z, xs, hxs, _⟩
    exact args_empty dead xs hxs
  next =>
    cases found : Builtin.call? ctx.sig h ps with
    | none => exact .refl hp
    | some c =>
      dsimp only
      obtain ⟨head, args⟩ := call_source found
      have sound := b.host h ps c found
      cases answer : ctx.host ctx.sig ctx.readings c with
      | unknown => exact .refl hp
      | undefined =>
        apply to_bottom b hp
        intro ρ sorted
        have empty := sound ρ sorted
        rw [answer] at empty
        simpa only [Builtin.CorrectResult, head, args] using empty
      | singleton p =>
        apply retain hp
        intro ρ sorted
        have same := sound ρ sorted
        rw [answer] at same
        simp only [Builtin.CorrectResult, head, args] at same
        exact funext fun z => propext (same.1 z)
      | value p =>
        apply retain hp
        intro ρ sorted
        have same := sound ρ sorted
        rw [answer] at same
        simp only [Builtin.CorrectResult, head, args] at same
        exact funext fun z => propext (same z)

end KoreLean.Exec.Normalize

namespace KoreLean.Exec.Normalize

open Guards

/-- Intermediate simplifications share a free-variable bound. Individual
    simplifications may remove different subsets of the variables. -/
structure Part (sig : Signature) (s : KSort) (vs : List Var) (p : Pat) : Prop where
  checked : Checked sig [] s p
  support : ∀ x ∈ p.freeVars, x ∈ vs

namespace Part

variable {sig : Signature} {s t : KSort} {p q : Pat} {vs : List Var}

theorem self (hp : Checked sig [] s p) : Part sig s p.freeVars p :=
  ⟨hp, fun _ h => h⟩

theorem bot (ty : sig.sortOK [] s = true) : Part sig s vs (.bot s) :=
  ⟨(Sweep.Domain.bot ty).checked, fun _ h => False.elim (List.not_mem_nil h)⟩

theorem top (ty : sig.sortOK [] s = true) : Part sig s vs (.top s) :=
  ⟨(Sweep.Domain.top ty).checked, fun _ h => False.elim (List.not_mem_nil h)⟩

theorem left (hp : Checked sig [] s p) (q : Pat) :
    Part sig s (p.freeVars ++ (q.freeVars ++ [])) p :=
  ⟨hp, fun _ h => List.mem_append.mpr (.inl h)⟩

theorem right (p : Pat) (hq : Checked sig [] s q) :
    Part sig s (p.freeVars ++ (q.freeVars ++ [])) q :=
  ⟨hq, fun _ h => List.mem_append.mpr (.inr (List.mem_append.mpr (.inl h)))⟩

theorem binary (op : Binary) (ty : sig.sortOK [] s = true)
    (a : Part sig s vs p) (b : Part sig s vs q) : Part sig s vs (.bin op s p q) := by
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · have node : P1.nodeOK sig [] (.bin op s p q) = true := by
      simp [P1.nodeOK, Pat.localSorts, Pat.annotatedSort?, ty, a.checked.1, b.checked.1]
    change (P1.nodeOK sig [] (.bin op s p q) &&
      (p.every (P1.nodeOK sig []) && (q.every (P1.nodeOK sig []) && true))) = true
    rw [node, a.checked.2, b.checked.2] <;> rfl
  · intro x hx
    change x ∈ p.freeVars ++ (q.freeVars ++ []) at hx
    rw [List.append_nil, List.mem_append] at hx
    exact hx.elim (a.support x) (b.support x)

theorem negate (ty : sig.sortOK [] s = true) (a : Part sig s vs p) :
    Part sig s vs (.un .neg s p) := by
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · have node : P1.nodeOK sig [] (.un .neg s p) = true := by
      simp [P1.nodeOK, Pat.localSorts, Pat.annotatedSort?, ty, a.checked.1]
    change (P1.nodeOK sig [] (.un .neg s p) && (p.every (P1.nodeOK sig []) && true)) = true
    rw [node, a.checked.2] <;> rfl
  · intro x hx
    change x ∈ p.freeVars ++ [] at hx
    exact a.support x (by simpa using hx)

theorem negated (ty : sig.sortOK [] s = true) (a : Part sig s vs p) :
    Part sig s vs (neg s p) := by
  cases p with
  | top _ => exact bot ty
  | bot _ => exact top ty
  | un op t r =>
    cases op with
    | next => exact negate ty a
    | neg =>
      have eq : t = s := Option.some.inj a.checked.1
      subst t
      exact ⟨a.checked.unary, fun _ h => a.support _ (List.mem_append.mpr (.inl h))⟩
  | _ => exact negate ty a

theorem disjunction (ty : sig.sortOK [] s = true) (a : Part sig s vs p) (b : Part sig s vs q) :
    Part sig s vs (disjoin s p q) := by
  unfold disjoin
  split
  · exact top ty
  · split
    · exact b
    · split
      · exact a
      · exact binary .disj ty a b

theorem conjunction (ty : sig.sortOK [] s = true) (a : Part sig s vs p) (b : Part sig s vs q) :
    Part sig s vs (conjoin s p q) := by
  unfold conjoin
  split
  · exact bot ty
  · split
    · exact b
    · split
      · exact a
      · exact binary .conj ty a b

theorem both (ctx : Context) (ty : sig.sortOK [] s = true)
    (a : Part sig s vs p) (b : Part sig s vs q) : Part sig s vs (ctx.both s p q) := by
  unfold Context.both
  split
  · exact bot ty
  · exact conjunction ty a b

theorem defined (ctx : Context) (arg : sig.sortOK [] t = true) (ty : sig.sortOK [] s = true)
    (a : Part sig t vs p) : Part sig s vs (ctx.defined t s p) := by
  unfold Context.defined
  split
  · exact bot ty
  · split
    · exact top ty
    · refine ⟨⟨rfl, ?_⟩, ?_⟩
      · have node : P1.nodeOK sig [] (.test .ceil t s p) = true := by
          simp [P1.nodeOK, Pat.localSorts, arg, ty, a.checked.1]
        change (P1.nodeOK sig [] (.test .ceil t s p) &&
          (p.every (P1.nodeOK sig []) && true)) = true
        rw [node, a.checked.2] <;> rfl
      · intro x hx
        change x ∈ p.freeVars ++ [] at hx
        exact a.support x (by simpa using hx)

end Part
end KoreLean.Exec.Normalize
