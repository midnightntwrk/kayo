import KoreLean.Builtins.MInt.Graph
import KoreLean.Proofs.ContextFacts
import KoreLean.Proofs.Uniqueness
import KoreLean.Proofs.ContextSeparation
import KoreLean.Proofs.Normalize.Tokens

namespace KoreLean.Exec.Context

variable {x : Request} {host : Builtin.Host} {std : Standard} {w : Frame}
  {σ : SortEnv} {η : Valuation w.M}

theorem app_profile {sig : Signature} {h : Head} {ps : List Pat}
    (ok : (Pat.app h ps).every (P1.nodeOK sig []) = true) :
    ∃ ts s, Written.Profiled sig ⟨h, ts, s⟩ ∧ P1.argumentsOK sig ps ts = true ∧
      ∀ p ∈ ps, p.every (P1.nodeOK sig []) = true := by
  cases found : sig.profile? h with
  | none =>
    have node := P1.checked_node ok
    simp [P1.nodeOK, found] at node
  | some pair =>
    obtain ⟨ts, s⟩ := pair
    have out : sig.result? (.app h ps) = some s := by simp [Signature.result?, found]
    obtain ⟨us, decl, sorts, typed, children⟩ := P1.checked_app ok out
    exact ⟨us, s, ⟨decl, sorts⟩, typed, children⟩

theorem head_fixed {sig : Signature} {op : Operation}
    (typed : Written.Profiled sig op) (σ : SortEnv) : op.head.subst σ = op.head :=
  Head.subst_ground σ op.head (sig.sortArgs_ground _ (List.all_eq_true.mp typed.2))

/-- The scalar premise remains separate because a standard can define its
    own token semantics. Application cases are discharged by the context. -/
theorem valueFacts (valid : P1.Answerable x) (hw : w.Realizes std x) (sorted : η.Sorted w.sig σ)
    (words : Builtin.MInt.Laws x.signature w.choice w.M)
    (scalar : ∀ s t, (Pat.dv s t).every (P1.nodeOK w.sig []) = true →
      (make x host).uniqueToken s t = true → AtMostOne (w.M.token (s.subst σ) t))
    (constant : ∀ h ps, (Pat.app h ps).every (P1.nodeOK w.sig []) = true →
      (make x host).constantBound h ps = true → AtMostOne (w.M.denote σ η (.app h ps))) :
    ValueFacts (make x host) w.M σ η (fun p => p.every (P1.nodeOK w.sig []) = true) := by
  refine ⟨?_, ?_, scalar, ?_, constant, ?_⟩
  · intro h ps ok
    obtain ⟨_, _, _, _, children⟩ := app_profile ok
    exact children
  · intro s p q ok
    obtain ⟨_, _, left, right⟩ := P1.checked_bin ok
    exact ⟨left, right⟩
  · intro h s t ok
    have test := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    obtain ⟨_,_,_,_,_,_,_,_,_,_,ground,_⟩ := Builtin.MInt.family test
    rw [KSort.subst_ground σ _ ground]
    exact words.bound s t test
  · intro h ps ok check
    obtain ⟨ts, s, typed, args, children⟩ := app_profile ok
    exact ⟨⟨h, ts, s⟩, (head_fixed typed σ).symm, singleValued_sound valid hw typed check,
      hw.2.2.2.text.sorted.args_of_every ps ts children args η sorted⟩

theorem all_fold {f : Pat → List Bool → Bool} {ps : List Pat}
    (ok : (Pat.foldList f ps).all id = true) : ∀ p ∈ ps, p.fold f = true := by
  induction ps with
  | nil => exact fun _ h => False.elim (List.not_mem_nil h)
  | cons p ps ih =>
    rw [Pat.foldList, List.all_cons, Bool.and_eq_true] at ok
    exact List.forall_mem_cons.mpr ⟨ok.1, ih ok.2⟩

def SingleCalls (ctx : Context) (M : Model) (sig : Signature) (σ : SortEnv) : Prop :=
  ∀ η : Valuation M, η.Sorted sig σ → ∀ h ps, ctx.hostSingleton h ps = true →
    ∃ z, ∀ y, M.denote σ η (.app h ps) y ↔ y = z

/- Exactly one value for each fixed valuation. Free element variables
    are permitted. The proof first identifies a unique tuple, then applies
    both halves of functionality to that typed tuple. -/
mutual
  theorem singleton_sound (valid : P1.Answerable x) (hw : w.Realizes std x)
      (sorted : η.Sorted w.sig σ)
      (calls : SingleCalls (make x host) w.M w.sig σ)
      (scalar : ∀ s t, (Pat.dv s t).every (P1.nodeOK w.sig []) = true →
        (make x host).knownToken s t = true → ∃ z, ∀ y, w.M.token (s.subst σ) t y ↔ y = z)
      {p : Pat} (checked : p.every (P1.nodeOK w.sig []) = true)
      (check : (make x host).singleton p = true) :
      ∃ z, ∀ y, w.M.denote σ η p y ↔ y = z := by
    cases p with
    | var v =>
      have kind : v.isSet = false := by simpa [singleton] using check
      exact ⟨η.elem v, fun _ => Model.elem_iff kind⟩
    | dv s t =>
      rw [Model.denote]
      exact scalar s t checked (by simpa [singleton] using check)
    | app h ps =>
      obtain ⟨ts, s, typed, args, children⟩ := app_profile checked
      rw [singleton] at check
      rcases Bool.or_eq_true_iff.mp check with full | known
      case inr => exact calls η sorted h ps (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp known).1).1
      obtain ⟨full, each⟩ := Bool.and_eq_true_iff.mp full
      obtain ⟨xs, only⟩ := singleton_args valid hw sorted calls scalar children (List.all_eq_true.mp each)
      have inputs := hw.2.2.2.text.sorted.args_of_every ps ts children args η sorted xs
        ((only xs).mpr rfl)
      have func := functional_sound valid hw typed full
      obtain ⟨z, hz, unique⟩ := w.M.functional_unique func inputs
      have same : h.subst σ = h := head_fixed typed σ
      refine ⟨z, ?_⟩
      intro y
      rw [Model.denote, same]
      constructor
      · rintro ⟨ys, hys, rel⟩
        rw [(only ys).mp hys] at rel
        exact unique y rel
      · rintro rfl
        exact ⟨xs, (only xs).mpr rfl, hz⟩
    | _ => simp [singleton] at check

  theorem singleton_args (valid : P1.Answerable x) (hw : w.Realizes std x)
      (sorted : η.Sorted w.sig σ)
      (calls : SingleCalls (make x host) w.M w.sig σ)
      (scalar : ∀ s t, (Pat.dv s t).every (P1.nodeOK w.sig []) = true →
        (make x host).knownToken s t = true → ∃ z, ∀ y, w.M.token (s.subst σ) t y ↔ y = z)
      {ps : List Pat} (checked : ∀ p ∈ ps, p.every (P1.nodeOK w.sig []) = true)
      (check : ∀ p ∈ ps, (make x host).singleton p = true) :
      ∃ xs, ∀ ys, w.M.denoteArgs σ η ps ys ↔ ys = xs := by
    cases ps with
    | nil => exact ⟨[], fun _ => Iff.rfl⟩
    | cons p ps =>
      obtain ⟨z, only⟩ := singleton_sound valid hw sorted calls scalar (checked p (.head _)) (check p (.head _))
      obtain ⟨zs, rest⟩ := singleton_args valid hw sorted calls scalar
        (ps := ps) (fun q h => checked q (.tail _ h)) (fun q h => check q (.tail _ h))
      refine ⟨z :: zs, ?_⟩
      intro ys
      rw [Model.denoteArgs]
      constructor
      · rintro ⟨y, xs, rfl, hy, hx⟩
        rw [(only y).mp hy, (rest xs).mp hx]
      · rintro rfl
        exact ⟨z, zs, rfl, (only z).mpr rfl, (rest zs).mpr rfl⟩
end

end KoreLean.Exec.Context

namespace KoreLean.Exec.Context

variable {x : Request} {host : Builtin.Host} {std : Standard} {w : Frame}
  {σ : SortEnv} {η ξ : Valuation w.M}

private theorem pick_arg {M : Model} {sig : Signature} {ρ : Valuation M}
    {ps : List Pat} {ts : List KSort} {xs : List M.Val} {p : Pat}
    (ok : P1.argumentsOK sig ps ts = true) (args : M.denoteArgs σ ρ ps xs)
    (mem : p ∈ ps) :
    ∃ t v, (t,v) ∈ ts.zip xs ∧ sig.result? p = some t ∧ M.denote σ ρ p v := by
  induction ps generalizing ts xs with
  | nil => contradiction
  | cons q ps ih =>
    cases ts with
    | nil => simp [P1.argumentsOK] at ok
    | cons t ts =>
      obtain ⟨ty,rest⟩ := P1.checked_args_cons ok
      rw [Model.denoteArgs] at args
      obtain ⟨v,vs,rfl,hv,hvs⟩ := args
      rw [List.zip_cons_cons]
      rcases List.mem_cons.mp mem with rfl|later
      · exact ⟨_,_,.head _,ty,hv⟩
      obtain ⟨_,_,m,h⟩ := ih rest hvs later
      exact ⟨_,_,.tail _ m,h⟩

private theorem base_unique (valid : P1.Answerable x) (hw : w.Realizes std x)
    {p : Pat} (nodes : p.every (P1.nodeOK w.sig []) = true)
    (one : (make x host).cycleBase p = true) {u v}
    (hu : w.M.denote σ η p u) (hv : w.M.denote σ η p v) : u = v := by
  unfold cycleBase at one
  split at one
  next y =>
    simp only [Bool.not_eq_true'] at one
    simp [Model.denote,one] at hu hv
    exact hu.trans hv.symm
  next h =>
    obtain ⟨ts,s,prof,ok,_⟩ := app_profile nodes
    have len : ts = [] := by simpa [P1.argumentsOK,eq_comm (a := 0)] using ok
    subst ts
    simp only [Model.denote,Model.denoteArgs,head_fixed prof σ,exists_eq_left] at hu hv
    exact singleValued_sound valid hw prof one [] trivial u v hu hv
  next => contradiction

private theorem rank_path (valid : P1.Answerable x) (hw : w.Realizes std x)
    (ht : Presentation.Height x.signature w.choice w.M)
    (sorted : η.Sorted w.sig σ) {p : Pat} {s : KSort} {u}
    (base : (make x host).cycleBase p = true)
    (ty : w.sig.result? p = some s) (hu : w.M.denote σ η p u)
    {q : Pat} {t : KSort} {z} (nodes : q.every (P1.nodeOK w.sig []) = true)
    (out : w.sig.result? q = some t) (hz : w.M.denote σ η q z)
    {fuel : Nat} {strict : Bool}
    (ok : (make x host).belowTerm p fuel strict q = true) :
    ht.rank s u ≤ ht.rank t z ∧ (strict = false → ht.rank s u < ht.rank t z) := by
  induction fuel generalizing q t z strict with
  | zero =>
    simp only [belowTerm,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    cases Option.some.inj (ty.symm.trans out)
    rw [base_unique valid hw nodes base hu hz]
    exact ⟨Nat.le_refl _,by simp⟩
  | succ n ih =>
    unfold belowTerm at ok
    rcases Bool.or_eq_true_iff.mp ok with here|step
    · obtain ⟨rfl,rfl⟩ := (Bool.and_eq_true_iff.mp here).imp_right eq_of_beq
      cases Option.some.inj (ty.symm.trans out)
      rw [base_unique valid hw nodes base hu hz]
      exact ⟨Nat.le_refl _,by simp⟩
    cases q with
    | app h ps =>
      obtain ⟨ts,prof,g,args,kids⟩ := P1.checked_app nodes out
      rw [Model.denote] at hz
      obtain ⟨xs,vals,rel⟩ := hz
      rw [head_fixed (op := ⟨h,ts,t⟩) ⟨prof,g⟩ σ] at rel
      have typed := hw.2.2.2.text.sorted.args_of_every ps ts kids args η sorted xs vals
      rw [hw.2.1] at prof
      rcases Bool.or_eq_true_iff.mp step with node|cast
      · obtain ⟨d,mem,checks⟩ := List.any_eq_true.mp node
        simp only [Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at checks
        obtain ⟨⟨⟨gen,eq⟩,pr⟩,a,m,path⟩ := checks
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (prof.symm.trans pr))
        rw [eq] at rel
        obtain ⟨r,v,inPair,rt,hv⟩ := pick_arg args vals m
        have lt := Nat.lt_of_le_of_lt (ih (kids a m) rt hv path).1
          (ht.node d mem gen xs z typed rel _ inPair)
        exact ⟨Nat.le_of_lt lt,fun _ => lt⟩
      · split at cast
        next a b r =>
          simp only [Bool.and_eq_true,beq_iff_eq] at cast
          obtain ⟨⟨⟨mode,edge⟩,pr⟩,path⟩ := cast
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (prof.symm.trans pr))
          rw [Model.denoteArgs] at vals
          obtain ⟨v,vs,rfl,hv,rest⟩ := vals
          change vs = [] at rest
          subst vs
          have le := ht.cast (hw.2.2.1.of_selected mode) a t (strictlyBelow_sound valid edge)
            v z typed.1 rel
          have part := ih (kids r (.head _)) (P1.checked_args_cons args).1 hv path
          exact ⟨Nat.le_trans part.1 le,fun eq => Nat.lt_of_lt_of_le (part.2 eq) le⟩
        next => contradiction
    | _ => contradiction

theorem diagonalCycle_false (valid : P1.Answerable x) (hw : w.Realizes std x)
    (sorted : ξ.Sorted w.sig σ) {h : Head} {ps qs : List Pat} {ts s}
    (prof : Written.Profiled w.sig ⟨h,ts,s⟩)
    (args : P1.argumentsOK w.sig ps ts = true) (rest : P1.argumentsOK w.sig qs ts = true)
    (kids : ∀ q ∈ qs, q.every (P1.nodeOK w.sig []) = true)
    (ok : (make x host).diagonalCycle h ps qs = true) {xs}
    (l : w.M.denoteArgs σ η ps xs) (r : w.M.denoteArgs σ ξ qs xs) : False := by
  unfold diagonalCycle at ok
  split at ok
  next a b p q =>
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at ok
    obtain ⟨ok,policy⟩ := ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl,elem⟩,base⟩,mark⟩,ctor⟩,gen⟩,path⟩,on⟩,free⟩ := ok
    have attr := hw.2.2.2.text.attributes
    rw [hw.2.1] at prof attr
    obtain ⟨ht⟩ := (attr.presentation on _ (constructorHead_sound valid hw prof mark)).height
      (hw.2.2.1.of_selected ctor) (hw.2.2.1.of_selected gen) free (by
        rcases Bool.or_eq_true_iff.mp policy with empty|both
        · exact .inl empty
        · simp only [Bool.and_eq_true,beq_iff_eq] at both
          exact .inr ⟨hw.2.2.1.of_selected both.1,hw.2.2.1.of_selected both.2⟩)
    have types : ts = [a.ty,a.ty] := by
      match ts with
      | [i,j] =>
        simp [P1.argumentsOK,Signature.result?,Pat.annotatedSort?] at args
        obtain ⟨rfl,rfl⟩ := args; rfl
      | [] | [_] | _::_::_::_ => simp [P1.argumentsOK] at args
    subst ts
    obtain ⟨tp,tq⟩ := P1.checked_args_cons rest
    simp [Model.denoteArgs,Model.denote,elem] at l
    subst xs
    simp [Model.denoteArgs] at r
    obtain ⟨_,_,⟨rfl,rfl⟩,left,v,eq,right⟩ := r
    cases List.cons.inj eq |>.1
    exact Nat.lt_irrefl _ ((rank_path valid hw ht sorted base tp left (kids q (by simp))
      (P1.checked_args_cons tq).1 right path).2 rfl)
  next => contradiction

end KoreLean.Exec.Context

namespace KoreLean.Exec.Context
variable {x : Request} {host : Builtin.Host} {std : Standard} {w : Frame}
  {σ : SortEnv} {η : Valuation w.M}

theorem lowerApart_false (valid : P1.Answerable x) (hw : w.Realizes std x)
    (sorted : η.Sorted w.sig σ) {h g : Head} {ps : List Pat} {ts us : List KSort} {s : KSort}
    (left : Written.Profiled w.sig ⟨h,ts,s⟩) (right : Written.Profiled w.sig ⟨g,us,s⟩)
    (args : P1.argumentsOK w.sig ps ts = true)
    (kids : ∀ p ∈ ps, p.every (P1.nodeOK w.sig []) = true)
    (ok : (make x host).lowerApart h ps g = true)
    {xs ys} (lx : w.M.denoteArgs σ η ps xs) (tx : w.M.TypedArgs ts xs) (ty : w.M.TypedArgs us ys)
    {z} (l : w.M.rel h xs z) (r : w.M.rel g ys z) : False := by
  unfold lowerApart at ok
  split at ok
  next a t k vs b u =>
    simp only [directInjection,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Option.any_eq_true] at ok
    obtain ⟨⟨⟨⟨⟨⟨diff,same⟩,na⟩,nb⟩,⟨⟨ea,pa⟩,unique⟩⟩,⟨⟨eb,pb⟩,_⟩⟩,sorts,common,all⟩ := ok
    subst u
    rw [hw.2.1] at left right
    obtain ⟨et,es⟩ : ts = [a] ∧ s = t := Prod.mk.inj (Option.some.inj (left.1.symm.trans pa))
    have eu : us = [b] := (Prod.mk.inj (Option.some.inj (right.1.symm.trans pb))).1
    subst ts us s
    rw [Model.denoteArgs] at lx
    obtain ⟨i,tail,rfl,hi,nil⟩ := lx
    change tail = [] at nil
    subst tail
    match ys with
    | [j] =>
      have laws := hw.2.2.2.text.injections
      rw [hw.2.1] at laws
      obtain ⟨d,v,da,db,cv,cast,_⟩ := laws.overlap a b _ (strictlyBelow_sound valid ea)
        (strictlyBelow_sound valid eb) unique i j z tx.1 ty.1 (.inr ⟨na,l⟩) (.inr ⟨nb,r⟩)
      have mem := ((commonLower_sound valid common).2 d).mpr ⟨da,db⟩
      have ok := List.all_eq_true.mp all d mem
      simp only [Bool.and_eq_true,bne_iff_ne] at ok
      obtain ⟨⟨⟨ne,gd⟩,ga⟩,scope⟩ := ok
      obtain ⟨ks,prof,ground,types,children⟩ := P1.checked_app (kids _ (.head _))
        (P1.checked_args_cons args).1
      have pk : Written.Profiled w.sig ⟨k,ks,a⟩ := ⟨prof,ground⟩
      have pc : Written.Profiled w.sig (injection d a) := by
        rw [hw.2.1]
        have test := scope
        simp only [castScoped,injection,directInjection,Bool.and_eq_true] at test
        exact ⟨eq_of_beq test.1.1.1.1.1.2,by simp [injection]; exact ⟨gd,ga⟩⟩
      have distinct : (injection d a).head.name ≠ k.name := Ne.symm diff
      apply castScoped_sound valid hw pc pk rfl distinct scope i
      · exact ⟨[v],⟨cv,trivial⟩,(cast.resolve_left (fun h => ne h.1)).2⟩
      rw [Model.denote] at hi
      obtain ⟨vals,hv,rel⟩ := hi
      rw [head_fixed pk σ] at rel
      exact ⟨vals,hw.2.2.2.text.sorted.args_of_every vs ks children types η sorted vals hv,rel⟩
    | [] | _::_::_ => simp [Model.TypedArgs] at ty
  next => contradiction

end KoreLean.Exec.Context

namespace KoreLean.Exec.Context

variable {x : Request} {host : Builtin.Host} {std : Standard} {w : Frame}
  {σ : SortEnv} {η ξ : Valuation w.M}

private theorem nonbottom {M : Model} {ρ : Valuation M} {p : Pat} {z : M.Val}
    (value : M.denote σ ρ p z) : isBot p = false := by
  cases p with
  | bot _ =>
    rw [Model.denote] at value
    exact False.elim value
  | _ => rfl

private theorem apart_conjunction {ctx : Context} {s : KSort} {a b q : Pat}
    (nonempty : isBot q = false) (ok : ctx.apart (.bin .conj s a b) q = true) :
    ctx.apart a q = true ∨ ctx.apart b q = true := by
  cases q <;> first | exact Bool.or_eq_true_iff.mp ok | exact False.elim (Bool.false_ne_true nonempty.symm)

private theorem apart_tokens (hw : w.Realizes std x) (tokens : LiteralFacts (make x host) w.M)
    {s : KSort} {t u : String} (left : (Pat.dv s t).every (P1.nodeOK w.sig []) = true)
    (check : (make x host).apart (.dv s t) (.dv s u) = true) (z : w.M.Val)
    (l : w.M.denote σ η (.dv s t) z) (r : w.M.denote σ ξ (.dv s u) z) : False := by
  have ty := P1.checked_local left (s := s) (.head _)
  rw [hw.2.1] at ty
  have same := P1.checked_subst σ left (s := s) (.head _)
  rw [Model.denote, same] at l r
  cases a : (make x host).literal? s t with
  | none => simp [apart, a] at check
  | some v =>
    cases b : (make x host).literal? s u with
    | none => simp [apart, a, b] at check
    | some j =>
      have ne : v ≠ j := by simpa [apart, a, b] using check
      exact tokens.apart ty a b ne z l r

mutual
  /-- A shared output of the same injective head forces the same argument
      tuple. Different heads require an actual disjointness law. -/
  theorem apart_sound {η : Valuation w.M} (valid : P1.Answerable x) (hw : w.Realizes std x)
      (sorted : η.Sorted w.sig σ) (other : ξ.Sorted w.sig σ) (tokens : LiteralFacts (make x host) w.M)
      {p q : Pat} {s : KSort}
      (left : p.every (P1.nodeOK w.sig []) = true) (right : q.every (P1.nodeOK w.sig []) = true)
      (first : w.sig.result? p = some s) (second : w.sig.result? q = some s)
      (check : (make x host).apart p q = true) (z : w.M.Val)
      (l : w.M.denote σ η p z) (r : w.M.denote σ ξ q z) : False := by
    have nonempty := nonbottom r
    cases p with
    | bot _ =>
      rw [Model.denote] at l
      exact l
    | dv t text =>
      cases q with
      | bot _ => exact Bool.false_ne_true nonempty.symm
      | dv u other =>
        have one : t = s := Option.some.inj first
        have two : u = s := Option.some.inj second
        subst t
        subst u
        exact apart_tokens hw tokens left check z l r
      | _ => exact Bool.false_ne_true check
    | app h ps =>
      cases q with
      | bot _ => exact Bool.false_ne_true nonempty.symm
      | app k qs =>
        obtain ⟨ts, hp, hs, args, children⟩ := P1.checked_app left first
        obtain ⟨us, kp, ks, rest, others⟩ := P1.checked_app right second
        have a : Written.Profiled w.sig ⟨h, ts, s⟩ := ⟨hp, hs⟩
        have b : Written.Profiled w.sig ⟨k, us, s⟩ := ⟨kp, ks⟩
        have hm := hw.2.2.2.text.sorted
        rw [Model.denote] at l r
        obtain ⟨xs, lx, hx⟩ := l
        obtain ⟨ys, ry, ky⟩ := r
        have tx := hm.args_of_every ps ts children args η sorted xs lx
        have ty := hm.args_of_every qs us others rest ξ other ys ry
        have fixedH : h.subst σ = h := head_fixed a σ
        have fixedK : k.subst σ = k := head_fixed b σ
        rw [fixedH] at hx
        rw [fixedK] at ky
        simp only [apart, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at check
        rcases check with ((sep | low) | low) | ⟨⟨same, mono,_⟩, recurse⟩
        · exact separated_sound valid hw a b rfl sep z ⟨xs, tx, hx⟩ ⟨ys, ty, ky⟩
        · exact lowerApart_false valid hw sorted a b args children low lx tx ty hx ky
        · exact lowerApart_false valid hw other b a rest others low ry ty tx ky hx
        · subst k
          have sorts : ts = us := congrArg Prod.fst (Option.some.inj (hp.symm.trans kp))
          subst us
          have eq := injectiveOn_sound valid hw a mono σ η ξ xs ys lx ry tx ty z hx ky
          subst ys
          rcases recurse with sub | cycle
          · exact apartArgs_sound valid hw sorted other tokens children others args rest sub xs lx ry
          · exact diagonalCycle_false valid hw other a args rest others cycle lx ry
      | _ => exact Bool.false_ne_true check
    | bind op t v a =>
      cases op with
      | ex =>
        have eq : t = s := Option.some.inj first
        subst t
        obtain ⟨_, out, child⟩ := P1.checked_bind left
        rw [Model.denote, Model.quantify] at l
        obtain ⟨u, hu, ha⟩ := l
        have test : (make x host).apart a q = true := by
          cases q <;> first | exact check | exact False.elim (Bool.false_ne_true nonempty.symm)
        exact apart_sound valid hw (sorted.put (x := v) hu) other tokens child right out second test z ha r
      | _ => cases q <;> first | exact Bool.false_ne_true check | exact Bool.false_ne_true nonempty.symm
    | bin op t a b =>
      cases op with
      | conj =>
        have eq : t = s := Option.some.inj first
        subst t
        obtain ⟨ha, hb, ca, cb⟩ := P1.checked_bin left
        rw [Model.denote, Model.binary] at l
        cases apart_conjunction nonempty check with
        | inl h => exact apart_sound valid hw sorted other tokens ca right ha second h z l.1 r
        | inr h => exact apart_sound valid hw sorted other tokens cb right hb second h z l.2 r
      | _ => cases q <;> first | exact Bool.false_ne_true check | exact Bool.false_ne_true nonempty.symm
    | _ => cases q <;> first | exact Bool.false_ne_true check | exact Bool.false_ne_true nonempty.symm

  theorem apartArgs_sound {η : Valuation w.M} (valid : P1.Answerable x) (hw : w.Realizes std x)
      (sorted : η.Sorted w.sig σ) (other : ξ.Sorted w.sig σ) (tokens : LiteralFacts (make x host) w.M)
      {ps qs : List Pat} {ts : List KSort}
      (left : ∀ p ∈ ps, p.every (P1.nodeOK w.sig []) = true)
      (right : ∀ q ∈ qs, q.every (P1.nodeOK w.sig []) = true)
      (first : P1.argumentsOK w.sig ps ts = true) (second : P1.argumentsOK w.sig qs ts = true)
      (check : (make x host).apartArgs ps qs = true) (xs : List w.M.Val)
      (l : w.M.denoteArgs σ η ps xs) (r : w.M.denoteArgs σ ξ qs xs) : False := by
    cases ps with
    | nil => simp [apartArgs] at check
    | cons p ps =>
      cases qs with
      | nil => simp [apartArgs] at check
      | cons q qs =>
        cases ts with
        | nil => simp [P1.argumentsOK] at first
        | cons t ts =>
          obtain ⟨hp, tail⟩ := P1.checked_args_cons first
          obtain ⟨hq, rest⟩ := P1.checked_args_cons second
          rw [Model.denoteArgs] at l r
          obtain ⟨a, as', rfl, ha, hs⟩ := l
          obtain ⟨b, bs, eq, hb, ht⟩ := r
          cases eq
          rw [apartArgs, Bool.or_eq_true] at check
          cases check with
          | inl head =>
            exact apart_sound valid hw sorted other tokens (left p (.head _)) (right q (.head _))
              hp hq head _ ha hb
          | inr more =>
            exact apartArgs_sound valid hw sorted other tokens
              (fun v h => left v (.tail _ h)) (fun v h => right v (.tail _ h))
              tail rest more _ hs ht
end

end KoreLean.Exec.Context
