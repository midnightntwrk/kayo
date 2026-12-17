import KoreLean.Rulings.Membership
import KoreLean.Rulings.SeparationProof

namespace KoreLean.Rulings.Membership
open Exec Exec.Refute Exec.Normalize Exec.Guards

variable {ctx : Context} {M : Model} {s : KSort} {ρ : Valuation M} {q : Pat} {h : Head}
  {z : M.Val}

theorem outside_sound (sep : Separates ctx M)
    (sorted : ρ.Sorted ctx.sig KSort.var) (hq : checkedAt ctx s q = true)
    (closed : q.closed = true) (test : outside ctx s q h = true) {op : Operation}
    (head : op.head = h) (profile : ctx.sig.profile? op.head = some (op.args,op.result))
    (left : M.denotes ρ q z) (right : M.Produces op z) : False := by
  rw [head] at profile
  simp only [outside,profile,Option.any_some,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.all_eq_true,Bool.not_eq_true'] at test
  obtain ⟨⟨⟨⟨nodup,elem⟩,tys⟩,good⟩,dis⟩ := test
  obtain ⟨xs,typed,rel⟩ := right
  have typed' : M.TypedArgs (Written.argumentSorts KSort.var (variables op.args)) xs := by
    have same : Written.argumentSorts KSort.var (variables op.args) = op.args := by
      rw [← tys]
      simp only [Written.argumentSorts,KSort.subst_id,tys]
    rw [same]
    exact typed
  obtain ⟨η,hη,vals,_⟩ := Written.assign (σ := KSort.var) sorted nodup typed'
  have hp := checkedAt_sound good
  have hqc := checkedAt_sound hq
  have app : M.denote KSort.var η (generic h op.args) z := by
    refine (Written.app_iff (σ := KSort.var) elem).mpr ?_
    rw [Head.subst_id,vals,← head]
    exact rel
  have same : M.denote KSort.var η q z := by
    rw [← Model.denote_closed KSort.var ρ η
      (P1.binderKinds_of_patternOK (Bool.and_eq_true_iff.mp hq).2) closed]
    exact left
  rcases Bool.or_eq_true_iff.mp dis with ab|ba
  · exact sep s _ _ hqc hp η hη ab z same app
  · exact sep s _ _ hp hqc η hη ba z app same

theorem uncovered_sound (f : Separation.Facts ctx M ρ) (sep : Separates ctx M)
    (test : uncovered ctx s q h = true) {op : Operation} (head : op.head = h)
    (profile : ctx.sig.profile? op.head = some (op.args,op.result))
    (left : M.denotes ρ q z) (right : M.Produces op z) : False := by
  unfold uncovered at test
  split at test
  next g y =>
    obtain ⟨⟨a,t⟩,_,test⟩ := List.any_eq_true.mp test
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at test
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl,ne⟩,edge⟩,sorts⟩,hy⟩,closed⟩,out⟩,members⟩ := test
    obtain ⟨p,_,rest⟩ := List.any_eq_true.mp members
    obtain ⟨general,_,rest⟩ := List.any_eq_true.mp rest
    simp only [Bool.and_eq_true,beq_iff_eq] at rest
    obtain ⟨⟨⟨⟨⟨⟨hp,hg⟩,prof⟩,leaf⟩,small⟩,two⟩,big⟩ := rest
    obtain ⟨j,hj,rel⟩ := Model.app_unary.mp left
    rw [Head.subst_id,hg] at rel
    obtain ⟨xs,typed,made⟩ := right
    rw [head,hp] at profile made
    rw [prof] at profile
    obtain ⟨args,_⟩ := Prod.mk.inj (Option.some.inj profile)
    rw [← args] at typed
    match xs, typed with
    | [i], typed =>
      have cj : M.carrier t j :=
        Model.Sorted.of_patternOK f.basis.model (Bool.and_eq_true_iff.mp hy).2
          (eq_of_beq (Bool.and_eq_true_iff.mp hy).1) f.sorted j hj
      obtain ⟨k,ck,cast⟩ := f.covered a t p general edge leaf small two big i j z typed.1 cj made rel
      rcases cast with ⟨same,_⟩|⟨_,cast⟩
      · exact ne same
      simp only [Separation.edge,Bool.and_eq_true,beq_iff_eq] at edge
      exact outside_sound sep f.sorted hy closed out (op := injection a t) rfl edge.2
        hj ⟨[k],⟨ck,trivial⟩,cast⟩
  next => contradiction

theorem loose_sound (f : Separation.Facts ctx M ρ) (test : loose ctx s q h = true)
    {op : Operation} (head : op.head = h)
    (profile : ctx.sig.profile? op.head = some (op.args,op.result))
    (left : M.denotes ρ q z) (right : M.Produces op z) : False := by
  unfold loose at test
  split at test
  next m =>
    rw [← head,profile] at test
    simp only [Option.any_some,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at test
    obtain ⟨out,d,_,e,_,⟨⟨⟨⟨small,member⟩,big⟩,plain⟩,ctor⟩,free⟩ := test
    have rel := Model.app_nullary.mp left
    rw [Head.subst_id] at rel
    exact f.loose d ⟨m,[],s⟩ e op small big member plain ctor free out.symm z ⟨[],trivial,rel⟩ right
  next => contradiction

theorem impossible (f : Separation.Facts ctx M ρ) (sep : Separates ctx M)
    (eqs : Equations ctx M) {w : Found} (ok : w.check ctx = true) : False := by
  obtain ⟨mem,ok⟩ := Bool.and_eq_true_iff.mp ok
  simp only [lost,Bool.and_eq_true] at ok
  obtain ⟨⟨closed,live⟩,all⟩ := ok
  obtain ⟨inside,z,hz⟩ := Separation.live f live
  simp only [vertex,Bool.and_eq_true] at live
  have hq : checkedAt ctx w.sort w.term = true := by
    simp only [checkedAt,Bool.and_eq_true]
    exact live.1
  rcases eqs.covers _ _ (List.contains_iff_mem.mp mem) z (inside z hz) with bad|⟨op,⟨member,profile⟩,_,made⟩
  · contradiction
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all _ member) with known|free
  · rcases Bool.or_eq_true_iff.mp known with direct|member
    · exact outside_sound sep f.sorted hq closed direct rfl profile.1 hz made
    · exact uncovered_sound f sep member rfl profile.1 hz made
  · exact loose_sound f free rfl profile.1 hz made

theorem found {host : Builtin.Host} {x : Request} {es : List Entry}
    (ok : citations host x = some es) : ∃ w : Found, w.check (Context.make x host) = true := by
  unfold citations at ok
  obtain ⟨w,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨w,(Builtin.CheckedCall.guard_some rest).1⟩

end KoreLean.Rulings.Membership
