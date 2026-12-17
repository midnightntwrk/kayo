import KoreLean.Rulings.Generation
import KoreLean.Proofs.Alternatives
namespace KoreLean.Rulings.Generation
open Exec Exec.Refute Exec.Normalize Exec.Guards
variable {ctx : Context} {M : Model} {s : KSort} {c : Choice} {ρ : Valuation M}
  {std : Standard} {u : Formula → Nat}

private theorem arg {ts : List KSort} {xs : List M.Val} (typed : M.TypedArgs ts xs) (mem : s ∈ ts) :
    ∃ y, (s,y) ∈ ts.zip xs := by
  induction ts generalizing xs with
  | nil => contradiction
  | cons a ts ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rcases List.mem_cons.mp mem with rfl|tail
      · exact ⟨x,.head _⟩
      obtain ⟨y,hy⟩ := ih typed.2 tail
      exact ⟨y,.tail _ hy⟩

theorem circular_impossible (b : Basis ctx M) (laws : Laws ctx.sig c M)
    (plainSig : plain ctx.sig = true) (ctor : generates c)
    (finite : c Point.finiteTerms.key = "generated") {blocked : List KSort}
    (test : circular ctx blocked = true) : False := by
  simp only [circular,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at test
  obtain ⟨⟨someSort,cover⟩,all⟩ := test
  obtain ⟨s,mem⟩ := List.exists_mem_of_ne_nil blocked (show blocked ≠ [] by intro h; simp [h] at someSort)
  have cov := cover s mem
  obtain ⟨z,hz⟩ := b.model.nonempty s (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cov).1).2
  apply laws.finite plainSig ctor finite s cov z hz (fun t _ => t ∉ blocked) _ _ mem
  · intro t _ notCovered inSet
    exact notCovered (cover _ inSet)
  · rintro f ⟨d,decl,gen⟩ xs typed previous _ _ inside
    have dep := all d decl.1
    simp only [gen,Bool.not_true,Bool.false_or,depends,Bool.or_eq_true,Bool.and_eq_true,
      Bool.not_eq_true',List.contains_iff_mem,List.any_eq_true,beq_iff_eq] at dep
    let σ := KSort.inst d.params f.head.sorts
    have out : f.result = d.result.subst σ := congrArg Operation.result decl.2.2.2
    have args : f.args = d.args.map (KSort.subst σ) := congrArg Operation.args decl.2.2.2
    rw [out] at inside
    rcases dep with ⟨ground,absent⟩|⟨t,ht,why⟩
    · rw [KSort.subst_ground σ _ ground] at inside
      simp [inside] at absent
    have hit : t.subst σ ∈ f.args := by rw [args]; exact List.mem_map_of_mem ht
    obtain ⟨y,hy⟩ := arg typed hit
    apply previous _ hy
    change t.subst σ ∈ blocked
    rcases why with rfl|⟨ground,here⟩
    · exact inside
    · rwa [KSort.subst_ground σ _ ground]

theorem confined_unique (b : Basis ctx M) (laws : Laws ctx.sig c M)
    (plainSig : plain ctx.sig = true) (ctor : generates c)
    (sorted : ρ.Sorted ctx.sig KSort.var) {h : Head}
    (test : confined ctx s h = true) : Unique M s := by
  simp only [confined,Bool.and_eq_true,value,vertex,beq_iff_eq] at test
  obtain ⟨⟨cov,⟨⟨⟨ty,good⟩,_⟩,one⟩⟩,all⟩ := test
  have hit (z) (hz : M.carrier s z) : M.denotes ρ (.app h []) z := by
    rcases laws.cover plainSig ctor s cov z hz with bad|⟨f,⟨d,decl,gen⟩,out,xs,args,rel⟩
    · contradiction
    have info := List.all_eq_true.mp all d decl.1
    simp only [gen,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,
      beq_iff_eq,List.isEmpty_iff] at info
    rcases info with ⟨ground,diff⟩|⟨⟨⟨name,params⟩,nil⟩,sorts⟩
    · rw [decl.2.2.2,SymbolDecl.operation] at out
      dsimp only at out
      rw [KSort.subst_ground _ _ ground] at out
      contradiction
    have len := decl.2.1
    rw [params] at len
    have eq : f.head = h := by
      have tag : f.head.name = d.name := congrArg (fun a : Operation => a.head.name) decl.2.2.2
      have hs := (List.length_eq_zero_iff.mp len).trans sorts.symm
      have hn := tag.trans name
      exact (show ∀ a b : Head, a.name = b.name → a.sorts = b.sorts → a = b by
        rintro ⟨_,_⟩ ⟨_,_⟩; simp; exact And.intro) f.head h hn hs
    have emp : f.args = [] := by rw [decl.2.2.2]; simp [SymbolDecl.operation,nil]
    rw [emp] at args
    cases xs with
    | cons => contradiction
    | nil =>
      rw [Model.denotes,Model.app_nullary,Head.subst_id,← eq]
      exact rel
  obtain ⟨v,hv⟩ := b.single ρ sorted _ (Checked.of_patternOK ty good).2 one
  exact fun a d ha hd => ((hv _).mp (hit a ha)).trans ((hv _).mp (hit d hd)).symm

theorem omitted_impossible (b : Basis ctx M) (eqs : Equations ctx M)
    (attrs : AttributeLaws ctx.sig c M) (laws : Laws ctx.sig c M) (base : plain ctx.sig = true)
    (ctor : generates c) (test : omitted ctx = true) : False := by
  obtain ⟨⟨s,hs⟩,mem,test⟩ := List.any_eq_true.mp test
  obtain ⟨heads,ds⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨d,decl,ds⟩ := List.any_eq_true.mp ds
  obtain ⟨marks,ts⟩ := Bool.and_eq_true_iff.mp ds
  obtain ⟨t,_,hit⟩ := List.any_eq_true.mp ts
  let f := d.operation [t]
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at marks hit
  obtain ⟨⟨⟨⟨⟨freeF,out⟩,missing⟩,params⟩,args⟩,prof⟩ := hit
  have arity : Declared ctx.sig d f := ⟨decl,marks.1.symm,params,rfl⟩
  have inhabit (ts : List KSort) (ok : ts.all (ctx.sig.sortOK []) = true) :
      ∃ xs, M.TypedArgs ts xs := by
    induction ts with
    | nil => exact ⟨[],trivial⟩
    | cons a ts ih =>
      obtain ⟨good,rest⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨y,hy⟩ := b.model.nonempty a good
      obtain ⟨ys,hys⟩ := ih rest
      exact ⟨y::ys,hy,hys⟩
  obtain ⟨xs,typed⟩ := inhabit f.args args
  obtain ⟨z,rel⟩ := attrs.ctorTotal _ _ arity marks.2 xs typed
  have live : M.carrier s z := out ▸ b.model.symbols _ _ _ prof params xs typed z rel
  rcases eqs.covers s hs mem z live with bad|⟨g,⟨member,profile⟩,same,hit⟩
  · contradiction
  have ne : f.head ≠ g.head := by
    intro equal
    have good := List.contains_iff_mem.mpr (equal.symm ▸ member : f.head ∈ hs)
    exact Bool.false_ne_true (missing.symm.trans good)
  exact laws.instances base ctor f g prof profile.1 freeF
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp heads).2 _ member) ne
    (out.trans same.symm) z ⟨xs,typed,rel⟩ hit

/-- The written indexes at their operations. -/
structure Indexes (ctx : Context) (M : Model) : Prop where
  functions : ∀ h, h ∈ ctx.info.functions → Written.AtHead ctx.sig h M.Functional
  apart : ∀ h k, (h,k) ∈ ctx.info.apart →
    Written.AtHead ctx.sig h fun a => Written.AtHead ctx.sig k (M.Disjoint a)

theorem excluded_impossible (b : Basis ctx M) (idx : Indexes ctx M) (laws : Laws ctx.sig c M)
    (base : plain ctx.sig = true) (ctor : generates c) (test : excluded ctx = true) : False := by
  obtain ⟨_,_,test⟩ := List.any_eq_true.mp test
  split at test
  next h _ =>
    obtain ⟨s,_,hit⟩ := (Option.any_eq_true _ _).mp test
    simp only [shut,Bool.and_eq_true,beq_iff_eq] at hit
    obtain ⟨⟨⟨⟨cov,fn⟩,prof⟩,sorts⟩,all⟩ := hit
    have typed : Written.Profiled ctx.sig ⟨h,[],s⟩ := ⟨prof,sorts⟩
    have one := (idx.functions h (Std.HashSet.contains_iff_mem.mp fn)).apply (op := ⟨h,[],s⟩) typed
    obtain ⟨z,rel⟩ := one.1 [] trivial
    have made : M.Produces ⟨h,[],s⟩ z := ⟨[],trivial,rel⟩
    have live : M.carrier s z := typed.carrier b.model made
    rcases laws.cover base ctor s cov z live with bad|⟨f,⟨d,decl,gen⟩,out,hit⟩
    · contradiction
    have info := List.all_eq_true.mp all d decl.1
    simp only [gen,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,
      beq_iff_eq,List.isEmpty_iff] at info
    rcases info with ⟨ground,diff⟩|⟨⟨params,profile⟩,written⟩
    · rw [decl.2.2.2,SymbolDecl.operation] at out
      dsimp only at out
      rw [KSort.subst_ground _ _ ground] at out
      contradiction
    have len := decl.2.1
    rw [params] at len
    have same : f = d.operation [] := by
      rw [decl.2.2.2,List.length_eq_zero_iff.mp len]
    subst same
    have left : Written.Profiled ctx.sig (d.operation []) := ⟨profile,by simp [SymbolDecl.operation]⟩
    rcases written with fwd|back
    · exact ((idx.apart _ _ (Std.HashSet.contains_iff_mem.mp fwd)).apply left).apply
        (op := ⟨h,[],s⟩) typed z hit made
    · exact ((idx.apart _ _ (Std.HashSet.contains_iff_mem.mp back)).apply (op := ⟨h,[],s⟩) typed).apply
        left z made hit
  next => contradiction

theorem impossible (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    (text : ModelsText std ctx.sig c u M) (laws : Laws ctx.sig c M)
    (ext : ExtendsReadings c ctx.readings) (sorted : ρ.Sorted ctx.sig KSort.var)
    (idx : Indexes ctx M)
    {es} (found : citations ctx = some es) : False := by
  unfold citations at found
  split at found
  · contradiction
  next ok =>
    have eligible : Generation.eligible ctx = true := by simpa using ok
    simp only [Generation.eligible,Bool.and_eq_true] at eligible
    obtain ⟨⟨⟨plainSig,_⟩,_⟩,read⟩ := eligible
    have ctor : generates c := (Bool.or_eq_true_iff.mp read).imp
      (fun h => ext _ _ (List.contains_iff_mem.mp h)) (fun h => ext _ _ (List.contains_iff_mem.mp h))
    split at found
    next cycle =>
      obtain ⟨gen,test⟩ := Bool.and_eq_true_iff.mp cycle
      exact circular_impossible b laws plainSig ctor (ext _ _ (List.contains_iff_mem.mp gen)) test
    split at found
    next small =>
      rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp small).2 with rest|shut
      rotate_left
      · exact excluded_impossible b idx laws plainSig ctor shut
      rcases Bool.or_eq_true_iff.mp rest with skipped|small
      · exact omitted_impossible b eqs text.attributes laws plainSig ctor skipped
      obtain ⟨_,_,test⟩ := List.any_eq_true.mp small
      split at test
      next h =>
        obtain ⟨s,_,hit⟩ := (Option.any_eq_true _ _).mp test
        obtain ⟨conf,rest⟩ := Bool.and_eq_true_iff.mp hit
        have unique := confined_unique b laws plainSig ctor sorted conf
        obtain ⟨a,_,rest⟩ := List.any_eq_true.mp rest
        obtain ⟨d,_,diff⟩ := List.any_eq_true.mp rest
        simp only [different,vertex,Bool.and_eq_true,beq_iff_eq] at diff
        obtain ⟨⟨⟨⟨ta,ga⟩,la⟩,⟨⟨td,gd⟩,ld⟩⟩,ne⟩ := diff
        have ca := Checked.of_patternOK ta ga
        have cd := Checked.of_patternOK td gd
        obtain ⟨y,hy⟩ := b.inhabited ρ sorted _ ca.2 la
        obtain ⟨z,hz⟩ := b.inhabited ρ sorted _ cd.2 ld
        have left := Model.Sorted.of_patternOK b.model ga ta sorted
        have right := Model.Sorted.of_patternOK b.model gd td sorted
        obtain rfl := unique y z (left y hy) (right z hz)
        rcases Bool.or_eq_true_iff.mp ne with dis|law
        · rcases Bool.or_eq_true_iff.mp dis with ad|da
          · exact sep _ _ _ ca cd ρ sorted ad _ hy hz
          · exact sep _ _ _ cd ca ρ sorted da _ hz hy
        have deny := forced text sorted law (left y hy)
        refine deny.2 ⟨deny.1,fun v => ⟨fun ha => ?_,fun hd => ?_⟩⟩
        · rwa [unique v y (left v ha) (left y hy)]
        · rwa [unique v y (right v hd) (left y hy)]
      next => contradiction
    next => contradiction

end KoreLean.Rulings.Generation
