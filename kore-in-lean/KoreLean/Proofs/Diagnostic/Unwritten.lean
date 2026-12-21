import KoreLean.Rulings.Unwritten
import KoreLean.Rulings.Catalogue
import KoreLean.Builtins.Collections.Operations

/-! The unwritable end read from exact finals. The hook theory supplies
    the empty list or sequence. A separate realizing frame excludes all
    independent writers of the final, even under injective wrappers. -/

namespace KoreLean.Rulings.Unwritten

open Builtin Builtin.Collections

theorem unitless_sound {sig : Signature} {s : KSort}
    (list : domainName? sig s = some Kind.list.hook) (none : unitless sig s = true) :
    ¬ UnitWriter sig s "LIST.unit" := by
  rintro ⟨h,d,⟨mem,_,_,eq⟩,hook⟩
  have args : [] = d.args.map (KSort.subst (KSort.inst d.params h.sorts)) :=
    congrArg Operation.args eq
  have nil := List.map_eq_nil_iff.mp args.symm
  have out : s = d.result.subst (KSort.inst d.params h.sorts) := congrArg Operation.result eq
  have clear := List.all_eq_true.mp none d mem
  have mark : hasHook d.attrs "LIST.unit" = true := List.contains_iff_mem.mpr hook
  simp only [writesUnit,mark,nil,List.isEmpty_nil,Bool.true_and,Bool.not_eq_true'] at clear
  cases s with
  | var => contradiction
  | app name ts =>
    cases ts with
    | cons => contradiction
    | nil =>
      cases result : d.result with
      | var n =>
        rw [result,KSort.subst,KSort.inst] at out
        cases lookup : (d.params.zip h.sorts).lookup n with
        | none => rw [lookup] at out; contradiction
        | some t =>
          obtain ⟨l,r,split,_⟩ := List.lookup_eq_some_iff.mp lookup
          have param := (List.of_mem_zip (show (n,t) ∈ d.params.zip h.sorts by
            rw [split]; exact List.mem_append_right _ (.head _))).1
          simp [result,param] at clear
      | app m us =>
        rw [result,KSort.subst] at out
        cases us with
        | cons => cases out
        | nil =>
          cases out
          simp [result] at clear

variable {mono : Head → Bool} {w : Frame} {v : Var}

def Monic (w : Frame) (mono : Head → Bool) :=
  ∀ op, Written.Profiled w.sig op → mono op.head = true → w.M.Injective op

mutual
  theorem retained_sound (sound : Monic w mono) (sorted : w.M.Sorted w.sig)
      (elem : v.isSet = false) (p : Pat) (ok : p.every (P1.nodeOK w.sig []) = true)
      (kept : retained mono v p = true) : Catalogue.Retains w p v := by
    intro ρ η hρ hη z left right
    cases p with
    | var x =>
      have eq : x = v := eq_of_beq kept
      subst x
      rw [Model.denotes,Model.elem_iff elem] at left right
      exact left.symm.trans right
    | app h ps =>
      obtain ⟨args,s,profile,typed,kids⟩ := Exec.Context.app_profile ok
      rw [retained,Bool.and_eq_true] at kept
      have inj := sound ⟨h,args,s⟩ profile kept.1
      rw [Model.denotes,Model.denote,Head.subst_id] at left right
      obtain ⟨xs,hx,rx⟩ := left
      obtain ⟨ys,hy,ry⟩ := right
      have same := inj xs ys (sorted.args_of_every ps args kids typed ρ hρ xs hx)
        (sorted.args_of_every ps args kids typed η hη ys hy) z rx ry
      subst ys
      exact retainedArgs_sound sound sorted elem ps kids kept.2 hρ hη xs hx hy
    | _ => contradiction

  theorem retainedArgs_sound (sound : Monic w mono) (sorted : w.M.Sorted w.sig)
      (elem : v.isSet = false) (ps : List Pat)
      (kids : ∀ p ∈ ps, p.every (P1.nodeOK w.sig []) = true)
      (kept : retainedArgs mono v ps = true) {ρ η : Valuation w.M}
      (hρ : ρ.Sorted w.sig KSort.var) (hη : η.Sorted w.sig KSort.var)
      (xs : List w.M.Val) (left : w.M.denoteArgs KSort.var ρ ps xs)
      (right : w.M.denoteArgs KSort.var η ps xs) : ρ.elem v = η.elem v := by
    cases ps with
    | nil => contradiction
    | cons p ps =>
      rw [Model.denoteArgs] at left right
      obtain ⟨a,as,rfl,ha,hs⟩ := left
      obtain ⟨b,bs,eq,hb,ht⟩ := right
      cases eq
      rw [retainedArgs,Bool.or_eq_true] at kept
      rcases kept with head|tail
      · exact retained_sound sound sorted elem p (kids _ (.head _)) head ρ η hρ hη a ha hb
      · exact retainedArgs_sound sound sorted elem ps (fun _ mem => kids _ (.tail _ mem))
          tail hρ hη as hs ht
end

variable {b : Backend} {std : Standard} {rules : Judgments} {x : Request}
  {accept alive : Pat → Bool} {compare : Pat → Pat → Option Bool} {fs : List Pat} {e : End}

private theorem site_sound
    (world : ∀ w : Frame, w.Realizes std x → World.Laws x.signature w.choice w.M)
    (lists : ∀ w : Frame, w.Realizes std x → ListLaw x.signature w.M)
    (ints : ∀ w : Frame, w.Realizes std x → Interprets integers x.signature w.M)
    (items : ∀ w : Frame, w.Realizes std x → ∀ ρ : Valuation w.M, ρ.Sorted w.sig KSort.var →
      Nonempty (Items w.M ρ accept compare))
    (living : ∀ w : Frame, w.Realizes std x → ∀ ρ : Valuation w.M, ρ.Sorted w.sig KSort.var →
      ∀ p, p.every (P1.nodeOK x.signature []) = true → alive p = true →
        Inhabits (w.M.denotes ρ p))
    {p : Pat} {s : KSort} {id : String} (found : site x accept alive p = some (s,id)) :
    MissingRole x.signature s id ∧ p.closed = true ∧ p.binderKinds = true ∧
    ∀ w : Frame, w.Realizes std x → ∀ ρ : Valuation w.M, ρ.Sorted w.sig KSort.var →
      ∃ z, w.M.carrier s z ∧ Stated id s "empty" w z ∧ Value w.M ρ p z := by
  unfold site siteWith at found
  split at found
  next t make =>
    cases Option.some.inj found
    unfold emptyMake at make
    split at make
    next h n text q =>
      split at make
      next u typed =>
        split at make
        next tests =>
          obtain ⟨makeKey, sorted, number, list, mark, bare, zero, item, closed, kinds⟩ := tests
          cases Option.some.inj make
          refine ⟨.inl ⟨.list,.inr ⟨rfl,rfl⟩,list,unitless_sound list bare⟩,closed,kinds,?_⟩
          intro w hw ρ hρ
          have sig := hw.2.1
          have named := named_sound makeKey
          obtain ⟨z, member, made, _⟩ := lists w hw _ list mark
          refine ⟨z,member,.inr (.inl ⟨rfl,rfl,member,sig ▸ list,
            ⟨h,n,sig ▸ named,sig ▸ number⟩,sig ▸ made⟩),?_⟩
          obtain ⟨atoms⟩ := items w hw ρ hρ
          obtain ⟨ri⟩ := ints w hw n sorted number
          have count : Value w.M ρ (.dv n text) (ri.encode 0) :=
            (Scalar.Spells.int zero).denotes ri ρ
          exact fun y => (count.binary (atoms.exactValue q item) h y).trans
            (made h n named number ri _ (atoms.typed q item) y)
        · contradiction
      · contradiction
    · contradiction
  next =>
    unfold freeSite at found
    split at found
    next h q _ =>
      split at found
      next t result =>
        split at found
        next checks =>
          obtain ⟨key,mono,fn,dom,mode,absent,ok,live,closed,kinds⟩ := checks
          cases Option.some.inj found
          have named := named_sound key
          refine ⟨.inr ⟨rfl,rfl,absent,h,t,named,mono,fn⟩,closed,kinds,?_⟩
          intro w hw ρ hρ
          have sig := hw.2.1
          have on := mode.imp_left (World.extended hw.2.2.1)
          obtain ⟨z,member,free⟩ := (world w hw).free dom h t named mono fn on
          refine ⟨z,member,.inr (.inr ⟨rfl,rfl,rfl,member,⟨h,t,sig ▸ named,mono,sig ▸ fn⟩,
            sig ▸ free⟩),?_⟩
          have typed := hw.2.2.2.text.sorted.of_every q t (sig ▸ ok) (sig ▸ result) ρ hρ
          obtain ⟨a,ha⟩ := living w hw ρ hρ q ok live
          intro y
          rw [Model.denotes,Model.app_unary,Head.subst_id]
          exact ⟨fun ⟨b,hb,rel⟩ => (free h t named mono fn on b (typed b hb) y).mp rel,
            fun eq => ⟨a,ha,(free h t named mono fn on a (typed a ha) y).mpr eq⟩⟩
        · contradiction
      · contradiction
    · contradiction

theorem detect_sound
    (reader : accept = (Builtin.Equality.reader (Backend.cache x)).accept x.signature x.readings)
    (free : ∀ s id p call, ((FreePart.find? x s id (holder s) p call).isSome = true ∨
        (FreeSequence.find? x s id (holder s) p call).isSome = true) →
      (catalogueFor b std rules).FreeFinal x id "empty" (holder s) p call)
    (world : ∀ w : Frame, w.Realizes std x → World.Laws x.signature w.choice w.M)
    (lists : ∀ w : Frame, w.Realizes std x → ListLaw x.signature w.M)
    (ints : ∀ w : Frame, w.Realizes std x → Interprets integers x.signature w.M)
    (items : ∀ w : Frame, w.Realizes std x → ∀ ρ : Valuation w.M, ρ.Sorted w.sig KSort.var →
      Nonempty (Items w.M ρ accept compare))
    (living : ∀ w : Frame, w.Realizes std x → ∀ ρ : Valuation w.M, ρ.Sorted w.sig KSort.var →
      ∀ p, p.every (P1.nodeOK x.signature []) = true → alive p = true →
        Inhabits (w.M.denotes ρ p))
    (held : (catalogueFor b std rules).Holds x (.finals fs))
    (found : detect x accept alive fs = some e) :
    (catalogueFor b std rules).Holds x e := by
  unfold detect at found
  split at found
  · contradiction
  split at found
  next absent many =>
    cases Option.some.inj found
    rw [reader] at many
    exact ⟨(Registry.ticket_iff unwritten).mp (by decide),
      .collection fs held.1 held.2 (Bool.eq_false_iff.mpr absent) many⟩
  obtain ⟨r, got, rfl⟩ := Option.map_eq_some_iff.mp found
  have ok : r.checked x accept alive fs = true := by
    unfold read at got
    exact (Option.filter_eq_some_iff.mp got).2
  unfold Reading.checked at ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true,
    List.contains_iff_mem] at ok
  obtain ⟨⟨⟨site, shape⟩, safe⟩, g₀, listed, occurs, nodes, kept, lives⟩ := ok
  obtain ⟨missing,closed,kinds,denotes⟩ := site_sound world lists ints items living site
  refine ⟨.inr (.inl ⟨r.sort, missing⟩), missing, "empty", holder r.sort, r.shape,
    rfl, rfl, g₀, listed, occurs, r.call, free _ _ _ _ (Bool.or_eq_true_iff.mp kept), ?_⟩
  intro w hw t ht ρ hρ
  have sig := hw.2.1
  obtain ⟨z,member,stated,whole⟩ := denotes w hw ρ hρ
  refine ⟨z, member, stated, whole, ?_,
    living w hw _ (hρ.put (x := holder r.sort) (by rw [KSort.subst_id]; exact member)) g₀ nodes lives⟩
  have same : ∀ g ∈ r.shape, w.M.denotes (ρ.put (holder r.sort) z) g =
      w.M.denotes ρ (g.subst KSort.var r.naming) := by
    intro g hg
    have checks := safe g hg
    have step := Model.denote_subst (M := w.M) KSort.var KSort.var r.naming ρ
      (ρ.put (holder r.sort) z) g checks.1 checks.2 (by
        intro y _
        unfold Valuation.ReplacesAt Reading.naming
        by_cases same : y = holder r.sort
        · subst same
          simp only [ite_true]
          intro ξ
          rw [Model.denote_closed KSort.var ξ ρ kinds closed, SortEnv.thenSubst_id]
          funext v
          apply propext
          refine (whole v).trans ?_
          rw [Model.elem_iff (x := holder r.sort) rfl]
          have put : (ρ.put (holder r.sort) z).elem (holder r.sort) = z := by
            simp [Valuation.put]
          rw [put]
          exact eq_comm
        · simp only [same, ite_false]
          rw [SortEnv.thenSubst_id, Var.subst_id]
          exact (Model.denote_var_put_other KSort.var ρ same z).symm)
    rw [SortEnv.thenSubst_id] at step
    exact step.symm
  intro y
  rw [← held.2 w hw t ht ρ hρ y]
  constructor
  · rintro ⟨g, hg, hy⟩
    rw [same g hg] at hy
    exact ⟨_, shape ▸ List.mem_map_of_mem hg, hy⟩
  · rintro ⟨f, hf, hy⟩
    rw [← shape] at hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    exact ⟨g, hg, (same g hg) ▸ hy⟩

end KoreLean.Rulings.Unwritten
