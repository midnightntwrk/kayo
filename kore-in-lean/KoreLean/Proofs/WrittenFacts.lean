import KoreLean.Proofs.WrittenProfiles

namespace KoreLean.Written

open P1.Spec

variable {sig : Signature} {V : P1.Spec.Context} {params : List String}
  {σ : SortEnv} {M : Model} {p : Pat} {hs : List Head} {s : KSort}

private theorem unscoped {env : List Var} {rule : Pat → Prop}
    (nodes : Under (fun _ => rule) env p) : Everywhere rule p := by
  have anyEnv : ∀ e, Under (fun _ => rule) e p := by
    induction nodes with
    | node head _ ih => exact fun _ => .node head (fun q h => ih q h _)
  exact anyEnv []

private theorem typed_args (inst : Instance sig V params σ) (hm : M.Sorted sig)
    {η : Valuation M} (sorted : η.Sorted sig σ) {ps : List Pat} {ts : List KSort}
    (typed : Arguments V ps ts) (nodes : ∀ q ∈ ps, Everywhere (TypingRule V params) q) :
    Included (M.denoteArgs σ η ps) (M.TypedArgs (KSort.substList σ ts)) := by
  induction typed with
  | nil =>
    intro xs hx
    rw [Model.denoteArgs] at hx
    subst xs
    exact trivial
  | cons head _ ih =>
    intro xs hx
    rw [Model.denoteArgs] at hx
    obtain ⟨z, zs, rfl, hz, rest⟩ := hx
    exact ⟨hm.of_nodes inst.presents inst.bounds inst.ground (nodes _ (.head _)) head sorted z hz,
      ih (fun q h => nodes q (.tail _ h)) zs rest⟩

/-- Even a vacuous existential in a cover can carry sort parameters.
    Instantiate it at the same environment as the original axiom. -/
theorem Cover.produces_inst (inst : Instance sig V params σ) (hm : M.Sorted sig)
    (form : Cover p hs) (fixed : GroundHeads hs)
    (nodes : Everywhere (TypingRule V params) p) (out : Result V p s)
    {η : Valuation M} (sorted : η.Sorted sig σ) {z : M.Val} (value : M.denote σ η p z) :
    ∃ f, Listed sig hs f ∧ f.result = s.subst σ ∧ M.Produces f z := by
  induction form generalizing η with
  | empty =>
    rw [Model.denote] at value
    exact False.elim value
  | @app h ps =>
    cases nodes with
    | node head children =>
      obtain ⟨ts, prof, args⟩ := inst.profile head out
      rw [Model.denote] at value
      obtain ⟨xs, hxs, rel⟩ := value
      have same := Head.subst_ground σ h (List.all_eq_true.mp (fixed h (.head _)))
      have typed := typed_args inst hm sorted args (fun q hq => unscoped (children q hq)) xs hxs
      rw [same] at prof rel
      exact ⟨⟨h, KSort.substList σ ts, s.subst σ⟩, ⟨.head _, prof⟩, rfl, xs, typed, rel⟩
  | @union t p q hs ks _ _ left right =>
    have eq : t = s := Option.some.inj out
    subst t
    cases nodes with
    | node head children =>
      rw [Model.denote, Model.binary] at value
      cases value with
      | inl h =>
        have fixedLeft : GroundHeads hs :=
          fun a ha => fixed a (List.mem_append_left _ ha)
        obtain ⟨f, listed, result, produced⟩ := left (η := η) fixedLeft
          (unscoped (children _ (.head _))) head.2.1 sorted h
        exact ⟨f, ⟨List.mem_append_left _ listed.1, listed.2⟩, result, produced⟩
      | inr h =>
        have fixedRight : GroundHeads ks :=
          fun a ha => fixed a (List.mem_append_right _ ha)
        obtain ⟨f, listed, result, produced⟩ := right (η := η) fixedRight
          (unscoped (children _ (.tail _ (.head _)))) head.2.2 sorted h
        exact ⟨f, ⟨List.mem_append_right _ listed.1, listed.2⟩, result, produced⟩
  | @existsVar t x p hs _ ih =>
    have eq : t = s := Option.some.inj out
    subst t
    cases nodes with
    | node head children =>
      rw [Model.denote, Model.quantify] at value
      obtain ⟨v, hv, body⟩ := value
      exact ih (η := η.put x v) fixed (unscoped (children _ (.head _))) head.2.2 (sorted.put (x := x) hv) body

theorem Instance.noJunk (inst : Instance sig V params σ) (hm : M.Sorted sig)
    (nodes : Everywhere (TypingRule V params) p)
    (ax : ∀ t, sig.result? p = some t → HoldsAt M sig σ t p)
    (found : Exec.writtenCover? p = some (s, hs)) :
    M.NoJunk s (Listed sig hs) (fun _ => False) := by
  obtain ⟨out, ground, form, fixed⟩ := writtenCover_sound sig found
  intro z hz
  obtain ⟨η, sorted⟩ := Exec.valuation_exists hm σ z
  have same := KSort.subst_ground σ s ground
  have value := ax s out η sorted z (by rw [same]; exact hz)
  have result := form.produces_inst inst hm fixed nodes
    ((result_iff inst.presents _ _).mp out) sorted value
  rw [same] at result
  exact .inr result

/-- Every listed head is checked, even if its particular branch denotes
    the empty set. No-junk on its own would only check productive heads. -/
theorem Cover.heads_sorted (inst : Instance sig V params σ) (form : Cover p hs)
    (fixed : GroundHeads hs) (nodes : Everywhere (TypingRule V params) p) :
    ∀ h ∈ hs, h.sorts.all (sig.sortOK []) = true := by
  induction form with
  | empty => exact fun _ h => False.elim (List.not_mem_nil h)
  | @app h ps =>
    cases nodes with
    | node head _ =>
      rw [List.forall_mem_singleton]
      apply List.all_eq_true.mpr
      intro t ht
      have valid := inst.sort (head.1 t ht)
      have ground := List.all_eq_true.mp (fixed h (.head _)) t ht
      rwa [KSort.subst_ground σ t ground] at valid
  | @union t p q hs ks _ _ left right =>
    cases nodes with
    | node _ children =>
      intro h hh
      cases List.mem_append.mp hh with
      | inl hl =>
        exact left (fun a ha => fixed a (List.mem_append_left _ ha))
          (unscoped (children _ (.head _))) h hl
      | inr hr =>
        exact right (fun a ha => fixed a (List.mem_append_right _ ha))
          (unscoped (children _ (.tail _ (.head _)))) h hr
  | existsVar _ ih =>
    cases nodes with
    | node _ children => exact ih fixed (unscoped (children _ (.head _)))

end KoreLean.Written

namespace KoreLean.Written

open P1.Spec

/-- Shared assumptions of the raw written theory and the execution theory.
    Only assertions retained after the repair pass enter the indexes. -/
structure Indexed (x : Request) (M : Model) : Prop where
  valid : P1.Answerable x
  sorted : M.Sorted x.signature
  axioms : ∀ f ∈ x.signature.axioms, factAxiom x.signature f = true → M.Satisfies x.signature f

namespace Indexed

variable {x : Request} {M : Model} {h k : Head} {s : KSort} {hs : List Head}

theorem of_written (valid : P1.Answerable x) (text : Written x.signature M) : Indexed x M :=
  ⟨valid, text.sorted, fun f hf _ => text.axioms f hf⟩

theorem of_frame {std : Standard} {w : Frame} (valid : P1.Answerable x)
    (hw : w.Realizes std x) : Indexed x w.M := by
  have text := hw.2.2.2.text
  rw [hw.2.1] at text
  exact ⟨valid, text.sorted, text.fact⟩

private theorem recover (basis : Indexed x M) {α : Type} (inspect : Pat → Option α) {a : α}
    (mem : a ∈ ((x.signature.axioms.filter (factAxiom x.signature)).map Formula.body).filterMap inspect) :
    ∃ params σ p, Instance x.signature (x.definition.Visible x.root) params σ ∧
      Everywhere (TypingRule (x.definition.Visible x.root) params) p ∧
      (∀ t, x.signature.result? p = some t → HoldsAt M x.signature σ t p) ∧
      inspect p = some a := by
  obtain ⟨p, origin, found⟩ := List.mem_filterMap.mp mem
  obtain ⟨f, listed, rfl⟩ := List.mem_map.mp origin
  obtain ⟨source, active⟩ := List.mem_filter.mp listed
  obtain ⟨t, _, good⟩ := basis.valid.start_sort
  have valid := ((answerable_iff x).mp basis.valid).text
  have pr := valid.requestPresents x
  have visible := (pr.text _).mp (Signature.mem_axioms.mp source)
  have ground : GroundEnv x.signature f.params (fun _ => t) := fun _ _ => good
  exact ⟨f.params, fun _ => t, f.body, ⟨pr, valid.profileBounds x.root, ground⟩,
    valid.axiom_nodes visible, fun _ out => holds_at (basis.axioms f source active) out ground,
    found⟩

theorem functional (basis : Indexed x M)
    (mem : h ∈ (Exec.facts x.signature x.readings).functions) :
    AtHead x.signature h M.Functional := by
  obtain ⟨_, _, _, inst, nodes, ax, found⟩ := basis.recover Exec.functionalFact? (List.contains_iff_mem.mp (Std.HashSet.mem_ofList.mp mem))
  unfold Exec.functionalFact? at found
  split at found
  next s a b =>
    split at found
    next same =>
      have eq := eq_of_beq same
      subst b
      cases nodes with
      | node rule children =>
        apply inst.functional basis.sorted (children _ (.head _)) _ found
        intro t out
        have eq := Option.some.inj (out.symm.trans ((result_iff inst.presents _ _).mpr rule.2.1))
        subst t
        exact fun η hη z hz => (ax s rfl η hη z hz).elim id id
    · contradiction
  next s a b =>
    cases nodes with
    | node rule children =>
      simp at found
      rcases found with left | ⟨_, right⟩
      · apply inst.functional basis.sorted (children _ (.head _)) _ left
        intro t out
        have eq := Option.some.inj (out.symm.trans ((result_iff inst.presents _ _).mpr rule.2.1))
        subst t
        exact fun η hη z hz => (ax s rfl η hη z hz).1
      · apply inst.functional basis.sorted (children _ (.tail _ (.head _))) _ right
        intro t out
        have eq := Option.some.inj (out.symm.trans ((result_iff inst.presents _ _).mpr rule.2.2))
        subst t
        exact fun η hη z hz => (ax s rfl η hη z hz).2
  next s t b =>
    cases nodes with
    | node rule children =>
      have same : t = s := Option.some.inj rule.2.1
      subst t
      apply inst.functional basis.sorted (children _ (.tail _ (.head _))) _ found
      intro u out
      have eq := Option.some.inj (out.symm.trans ((result_iff inst.presents _ _).mpr rule.2.2))
      subst u
      exact fun η hη z hz => (ax s rfl η hη z hz).2 hz
  next => exact inst.functional basis.sorted nodes ax found

theorem disjoint (basis : Indexed x M)
    (mem : (h, k) ∈ (Exec.facts x.signature x.readings).apart) :
    AtHead x.signature h fun a => AtHead x.signature k (M.Disjoint a) := by
  obtain ⟨_, _, _, inst, nodes, ax, found⟩ := basis.recover Exec.writtenApart? (List.contains_iff_mem.mp (Std.HashSet.mem_ofList.mp mem))
  exact inst.disjoint basis.sorted nodes ax found

theorem injective (basis : Indexed x M)
    (mem : h ∈ (Exec.facts x.signature x.readings).injections) :
    AtHead x.signature h M.Injective := by
  obtain ⟨_, _, _, inst, nodes, ax, found⟩ := basis.recover Exec.writtenInjection? (List.contains_iff_mem.mp (Std.HashSet.mem_ofList.mp mem))
  exact inst.injective basis.sorted nodes ax found

theorem noJunk (basis : Indexed x M)
    (mem : (s, hs) ∈ (Exec.facts x.signature x.readings).covers) :
    M.NoJunk s (Listed x.signature hs) (fun _ => False) ∧
      ∀ h ∈ hs, h.sorts.all (x.signature.sortOK []) = true := by
  obtain ⟨_, _, _, inst, nodes, ax, found⟩ := basis.recover Exec.writtenCover? mem
  obtain ⟨_, _, form, fixed⟩ := writtenCover_sound x.signature found
  exact ⟨inst.noJunk basis.sorted nodes ax found, form.heads_sorted inst fixed nodes⟩

/-- A written equality of two distinct element variables of one ground
    sort leaves that sort at most one element. -/
theorem oneSort (basis : Indexed x M)
    (mem : s ∈ (Exec.facts x.signature x.readings).oneSorts) :
    ∀ u v, M.carrier s u → M.carrier s v → u = v := by
  obtain ⟨params, σ, p, inst, nodes, ax, found⟩ := basis.recover Exec.writtenOneSort? mem
  cases p with
  | cmp op a t l r =>
    cases op with
    | mem => simp [Exec.writtenOneSort?] at found
    | eq =>
      cases l with
      | var X =>
        cases r with
        | var Y =>
          simp only [Exec.writtenOneSort?] at found
          split at found
          next ok =>
            cases Option.some.inj found
            simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, beq_iff_eq] at ok
            obtain ⟨⟨⟨⟨⟨⟨xs, ys⟩, ne⟩, xt⟩, yt⟩, ta⟩, ground⟩ := ok
            subst ta
            intro u v hu hv
            obtain ⟨ρ, hρ⟩ := Exec.valuation_exists basis.sorted σ u
            have sub : t.subst σ = t := KSort.subst_ground σ t ground
            have h1 := hρ.put (x := X) (v := u) (by rw [xt, sub]; exact hu)
            have h2 := h1.put (x := Y) (v := v) (by rw [yt, sub]; exact hv)
            have holds := ax t rfl _ h2 u (by rw [sub]; exact hu)
            have same := holds.2 u
            simp [Model.denote, xs, ys, Valuation.put] at same
            exact same.resolve_left ne
          next => contradiction
        | _ => simp [Exec.writtenOneSort?] at found
      | _ => simp [Exec.writtenOneSort?] at found
  | _ => simp [Exec.writtenOneSort?] at found

end Indexed
end KoreLean.Written

namespace KoreLean

theorem ExtendsReadings.of_selected {c : Choice} {r : Readings} {p : Point} {v : String}
    (ext : ExtendsReadings c r) (seen : selected r p = some v) : c p.key = v := by
  obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp seen
  apply ext
  rw [eq]
  exact List.mem_append_right _ (.head _)

namespace Exec.Context

private theorem index_origin {n : String} {d : SymbolDecl}
    (ds : List SymbolDecl) (m : Std.HashMap String SymbolDecl)
    (found : (ds.foldl (fun acc e => acc.insert e.name e) m)[n]? = some d) :
    m[n]? = some d ∨ d ∈ ds ∧ d.name = n := by
  induction ds generalizing m with
  | nil => exact .inl found
  | cons e ds ih =>
    rw [List.foldl_cons] at found
    rcases ih _ found with prior | ⟨mem, name⟩
    · rw [Std.HashMap.getElem?_insert] at prior
      split at prior
      · rename_i key
        have eq : e = d := Option.some.inj prior
        subst e
        exact .inr ⟨.head _, eq_of_beq key⟩
      · exact .inl prior
    · exact .inr ⟨.tail _ mem, name⟩

variable {x : Request} {host : Builtin.Host} {op : Operation}
  {std : Standard} {w : Frame} {d : SymbolDecl}

theorem plain_origin (ctx : Signature) (r : Readings) {n : String}
    (found : (facts ctx r).plain[n]? = some d) : d ∈ ctx.declarations ∧ d.name = n := by
  rcases index_origin (n := n) ctx.declarations {} found with bad | good
  · rw [Std.HashMap.getElem?_empty] at bad
    contradiction
  · exact good

/-- Only plain symbols enter this cache. The full visible signature
    also contains aliases, so P1 name uniqueness matters here. -/
theorem plain_declared (valid : P1.Answerable x) (typed : Written.Profiled x.signature op)
    (found : (make x host).info.plain[op.head.name]? = some d) :
    Declared x.signature d op := by
  obtain ⟨source, name⟩ := plain_origin x.signature x.readings (n := op.head.name) found
  have pr := valid.1.requestPresents x
  have visible := (pr.text _).mp (Signature.mem_declarations.mp source)
  have lookup : x.signature.symbols[op.head.name]? = some d :=
    (pr.symbol _ _).mpr ⟨.inl visible, name⟩
  obtain ⟨⟨n, ss⟩, args, t⟩ := op
  change d.name = n at name
  subst n
  change x.signature.symbols[d.name]? = some d at lookup
  have profile : x.signature.profile? ⟨d.name, ss⟩ = some (args, t) := typed.1
  by_cases arity : d.params.length = ss.length
  · have expected : x.signature.profile? ⟨d.name, ss⟩ =
        some (KSort.substList (KSort.inst d.params ss) d.args,
          d.result.subst (KSort.inst d.params ss)) := by
      simp [Signature.profile?, lookup, guard, arity]
    obtain ⟨inputs, output⟩ := Prod.mk.inj (Option.some.inj (profile.symm.trans expected))
    subst args
    subst t
    refine ⟨source, arity.symm, typed.2, ?_⟩
    simp only [SymbolDecl.operation, KSort.substList_map]
  · simp [Signature.profile?, lookup, guard, arity] at profile
    contradiction

theorem marked_declared (valid : P1.Answerable x) (typed : Written.Profiled x.signature op)
    {attr : String} (check : (make x host).marked op.head attr = true) :
    ∃ d, Declared x.signature d op ∧ bare d.attrs attr = true := by
  unfold marked at check
  split at check
  · rename_i d found
    exact ⟨d, plain_declared valid typed found, check⟩
  · contradiction

theorem declaredWith_declared (valid : P1.Answerable x) (typed : Written.Profiled x.signature op)
    {test : SymbolDecl → Bool} (check : (make x host).declaredWith op.head test = true) :
    ∃ d, Declared x.signature d op ∧ test d = true := by
  unfold declaredWith at check
  cases found : (make x host).info.plain[op.head.name]? with
  | none => rw [found] at check; contradiction
  | some d =>
    rw [found] at check
    exact ⟨d, plain_declared valid typed found, check⟩

theorem rigid_sound (hw : w.Realizes std x) (check : (make x host).info.rigid = true) :
    rigidAt x.signature w.choice := by
  change (unopposed x.signature || selected x.readings Point.constructorMeaning == some "no-confusion" ||
    selected x.readings Point.constructorMeaning == some "constructors-for-sort") = true at check
  simp only [Bool.or_eq_true, beq_iff_eq] at check
  rcases check with (clean | noConfusion) | cover
  · exact .inl clean
  · exact .inr (.inl (hw.2.2.1.of_selected noConfusion))
  · exact .inr (.inr (hw.2.2.1.of_selected cover))

theorem constructor_of_mark (valid : P1.Answerable x) (typed : Written.Profiled x.signature op)
    (check : (make x host).marked op.head "constructor" = true) :
    isConstructor x.signature op :=
  marked_declared valid typed check

end Exec.Context
end KoreLean
