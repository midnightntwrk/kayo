import KoreLean.Interpreter.Facts
import KoreLean.Proofs.ValiditySpecAlias
import KoreLean.Proofs.WrittenCover
import KoreLean.Proofs.ValiditySpecSorting

namespace KoreLean.Written

theorem after_guard {α : Type} {b : Bool} {k : Unit → Option α} {x : α}
    (ok : (guard b : Option Unit).bind k = some x) :
    b = true ∧ k () = some x := by
  cases b with
  | false => contradiction
  | true => exact ⟨rfl, ok⟩

private def plain : Pat → Option Var
  | .var x => if x.isSet then none else some x
  | _ => none

private theorem plain_vars {ps : List Pat} {vs : List Var} (ok : ps.mapM plain = some vs) :
    ps = vs.map Pat.var ∧ Elements vs := by
  induction ps generalizing vs with
  | nil =>
    have eq : [] = vs := Option.some.inj ok
    subst vs
    exact ⟨rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons p ps ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨x, hx, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨xs, hxs, eq⟩ := Option.bind_eq_some_iff.mp rest
    have same : x :: xs = vs := Option.some.inj eq
    subst vs
    obtain ⟨rfl, tail⟩ := ih hxs
    cases p with
    | var y =>
      by_cases kind : y.isSet = true
      · simp [plain, kind] at hx
      · have hy : y = x := by simpa [plain, kind] using hx
        subst x
        refine ⟨rfl, ?_⟩
        intro v hv
        rcases List.mem_cons.mp hv with rfl | h
        · exact Bool.eq_false_iff.mpr kind
        · exact tail v h
    | _ => contradiction

theorem simpleVars_sound {ps : List Pat} {vs : List Var} (ok : Exec.simpleVars? ps = some vs) :
    ps = vs.map Pat.var ∧ Elements vs ∧ vs.Nodup := by
  unfold Exec.simpleVars? at ok
  obtain ⟨xs, hxs, tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨nd, eq⟩ := after_guard tail
  have same : xs = vs := Option.some.inj eq
  subst xs
  obtain ⟨shape, elem⟩ := plain_vars (ps := ps) (vs := vs) hxs
  exact ⟨shape, elem, (P1.Spec.erase_iff vs).mp (eq_of_beq nd)⟩

private theorem split_vars {ps qs : List Pat} {us : List Var}
    (ok : Exec.simpleVars? (ps ++ qs) = some us) :
    ∃ vs ws : List Var, ps = vs.map Pat.var ∧ qs = ws.map Pat.var ∧
      Elements vs ∧ Elements ws ∧ (vs ++ ws).Nodup := by
  obtain ⟨shape, elem, fresh⟩ := simpleVars_sound ok
  obtain ⟨vs, ws, rfl, left, right⟩ := List.append_eq_map_iff.mp shape
  exact ⟨vs, ws, left.symm, right.symm,
    fun x h => elem x (List.mem_append_left _ h),
    fun x h => elem x (List.mem_append_right _ h), fresh⟩

def GroundHeads (hs : List Head) : Prop := ∀ h ∈ hs, h.sorts.all KSort.ground = true

theorem cover_sound (bound : List Var) (p : Pat) {hs : List Head}
    (ok : Exec.cover? bound p = some hs) : Cover p hs ∧ GroundHeads hs := by
  cases p with
  | bot s =>
    have eq : [] = hs := Option.some.inj ok
    subst hs
    exact ⟨.empty, fun _ h => False.elim (List.not_mem_nil h)⟩
  | app h ps =>
    rw [Exec.cover?] at ok
    obtain ⟨ground, rest⟩ := after_guard ok
    obtain ⟨_, _, last⟩ := Option.bind_eq_some_iff.mp rest
    have eq : [h] = hs := Option.some.inj (after_guard last).2
    subst hs
    exact ⟨.app, List.forall_mem_singleton.mpr ground⟩
  | bin op s p q =>
    cases op with
    | disj =>
      rw [Exec.cover?] at ok
      obtain ⟨as', left, rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨bs, right, last⟩ := Option.bind_eq_some_iff.mp rest
      have eq : as' ++ bs = hs := Option.some.inj last
      subst hs
      obtain ⟨a, ga⟩ := cover_sound bound p left
      obtain ⟨b, gb⟩ := cover_sound bound q right
      exact ⟨.union a b, fun i hi => Or.elim (List.mem_append.mp hi) (ga i) (gb i)⟩
    | _ => contradiction
  | bind op s x p =>
    cases op with
    | ex =>
      obtain ⟨a, ga⟩ := cover_sound (x :: bound) p ok
      exact ⟨.existsVar a, ga⟩
    | _ => contradiction
  | _ => contradiction

theorem writtenCover_sound {p : Pat} {hs : List Head} {s : KSort} (sig : Signature)
    (ok : Exec.writtenCover? p = some (s, hs)) :
    sig.result? p = some s ∧ s.ground = true ∧ Cover p hs ∧ GroundHeads hs := by
  unfold Exec.writtenCover? at ok
  obtain ⟨t, out, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨ground, step⟩ := after_guard rest
  obtain ⟨ks, cover, last⟩ := Option.bind_eq_some_iff.mp step
  have eq : (t, ks) = (s, hs) := Option.some.inj last
  cases eq
  refine ⟨?_, ground, cover_sound [] p cover⟩
  cases p with
  | app _ _ => contradiction
  | _ => exact out

theorem writtenFunction_sound {p : Pat} {h : Head} (ok : Exec.writtenFunction? p = some h) :
    ∃ t v s u, ∃ vs : List Var, p = .bind .ex t v (.cmp .eq s u (.var v) (.app h (vs.map Pat.var))) ∧
      h.sorts.all KSort.ground = true ∧ v.isSet = false ∧ Elements vs ∧ (v :: vs).Nodup := by
  cases p with
  | bind op t v q =>
    cases op with
    | ex =>
      cases q with
      | cmp kind s u a b =>
        cases kind with
        | eq =>
          cases a with
          | var y =>
            cases b with
            | app k ps =>
              unfold Exec.writtenFunction? at ok
              obtain ⟨test, rest⟩ := after_guard ok
              obtain ⟨vs, args, last⟩ := Option.bind_eq_some_iff.mp rest
              obtain ⟨away, result⟩ := after_guard last
              have eq : k = h := Option.some.inj result
              subst k
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at test
              obtain ⟨⟨matchVar, elem⟩, ground⟩ := test
              subst y
              obtain ⟨rfl, kinds, nd⟩ := simpleVars_sound args
              have fresh : v ∉ vs := by
                intro hv
                have bad := (Bool.and_eq_true_iff.mp away).1
                rw [List.contains_iff_mem.mpr hv] at bad
                contradiction
              exact ⟨t, v, s, u, vs, rfl, ground, elem, kinds, List.nodup_cons.mpr ⟨fresh, nd⟩⟩
            | _ => contradiction
          | _ => contradiction
        | mem => contradiction
      | _ => contradiction
    | _ => contradiction
  | _ => contradiction

theorem writtenApart_sound {p : Pat} {h k : Head} (ok : Exec.writtenApart? p = some (h, k)) :
    ∃ s t, ∃ vs ws : List Var, p = .un .neg s (.bin .conj t
      (.app h (vs.map Pat.var)) (.app k (ws.map Pat.var))) ∧
      h.sorts.all KSort.ground = true ∧ k.sorts.all KSort.ground = true ∧
      Elements vs ∧ Elements ws ∧ (vs ++ ws).Nodup := by
  cases p with
  | un op s q =>
    cases op with
    | neg =>
      cases q with
      | bin kind t a b =>
        cases kind with
        | conj =>
          cases a with
          | app i ps =>
            cases b with
            | app j qs =>
              unfold Exec.writtenApart? at ok
              obtain ⟨test, rest⟩ := after_guard ok
              obtain ⟨_, args, last⟩ := Option.bind_eq_some_iff.mp rest
              have eq : (i, j) = (h, k) := Option.some.inj (after_guard last).2
              cases eq
              obtain ⟨vs, ws, rfl, rfl, left, right, nd⟩ := split_vars args
              obtain ⟨hi, hj⟩ := Bool.and_eq_true_iff.mp test
              exact ⟨s, t, vs, ws, rfl, hi, hj, left, right, nd⟩
            | _ => contradiction
          | _ => contradiction
        | _ => contradiction
      | _ => contradiction
    | _ => contradiction
  | _ => contradiction

private def paired (xs ys : List Pat) :=
  (xs.zip ys).map fun pair =>
    match pair.1 with
    | .var x => Pat.bin .conj x.ty pair.1 pair.2
    | _ => pair.1

private theorem components_paired {vs ws : List Var} (length : vs.length = ws.length) :
    Components vs ws (paired (vs.map Pat.var) (ws.map Pat.var)) := by
  induction vs generalizing ws with
  | nil =>
    cases ws with
    | nil => exact .nil
    | cons _ _ => contradiction
  | cons x vs ih =>
    cases ws with
    | nil => contradiction
    | cons y ws =>
      exact .cons (.inl ⟨rfl, rfl⟩) (ih (Nat.succ.inj length))

/-- The recognizer uses zip. P1 will rule out truncation by comparing the
    two applications at their common symbol profile. -/
theorem writtenInjection_sound {p : Pat} {h : Head} (ok : Exec.writtenInjection? p = some h) :
    ∃ s t, ∃ vs ws : List Var, ∃ zs, p = .bin .imp s (.bin .conj t
      (.app h (vs.map Pat.var)) (.app h (ws.map Pat.var))) (.app h zs) ∧
      h.sorts.all KSort.ground = true ∧ Elements vs ∧ Elements ws ∧ (vs ++ ws).Nodup ∧
      (vs.length = ws.length → Components vs ws zs) := by
  cases p with
  | bin op s q r =>
    cases op with
    | imp =>
      cases q with
      | bin kind t a b =>
        cases kind with
        | conj =>
          cases a with
          | app i ps =>
            cases b with
            | app j qs =>
              cases r with
              | app k zs =>
                unfold Exec.writtenInjection? at ok
                obtain ⟨test, rest⟩ := after_guard ok
                obtain ⟨_, args, check⟩ := Option.bind_eq_some_iff.mp rest
                obtain ⟨_, last⟩ := after_guard check
                obtain ⟨expected, result⟩ := after_guard last
                have eq : i = h := Option.some.inj result
                subst i
                simp only [Bool.and_eq_true, beq_iff_eq] at test
                obtain ⟨⟨first, second⟩, ground⟩ := test
                subst k
                subst j
                have target : zs = paired ps qs := eq_of_beq expected
                subst zs
                obtain ⟨vs, ws, rfl, rfl, left, right, nd⟩ := split_vars args
                exact ⟨s, t, vs, ws, _, rfl, ground, left, right, nd, components_paired⟩
              | _ => contradiction
            | _ => contradiction
          | _ => contradiction
        | _ => contradiction
      | _ => contradiction
    | _ => contradiction
  | _ => contradiction

end KoreLean.Written

namespace KoreLean

open P1.Spec

namespace P1.Spec

private theorem inst_sorted {V : Context} {ns : List String} {ss : List KSort}
    (length : ns.length = ss.length) (args : ∀ t ∈ ss, WellSorted V [] t) :
    ∀ n ∈ ns, WellSorted V [] (KSort.inst ns ss n) := by
  induction ns generalizing ss with
  | nil => exact fun _ h => False.elim (List.not_mem_nil h)
  | cons x ns ih =>
    cases ss with
    | nil => contradiction
    | cons s ss =>
      intro n hn
      by_cases eq : n = x
      · subst n
        simpa [KSort.inst, List.zip_cons_cons] using args s (.head _)
      · have tail := ih (ss := ss) (Nat.succ.inj length) (fun t h => args t (.tail _ h))
          n ((List.mem_cons.mp hn).resolve_left eq)
        simpa [KSort.inst, List.zip_cons_cons, List.lookup_cons, beq_eq_false_iff_ne.mpr eq] using tail

theorem WellFormed.ground_result {d : Definition} {root : String} {p : Pat} {s : KSort}
    (valid : WellFormed d) (ok : TypingRule (d.Visible root) [] p)
    (out : Result (d.Visible root) p s) : WellSorted (d.Visible root) [] s := by
  cases p with
  | app h ps =>
    obtain ⟨_, decl, source, arity, _, rfl⟩ := out
    have res : WellSorted (d.Visible root) decl.params decl.result := by
      rcases source.1 with hd | ⟨l, r, hd⟩
      · exact valid.declared_sort hd (s := decl.result) (.head _)
      · exact valid.declared_sort hd (s := decl.result) (.head _)
    exact res.subst (inst_sorted arity ok.1)
  | lit _ => contradiction
  | test _ _ t _ | cmp _ _ t _ _ =>
    have eq : t = s := Option.some.inj out
    subst s
    exact ok.1 _ (.tail _ (.head _))
  | var x =>
    have eq : x.ty = s := Option.some.inj out
    subst s
    exact ok.1 _ (.head _)
  | bind _ t _ _ | top t | bot t | un _ t _ | bin _ t _ _ | dv t _ =>
    have eq : t = s := Option.some.inj out
    subst s
    exact ok.1 _ (.head _)

end P1.Spec

/-- A checked request itself witnesses a valid closed sort. This supplies a
    ground instance of every finite list of axiom parameters, including the
    result parameter used in the usual functionality equation. -/
theorem P1.Answerable.start_sort {x : Request} (ok : P1.Answerable x) :
    ∃ t, x.signature.result? x.start = some t ∧ x.signature.sortOK [] t = true := by
  have valid := (answerable_iff x).mp ok
  have pr := valid.text.requestPresents x
  obtain ⟨t, _, typed, out⟩ := valid.start
  cases typed with
  | node head _ =>
    exact ⟨t, (result_iff pr _ _).mpr out,
      (sortOK_iff pr _ _).mpr (valid.text.ground_result head out)⟩

namespace Written

structure Instance (sig : Signature) (V : P1.Spec.Context) (params : List String)
    (σ : SortEnv) : Prop where
  presents : sig.Presents V
  bounds : ProfileBounds V
  ground : GroundEnv sig params σ

variable {sig : Signature} {V : P1.Spec.Context} {params : List String}
  {σ : SortEnv} {s : KSort} {h : Head} {ps : List Pat}

theorem Instance.sort (inst : Instance sig V params σ) (ok : WellSorted V params s) :
    sig.sortOK [] (s.subst σ) = true :=
  (sortOK_iff inst.presents [] _).mpr
    (ok.subst fun n hn => (sortOK_iff inst.presents [] _).mp (inst.ground n hn))

theorem Instance.profile (inst : Instance sig V params σ) (ok : TypingRule V params (.app h ps))
    (out : Result V (.app h ps) s) :
    ∃ ts, Profiled sig ⟨h.subst σ, KSort.substList σ ts, s.subst σ⟩ ∧ Arguments V ps ts := by
  obtain ⟨ts, t, decl, args⟩ := ok.2
  have result := (result_iff inst.presents (.app h ps) s).mpr out
  change (sig.profile? h).map Prod.snd = some s at result
  rw [(profile_iff inst.presents _ _ _).mpr decl] at result
  have eq : t = s := Option.some.inj result
  subst t
  refine ⟨ts, ⟨(profile_iff inst.presents _ _ _).mpr (decl.subst inst.bounds σ), ?_⟩, args⟩
  change (KSort.substList σ h.sorts).all (sig.sortOK []) = true
  rw [KSort.substList_map, List.all_eq_true, List.forall_mem_map]
  exact fun u hu => inst.sort (ok.1 u hu)

private theorem argument_types {vs : List Var} {ts : List KSort}
    (typed : Arguments V (vs.map Pat.var) ts) : ts = vs.map Var.ty := by
  induction vs generalizing ts with
  | nil => cases typed; rfl
  | cons v vs ih =>
    cases typed with
    | @cons _ _ t _ head rest =>
      have eq : v.ty = t := Option.some.inj head
      rw [List.map_cons, eq, ih rest]

theorem Instance.operation_profile (inst : Instance sig V params σ) {vs : List Var}
    (ok : TypingRule V params (.app h (vs.map Pat.var)))
    (out : Result V (.app h (vs.map Pat.var)) s) :
    Profiled sig (operation σ h vs s) := by
  obtain ⟨ts, prof, args⟩ := inst.profile ok out
  rw [argument_types args, KSort.substList_map, List.map_map] at prof
  exact prof

theorem Profiled.unique {a b : Operation} (left : Profiled sig a) (right : Profiled sig b)
    (eq : a.head = b.head) : a = b := by
  have first := left.1
  rw [eq, right.1] at first
  have pair := Option.some.inj first
  cases a
  cases b
  cases eq
  cases pair
  rfl

end Written
end KoreLean

namespace KoreLean.Written

open P1.Spec

/-- A head in an index denotes an actual operation in this signature. -/
def AtHead (sig : Signature) (h : Head) (P : Operation → Prop) : Prop :=
  ∃ op, op.head = h ∧ Profiled sig op ∧ P op

theorem AtHead.apply {sig : Signature} {op : Operation} {P : Operation → Prop}
    (indexed : AtHead sig op.head P) (typed : Profiled sig op) : P op := by
  obtain ⟨a, name, valid, law⟩ := indexed
  rwa [valid.unique typed name] at law

variable {sig : Signature} {V : P1.Spec.Context} {params : List String}
  {σ : SortEnv} {M : Model} {p : Pat} {h k : Head}

private theorem node_rule {env : List Var}
    (nodes : Under (fun _ => TypingRule V params) env p) : TypingRule V params p := by
  cases nodes with
  | node head _ => exact head

private theorem pair_profiles (inst : Instance sig V params σ)
    {vs ws : List Var} {env : List Var} {s : KSort}
    (nodes : Under (fun _ => TypingRule V params) env (.bin .conj s
      (.app h (vs.map Pat.var)) (.app k (ws.map Pat.var)))) :
    Profiled sig (operation σ h vs s) ∧ Profiled sig (operation σ k ws s) := by
  cases nodes with
  | node both parts =>
    exact ⟨inst.operation_profile (node_rule (parts _ (.head _))) both.2.1,
      inst.operation_profile (node_rule (parts _ (.tail _ (.head _)))) both.2.2⟩

theorem Instance.functional (inst : Instance sig V params σ) (hm : M.Sorted sig)
    (nodes : Everywhere (TypingRule V params) p)
    (ax : ∀ s, sig.result? p = some s → HoldsAt M sig σ s p)
    (found : Exec.writtenFunction? p = some h) : AtHead sig h M.Functional := by
  obtain ⟨t, v, s, u, vs, rfl, ground, kind, elem, fresh⟩ := writtenFunction_sound found
  cases nodes with
  | node root children =>
    have equation := children _ (.head _)
    cases equation with
    | node body parts =>
      have same : v.ty = s := Option.some.inj body.2.1
      subst s
      have prof := inst.operation_profile (node_rule (parts _ (.tail _ (.head _)))) body.2.2
      have valid := inst.sort (root.1 t (.head _))
      exact ⟨operation σ h vs v.ty, Head.subst_ground σ h (List.all_eq_true.mp ground), prof,
        Written.functional (ax t rfl) (Or.inl ⟨rfl, rfl⟩) valid hm kind elem fresh⟩

theorem Instance.disjoint (inst : Instance sig V params σ) (hm : M.Sorted sig)
    (nodes : Everywhere (TypingRule V params) p)
    (ax : ∀ s, sig.result? p = some s → HoldsAt M sig σ s p)
    (found : Exec.writtenApart? p = some (h, k)) :
    AtHead sig h fun a => AtHead sig k (M.Disjoint a) := by
  obtain ⟨s, t, vs, ws, rfl, gh, gk, left, right, fresh⟩ := writtenApart_sound found
  cases nodes with
  | node root children =>
    have same : t = s := Option.some.inj root.2
    subst t
    obtain ⟨a, b⟩ := pair_profiles inst (children _ (.head _))
    exact ⟨operation σ h vs s, Head.subst_ground σ h (List.all_eq_true.mp gh), a,
      operation σ k ws s, Head.subst_ground σ k (List.all_eq_true.mp gk), b,
      Written.disjoint hm a (ax s rfl) left right fresh⟩

theorem Instance.injective (inst : Instance sig V params σ) (hm : M.Sorted sig)
    (nodes : Everywhere (TypingRule V params) p)
    (ax : ∀ s, sig.result? p = some s → HoldsAt M sig σ s p)
    (found : Exec.writtenInjection? p = some h) : AtHead sig h M.Injective := by
  obtain ⟨s, t, vs, ws, zs, rfl, ground, left, right, fresh, parts⟩ := writtenInjection_sound found
  cases nodes with
  | node root children =>
    have same : t = s := Option.some.inj root.2.1
    subst t
    obtain ⟨a, b⟩ := pair_profiles inst (children _ (.head _))
    have sorts : argumentSorts σ vs = argumentSorts σ ws :=
      congrArg Operation.args (a.unique b rfl)
    have lengths : vs.length = ws.length := by
      simpa only [argumentSorts, List.length_map] using congrArg List.length sorts
    exact ⟨operation σ h vs s, Head.subst_ground σ h (List.all_eq_true.mp ground), a,
      Written.injective hm a (ax s rfl) left right fresh sorts (parts lengths)⟩

end KoreLean.Written
