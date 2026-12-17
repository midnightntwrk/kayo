import KoreLean.Proofs.Rules
import KoreLean.Obligations
import KoreLean.Validity
import KoreLean.Semantics.Applications
import KoreLean.Proofs.SortIdentity

/-! Ground here means that the pattern is checked with no sort parameters.
    Free element and set variables are allowed in a sorted valuation. -/

namespace KoreLean

namespace P1

variable {sig : Signature} {p q : Pat} {s : KSort}

theorem checked_node (ok : p.every (nodeOK sig []) = true) :
    nodeOK sig [] p = true := by
  cases p <;> simp only [Pat.every, Pat.fold, Bool.and_eq_true] at ok <;> exact ok.1

theorem checked_local (ok : p.every (nodeOK sig []) = true)
    (hs : s ∈ p.localSorts) : sig.sortOK [] s = true := by
  have node := checked_node ok
  unfold nodeOK at node
  rw [Bool.and_eq_true] at node
  exact List.all_eq_true.mp node.1 s hs

theorem checked_subst (σ : SortEnv) (ok : p.every (nodeOK sig []) = true)
    (hs : s ∈ p.localSorts) : s.subst σ = s :=
  KSort.subst_ground σ s (sig.sortOK_ground s (checked_local ok hs))

private theorem child_checks (f : Pat → Bool) (ps : List Pat)
    (ok : (Pat.foldList (fun p xs => f p && xs.all id) ps).all id = true) :
    ∀ p ∈ ps, p.every f = true := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [Pat.foldList, List.all_cons, Bool.and_eq_true] at ok
    rw [List.forall_mem_cons]
    exact ⟨ok.1, ih ok.2⟩

theorem checked_app {h : Head} {ps : List Pat}
    (ok : (Pat.app h ps).every (nodeOK sig []) = true)
    (out : sig.result? (.app h ps) = some s) :
    ∃ ts, sig.profile? h = some (ts, s) ∧ h.sorts.all (sig.sortOK []) = true ∧
      argumentsOK sig ps ts = true ∧ ∀ p ∈ ps, p.every (nodeOK sig []) = true := by
  rw [Pat.every, Pat.fold, Bool.and_eq_true] at ok
  have node := ok.1
  change (sig.profile? h).map Prod.snd = some s at out
  obtain ⟨⟨ts, u⟩, prof, eq⟩ := Option.map_eq_some_iff.mp out
  change u = s at eq
  subst u
  simp only [nodeOK, Pat.localSorts, prof, Bool.and_eq_true] at node
  exact ⟨ts, prof, node.1, node.2, child_checks (nodeOK sig []) ps ok.2⟩

theorem checked_args_cons {ps : List Pat} {ts : List KSort}
    (ok : argumentsOK sig (p :: ps) (s :: ts) = true) :
    sig.result? p = some s ∧ argumentsOK sig ps ts = true := by
  rw [argumentsOK, Bool.and_eq_true] at ok
  have length : ps.length = ts.length := Nat.succ.inj (eq_of_beq ok.1)
  have each := ok.2
  rw [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at each
  rw [argumentsOK, Bool.and_eq_true]
  exact ⟨eq_of_beq each.1, beq_of_eq length, each.2⟩

theorem checked_bin {op : Binary}
    (ok : (Pat.bin op s p q).every (nodeOK sig []) = true) :
    sig.result? p = some s ∧ sig.result? q = some s ∧
    p.every (nodeOK sig []) = true ∧ q.every (nodeOK sig []) = true := by
  rw [Pat.every, Pat.fold, Bool.and_eq_true] at ok
  have node := ok.1
  simp only [nodeOK, Bool.and_eq_true, beq_iff_eq] at node
  have kids := ok.2
  rw [List.all_cons, Bool.and_eq_true] at kids
  have right := kids.2
  rw [List.all_cons, Bool.and_eq_true] at right
  exact ⟨node.2.1, node.2.2, kids.1, right.1⟩

theorem checked_bind {op : Binder} {x : Var}
    (ok : (Pat.bind op s x p).every (nodeOK sig []) = true) :
    (op.fixed = true → x.ty = s) ∧ sig.result? p = some s ∧
      p.every (nodeOK sig []) = true := by
  rw [Pat.every, Pat.fold, Bool.and_eq_true] at ok
  have node := ok.1
  simp only [nodeOK, Bool.and_eq_true, beq_iff_eq] at node
  have kids := ok.2
  rw [List.all_cons, Bool.and_eq_true] at kids
  refine ⟨?_, node.2.2, kids.1⟩
  intro fixed
  have same := node.2.1.2
  simpa [fixed] using same

end P1

namespace Model

variable {M : Model} {sig : Signature} {σ : SortEnv} {ρ : Valuation M}

/-- The domain bounds μ and ν directly. For μ the sort carrier is
    pre-fixed. For ν every post-fixed set is included in the carrier. -/
theorem quantify_sorted {op : Binder} {s : KSort} {x : Var}
    {body : Valuation M → Region M.Val}
    (fixed : op.fixed = true → x.ty.subst σ = s)
    (typed : ∀ v, M.carrier (x.ty.subst σ) v →
      Included (body (ρ.put x v)) (M.carrier s)) :
    Included (M.quantify σ ρ op s x body) (M.carrier s) := by
  intro z hz
  cases op with
  | ex =>
    rw [quantify] at hz
    obtain ⟨v, hv, hp⟩ := hz
    exact typed v hv z hp
  | all =>
    rw [quantify] at hz
    exact hz.1
  | mu =>
    rw [quantify] at hz
    rw [← fixed rfl]
    exact hz (M.carrier (x.ty.subst σ)) (fun _ h => h.1)
  | nu =>
    rw [quantify] at hz
    obtain ⟨a, post, ha⟩ := hz
    rw [← fixed rfl]
    exact (post z ha).1

namespace Sorted

mutual
  /-- Compositional sorting uses the node checks alone. No declaration
      uniqueness, existence of a model or successful interpreter run is used. -/
  theorem of_every (hm : M.Sorted sig) (p : Pat) (s : KSort)
      (ok : p.every (P1.nodeOK sig []) = true) (out : sig.result? p = some s)
      (η : Valuation M) (hη : η.Sorted sig σ) :
      Included (M.denote σ η p) (M.carrier s) := by
    intro z hz
    cases p with
    | var x =>
      have eq : x.ty = s := Option.some.inj out
      subst s
      have valid : sig.sortOK [] x.ty = true := P1.checked_local ok (.head _)
      have same := KSort.subst_ground σ x.ty (sig.sortOK_ground _ valid)
      have values := hη x (by rw [same]; exact valid)
      rw [same] at values
      rw [denote] at hz
      split at hz
      · exact values.2 z hz
      · rw [hz]; exact values.1
    | lit _ =>
      rw [denote] at hz
      exact False.elim hz
    | app h ps =>
      obtain ⟨ts, prof, hs, hargs, kids⟩ := P1.checked_app ok out
      have same := Head.subst_ground σ h (sig.sortArgs_ground _ (List.all_eq_true.mp hs))
      rw [denote] at hz
      obtain ⟨xs, hxs, rel⟩ := hz
      rw [same] at rel
      have args := args_of_every hm ps ts kids hargs η hη xs hxs
      exact hm.symbols h ts s prof hs xs args z rel
    | top t =>
      have eq : t = s := Option.some.inj out
      subst s
      rw [denote, P1.checked_subst σ ok (s := t) (.head _)] at hz
      exact hz
    | bot _ =>
      rw [denote] at hz
      exact False.elim hz
    | un op t p =>
      have eq : t = s := Option.some.inj out
      subst s
      rw [denote, P1.checked_subst σ ok (s := t) (.head _)] at hz
      cases op with
      | neg => exact hz.1
      | next =>
        obtain ⟨y, step, _⟩ := hz
        exact (hm.steps t z y step).1
    | bin op t a b =>
      have eq : t = s := Option.some.inj out
      subst s
      obtain ⟨ha, hb, ca, cb⟩ := P1.checked_bin ok
      have left := of_every hm a t ca ha η hη
      have right := of_every hm b t cb hb η hη
      rw [denote, P1.checked_subst σ ok (s := t) (.head _)] at hz
      cases op with
      | conj => exact left z hz.1
      | disj =>
        cases hz with
        | inl h => exact left z h
        | inr h => exact right z h
      | imp | iff | rewrites => exact hz.1
    | bind op t x p =>
      have eq : t = s := Option.some.inj out
      subst s
      obtain ⟨fixed, result, body⟩ := P1.checked_bind ok
      have same := P1.checked_subst σ ok (s := t) (.head _)
      rw [denote, same] at hz
      have bound : op.fixed = true → x.ty.subst σ = t := by
        intro h
        rw [fixed h, same]
      exact quantify_sorted (op := op) (x := x) (ρ := η) (σ := σ)
        (body := fun ν => M.denote σ ν p) bound
        (fun v hv => of_every hm p t body result (η.put x v) (hη.put (x := x) hv)) z hz
    | test op a t p =>
      have eq : t = s := Option.some.inj out
      subst s
      rw [denote, P1.checked_subst σ ok (s := t) (.tail _ (.head _))] at hz
      exact hz.1
    | cmp op a t p q =>
      have eq : t = s := Option.some.inj out
      subst s
      rw [denote, P1.checked_subst σ ok (s := t) (.tail _ (.head _))] at hz
      exact hz.1
    | dv t text =>
      have eq : t = s := Option.some.inj out
      subst s
      have valid : sig.sortOK [] t = true := P1.checked_local ok (.head _)
      rw [denote, KSort.subst_ground σ t (sig.sortOK_ground t valid)] at hz
      exact hm.tokens t text valid z hz

  theorem args_of_every (hm : M.Sorted sig) (ps : List Pat) (ts : List KSort)
      (kids : ∀ p ∈ ps, p.every (P1.nodeOK sig []) = true)
      (args : P1.argumentsOK sig ps ts = true)
      (η : Valuation M) (hη : η.Sorted sig σ) :
      Included (M.denoteArgs σ η ps) (M.TypedArgs ts) := by
    intro xs hxs
    cases ps with
    | nil =>
      cases ts with
      | nil =>
        rw [denoteArgs] at hxs
        subst xs
        exact trivial
      | cons _ _ => simp [P1.argumentsOK] at args
    | cons p ps =>
      cases ts with
      | nil => simp [P1.argumentsOK] at args
      | cons t ts =>
        rw [denoteArgs] at hxs
        obtain ⟨z, zs, rfl, hz, rest⟩ := hxs
        obtain ⟨out, tail⟩ := P1.checked_args_cons args
        exact ⟨of_every hm p t (kids p (.head _)) out η hη z hz,
          args_of_every hm ps ts (fun q hq => kids q (.tail _ hq)) tail η hη zs rest⟩
end

theorem of_patternOK (hm : M.Sorted sig) {p : Pat} {s : KSort}
    (ok : P1.patternOK sig [] p = true) (out : sig.result? p = some s)
    (hρ : ρ.Sorted sig σ) : Included (M.denote σ ρ p) (M.carrier s) := by
  simp only [P1.patternOK, Bool.and_eq_true] at ok
  exact hm.of_every p s ok.1.2 out ρ hρ

end Sorted
end Model

theorem P1.Answerable.start_checked {req : Request} (h : P1.Answerable req) :
    P1.patternOK req.signature [] req.start = true :=
  h.2 ⟨"kk:t463-start-not-valid-pattern", P1.patternOK req.signature [] req.start⟩
    (.tail _ (.tail _ (.head _)))

theorem Frame.Realizes.start_sorted {std : Standard} {req : Request} {w : Frame} {s : KSort}
    (hw : w.Realizes std req) (valid : P1.Answerable req)
    (out : req.signature.result? req.start = some s)
    {η : Valuation w.M} (hη : η.Sorted w.sig KSort.var) :
    Included (w.M.denotes η req.start) (w.M.carrier s) := by
  have start := valid.start_checked
  rw [← hw.2.1] at start out
  exact hw.2.2.2.text.sorted.of_patternOK start out hη

theorem Writable.sorted {x : Request} {fs : List Pat} {M : Model} {s : KSort}
    (ok : Writable x fs) (out : x.signature.result? x.start = some s)
    (hm : M.Sorted x.signature) {η : Valuation M} (hη : η.Sorted x.signature KSort.var) :
    Included (M.unionOf η fs) (M.carrier s) := by
  rintro z ⟨p, hp, hz⟩
  obtain ⟨_, check, same⟩ := ok p hp
  exact hm.of_patternOK check (same.trans out) hη z hz

/-- Checking the visible rewrite bodies in the selected signature suffices
    for sorted matching at every instantiation of the rule valuation. -/
theorem Frame.matchesSorted_of_checked {w : Frame} (hm : w.M.Sorted w.sig)
    (checks : ∀ r ∈ w.sig.rules, (Pat.bin .rewrites r.ty r.lhs r.rhs).every (P1.nodeOK w.sig []) = true) :
    w.MatchesSorted := by
  rintro s r σ η z ⟨hr, _, eq, hη, hz⟩
  have checked := checks r hr
  change (Pat.bin .rewrites r.ty r.lhs r.rhs).every (P1.nodeOK w.sig []) = true at checked
  have same := P1.checked_subst σ checked (s := r.ty) (.head _)
  rw [same] at eq
  rw [← eq]
  obtain ⟨out, _, left, _⟩ := P1.checked_bin checked
  exact hm.of_every r.lhs r.ty left out η hη z hz

end KoreLean
