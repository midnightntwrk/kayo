import KoreLean.Proofs.Conditions
import KoreLean.Proofs.ContextApart

namespace KoreLean.Exec.Context

variable {x : Request} {host : Builtin.Host} {std : Standard} {w : Frame}
  {σ : SortEnv}

private theorem sort_valid {sig : Signature} {p : Pat} {s : KSort}
    (checked : p.every (P1.nodeOK sig []) = true) (mem : s ∈ p.localSorts) (σ : SortEnv) :
    sig.sortOK [] (s.subst σ) = true := by
  rw [P1.checked_subst σ checked mem]
  exact P1.checked_local checked mem

private theorem union_mem {M : Model} {η : Valuation M} {p q : Pat}
    (hit : inUnion p q = true) : Included (M.denote σ η p) (M.denote σ η q) := by
  unfold inUnion at hit
  split at hit
  · rcases Bool.or_eq_true_iff.mp hit with h | h
    · rw [eq_of_beq h]
      exact fun _ hz => Or.inl hz
    · rw [eq_of_beq h]
      exact fun _ hz => Or.inr hz
  · rw [eq_of_beq hit]
    exact fun _ hz => hz

private theorem intersection {M : Model} {η : Valuation M} {p q : Pat}
    {sig : Signature} {s : KSort}
    (sub : s.subst σ = s) (hm : M.Sorted sig) (sorted : η.Sorted sig σ)
    (hp : Guards.Checked sig [] s p) (hq : Guards.Checked sig [] s q)
    (pred : predicate p = true)
    (a : Inhabits (M.denote σ η p)) (b : Inhabits (M.denote σ η q)) :
    Inhabits (M.denote σ η (.bin .conj s p q)) := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  have cx := hm.of_every _ _ hp.2 hp.1 η sorted x hx
  have cy := hm.of_every _ _ hq.2 hq.1 η sorted y hy
  exact ⟨y,(Guards.predicate_uniform p hp pred η x y
    (by rwa [sub]) (by rwa [sub])).mp hx,hy⟩

mutual
  /-- The executable test is sufficient for nonemptiness. Its application
      case needs only totality and its disjunction chooses one witness. -/
  theorem inhabited_sound {η : Valuation w.M} (valid : P1.Answerable x) (hw : w.Realizes std x)
      (sorted : η.Sorted w.sig σ)
      (calls : SingleCalls (make x host) w.M w.sig σ)
      (scalar : ∀ s t, (Pat.dv s t).every (P1.nodeOK w.sig []) = true →
        (make x host).knownToken s t = true → Inhabits (w.M.token (s.subst σ) t))
      {p : Pat} (checked : p.every (P1.nodeOK w.sig []) = true)
      (check : (make x host).inhabited p = true) :
      Inhabits (w.M.denote σ η p) := by
    have hm := hw.2.2.2.text.sorted
    cases p with
    | top s =>
      rw [Model.denote]
      exact hm.nonempty _ (sort_valid checked (.head _) σ)
    | var v =>
      have kind : v.isSet = false := by simpa [inhabited, foldInhabited, Pat.fold] using check
      exact ⟨η.elem v, (Model.elem_iff kind).mpr rfl⟩
    | dv s t =>
      rw [Model.denote]
      exact scalar s t checked check
    | app h ps =>
      obtain ⟨ts, s, typed, args, children⟩ := app_profile checked
      rw [inhabited, foldInhabited, Pat.fold] at check
      rcases Bool.or_eq_true_iff.mp check with total | known
      case inr =>
        obtain ⟨z, only⟩ := calls η sorted h ps known
        exact ⟨z, (only z).mpr rfl⟩
      obtain ⟨each, total⟩ := Bool.and_eq_true_iff.mp total
      obtain ⟨xs, values⟩ := inhabited_args valid hw sorted calls scalar children (all_fold each)
      have inputs := hm.args_of_every ps ts children args η sorted xs values
      obtain ⟨z, rel⟩ := total_sound valid hw typed total xs inputs
      have same : h.subst σ = h := head_fixed typed σ
      rw [Model.denote, same]
      exact ⟨z, xs, values, rel⟩
    | bind op t v body =>
      cases op with
      | ex =>
        obtain ⟨_, _, child⟩ := P1.checked_bind checked
        have good := sort_valid (s := v.ty) checked (.tail _ (.head _)) σ
        obtain ⟨a, ha⟩ := hm.nonempty _ good
        change [(make x host).inhabited body].all id = true at check
        have selected : (make x host).inhabited body = true :=
          List.all_eq_true.mp check _ (.head _)
        obtain ⟨z, value⟩ := inhabited_sound valid hw (sorted.put (x := v) ha) calls scalar child selected
        rw [Model.denote, Model.quantify]
        exact ⟨z, a, ha, value⟩
      | _ => simp [inhabited, foldInhabited, Pat.fold] at check
    | cmp op a s p q =>
      obtain ⟨z,hz⟩ := hm.nonempty _ (sort_valid (s := s) checked (.tail _ (.head _)) σ)
      cases op with
      | eq =>
        have eq : p = q := eq_of_beq check
        subst q
        exact ⟨z,hz,fun _ => Iff.rfl⟩
      | mem =>
        change ((make x host).inhabited p && inUnion p q) = true at check
        obtain ⟨live,inc⟩ := Bool.and_eq_true_iff.mp check
        rw [Pat.every, Pat.fold, Bool.and_eq_true, List.all_cons, Bool.and_eq_true] at checked
        obtain ⟨y,hy⟩ := inhabited_sound valid hw sorted calls scalar (p := p) checked.2.1 live
        exact ⟨z,hz,y,hy,union_mem inc y hy⟩
    | test op a s p =>
      cases op with
      | ceil =>
        obtain ⟨z,hz⟩ := hm.nonempty _ (sort_valid (s := s) checked (.tail _ (.head _)) σ)
        rw [Pat.every, Pat.fold, Bool.and_eq_true, List.all_cons, Bool.and_eq_true] at checked
        change [(make x host).inhabited p].all id = true at check
        exact ⟨z,hz,inhabited_sound valid hw sorted calls scalar (p := p) checked.2.1
          (List.all_eq_true.mp check _ (.head _))⟩
      | floor => contradiction
    | bin op s p q =>
      cases op with
      | conj =>
        obtain ⟨tp,tq,first,second⟩ := P1.checked_bin checked
        let c := make x host
        change ((c.inhabited p && (c.inhabited q && true) && (predicate p || predicate q)) ||
          (c.inhabited p && inUnion p q) || (c.inhabited q && inUnion q p)) = true at check
        simp only [Bool.and_true, Bool.and_eq_true, Bool.or_eq_true] at check
        rcases check with (⟨⟨a,b⟩,pred⟩ | ⟨a,inc⟩) | ⟨b,inc⟩
        · have left := inhabited_sound valid hw sorted calls scalar first a
          have right := inhabited_sound valid hw sorted calls scalar second b
          cases pred with
          | inl h => exact intersection (P1.checked_subst σ checked (.head _)) hm sorted ⟨tp,first⟩ ⟨tq,second⟩ h left right
          | inr h =>
            obtain ⟨z,hz⟩ := intersection (P1.checked_subst σ checked (.head _)) hm sorted ⟨tq,second⟩ ⟨tp,first⟩ h right left
            exact ⟨z,hz.2,hz.1⟩
        · obtain ⟨z,hz⟩ := inhabited_sound valid hw sorted calls scalar first a
          exact ⟨z,hz,union_mem inc z hz⟩
        · obtain ⟨z,hz⟩ := inhabited_sound valid hw sorted calls scalar second b
          exact ⟨z,union_mem inc z hz,hz⟩
      | disj =>
        obtain ⟨_, _, first, second⟩ := P1.checked_bin checked
        change [(make x host).inhabited p, (make x host).inhabited q].any id = true at check
        simp only [List.any_cons, List.any_nil, Bool.or_false, id_eq, Bool.or_eq_true] at check
        rw [Model.denote, Model.binary]
        cases check with
        | inl left =>
          obtain ⟨z, value⟩ := inhabited_sound valid hw sorted calls scalar first left
          exact ⟨z, .inl value⟩
        | inr right =>
          obtain ⟨z, value⟩ := inhabited_sound valid hw sorted calls scalar second right
          exact ⟨z, .inr value⟩
      | _ => simp [inhabited, foldInhabited, Pat.fold] at check
    | _ => simp [inhabited, foldInhabited, Pat.fold] at check

  theorem inhabited_args {η : Valuation w.M} (valid : P1.Answerable x) (hw : w.Realizes std x)
      (sorted : η.Sorted w.sig σ)
      (calls : SingleCalls (make x host) w.M w.sig σ)
      (scalar : ∀ s t, (Pat.dv s t).every (P1.nodeOK w.sig []) = true →
        (make x host).knownToken s t = true → Inhabits (w.M.token (s.subst σ) t))
      {ps : List Pat} (checked : ∀ p ∈ ps, p.every (P1.nodeOK w.sig []) = true)
      (check : ∀ p ∈ ps, (make x host).inhabited p = true) :
      Inhabits (w.M.denoteArgs σ η ps) := by
    cases ps with
    | nil => exact ⟨[], rfl⟩
    | cons p ps =>
      obtain ⟨z, value⟩ := inhabited_sound valid hw sorted calls scalar (checked p (.head _)) (check p (.head _))
      obtain ⟨zs, values⟩ := inhabited_args valid hw sorted calls scalar
        (ps := ps) (fun q h => checked q (.tail _ h)) (fun q h => check q (.tail _ h))
      rw [Model.denoteArgs]
      exact ⟨z :: zs, z, zs, rfl, value, values⟩
end

end KoreLean.Exec.Context
