import KayoLangProofs.MatchRows

open KayoSpec
namespace KayoLangProofs.Bridge

def entry : KFieldPat → String × KPat
  | .Field x p => (x, p)
  | .Shorthand x => (x, .Var x)

def keys {α : Type} (xs : List (String × α)) := xs.map Prod.fst

theorem insert_perm {α : Type} (m : KayoMap String α) (x : String) (v : α)
    (fresh : x ∉ keys m.entries) : (m.insert x v).entries.Perm ((x, v) :: m.entries) := by
  cases m with
  | mk es =>
    induction es with
    | nil => exact .refl _
    | cons e es ih =>
      obtain ⟨k, w⟩ := e
      simp only [keys, List.map_cons, List.mem_cons, not_or] at fresh
      simp only [KayoMap.insert, KayoMap.insert.go, beq_iff_eq, fresh.1, ↓reduceIte]
      split
      · exact .refl _
      · exact ((ih fresh.2).cons _).trans (.swap ..)

theorem by_name_perm (fs : List KFieldPat) (acc out : KayoMap String KPat)
    (nd : (keys (fs.map entry ++ acc.entries)).Nodup)
    (eq : __kayo_fn_field_pats_by_name fs acc = .ok out) :
    out.entries.Perm (fs.map entry ++ acc.entries) := by
  induction fs generalizing acc with
  | nil => cases eq; exact .refl _
  | cons f fs ih =>
    simp only [List.map_cons, List.cons_append, keys, List.map_append, List.nodup_cons,
      List.mem_append, not_or] at nd
    have no : acc.contains (entry f).1 = false := by
      simp [KayoMap.contains]
      intro a b mem h
      exact nd.1.2 (List.mem_map.mpr ⟨(a, b), mem, h⟩)
    have perm : ((fs.map entry) ++ (acc.insert (entry f).1 (entry f).2).entries).Perm
        ((f :: fs).map entry ++ acc.entries) :=
      ((insert_perm acc _ _ nd.1.2).append_left _).trans List.perm_middle
    apply List.Perm.trans _ perm
    apply ih
    · apply (perm.map Prod.fst).nodup_iff.mpr
      simpa [keys] using nd
    · cases f <;> simp only [entry] at no ⊢ <;>
        simp [__kayo_fn_field_pats_by_name, Bind.bind, KayoRes.bind, pure, no, KayoLift.kLift] at eq <;>
        exact eq

theorem entry_origin {es parts ms k}
    (eq : normRun k (.call_entry_pat_malts es) = .ok (.ret_entry_pat_malts parts))
    (pick : Paired Has parts ms) : Paired (fun e m => FromPat e.2 m) es ms := by
  induction es generalizing k parts ms with
  | nil => cases k <;> cases eq; cases pick; exact .nil
  | cons e es ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      norm_step eq
      extract_call k eq via hp : (.call_normalize_pat e.2)
      extract_call k eq via hq : (.call_entry_pat_malts es)
      cases eq
      cases pick with
      | cons a b => exact .cons ⟨k, _, hp, a⟩ (ih hq b)

theorem zip_exact {ns ps fs} (eq : __kayo_fn_zip_fields ns ps = .ok fs) :
    fs = ns.zip ps := by
  unfold __kayo_fn_zip_fields __kayo_fn_zip_fields_fuel at eq
  generalize defaultFuel = k at eq
  induction k generalizing ns ps fs with
  | zero => contradiction
  | succ k ih =>
    cases ns with
    | nil => cases eq; rfl
    | cons n ns =>
      cases ps with
      | nil => cases eq; rfl
      | cons p ps =>
        rw [runFuel] at eq
        simp only [kayo_zip_fields_step, kayo_zip_fields_body, __kayo_body_zip_fields,
          KayoProg.run, KayoProg.eval_bind, KayoProg.eval_request, KayoProg.eval,
          Bind.bind, pure] at eq
        cases r : runFuel kayo_zip_fields_step k (.call_zip_fields ns ps) with
        | ok ans =>
          rw [r] at eq
          cases ans with
          | ret_zip_fields tail =>
            cases eq
            have t : tail = ns.zip ps := by apply ih; rw [r]; rfl
            rw [t]; rfl
        | _ => rw [r] at eq; contradiction

theorem rec_pick {key ns cs a m} (eq : __kayo_fn_rec_malts_wrap key ns cs = .ok a)
    (mem : Has a m) : ∃ ps info, (ps, info) ∈ cs ∧ m = .Rec key (ns.zip ps) := by
  induction cs generalizing a with
  | nil => cases eq; obtain ⟨_, h⟩ := mem; contradiction
  | cons t ts ih =>
    obtain ⟨ps, info⟩ := t
    rw [__kayo_fn_rec_malts_wrap] at eq
    simp only [KayoProg.run, KayoProg.eval_bind, KayoProg.eval_lift, KayoProg.eval,
      Bind.bind, pure] at eq
    extract_res eq via z : (__kayo_fn_zip_fields ns ps)
    extract_res eq via tail : (__kayo_fn_rec_malts_wrap key ns ts)
    cases eq
    obtain ⟨i, hi⟩ := mem
    rcases List.mem_cons.mp hi with e | h
    · cases e
      exact ⟨ps, info, .head _, by rw [zip_exact z]⟩
    obtain ⟨qs, j, hj, rfl⟩ := ih tail ⟨i, h⟩
    exact ⟨qs, j, .tail _ hj, rfl⟩

theorem field_origin {es : List (String × KPat)} {ms x p}
    (nd : (keys es).Nodup) (mem : (x, p) ∈ es)
    (orig : Paired (fun e m => FromPat e.2 m) es ms) :
    ∃ m, FromPat p m ∧ __kayo_fn_field_pat_or_wild ((keys es).zip ms) x = .ok m := by
  induction orig with
  | nil => contradiction
  | @cons e m es ms a _ ih =>
    obtain ⟨n, q⟩ := e
    simp only [keys, List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp mem with e | h
    · cases e
      refine ⟨m, a, ?_⟩
      change (if x == x then KayoRes.ok m else __kayo_fn_field_pat_or_wild ((keys es).zip ms) x) = _
      simp
    have ne : n ≠ x := by
      intro e
      subst n
      exact nd.1 (List.mem_map.mpr ⟨_, h, rfl⟩)
    obtain ⟨u, b, r⟩ := ih nd.2 h
    exact ⟨u, b, by simpa [keys, __kayo_fn_field_pat_or_wild, Bind.bind, pure, KayoRes.bind,
      KayoLift.kLift, ne] using r⟩

theorem field_matches {fs ns ps vs x m v}
    (fields : __kayo_fn_fields_in fs ns = .ok ps)
    (get : __kayo_fn_field_pat_or_wild fs x = .ok m)
    (mem : (x, v) ∈ ns.zip vs) (hit : Matches ps vs) : Matches [m] [v] := by
  induction ns generalizing ps vs with
  | nil => simp at mem
  | cons n ns ih =>
    cases vs with
    | nil => simp at mem
    | cons y ys =>
      rw [__kayo_fn_fields_in] at fields
      cases h : __kayo_fn_field_pat_or_wild fs n <;> rw [h] at fields <;> try contradiction
      cases t : __kayo_fn_fields_in fs ns <;> rw [t] at fields <;> try contradiction
      cases fields
      obtain ⟨head, tail⟩ := split_head hit
      rcases List.mem_cons.mp mem with e | rest
      · cases e; rw [get] at h; cases h; exact head
      exact ih t rest tail

def FieldHits (fs : List KFieldPat) (layout : List (String × Value)) :=
  ∀ f ∈ fs, ∀ v, ((entry f).1, v) ∈ layout → Hit (entry f).2 v

abbrev unpack (fps : KFieldPatList) := (__kayo_fn_field_pat_list_unpack fps).1

theorem record_hit {key fps c ns vs}
    (nd : (keys ((unpack fps).map entry)).Nodup)
    (hit : ∃ m, Origin (.call_rec_malts key fps) .ret_rec_malts m ∧
      Matches [m] [.node c ns vs]) : FieldHits (unpack fps) (ns.zip vs) := by
  have keys_eq (es : List (String × KPat)) : __kayo_fn_entry_keys es = .ok (keys es) := by
    induction es with
    | nil => rfl
    | cons _ _ ih => rw [__kayo_fn_entry_keys, ih]; rfl
  obtain ⟨m, ⟨_ | k, a, eq, mem⟩, h⟩ := hit
  · contradiction
  norm_step eq
  extract_res eq via byName : (__kayo_fn_field_pats_by_name ..)
  rename_i byMap
  rw [keys_eq] at eq
  extract_call k eq via hp : (.call_entry_pat_malts byMap.entries)
  extract_res eq via prod : (__kayo_fn_malts_product ..)
  extract_res eq via wrap : (__kayo_fn_rec_malts_wrap ..)
  cases eq
  obtain ⟨ps, i, hi, rfl⟩ := rec_pick wrap mem
  have orig := entry_origin hp (product_pick prod hi)
  have perm : byMap.entries.Perm ((unpack fps).map entry) := by
    simpa [KayoMap.empty] using by_name_perm (unpack fps) .empty byMap
      (by simpa [KayoMap.empty] using nd) byName
  cases h with
  | record _ fields _ sub =>
    intro f hf v hv
    have fm := perm.mem_iff.mpr (List.mem_map_of_mem hf)
    obtain ⟨_, o, g⟩ := field_origin ((perm.map Prod.fst).nodup_iff.mpr nd) fm orig
    exact ⟨_, o, field_matches fields g hv (by simpa using sub)⟩

theorem struct_hit {s fps c ns vs}
    (nd : (keys ((unpack fps).map entry)).Nodup)
    (h : Hit (.Struct s fps) (.node c ns vs)) : FieldHits (unpack fps) (ns.zip vs) := by
  obtain ⟨m, ⟨_ | k, a, eq, mem⟩, hit⟩ := h
  · contradiction
  norm_step eq
  extract_call k eq via hp : (.call_rec_malts s fps)
  cases eq
  exact record_hit nd ⟨m, ⟨k, _, hp, mem⟩, hit⟩

theorem anon_hit {fps c ns vs}
    (nd : (keys ((unpack fps).map entry)).Nodup)
    (h : Hit (.AnonStruct fps) (.node c ns vs)) : FieldHits (unpack fps) (ns.zip vs) := by
  obtain ⟨m, ⟨_ | k, a, eq, mem⟩, hit⟩ := h
  · contradiction
  norm_step eq
  extract_call k eq via hp : (.call_rec_malts "{}" fps)
  cases eq
  exact record_hit nd ⟨m, ⟨k, _, hp, mem⟩, hit⟩

end KayoLangProofs.Bridge
