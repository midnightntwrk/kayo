import EarleySpec

open KayoSpec KayoSpec.EarleySpec
namespace EarleyProofs

theorem is_nullable_sym_term (k : Int) (nulls : KayoSet Int) :
    __kayo_fn_is_nullable_sym (.Term k) nulls = false := rfl

theorem is_nullable_sym_nonterm (nt : Int) (nulls : KayoSet Int) :
    __kayo_fn_is_nullable_sym (.NonTerm nt) nulls = KayoSet.contains nulls nt := rfl

theorem rhs_is_nullable_nil (nulls : KayoSet Int) :
    __kayo_fn_rhs_is_nullable [] nulls = .ok true := rfl

theorem rhs_is_nullable_cons_eq (s : SymKind) (rest : List SymKind) (nulls : KayoSet Int) (b : Bool)
    (hrest : __kayo_fn_rhs_is_nullable rest nulls = .ok b) :
    __kayo_fn_rhs_is_nullable (s :: rest) nulls =
      .ok (__kayo_fn_is_nullable_sym s nulls && b) := by
  cases hs : __kayo_fn_is_nullable_sym s nulls <;>
  cases b <;>
  simp [__kayo_fn_rhs_is_nullable, __kayo_fn_nullable_seq_bool, __kayo_fn_nullable_flag_and,
    __kayo_fn_bool_to_flag, Id.run, KayoLift.kLift, pure, Bind.bind, KayoRes.bind, hrest, hs]

theorem rhs_is_nullable_total (rhs : List SymKind) (nulls : KayoSet Int) :
    ∃ b : Bool, __kayo_fn_rhs_is_nullable rhs nulls = .ok b := by
  induction rhs with
  | nil => exact ⟨true, rfl⟩
  | cons s rest ih =>
    rcases ih with ⟨b, hb⟩
    exact ⟨__kayo_fn_is_nullable_sym s nulls && b, rhs_is_nullable_cons_eq s rest nulls b hb⟩

theorem rhs_is_nullable_term_cons (k : Int) (rest : List SymKind) (nulls : KayoSet Int) :
    __kayo_fn_rhs_is_nullable (.Term k :: rest) nulls = .ok false := by
  rcases rhs_is_nullable_total rest nulls with ⟨b, hb⟩
  simpa [is_nullable_sym_term] using rhs_is_nullable_cons_eq (.Term k) rest nulls b hb

theorem rhs_is_nullable_append (xs ys : List SymKind) (nulls : KayoSet Int) (bx by_ : Bool)
    (hx : __kayo_fn_rhs_is_nullable xs nulls = .ok bx)
    (hy : __kayo_fn_rhs_is_nullable ys nulls = .ok by_) :
    __kayo_fn_rhs_is_nullable (xs ++ ys) nulls = .ok (bx && by_) := by
  induction xs generalizing bx with
  | nil =>
    cases hx
    simpa using hy
  | cons s rest ih =>
    rcases rhs_is_nullable_total rest nulls with ⟨br, hbr⟩
    rw [rhs_is_nullable_cons_eq s rest nulls br hbr] at hx
    cases hx
    have hrec := ih br hbr
    rw [List.cons_append, rhs_is_nullable_cons_eq s (rest ++ ys) nulls (br && by_) hrec]
    simp [Bool.and_assoc]

theorem nullable_step_nil (nulls : KayoSet Int) :
    __kayo_fn_nullable_step [] nulls = .ok nulls := rfl

private theorem nullable_fixpoint_succ (k : Nat) (prods : List Prod) (nulls : KayoSet Int) (fuel : UInt64) :
    __kayo_fn_nullable_fixpoint_fuel (k + 1) prods nulls fuel =
      KayoProg.run (__kayo_body_nullable_fixpoint prods nulls fuel) (runFuel kayo_nullable_fixpoint_step k) := by
  have hraw : runFuel kayo_nullable_fixpoint_step (k + 1) (.call_nullable_fixpoint prods nulls fuel) =
      tagOutcome kayo_nullable_fixpointOut.ret_nullable_fixpoint
        (KayoProg.run (__kayo_body_nullable_fixpoint prods nulls fuel) (runFuel kayo_nullable_fixpoint_step k)) :=
    KayoProg.run_map_ret (__kayo_body_nullable_fixpoint prods nulls fuel) (runFuel kayo_nullable_fixpoint_step k) kayo_nullable_fixpointOut.ret_nullable_fixpoint
  unfold __kayo_fn_nullable_fixpoint_fuel
  rw [hraw]
  cases KayoProg.run (__kayo_body_nullable_fixpoint prods nulls fuel) (runFuel kayo_nullable_fixpoint_step k) <;> rfl

theorem nullable_fixpoint_zero_u64 (k : Nat) (prods : List Prod) (nulls : KayoSet Int) :
    __kayo_fn_nullable_fixpoint_fuel (k + 1) prods nulls 0 = .ok nulls := by
  rw [nullable_fixpoint_succ]
  rfl

theorem nullable_fixpoint_stable (k : Nat) (prods : List Prod) (nulls : KayoSet Int) (fuel : UInt64)
    (hstep : __kayo_fn_nullable_step prods nulls = .ok nulls)
    (heq : (nulls == nulls) = true) :
    __kayo_fn_nullable_fixpoint_fuel (k + 1) prods nulls fuel = .ok nulls := by
  rw [nullable_fixpoint_succ]
  unfold __kayo_body_nullable_fixpoint
  cases h0 : (fuel == (0 : UInt64))
  · simp only [Bool.false_eq_true, ↓reduceIte, KayoProg.run_bind, KayoProg.run_kLift, hstep,
      heq, KayoProg.run_pure]
  · simp [KayoProg.run_pure]

theorem valid_span_refl (k : Int) (hk : k ≥ 0) :
    __kayo_fn_valid_span k k = true := by
  unfold __kayo_fn_valid_span
  simp [Id.run, pure, hk]

theorem valid_span_trans (s1 e1 e2 : Int)
    (h1 : __kayo_fn_valid_span s1 e1 = true)
    (h2 : __kayo_fn_valid_span e1 e2 = true) :
    __kayo_fn_valid_span s1 e2 = true := by
  unfold __kayo_fn_valid_span at h1 h2 ⊢
  simp only [Id.run, pure] at h1 h2 ⊢
  split at h1
  · rename_i hs1
    split at h2
    · rename_i he1
      simp only [decide_eq_true_eq] at hs1 he1 h1 h2
      have hle : s1 ≤ e2 := by omega
      simp [hs1, hle]
    · simp at h2
  · simp at h1

theorem valid_span_neg (start end_ : Int) (h : start < 0) :
    __kayo_fn_valid_span start end_ = false := by
  unfold __kayo_fn_valid_span
  have hge : ¬ (start ≥ 0) := by omega
  simp [Id.run, pure, hge]

theorem sppf_node_count_nonneg (forest : ParseForest) :
    __kayo_fn_sppf_node_count forest ≥ 0 := by
  unfold __kayo_fn_sppf_node_count
  simp only [Id.run, pure]
  exact Int.natCast_nonneg _

theorem empty_sppf_initial :
    (__kayo_fn_empty_sppf).next_id = 0 ∧ (__kayo_fn_empty_sppf).kinds = [] :=
  ⟨rfl, rfl⟩

theorem packed_contains_nil (pk : Packed) :
    __kayo_fn_packed_contains [] pk = .ok false := rfl

theorem pair_contains_nil (pr : Pair) :
    __kayo_fn_pair_contains [] pr = .ok false := rfl

theorem get_or_create_tok_hit (sppf : SppfState) (tok_kind pos id : Int)
    (h : KayoMap.get sppf.tok_map (tok_kind, pos) = some id) :
    __kayo_fn_get_or_create_tok sppf tok_kind pos = (id, sppf) := by
  unfold __kayo_fn_get_or_create_tok
  simp [Id.run, pure, h]

theorem get_or_create_tok_miss (sppf : SppfState) (tok_kind pos : Int)
    (h : KayoMap.get sppf.tok_map (tok_kind, pos) = none) :
    let res := __kayo_fn_get_or_create_tok sppf tok_kind pos
    res.1 = sppf.next_id ∧
    res.2.next_id = sppf.next_id + 1 ∧
    res.2.kinds.length = sppf.kinds.length + 1 := by
  unfold __kayo_fn_get_or_create_tok
  simp [Id.run, pure, h]

theorem get_or_create_sym_hit (sppf : SppfState) (nt start end_ id : Int)
    (h : KayoMap.get sppf.sym_map (nt, (start, end_)) = some id) :
    __kayo_fn_get_or_create_sym sppf nt start end_ = (id, sppf) := by
  unfold __kayo_fn_get_or_create_sym
  simp [Id.run, pure, h]

theorem get_or_create_sym_miss (sppf : SppfState) (nt start end_ : Int)
    (h : KayoMap.get sppf.sym_map (nt, (start, end_)) = none) :
    let res := __kayo_fn_get_or_create_sym sppf nt start end_
    res.1 = sppf.next_id ∧
    res.2.next_id = sppf.next_id + 1 ∧
    res.2.kinds.length = sppf.kinds.length + 1 := by
  unfold __kayo_fn_get_or_create_sym
  simp [Id.run, pure, h]

theorem get_or_create_inter_hit (sppf : SppfState) (prod_id dot start end_ id : Int)
    (h : KayoMap.get sppf.inter_map (prod_id, (dot, (start, end_))) = some id) :
    __kayo_fn_get_or_create_inter sppf prod_id dot start end_ = (id, sppf) := by
  unfold __kayo_fn_get_or_create_inter
  simp [Id.run, pure, h]

theorem get_or_create_inter_miss (sppf : SppfState) (prod_id dot start end_ : Int)
    (h : KayoMap.get sppf.inter_map (prod_id, (dot, (start, end_))) = none) :
    let res := __kayo_fn_get_or_create_inter sppf prod_id dot start end_
    res.1 = sppf.next_id ∧
    res.2.next_id = sppf.next_id + 1 ∧
    res.2.kinds.length = sppf.kinds.length + 1 := by
  unfold __kayo_fn_get_or_create_inter
  simp [Id.run, pure, h]

theorem make_node_invalid_span (sppf : SppfState) (prod : Prod)
    (next_dot origin split end_ : Int) (w_opt : Option Int) (v : Int)
    (h : __kayo_fn_valid_span origin end_ = false) :
    __kayo_fn_make_node sppf prod next_dot origin split end_ w_opt v = .ok (-1, sppf) := by
  unfold __kayo_fn_make_node
  have hsub : KayoInt.kSub (0 : Int) (1 : Int) = .ok (-1) := rfl
  simp [h, hsub, KayoLift.kLift, pure, Bind.bind, KayoRes.bind]

theorem make_node_first_of_multi (sppf : SppfState) (prod : Prod)
    (origin split end_ : Int) (w_opt : Option Int) (v : Int)
    (hspan : __kayo_fn_valid_span origin end_ = true)
    (hlen : Int.ofNat (UInt64.ofNat prod.rhs.length).toNat > 1) :
    __kayo_fn_make_node sppf prod 1 origin split end_ w_opt v = .ok (v, sppf) := by
  unfold __kayo_fn_make_node
  have hd : decide (Int.ofNat (UInt64.ofNat prod.rhs.length).toNat > 1) = true :=
    decide_eq_true hlen
  simp only [hspan, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hd,
    pure, Bind.bind, KayoRes.bind]

theorem enqueue_item_duplicate_noop (work : ColWork) (item : EarleyItem)
    (h : KayoSet.contains work.col.items (item.prod_id, (item.dot, item.origin)) = true) :
    __kayo_fn_enqueue_item work item = work := by
  unfold __kayo_fn_enqueue_item
  simp [Id.run, pure, h]

theorem enqueue_item_fresh_grows_queue (work : ColWork) (item : EarleyItem)
    (h : KayoSet.contains work.col.items (item.prod_id, (item.dot, item.origin)) = false) :
    (__kayo_fn_enqueue_item work item).queue = work.queue ++ [item] := by
  unfold __kayo_fn_enqueue_item
  simp [Id.run, pure, h]

theorem predict_nt_duplicate_noop (idx : GrammarIndex) (col_idx nt : Int) (work : ColWork)
    (h : KayoSet.contains work.col.predicted nt = true) :
    __kayo_fn_predict_nt idx col_idx nt work = work := by
  unfold __kayo_fn_predict_nt
  simp [Id.run, pure, h]

private theorem drain_queue_succ (k : Nat) (idx : GrammarIndex) (prev_cols : List ColState)
    (col_idx : Int) (cur_tok : Option Token) (work : ColWork) :
    __kayo_fn_drain_queue_fuel (k + 1) idx prev_cols col_idx cur_tok work =
      KayoProg.run (__kayo_body_drain_queue idx prev_cols col_idx cur_tok work) (runFuel kayo_drain_queue_step k) := by
  have hraw : runFuel kayo_drain_queue_step (k + 1) (.call_drain_queue idx prev_cols col_idx cur_tok work) =
      tagOutcome kayo_drain_queueOut.ret_drain_queue
        (KayoProg.run (__kayo_body_drain_queue idx prev_cols col_idx cur_tok work) (runFuel kayo_drain_queue_step k)) :=
    KayoProg.run_map_ret (__kayo_body_drain_queue idx prev_cols col_idx cur_tok work) (runFuel kayo_drain_queue_step k) kayo_drain_queueOut.ret_drain_queue
  unfold __kayo_fn_drain_queue_fuel
  rw [hraw]
  cases KayoProg.run (__kayo_body_drain_queue idx prev_cols col_idx cur_tok work) (runFuel kayo_drain_queue_step k) <;> rfl

theorem drain_queue_empty (k : Nat) (idx : GrammarIndex) (prev_cols : List ColState)
    (col_idx : Int) (cur_tok : Option Token) (work : ColWork)
    (hq : work.queue = []) :
    __kayo_fn_drain_queue_fuel (k + 1) idx prev_cols col_idx cur_tok work = .ok work := by
  rw [drain_queue_succ]
  unfold __kayo_body_drain_queue
  simp [hq, KayoProg.run_pure]

theorem finalize_nodes_loop_length (kinds : List NodeKind) (idx : Int)
    (sym_packed : KayoMap Int (List Packed)) (inter_pairs : KayoMap Int (List Pair))
    (acc nodes : List ForestNode)
    (h : __kayo_fn_finalize_nodes_loop kinds idx sym_packed inter_pairs acc = .ok nodes) :
    nodes.length = acc.length + kinds.length := by
  induction kinds generalizing idx acc with
  | nil =>
    unfold __kayo_fn_finalize_nodes_loop at h
    simp only [pure] at h
    cases h
    simp
  | cons k rest ih =>
    unfold __kayo_fn_finalize_nodes_loop at h
    cases hk : k with
    | TokK tk pos =>
      simp only [hk, pure, Bind.bind, KayoRes.bind, KayoLift.kLift] at h
      cases hadd : KayoInt.kAdd idx 1 with
      | ok next_idx =>
        rw [hadd] at h
        have hlen := ih next_idx (acc ++ [ForestNode.Tok tk pos]) h
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
        omega
      | refused e => rw [hadd] at h; cases h
    | SymK nt s e =>
      simp only [hk, pure, Bind.bind, KayoRes.bind, KayoLift.kLift] at h
      cases hadd : KayoInt.kAdd idx 1 with
      | ok next_idx =>
        rw [hadd] at h
        have hlen := ih next_idx (acc ++ [ForestNode.Sym nt s e (KayoMap.getOr sym_packed idx [])]) h
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
        omega
      | refused e => rw [hadd] at h; cases h
    | InterK pid d s e =>
      simp only [hk, pure, Bind.bind, KayoRes.bind, KayoLift.kLift] at h
      cases hadd : KayoInt.kAdd idx 1 with
      | ok next_idx =>
        rw [hadd] at h
        have hlen := ih next_idx (acc ++ [ForestNode.Inter pid d s e (KayoMap.getOr inter_pairs idx [])]) h
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
        omega
      | refused e => rw [hadd] at h; cases h

theorem slot_position_bracket (idx rhs_len : Int) :
    __kayo_fn_slot_position true idx rhs_len = 0 := rfl

theorem slot_position_unit :
    __kayo_fn_slot_position false 0 1 = 3 := rfl

theorem slot_position_leftmost (rhs_len : Int) (h : rhs_len > 1) :
    __kayo_fn_slot_position false 0 rhs_len = 1 := by
  unfold __kayo_fn_slot_position
  have hne : (rhs_len == 1) = false := by
    simp only [beq_eq_false_iff_ne]
    omega
  simp [Id.run, pure, Bind.bind, hne, h]

theorem slot_position_rightmost (rhs_len : Int) (h : rhs_len > 1) :
    __kayo_fn_slot_position false (rhs_len - 1) rhs_len = 2 := by
  unfold __kayo_fn_slot_position
  have hne1 : (rhs_len == 1) = false := by
    simp only [beq_eq_false_iff_ne]
    omega
  have hne0 : (rhs_len - 1 == 0) = false := by
    simp only [beq_eq_false_iff_ne]
    omega
  simp [Id.run, pure, Bind.bind, hne1, hne0, h]

theorem slot_position_middle (idx rhs_len : Int) (h1 : idx > 0) (h2 : idx < rhs_len - 1) :
    __kayo_fn_slot_position false idx rhs_len = 0 := by
  unfold __kayo_fn_slot_position
  have hne1 : (rhs_len == 1) = false := by
    simp only [beq_eq_false_iff_ne]
    omega
  have hne0 : (idx == 0) = false := by
    simp only [beq_eq_false_iff_ne]
    omega
  have hnelast : (idx == rhs_len - 1) = false := by
    simp only [beq_eq_false_iff_ne]
    omega
  simp [Id.run, pure, Bind.bind, hne1, hne0, hnelast]

theorem slot_position_bounds (is_bracket : Bool) (idx rhs_len : Int) :
    0 ≤ __kayo_fn_slot_position is_bracket idx rhs_len ∧
    __kayo_fn_slot_position is_bracket idx rhs_len ≤ 3 := by
  unfold __kayo_fn_slot_position
  cases is_bracket
  · simp only [Id.run, pure, Bind.bind, Bool.false_eq_true, ↓reduceIte]
    cases (rhs_len == 1) <;> cases (idx == 0) <;> cases decide (rhs_len > 1) <;>
      cases (idx == rhs_len - 1) <;> decide
  · simp only [Id.run, pure, ↓reduceIte]
    decide

theorem flip_assoc_involutive (a : Int) :
    __kayo_fn_flip_assoc (__kayo_fn_flip_assoc a) = a := by
  unfold __kayo_fn_flip_assoc
  by_cases h1 : a = 1
  · subst h1; decide
  · by_cases h2 : a = 2
    · subst h2; decide
    · have hb1 : (a == 1) = false := beq_false_of_ne h1
      have hb2 : (a == 2) = false := beq_false_of_ne h2
      simp [hb1, hb2]

theorem flip_slot_pos_involutive (p : Int) :
    __kayo_fn_flip_slot_pos (__kayo_fn_flip_slot_pos p) = p := by
  unfold __kayo_fn_flip_slot_pos
  by_cases h1 : p = 1
  · subst h1; decide
  · by_cases h2 : p = 2
    · subst h2; decide
    · have hb1 : (p == 1) = false := beq_false_of_ne h1
      have hb2 : (p == 2) = false := beq_false_of_ne h2
      simp [hb1, hb2]

theorem assoc_rejects_self_diff_id (pid assoc pos cid : Int) (hne : pid ≠ cid) :
    __kayo_fn_assoc_rejects_self pid assoc pos cid = false := by
  unfold __kayo_fn_assoc_rejects_self
  have h : (pid != cid) = true := by simp [bne_iff_ne, hne]
  simp [Id.run, pure, h]

theorem assoc_rejects_self_free_slot (pid assoc cid : Int) :
    __kayo_fn_assoc_rejects_self pid assoc 0 cid = false := by
  unfold __kayo_fn_assoc_rejects_self __kayo_fn_flip_assoc __kayo_fn_flip_slot_pos
  simp [Id.run, pure]

theorem assoc_rejects_self_unit_slot (pid assoc cid : Int) :
    __kayo_fn_assoc_rejects_self pid assoc 3 cid = false := by
  unfold __kayo_fn_assoc_rejects_self __kayo_fn_flip_assoc __kayo_fn_flip_slot_pos
  simp [Id.run, pure]

theorem assoc_rejects_self_left (pid pos : Int) :
    __kayo_fn_assoc_rejects_self pid 1 pos pid = (pos == 2) := by
  unfold __kayo_fn_assoc_rejects_self
  simp [Id.run, pure]

theorem assoc_rejects_self_right (pid pos : Int) :
    __kayo_fn_assoc_rejects_self pid 2 pos pid = (pos == 1) := by
  unfold __kayo_fn_assoc_rejects_self __kayo_fn_flip_assoc __kayo_fn_flip_slot_pos
  simp [Id.run, pure]

theorem assoc_rejects_self_nonassoc (pid pos : Int) :
    __kayo_fn_assoc_rejects_self pid 3 pos pid = (pos == 1 || pos == 2) := by
  unfold __kayo_fn_assoc_rejects_self __kayo_fn_flip_assoc __kayo_fn_flip_slot_pos
  cases (pos == 1) <;> simp [Id.run, pure]

theorem assoc_rejects_self_flip_symm (pid assoc pos cid : Int) :
    __kayo_fn_assoc_rejects_self pid (__kayo_fn_flip_assoc assoc) (__kayo_fn_flip_slot_pos pos) cid =
      __kayo_fn_assoc_rejects_self pid assoc pos cid := by
  by_cases hid : pid = cid
  · subst hid
    by_cases ha1 : assoc = 1
    · subst ha1
      rw [show __kayo_fn_flip_assoc 1 = 2 from rfl, assoc_rejects_self_right, assoc_rejects_self_left]
      unfold __kayo_fn_flip_slot_pos
      by_cases hp1 : pos = 1
      · subst hp1; decide
      · by_cases hp2 : pos = 2
        · subst hp2; decide
        · have hb1 : (pos == 1) = false := beq_false_of_ne hp1
          have hb2 : (pos == 2) = false := beq_false_of_ne hp2
          simp [hb1, hb2]
    · by_cases ha2 : assoc = 2
      · subst ha2
        rw [show __kayo_fn_flip_assoc 2 = 1 from rfl, assoc_rejects_self_left, assoc_rejects_self_right]
        unfold __kayo_fn_flip_slot_pos
        by_cases hp1 : pos = 1
        · subst hp1; decide
        · by_cases hp2 : pos = 2
          · subst hp2; decide
          · have hb1 : (pos == 1) = false := beq_false_of_ne hp1
            have hb2 : (pos == 2) = false := beq_false_of_ne hp2
            simp [hb1, hb2]
      · have hfa : __kayo_fn_flip_assoc assoc = assoc := by
          unfold __kayo_fn_flip_assoc
          simp [beq_false_of_ne ha1, beq_false_of_ne ha2]
        rw [hfa]
        by_cases ha3 : assoc = 3
        · subst ha3
          rw [assoc_rejects_self_nonassoc, assoc_rejects_self_nonassoc]
          unfold __kayo_fn_flip_slot_pos
          by_cases hp1 : pos = 1
          · subst hp1; decide
          · by_cases hp2 : pos = 2
            · subst hp2; decide
            · have hb1 : (pos == 1) = false := beq_false_of_ne hp1
              have hb2 : (pos == 2) = false := beq_false_of_ne hp2
              simp [hb1, hb2]
        · unfold __kayo_fn_assoc_rejects_self
          have hfa1 : (__kayo_fn_flip_assoc assoc == 1) = false := by
            rw [hfa]; exact beq_false_of_ne ha1
          simp [Id.run, pure, beq_false_of_ne ha1, hfa1, beq_false_of_ne ha3]
  · rw [assoc_rejects_self_diff_id _ _ _ _ hid, assoc_rejects_self_diff_id _ _ _ _ hid]

theorem is_prod_rejected_free_slot (prio left right : KayoSet (Int × Int))
    (parent_id parent_assoc child_id : Int) :
    __kayo_fn_is_prod_rejected prio left right parent_id parent_assoc 0 child_id = false := rfl

theorem is_prod_rejected_prio (prio left right : KayoSet (Int × Int))
    (parent_id parent_assoc slot_pos child_id : Int)
    (hslot : slot_pos ≠ 0)
    (hprio : KayoSet.contains prio (parent_id, child_id) = true) :
    __kayo_fn_is_prod_rejected prio left right parent_id parent_assoc slot_pos child_id = true := by
  unfold __kayo_fn_is_prod_rejected
  simp [Id.run, pure, beq_false_of_ne hslot, hprio]

theorem is_prod_rejected_left_edge (prio left right : KayoSet (Int × Int))
    (parent_id parent_assoc slot_pos child_id : Int)
    (hslot : slot_pos = 1 ∨ slot_pos = 3)
    (hleft : KayoSet.contains left (parent_id, child_id) = true) :
    __kayo_fn_is_prod_rejected prio left right parent_id parent_assoc slot_pos child_id = true := by
  unfold __kayo_fn_is_prod_rejected
  rcases hslot with rfl | rfl <;>
  cases KayoSet.contains prio (parent_id, child_id) <;>
  simp [Id.run, pure, Bind.bind, hleft]

theorem is_prod_rejected_right_edge (prio left right : KayoSet (Int × Int))
    (parent_id parent_assoc slot_pos child_id : Int)
    (hslot : slot_pos = 2 ∨ slot_pos = 3)
    (hright : KayoSet.contains right (parent_id, child_id) = true) :
    __kayo_fn_is_prod_rejected prio left right parent_id parent_assoc slot_pos child_id = true := by
  unfold __kayo_fn_is_prod_rejected
  rcases hslot with rfl | rfl <;>
  cases KayoSet.contains prio (parent_id, child_id) <;>
  cases KayoSet.contains left (parent_id, child_id) <;>
  simp [Id.run, pure, Bind.bind, hright]

theorem pref_rank_bounds (pref av : Bool) :
    -1 ≤ __kayo_fn_pref_rank pref av ∧ __kayo_fn_pref_rank pref av ≤ 1 := by
  cases pref <;> cases av <;> decide

theorem pref_rank_order :
    __kayo_fn_pref_rank true false > __kayo_fn_pref_rank false false ∧
    __kayo_fn_pref_rank false false > __kayo_fn_pref_rank false true := by
  decide

theorem alt_is_better_irrefl (p c : Int) :
    __kayo_fn_alt_is_better p c p c = false := by
  unfold __kayo_fn_alt_is_better
  simp [Id.run, pure]

theorem alt_is_better_asym (p1 c1 p2 c2 : Int)
    (h : __kayo_fn_alt_is_better p1 c1 p2 c2 = true) :
    __kayo_fn_alt_is_better p2 c2 p1 c1 = false := by
  unfold __kayo_fn_alt_is_better at h ⊢
  simp only [Id.run, pure] at h ⊢
  by_cases hgt : p1 > p2
  · have hlt : ¬ (p2 > p1) := by omega
    have hne : (p2 == p1) = false := beq_false_of_ne (by omega)
    simp [hlt, hne]
  · simp only [decide_eq_true_eq, hgt, ↓reduceIte] at h
    split at h
    · rename_i heq
      have hpeq : p1 = p2 := beq_iff_eq.mp heq
      subst hpeq
      simp only [decide_eq_true_eq] at h
      have hlt : ¬ (p1 > p1) := by omega
      have hnc : ¬ (c2 < c1) := by omega
      simp [hlt, hnc]
    · simp at h

theorem alt_is_better_trans (p1 c1 p2 c2 p3 c3 : Int)
    (h12 : __kayo_fn_alt_is_better p1 c1 p2 c2 = true)
    (h23 : __kayo_fn_alt_is_better p2 c2 p3 c3 = true) :
    __kayo_fn_alt_is_better p1 c1 p3 c3 = true := by
  unfold __kayo_fn_alt_is_better at h12 h23 ⊢
  simp only [Id.run, pure] at h12 h23 ⊢
  by_cases hg12 : p1 > p2
  · by_cases hg23 : p2 > p3
    · have hg13 : p1 > p3 := by omega
      simp [hg13]
    · simp only [decide_eq_true_eq, hg23, ↓reduceIte] at h23
      split at h23
      · rename_i heq23
        have hp23 : p2 = p3 := beq_iff_eq.mp heq23
        subst hp23
        simp [hg12]
      · simp at h23
  · simp only [decide_eq_true_eq, hg12, ↓reduceIte] at h12
    split at h12
    · rename_i heq12
      have hp12 : p1 = p2 := beq_iff_eq.mp heq12
      subst hp12
      simp only [decide_eq_true_eq] at h12
      by_cases hg23 : p1 > p3
      · simp [hg23]
      · simp only [decide_eq_true_eq, hg23, ↓reduceIte] at h23
        split at h23
        · rename_i heq23
          have hp23 : p1 = p3 := beq_iff_eq.mp heq23
          subst hp23
          simp only [decide_eq_true_eq] at h23
          have hc : c1 < c3 := by omega
          simp [hg23, hc]
        · simp at h23
    · simp at h12

theorem capped_add_comm (a b : Int) :
    __kayo_fn_capped_add a b = __kayo_fn_capped_add b a := by
  unfold __kayo_fn_capped_add
  simp only [Id.run, pure, Bind.bind]
  by_cases ha : a ≥ 1000000000 <;> by_cases hb : b ≥ 1000000000
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]
  · have hsum : a + b = b + a := Int.add_comm a b
    simp [ha, hb, hsum]

theorem capped_add_bounds (a b : Int) (ha : a ≥ 0) (hb : b ≥ 0) :
    0 ≤ __kayo_fn_capped_add a b ∧ __kayo_fn_capped_add a b ≤ 1000000000 := by
  unfold __kayo_fn_capped_add
  simp only [Id.run, pure, Bind.bind]
  by_cases h1 : a ≥ 1000000000
  · simp [h1]
  · by_cases h2 : b ≥ 1000000000
    · simp [h1, h2]
    · by_cases h3 : a + b ≥ 1000000000
      · simp [h1, h2, h3]
      · simp only [decide_eq_true_eq, h1, h2, h3, ↓reduceIte]
        omega

theorem capped_mul_zero_left (b : Int) :
    __kayo_fn_capped_mul 0 b = 0 := rfl

theorem capped_mul_zero_right (a : Int) :
    __kayo_fn_capped_mul a 0 = 0 := by
  unfold __kayo_fn_capped_mul
  by_cases h : (a == 0) = true <;> simp [Id.run, pure, Bind.bind, h]

theorem capped_mul_bounds (a b : Int) (ha : a ≥ 0) (hb : b ≥ 0) :
    0 ≤ __kayo_fn_capped_mul a b ∧ __kayo_fn_capped_mul a b ≤ 1000000000 := by
  unfold __kayo_fn_capped_mul
  simp only [Id.run, pure, Bind.bind]
  by_cases hz : (a == 0) = true ∨ (b == 0) = true
  · rcases hz with hza | hzb
    · simp [hza]
    · by_cases hza : (a == 0) = true <;> simp [hza, hzb]
  · have hza : (a == 0) = false := by
      cases h : (a == 0)
      · rfl
      · exact False.elim (hz (Or.inl h))
    have hzb : (b == 0) = false := by
      cases h : (b == 0)
      · rfl
      · exact False.elim (hz (Or.inr h))
    simp only [hza, hzb, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : a ≥ 1000000000
    · simp [h1]
    · by_cases h2 : b ≥ 1000000000
      · simp [h1, h2]
      · by_cases h3 : a * b ≥ 1000000000
        · simp [h1, h2, h3]
        · simp only [decide_eq_true_eq, h1, h2, h3, ↓reduceIte]
          exact ⟨Int.mul_nonneg ha hb, by omega⟩

private theorem unwind_prefix_succ (k : Nat) (nodes : List ForestNode) (node_id rem : Int) :
    __kayo_fn_unwind_prefix_fuel (k + 1) nodes node_id rem =
      KayoProg.run (__kayo_body_unwind_prefix nodes node_id rem) (runFuel kayo_unwind_prefix_step k) := by
  have hraw : runFuel kayo_unwind_prefix_step (k + 1) (.call_unwind_prefix nodes node_id rem) =
      tagOutcome kayo_unwind_prefixOut.ret_unwind_prefix
        (KayoProg.run (__kayo_body_unwind_prefix nodes node_id rem) (runFuel kayo_unwind_prefix_step k)) :=
    KayoProg.run_map_ret (__kayo_body_unwind_prefix nodes node_id rem) (runFuel kayo_unwind_prefix_step k) kayo_unwind_prefixOut.ret_unwind_prefix
  unfold __kayo_fn_unwind_prefix_fuel
  rw [hraw]
  cases KayoProg.run (__kayo_body_unwind_prefix nodes node_id rem) (runFuel kayo_unwind_prefix_step k) <;> rfl

theorem unwind_prefix_le_zero (k : Nat) (nodes : List ForestNode) (node_id rem : Int)
    (h : rem ≤ 0) :
    __kayo_fn_unwind_prefix_fuel (k + 1) nodes node_id rem = .ok [[]] := by
  rw [unwind_prefix_succ]
  unfold __kayo_body_unwind_prefix
  simp [h, KayoProg.run_pure]

theorem unwind_prefix_one (k : Nat) (nodes : List ForestNode) (node_id : Int) :
    __kayo_fn_unwind_prefix_fuel (k + 1) nodes node_id 1 = .ok [[node_id]] := by
  rw [unwind_prefix_succ]
  unfold __kayo_body_unwind_prefix
  simp [KayoProg.run_pure]

theorem unpack_packed_eps (nodes : List ForestNode) (pk : Packed) :
    __kayo_fn_unpack_packed nodes 0 pk = .ok [[]] := rfl

theorem unpack_packed_unit_some (nodes : List ForestNode) (pk : Packed) (r : Int)
    (hr : pk.right = some r) :
    __kayo_fn_unpack_packed nodes 1 pk = .ok [[r]] := by
  unfold __kayo_fn_unpack_packed
  simp [hr, KayoProg.run_pure]

theorem unpack_packed_unit_none (nodes : List ForestNode) (pk : Packed)
    (hr : pk.right = none) :
    __kayo_fn_unpack_packed nodes 1 pk = .ok [] := by
  unfold __kayo_fn_unpack_packed
  simp [hr, KayoProg.run_pure]

theorem select_best_alts_nil :
    __kayo_fn_select_best_alts [] = .ok (0, (none, 0)) := rfl

private theorem eval_node_succ (k : Nat) (ctx : DisambigCtx)
    (node_id parent_id parent_assoc slot_pos : Int)
    (visiting : KayoSet Int) (memo : KayoMap (Int × (Int × Int)) NodeEval) :
    __kayo_fn_eval_node_fuel (k + 1) ctx node_id parent_id parent_assoc slot_pos visiting memo =
      KayoProg.run (__kayo_body_eval_node ctx node_id parent_id parent_assoc slot_pos visiting memo) (runFuel kayo_eval_child_lists_step k) := by
  have hraw : runFuel kayo_eval_child_lists_step (k + 1) (.call_eval_node ctx node_id parent_id parent_assoc slot_pos visiting memo) =
      tagOutcome kayo_eval_child_listsOut.ret_eval_node
        (KayoProg.run (__kayo_body_eval_node ctx node_id parent_id parent_assoc slot_pos visiting memo) (runFuel kayo_eval_child_lists_step k)) :=
    KayoProg.run_map_ret (__kayo_body_eval_node ctx node_id parent_id parent_assoc slot_pos visiting memo) (runFuel kayo_eval_child_lists_step k) kayo_eval_child_listsOut.ret_eval_node
  unfold __kayo_fn_eval_node_fuel
  rw [hraw]
  cases KayoProg.run (__kayo_body_eval_node ctx node_id parent_id parent_assoc slot_pos visiting memo) (runFuel kayo_eval_child_lists_step k) <;> rfl

theorem eval_node_cycle_blocked (k : Nat) (ctx : DisambigCtx)
    (node_id parent_id parent_assoc slot_pos : Int)
    (visiting : KayoSet Int) (memo : KayoMap (Int × (Int × Int)) NodeEval)
    (hvis : KayoSet.contains visiting node_id = true) :
    __kayo_fn_eval_node_fuel (k + 1) ctx node_id parent_id parent_assoc slot_pos visiting memo =
      .ok ({ count := 0, tree := none, best_cost := 0, blocked := [node_id] }, memo) := by
  rw [eval_node_succ]
  unfold __kayo_body_eval_node
  simp [hvis, KayoProg.run_pure]

theorem eval_node_memo_hit (k : Nat) (ctx : DisambigCtx)
    (node_id parent_id parent_assoc slot_pos : Int)
    (visiting : KayoSet Int) (memo : KayoMap (Int × (Int × Int)) NodeEval)
    (ev : NodeEval)
    (hvis : KayoSet.contains visiting node_id = false)
    (hmemo : KayoMap.get memo (if slot_pos == 0 then (node_id, (0, 0)) else (node_id, (parent_id, slot_pos))) = some ev) :
    __kayo_fn_eval_node_fuel (k + 1) ctx node_id parent_id parent_assoc slot_pos visiting memo =
      .ok (ev, memo) := by
  rw [eval_node_succ]
  unfold __kayo_body_eval_node
  cases h0 : (slot_pos == 0)
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hmemo
    simp [hvis, hmemo, KayoProg.run_pure]
  · simp only [h0, ↓reduceIte] at hmemo
    simp [hvis, hmemo, KayoProg.run_pure]

theorem earley_disambiguate_no_root (g : Grammar) (forest : ParseForest)
    (hroot : forest.root = none) :
    __kayo_fn_earley_disambiguate g forest = .ok (.NoParse forest.farthest_col) := by
  unfold __kayo_fn_earley_disambiguate
  simp [hroot, KayoProg.run_pure]

end EarleyProofs
