import KayoLangProofs.MatchExhaustiveness

open KayoSpec
namespace KayoLangProofs.Bridge

abbrev Alts := List (MPat × List String × Bool)
abbrev Combos := List (List MPat × List String × Bool)
abbrev NIn := kayo_normalize_patIn
abbrev NOut := kayo_normalize_patOut
abbrev normRun := runFuel kayo_normalize_pat_step

inductive Paired {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Paired R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → Paired R as bs → Paired R (a :: as) (b :: bs)

def Has (a : Alts) (p : MPat) := ∃ info, (p, info) ∈ a

def Origin (i : NIn) (tag : Alts → NOut) (p : MPat) :=
  ∃ n a, normRun n i = .ok (tag a) ∧ Has a p

def FromPat (p : KPat) := Origin (.call_normalize_pat p) .ret_normalize_pat

def Hit (p : KPat) (v : Value) := ∃ m, FromPat p m ∧ Matches [m] [v]

def TupleHit (ps : List KPat) (v : Value) :=
  ∃ m, Origin (.call_tuple_malts ps) .ret_tuple_malts m ∧ Matches [m] [v]

def ListHit (es : List KListPatElem) (v : Value) :=
  ∃ m, Origin (.call_list_malts es) .ret_list_malts m ∧ Matches [m] [v]

theorem split_matches {ps qs : List MPat} {xs ys : List Value}
    (len : ps.length = xs.length) (hit : Matches (ps ++ qs) (xs ++ ys)) :
    Matches ps xs ∧ Matches qs ys := by
  generalize h : ps ++ qs = pats at hit
  generalize g : xs ++ ys = vals at hit
  induction hit generalizing ps xs with
  | nil => simp_all [List.append_eq_nil_iff, Matches.nil]
  | wild _ ih =>
    cases ps <;> cases xs <;> simp_all only [List.length_cons, List.length_nil, Nat.succ.injEq,
      List.cons_append, List.nil_append, List.cons.injEq, Nat.succ_ne_zero, eq_comm (a := 0)]
    · exact ⟨.nil, .wild ‹_›⟩
    obtain ⟨a, b⟩ := ih len h.2 g.2
    exact ⟨.wild a, b⟩
  | ctor ar sub ih =>
    cases ps <;> cases xs <;> simp_all only [List.length_cons, List.length_nil, Nat.succ.injEq,
      List.cons_append, List.nil_append, List.cons.injEq, Nat.succ_ne_zero, eq_comm (a := 0)]
    · exact ⟨.nil, .ctor ar sub⟩
    rcases h with ⟨rfl, rfl⟩
    rcases g with ⟨rfl, rfl⟩
    obtain ⟨a, b⟩ := ih (by simp [ar, len]) (List.append_assoc ..) (List.append_assoc ..)
    exact ⟨.ctor ar a, b⟩
  | record comp fields ar sub ih =>
    cases ps <;> cases xs <;> simp_all only [List.length_cons, List.length_nil, Nat.succ.injEq,
      List.cons_append, List.nil_append, List.cons.injEq, Nat.succ_ne_zero, eq_comm (a := 0)]
    · exact ⟨.nil, .record comp fields ar sub⟩
    rcases h with ⟨rfl, rfl⟩
    rcases g with ⟨rfl, rfl⟩
    obtain ⟨a, b⟩ := ih (by simp [ar, len]) (List.append_assoc ..) (List.append_assoc ..)
    exact ⟨.record comp fields ar a, b⟩

theorem split_head {p : MPat} {v : Value} {ps vs} (h : Matches (p :: ps) (v :: vs)) :
    Matches [p] [v] ∧ Matches ps vs :=
  split_matches (ps := [p]) (xs := [v]) rfl h

theorem ctor_payload {c d : String} {ps vs}
    (h : Matches [.Ctor c ps] [.node d [] vs]) : c = d ∧ Matches ps vs := by
  cases h with
  | ctor _ m => exact ⟨rfl, by simpa using m⟩

def prepend (h : MPat × List String × Bool) (t : List MPat × List String × Bool) :=
  (h.1 :: t.1, h.2.1 ++ t.2.1, if h.2.2 then true else t.2.2)

theorem prefix_one (h) (ts : Combos) :
    __kayo_fn_malts_prefix_one h ts = .ok (ts.map (prepend h)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [__kayo_fn_malts_prefix_one, ih]
    obtain ⟨_, _, b⟩ := h; cases b <;> rfl

theorem prefix_each (hs : Alts) (ts : Combos) :
    __kayo_fn_malts_prefix_each hs ts = .ok (hs.flatMap fun h => ts.map (prepend h)) := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    rw [__kayo_fn_malts_prefix_each, prefix_one, ih]
    rfl

theorem product_pick {parts : List Alts} {cs : Combos} {ps info}
    (eq : __kayo_fn_malts_product parts = .ok cs) (mem : (ps, info) ∈ cs) :
    Paired Has parts ps := by
  induction parts generalizing cs ps info with
  | nil => cases eq; simp at mem; obtain ⟨rfl, _⟩ := mem; exact .nil
  | cons h hs ih =>
    rw [__kayo_fn_malts_product] at eq
    cases t : __kayo_fn_malts_product hs with
    | refused => rw [t] at eq; contradiction
    | ok ts =>
      rw [t] at eq
      change __kayo_fn_malts_prefix_each h ts = _ at eq
      rw [prefix_each] at eq
      cases eq
      obtain ⟨⟨p, i⟩, hp, m⟩ := List.mem_flatMap.mp mem
      obtain ⟨⟨qs, j⟩, hq, e⟩ := List.mem_map.mp m
      cases e
      exact .cons ⟨i, hp⟩ (ih t hq)

theorem ctor_pick {name parts a m} (eq : __kayo_fn_ctor_malts name parts = .ok a)
    (mem : Has a m) : ∃ ps, m = .Ctor name ps ∧ Paired Has parts ps := by
  have wrap (cs : Combos) : __kayo_fn_ctor_malts_wrap name cs =
      .ok (cs.map fun t => (MPat.Ctor name t.1, t.2)) := by
    induction cs with
    | nil => rfl
    | cons _ _ ih => rw [__kayo_fn_ctor_malts_wrap, ih]; rfl
  unfold __kayo_fn_ctor_malts at eq
  cases t : __kayo_fn_malts_product parts with
  | refused => rw [t] at eq; contradiction
  | ok ts =>
    rw [t] at eq
    change __kayo_fn_ctor_malts_wrap name ts = _ at eq
    rw [wrap] at eq
    cases eq
    obtain ⟨i, hi⟩ := mem
    obtain ⟨⟨ps, j⟩, hp, e⟩ := List.mem_map.mp hi
    cases e
    exact ⟨ps, rfl, product_pick t hp⟩

theorem binary_pick {c d a b alts m x y}
    (eq : __kayo_fn_ctor_malts c [a, b] = .ok alts) (mem : Has alts m)
    (h : Matches [m] [.node d [] [x, y]]) :
    c = d ∧ (∃ p, Has a p ∧ Matches [p] [x]) ∧ (∃ q, Has b q ∧ Matches [q] [y]) := by
  obtain ⟨ps, rfl, pick⟩ := ctor_pick eq mem
  cases pick with
  | cons first tail =>
    cases tail with
    | cons second rest =>
      cases rest
      obtain ⟨e, h₁, h₂⟩ := And.imp_right split_head (ctor_payload h)
      exact ⟨e, ⟨_, first, h₁⟩, ⟨_, second, h₂⟩⟩

macro "norm_step " h:ident : tactic => `(tactic|
  (unfold normRun at $h:ident
   rw [runFuel] at $h:ident
   simp only [kayo_normalize_pat_step_eq, kayo_tuple_malts_step_eq, kayo_pats_malts_step_eq,
     kayo_list_malts_step_eq, kayo_entry_pat_malts_step_eq, kayo_rec_malts_step_eq,
     __kayo_body_normalize_pat,
     __kayo_body_tuple_malts, __kayo_body_pats_malts, __kayo_body_list_malts,
     __kayo_body_entry_pat_malts, __kayo_body_rec_malts, KayoProg.run, KayoProg.eval_bind,
     KayoProg.eval_request, KayoProg.eval_lift, KayoProg.eval_kLift, KayoProg.eval,
     Bind.bind, pure, List.cons_append, List.nil_append] at $h:ident))

macro "extract_call " k:ident h:ident " via " e:ident " : " s:term : tactic => `(tactic|
  (cases $e:ident : runFuel kayo_normalize_pat_step $k $s
   case' ok ans _ => cases ans
   all_goals rw [($e)] at $h:ident <;> try contradiction
   all_goals simp only [KayoProg.eval_bind, KayoProg.eval_request, KayoProg.eval_lift,
     KayoProg.eval_kLift, KayoProg.eval, pure, List.cons_append, List.nil_append] at $h:ident))

macro "extract_res " h:ident " via " e:ident " : " s:term : tactic => `(tactic|
  (cases $e:ident : $s <;> rw [($e)] at $h:ident <;> try contradiction
   simp only [KayoProg.eval_bind, KayoProg.eval_lift, KayoProg.eval_kLift, KayoProg.eval,
     pure] at $h:ident))

theorem or_hit {l r v} (h : Hit (.Or l r) v) : Hit l v ∨ Hit r v := by
  obtain ⟨m, ⟨_ | k, a, eq, i, mem⟩, hit⟩ := h
  · contradiction
  norm_step eq
  extract_call k eq via hl : (.call_normalize_pat l)
  extract_call k eq via hr : (.call_normalize_pat r)
  cases eq
  rcases List.mem_append.mp mem with h | h
  · exact .inl ⟨m, ⟨k, _, hl, i, h⟩, hit⟩
  · exact .inr ⟨m, ⟨k, _, hr, i, h⟩, hit⟩

theorem at_hit {x p v} (h : Hit (.At x p) v) : Hit p v := by
  have add (a : Alts) : __kayo_fn_add_binder a x =
      .ok (a.map fun t => (t.1, x :: t.2.1, t.2.2)) := by
    induction a with
    | nil => rfl
    | cons _ _ ih => rw [__kayo_fn_add_binder, ih]; rfl
  obtain ⟨m, ⟨_ | k, a, eq, i, mem⟩, hit⟩ := h
  · contradiction
  norm_step eq
  extract_call k eq via hp : (.call_normalize_pat p)
  rw [add] at eq
  cases eq
  obtain ⟨⟨q, j⟩, hj, e⟩ := List.mem_map.mp mem
  cases e
  exact ⟨q, ⟨k, _, hp, j, hj⟩, hit⟩

theorem tuple_hit {p rest v} (h : Hit (.Tuple p rest) v) :
    TupleHit (p :: __kayo_fn_pat_list_vec rest) v := by
  obtain ⟨m, ⟨_ | k, a, eq, mem⟩, hit⟩ := h
  · contradiction
  norm_step eq
  extract_call k eq via hp : (.call_tuple_malts (p :: __kayo_fn_pat_list_vec rest))
  cases eq
  exact ⟨m, ⟨k, _, hp, mem⟩, hit⟩

theorem singleton_hit {p v} (h : TupleHit [p] v) : Hit p v := by
  obtain ⟨m, ⟨_ | k, a, eq, mem⟩, hit⟩ := h
  · contradiction
  norm_step eq
  extract_call k eq via hp : (.call_normalize_pat p)
  cases eq
  exact ⟨m, ⟨k, _, hp, mem⟩, hit⟩

theorem pair_hit {p q ps x y} (h : TupleHit (p :: q :: ps) (.node "(,)" [] [x, y])) :
    Hit p x ∧ TupleHit (q :: ps) y := by
  obtain ⟨m, ⟨_ | k, a, eq, mem⟩, hit⟩ := h
  · contradiction
  norm_step eq
  extract_call k eq via hp : (.call_normalize_pat p)
  extract_call k eq via hq : (.call_tuple_malts (q :: ps))
  extract_res eq via hc : (__kayo_fn_ctor_malts ..)
  cases eq
  obtain ⟨_, ⟨_, hm, hx⟩, ⟨_, hn, hy⟩⟩ := binary_pick hc mem hit
  exact ⟨⟨_, ⟨k, _, hp, hm⟩, hx⟩, ⟨_, ⟨k, _, hq, hn⟩, hy⟩⟩

theorem list_hit {es v} (h : Hit (.List es) v) :
    ListHit (__kayo_fn_list_pat_elem_list_vec es) v := by
  obtain ⟨m, ⟨_ | k, a, eq, mem⟩, hit⟩ := h
  · contradiction
  norm_step eq
  extract_call k eq via hp : (.call_list_malts (__kayo_fn_list_pat_elem_list_vec es))
  cases eq
  exact ⟨m, ⟨k, _, hp, mem⟩, hit⟩

theorem cons_hit {p es c vs} (h : ListHit (.Elem p :: es) (.node c [] vs)) :
    c = "::" ∧ ∃ x y, vs = [x, y] ∧ Hit p x ∧ ListHit es y := by
  obtain ⟨m, ⟨_ | k, a, eq, mem⟩, hit⟩ := h
  · contradiction
  norm_step eq
  extract_call k eq via hp : (.call_normalize_pat p)
  extract_call k eq via hq : (.call_list_malts es)
  extract_res eq via hc : (__kayo_fn_ctor_malts ..)
  cases eq
  obtain ⟨ps, rfl, pick⟩ := ctor_pick hc mem
  cases pick with
  | cons first tail =>
    cases tail with
    | cons second rest =>
      cases rest
      cases hit with
      | ctor ar sub =>
        match vs with
        | x :: y :: [] =>
          simp only [List.append_nil] at sub
          obtain ⟨hx, hy⟩ := split_head sub
          exact ⟨rfl, x, y, rfl, ⟨_, ⟨k, _, hp, first⟩, hx⟩, ⟨_, ⟨k, _, hq, second⟩, hy⟩⟩
        | [] | [_] | _ :: _ :: _ :: _ => simp at ar

theorem args_origin {ps parts ms k}
    (eq : normRun k (.call_pats_malts ps) = .ok (.ret_pats_malts parts))
    (pick : Paired Has parts ms) : Paired FromPat ps ms := by
  induction ps generalizing k parts ms with
  | nil => cases k <;> cases eq; cases pick; exact .nil
  | cons p ps ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      norm_step eq
      extract_call k eq via hp : (.call_normalize_pat p)
      extract_call k eq via hq : (.call_pats_malts ps)
      cases eq
      cases pick with
      | cons a b => exact .cons ⟨k, _, hp, a⟩ (ih hq b)

theorem args_hit {ps ms vs} (orig : Paired FromPat ps ms) (hit : Matches ms vs) :
    Paired Hit ps vs := by
  induction orig generalizing vs with
  | nil => cases hit; exact .nil
  | cons a b ih =>
    cases vs with
    | nil => cases hit
    | cons v vs =>
      obtain ⟨hx, hy⟩ := split_head hit
      exact .cons ⟨_, a, hx⟩ (ih hy)

theorem ctor_hit {en vn ps c vs} (h : Hit (.CtorTuple en vn ps) (.node c [] vs)) :
    en ++ "::" ++ vn = c ∧ Paired Hit (__kayo_fn_pat_list_vec ps) vs := by
  obtain ⟨m, ⟨_ | k, a, eq, mem⟩, hit⟩ := h
  · contradiction
  norm_step eq
  extract_call k eq via hp : (.call_pats_malts (__kayo_fn_pat_list_vec ps))
  extract_res eq via hc : (__kayo_fn_ctor_malts ..)
  cases eq
  obtain ⟨ms, rfl, pick⟩ := ctor_pick hc mem
  obtain ⟨e, sub⟩ := ctor_payload hit
  exact ⟨e, args_hit (args_origin hp pick) sub⟩

theorem unit_hit {en vn c vs} (h : Hit (.CtorUnit en vn) (.node c [] vs)) :
    en ++ "::" ++ vn = c ∧ vs = [] := by
  obtain ⟨m, ⟨_ | k, a, eq, i, mem⟩, hit⟩ := h
  · contradiction
  cases eq
  obtain ⟨rfl, _⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
  cases hit with
  | ctor ar _ => exact ⟨rfl, List.length_eq_zero_iff.mp ar.symm⟩

end KayoLangProofs.Bridge
