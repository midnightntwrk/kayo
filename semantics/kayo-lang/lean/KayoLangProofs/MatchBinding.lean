import KayoLangProofs.MatchFields
import KayoLangProofs.Patterns
import Std.Data.String.ToInt

open KayoSpec
namespace KayoLangProofs.Bridge

abbrev Names := List String
abbrev MIn := kayo_match_patIn
abbrev MOut := kayo_match_patOut

structure Job where
  input : Bindings → MIn
  output : Option Bindings → MOut
  demand : Prop

def pat (p : KPat) (v : KVal) (x : Value) : Job :=
  ⟨.call_match_pat p v, .ret_match_pat, Hit p x⟩

def tuple (ps : List KPat) (v : KVal) (x : Value) : Job :=
  ⟨.call_match_tuple_pat ps v, .ret_match_tuple_pat, TupleHit ps x⟩

def elems (es : List KListPatElem) (vs : List KVal) (x : Value) : Job :=
  ⟨.call_match_list_pat_elems es vs, .ret_match_list_pat_elems, ListHit es x⟩

def args (ps : List KPat) (vs : List KVal) (xs : List Value) : Job :=
  ⟨.call_match_pat_list ps vs, .ret_match_pat_list, Paired Hit ps xs⟩

def fields (fs : List KFieldPat) (vals : Bindings) (layout : List (String × Value)) : Job :=
  ⟨.call_match_field_pats fs vals, .ret_match_field_pats, FieldHits fs layout⟩

def Returns (k : Nat) (j : Job) (e : Bindings) (o : Option Bindings) :=
  runFuel kayo_match_pat_step k (j.input e) = .ok (j.output o)

def Fresh (e : Bindings) (xs : Names) := ∀ x ∈ xs, e.get x = none

def Preserves (xs : Names) (e out : Bindings) :=
  ∀ x, x ∉ xs → e.get x = none → out.get x = none

def Safe (k : Nat) (xs : Names) (j : Job) :=
  ∀ e, Fresh e xs →
    (Returns k j e none ∧ ¬j.demand) ∨
    ∃ out, Returns k j e (some out) ∧ Preserves xs e out

variable {k : Nat} {a b j : Job} {xs ys : Names}

theorem Safe.pass (h : ∀ e, Returns k j e (some e)) : Safe k [] j :=
  fun e _ => .inr ⟨e, h e, fun _ _ g => g⟩

theorem Safe.miss (no : ¬j.demand) (r : ∀ e, Returns k j e none) : Safe k xs j :=
  fun e _ => .inl ⟨r e, no⟩

theorem Safe.wrap (ih : Safe k xs a) (d : j.demand → a.demand)
    (r : ∀ e o, Returns k a e o → Returns (k + 1) j e o) : Safe (k + 1) xs j := by
  intro e f
  rcases ih e f with ⟨h, no⟩ | ⟨y, h, g⟩
  · exact .inl ⟨r _ _ h, mt d no⟩
  exact .inr ⟨y, r _ _ h, g⟩

theorem Safe.seq (l : Safe k xs a) (r : Safe k ys b)
    (disj : ∀ x ∈ ys, x ∉ xs) (d : j.demand → a.demand ∧ b.demand)
    (stop : ∀ e, Returns k a e none → Returns (k + 1) j e none)
    (step : ∀ e y o, Returns k a e (some y) → Returns k b y o → Returns (k + 1) j e o) :
    Safe (k + 1) (xs ++ ys) j := by
  intro e f
  rcases l e (fun x h => f x (List.mem_append_left _ h)) with ⟨h, no⟩ | ⟨y, h, g⟩
  · exact .inl ⟨stop e h, fun t => no (d t).1⟩
  rcases r y (fun x m => g x (disj x m) (f x (List.mem_append_right _ m))) with
    ⟨hr, no⟩ | ⟨z, hr, g'⟩
  · exact .inl ⟨step e y _ h hr, fun t => no (d t).2⟩
  refine .inr ⟨z, step e y _ h hr, ?_⟩
  intro x m fresh
  simp only [List.mem_append, not_or] at m
  exact g' x m.2 (g x m.1 fresh)

theorem fresh_insert (e : Bindings) (x : String) (v : KVal) (f : e.get x = none) :
    Preserves [x] e (e.insert x v) := by
  have absent (m : Bindings) (n : String) : m.get n = none ↔ n ∉ keys m.entries := by
    unfold KayoMap.get
    cases h : m.entries.find? (fun p => p.1 == n) with
    | none =>
      simp only [keys, List.mem_map]
      exact iff_of_true trivial (fun ⟨a, ha, eq⟩ => List.find?_eq_none.mp h a ha (beq_iff_eq.mpr eq))
    | some a =>
      simp only [keys, List.mem_map]
      have mem := List.mem_of_find?_eq_some h
      have eq : a.1 = n := by simpa using List.find?_some h
      exact iff_of_false (by simp) (fun no => no ⟨a, mem, eq⟩)
  intro n ne hn
  rw [absent, keys, ((insert_perm e x v ((absent ..).mp f)).map Prod.fst).mem_iff]
  exact fun h => (List.mem_cons.mp h).elim (fun eq => ne (by simp [eq])) ((absent ..).mp hn)

theorem matched_ctor (m en vn : String) (vs : List KVal) :
    __kayo_fn_matched_state m (.Ctor en vn vs) = .ok (.Ctor en vn vs) := rfl

theorem matched_some (m : String) (v : KVal) :
    __kayo_fn_matched_state m (.SomeVal v) = .ok (.SomeVal v) := rfl

theorem matched_ok (m : String) (v : KVal) :
    __kayo_fn_matched_state m (.OkVal v) = .ok (.OkVal v) := rfl

theorem matched_err (m : String) (v : KVal) :
    __kayo_fn_matched_state m (.ErrVal v) = .ok (.ErrVal v) := rfl

macro "match_step" : tactic => `(tactic|
  (simp only [Returns, pat, tuple, elems, args, fields] at *
   first
     | rw [match_pat_raw_succ]
     | rw [match_tuple_pat_raw_succ]
     | rw [match_pat_list_raw_succ]
     | rw [match_list_pat_elems_raw_succ]
     | rw [match_field_pats_raw_succ]
   simp only [tagOutcome, __kayo_body_match_pat,
     __kayo_body_match_tuple_pat, __kayo_body_match_pat_list, __kayo_body_match_list_pat_elems,
     __kayo_body_match_field_pats, KayoProg.run, KayoProg.eval_finish, KayoProg.eval_bind,
     KayoProg.eval_opt, KayoProg.eval_request, KayoProg.eval_lift, KayoProg.eval_kLift,
     KayoProg.eval, Bind.bind, pure, List.cons_append,
     List.nil_append, beq_self_eq_true, ↓reduceIte, matched_ctor, matched_some, matched_ok,
     matched_err, *]
   try rfl))

theorem var_safe (x v t) : Safe (k + 1) [x] (pat (.Var x) v t) := by
  intro e f
  have h := f x (.head _)
  exact .inr ⟨_, by match_step, fresh_insert e x v h⟩

theorem at_safe {p v t x} (ih : Safe k xs (pat p v t)) (ne : x ∉ xs) :
    Safe (k + 1) (x :: xs) (pat (.At x p) v t) := by
  intro e f
  have h := f x (.head _)
  have g := fresh_insert e x v h
  have fr : Fresh (e.insert x v) xs := by
    intro y m
    exact g y (by simp; exact fun eq => ne (eq ▸ m)) (f y (.tail _ m))
  rcases ih _ fr with ⟨r, no⟩ | ⟨out, r, g'⟩
  · exact .inl ⟨by match_step, fun d => no (at_hit d)⟩
  refine .inr ⟨out, by match_step, ?_⟩
  intro n m hn
  simp only [List.mem_cons, not_or] at m
  exact g' n m.2 (g n (by simpa using m.1) hn)

theorem or_safe {p q v t} (l : Safe k xs (pat p v t)) (r : Safe k ys (pat q v t))
    (same : xs.Perm ys) : Safe (k + 1) xs (pat (.Or p q) v t) := by
  intro e f
  rcases l e f with ⟨h, no⟩ | ⟨y, h, g⟩
  · rcases r e (fun n m => f n (same.mem_iff.mpr m)) with ⟨hr, no'⟩ | ⟨z, hr, g'⟩
    · exact .inl ⟨by match_step, fun d => (or_hit d).elim no no'⟩
    exact .inr ⟨z, by match_step, fun n m => g' n (mt same.mem_iff.mpr m)⟩
  exact .inr ⟨y, by match_step, g⟩

theorem int_safe (n m : Int) (w : KWidth) :
    Safe (k + 1) [] (pat (.IntLit n) (.Int w m) (.node ("#lit:i:" ++ toString m) [] [])) := by
  have conv : __kayo_fn_val_to_int (.Int w m) = some m := rfl
  by_cases e : m = n
  · subst n; apply Safe.pass; intro env; match_step
  apply Safe.miss
  · rintro ⟨p, ⟨_ | j, a, eq, i, mem⟩, hit⟩
    · contradiction
    cases eq
    obtain ⟨rfl, _⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    have tags : "#lit:i:" ++ n.repr = "#lit:i:" ++ m.repr := (ctor_payload hit).1
    have same := congrArg String.toInt? ((String.append_right_inj _).mp tags)
    rw [Int.toInt?_repr, Int.toInt?_repr] at same
    exact e (Option.some.inj same.symm)
  · have ne := beq_eq_false_iff_ne.mpr e
    intro env; match_step

theorem str_safe (s t : String) :
    Safe (k + 1) [] (pat (.StrLit s) (.Str (kayoStrUnescapeLit t)) (.node ("#lit:s:" ++ t) [] [])) := by
  by_cases e : kayoStrUnescapeLit t = kayoStrUnescapeLit s
  · apply Safe.pass; intro env; match_step
  apply Safe.miss
  · rintro ⟨p, ⟨_ | j, a, eq, i, mem⟩, hit⟩
    · contradiction
    cases eq
    obtain ⟨rfl, _⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    have tags : "#lit:s:" ++ s = "#lit:s:" ++ t := (ctor_payload hit).1
    exact e (congrArg _ ((String.append_right_inj _).mp tags).symm)
  · have ne := beq_eq_false_iff_ne.mpr e
    intro env; match_step

theorem ctor_args_safe {en vn ps vs ts}
    (ih : Safe k xs (args (__kayo_fn_pat_list_vec ps) vs ts)) :
    Safe (k + 1) xs (pat (.CtorTuple en vn ps) (.Ctor en vn vs) (.node (en ++ "::" ++ vn) [] ts)) := by
  apply ih.wrap (fun d => (ctor_hit d).2)
  intro e o h
  match_step

theorem ctor_other_safe {en vn other ps vs ts} (ne : vn ≠ other) :
    Safe (k + 1) xs (pat (.CtorTuple en vn ps) (.Ctor en other vs) (.node (en ++ "::" ++ other) [] ts)) := by
  apply Safe.miss
  · exact fun d => ne ((String.append_right_inj _).mp (ctor_hit d).1)
  · have diff := beq_eq_false_iff_ne.mpr ne
    intro e; match_step

theorem ctor_unit_safe {en vn other vs ts} (len : List.length vs = List.length ts) :
    Safe (k + 1) [] (pat (.CtorUnit en vn) (.Ctor en other vs) (.node (en ++ "::" ++ other) [] ts)) := by
  by_cases e : vn = other
  · subst other
    by_cases z : UInt64.ofNat vs.length = 0
    · clear len; apply Safe.pass; intro env; match_step
    apply Safe.miss
    · intro d
      have zero := (unit_hit d).2
      rw [zero] at len
      exact z (by rw [len]; rfl)
    · clear len; have diff := beq_eq_false_iff_ne.mpr z
      intro env; match_step
  apply Safe.miss
  · exact fun d => e ((String.append_right_inj _).mp (unit_hit d).1)
  · have diff := beq_eq_false_iff_ne.mpr e
    intro env; match_step

end KayoLangProofs.Bridge
