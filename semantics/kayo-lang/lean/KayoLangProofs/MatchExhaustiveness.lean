import Spec.Check

open KayoSpec
namespace KayoLangProofs

abbrev Matrix := List (List MPat × Bool)

theorem wild_always_useful_on_empty (env : CheckEnv) :
    __kayo_fn_match_useful [] [.Wild] env = .ok true := by
  rfl

def opEnv : CheckEnv :=
  { __kayo_fn_empty_check_env with enums := KayoMap.empty.insert "Op" ["Push", "Pop"] }

def arm (p : KPat) : KMatchArm := .Arm p none .Unit

local instance : DecidableEq (Except String Unit) := fun x y => by
  cases x with
  | ok u => cases y with
    | ok v => exact isTrue rfl
    | error => exact isFalse (by intro h; cases h)
  | error a => cases y with
    | ok => exact isFalse (by intro h; cases h)
    | error b => exact if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => h (Except.error.inj e))

set_option maxRecDepth 8192 in
theorem ctor_payload_refines_variant :
    __kayo_fn_specialize_rows [([.Ctor "Op::Push" [.Ctor "#lit:i:0" []]], false),
      ([.Ctor "Op::Pop" []], false)] "Op::Push" 1 [] = .ok [([.Ctor "#lit:i:0" []], false)] ∧
    __kayo_fn_match_useful [([.Ctor "Op::Push" [.Ctor "#lit:i:0" []]], false)]
      [.Ctor "Op::Push" [.Wild]] opEnv = .ok true ∧
    __kayo_fn_check_match_exhaustiveness
      [arm (.CtorTuple "Op" "Push" (.Single (.IntLit 0))), arm (.CtorUnit "Op" "Pop")]
      opEnv = .ok (.error "non-exhaustive-match") := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide +kernel

def somePair (b : KPat) := arm (.Tuple (.CtorTuple "Option" "Some" (.Single (.Var "x"))) (.Single b))
def nonePair := arm (.Tuple (.CtorUnit "Option" "None") (.Single .Wild))

set_option maxRecDepth 8192 in
theorem tuple_matrix_completeness :
    __kayo_fn_check_match_exhaustiveness [somePair .BoolTrue, nonePair] __kayo_fn_empty_check_env =
      .ok (.error "non-exhaustive-match") ∧
    __kayo_fn_check_match_exhaustiveness [somePair .BoolTrue, nonePair, somePair .BoolFalse]
      __kayo_fn_empty_check_env = .ok (.ok ()) := by
  constructor <;> decide +kernel

theorem guard_classification (b : KBlock) :
    __kayo_fn_row_is_guarded ["x", "x"] false none = .ok true ∧
    __kayo_fn_row_is_guarded [] false (some b) = .ok true ∧
    __kayo_fn_match_coverage [.Arm .Wild (some b) .Unit] __kayo_fn_empty_check_env =
      .ok (false, []) := by
  exact ⟨rfl, rfl, rfl⟩

abbrev useful := __kayo_fn_match_useful_fuel
abbrev heads := __kayo_fn_any_head_useful_fuel

section
variable {env : CheckEnv} {rs ds : Matrix} {fuel : Nat} {b : Bool}
  {qs ws : List MPat} {hs names : List String} {c : String} {ar : UInt64}

theorem useful_nil (ok : useful fuel rs [] env = .ok b) :
    __kayo_fn_any_unguarded rs = .ok (!b) := by
  cases fuel with
  | zero => contradiction
  | succ k =>
    unfold useful __kayo_fn_match_useful_fuel at ok
    rw [runFuel] at ok
    simp only [kayo_match_useful_step, kayo_match_useful_body, __kayo_body_match_useful,
      KayoProg.run, KayoProg.eval_bind, KayoProg.eval_request, KayoProg.eval_lift,
      KayoProg.eval_kLift, KayoProg.eval, Bind.bind, pure] at ok
    cases h : __kayo_fn_any_unguarded rs with
    | refused => rw [h] at ok; contradiction
    | ok v => rw [h] at ok; cases v <;> cases b <;> first | rfl | cases ok

theorem useful_wild (ok : useful fuel rs (.Wild :: qs) env = .ok b) :
    ∃ k hs, fuel = k+1 ∧ __kayo_fn_column_heads rs [] = .ok hs ∧
      ((__kayo_fn_sig_complete hs env = .ok true ∧ heads k hs rs qs env = .ok b) ∨
       (∃ ds, __kayo_fn_default_rows rs = .ok ds ∧ useful k ds qs env = .ok b)) := by
  cases fuel with
  | zero => contradiction
  | succ k =>
    unfold useful __kayo_fn_match_useful_fuel at ok
    rw [runFuel] at ok
    simp only [kayo_match_useful_step, kayo_match_useful_body, __kayo_body_match_useful,
      KayoProg.run, KayoProg.eval_bind, KayoProg.eval_request, KayoProg.eval_lift,
      KayoProg.eval_kLift, KayoProg.eval, Bind.bind, pure] at ok
    cases h : __kayo_fn_column_heads rs [] with
    | refused => rw [h] at ok; contradiction
    | ok hs =>
      refine ⟨k, hs, rfl, rfl, ?_⟩
      simp only [h] at ok
      cases sig : __kayo_fn_sig_complete hs env with
      | ok v =>
        simp only [sig, KayoProg.eval_bind, KayoProg.eval_request, KayoProg.eval_lift,
          KayoProg.eval_kLift, KayoProg.eval, pure] at ok
        cases v
        · right
          cases d : __kayo_fn_default_rows rs with
          | refused => rw [d] at ok; contradiction
          | ok ds =>
            refine ⟨ds, rfl, ?_⟩
            simp only [d, Bool.false_eq_true, ↓reduceIte] at ok
            unfold useful __kayo_fn_match_useful_fuel
            simp only [KayoProg.eval_bind, KayoProg.eval_request, KayoProg.eval_lift,
              KayoProg.eval_kLift, KayoProg.eval] at ok
            cases r : runFuel kayo_match_useful_step k (.call_match_useful ds qs env) with
            | ok ans => rw [r] at ok; cases ans <;> first | exact ok | cases ok
            | _ => rw [r] at ok; contradiction
        · left
          refine ⟨rfl, ?_⟩
          unfold heads __kayo_fn_any_head_useful_fuel
          simp only [KayoProg.eval_bind, KayoProg.eval_request, KayoProg.eval_lift,
            KayoProg.eval_kLift, KayoProg.eval, ↓reduceIte] at ok
          cases r : runFuel kayo_match_useful_step k (.call_any_head_useful hs rs qs env) with
          | ok ans => rw [r] at ok; cases ans <;> first | exact ok | cases ok
          | _ => rw [r] at ok; contradiction
      | _ => rw [sig] at ok; contradiction

def Branch (rs : Matrix) (c : String) (ds : Matrix) (ws : List MPat) :=
  ∃ ar names, __kayo_fn_head_arity_names c rs = .ok (ar, names) ∧
    __kayo_fn_specialize_rows rs c ar names = .ok ds ∧ __kayo_fn_wilds ar = .ok ws

theorem heads_step (ok : heads fuel (c :: hs) rs qs env = .ok b) :
    ∃ k ds ws, fuel = k+1 ∧ Branch rs c ds ws ∧
      ((useful k ds (ws ++ qs) env = .ok true ∧ b = true) ∨
       (useful k ds (ws ++ qs) env = .ok false ∧ heads k hs rs qs env = .ok b)) := by
  cases fuel with
  | zero => contradiction
  | succ k =>
    unfold heads __kayo_fn_any_head_useful_fuel at ok
    rw [runFuel] at ok
    simp only [kayo_match_useful_step, kayo_match_useful_body, __kayo_body_any_head_useful,
      KayoProg.run, KayoProg.eval_bind, KayoProg.eval_request, KayoProg.eval_lift,
      KayoProg.eval_kLift, KayoProg.eval, Bind.bind, pure] at ok
    cases ha : __kayo_fn_head_arity_names c rs with
    | refused => rw [ha] at ok; contradiction
    | ok pair =>
      obtain ⟨ar, names⟩ := pair
      simp only [ha] at ok
      cases sp : __kayo_fn_specialize_rows rs c ar names with
      | ok ds =>
        simp only [sp, KayoProg.eval_bind, KayoProg.eval_request, KayoProg.eval_lift,
          KayoProg.eval_kLift, KayoProg.eval, pure] at ok
        cases w : __kayo_fn_wilds ar with
        | ok ws =>
          refine ⟨k, ds, ws, rfl, ⟨ar, names, ha, sp, w⟩, ?_⟩
          simp only [w, KayoProg.eval_bind, KayoProg.eval_request, KayoProg.eval_lift,
            KayoProg.eval_kLift, KayoProg.eval] at ok
          cases r : runFuel kayo_match_useful_step k (.call_match_useful ds (ws ++ qs) env) with
          | ok ans =>
            rw [r] at ok
            cases ans with
            | ret_any_head_useful => contradiction
            | ret_match_useful v =>
              cases v
              · right
                unfold useful __kayo_fn_match_useful_fuel heads __kayo_fn_any_head_useful_fuel
                rw [r]
                refine ⟨rfl, ?_⟩
                simp only [KayoProg.eval_bind, KayoProg.eval_request, KayoProg.eval, pure,
                  Bool.false_eq_true, ↓reduceIte] at ok
                cases rr : runFuel kayo_match_useful_step k (.call_any_head_useful hs rs qs env) with
                | ok ans => rw [rr] at ok; cases ans <;> first | exact ok | cases ok
                | _ => rw [rr] at ok; contradiction
              · left
                unfold useful __kayo_fn_match_useful_fuel
                rw [r]
                exact ⟨rfl, (Outcome.ok.inj (show (Outcome.ok true) = .ok b from ok)).symm⟩
          | _ => rw [r] at ok; contradiction
        | _ => rw [w] at ok; contradiction
      | _ => rw [sp] at ok; contradiction

theorem heads_false (ok : heads fuel hs rs qs env = .ok false) (mem : c ∈ hs) :
    ∃ k ds ws, k < fuel ∧ Branch rs c ds ws ∧ useful k ds (ws ++ qs) env = .ok false := by
  induction hs generalizing fuel with
  | nil => contradiction
  | cons h hs ih =>
    obtain ⟨k, ds, ws, rfl, br, step⟩ := heads_step ok
    rcases step with ⟨_, bad⟩ | ⟨no, rest⟩
    · contradiction
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨k, ds, ws, Nat.lt_succ_self _, br, no⟩
    obtain ⟨j, d, w, lt, found⟩ := ih rest tail
    exact ⟨j, d, w, Nat.lt_succ_of_lt lt, found⟩

theorem heads_true (ok : heads fuel hs rs qs env = .ok true) :
    ∃ k c ds ws, k < fuel ∧ Branch rs c ds ws ∧ useful k ds (ws ++ qs) env = .ok true := by
  induction hs generalizing fuel with
  | nil => cases fuel <;> cases ok
  | cons h hs ih =>
    obtain ⟨k, ds, ws, rfl, br, step⟩ := heads_step ok
    rcases step with ⟨yes, _⟩ | ⟨_, rest⟩
    · exact ⟨k, h, ds, ws, Nat.lt_succ_self _, br, yes⟩
    obtain ⟨j, c, d, w, lt, found⟩ := ih rest
    exact ⟨j, c, d, w, Nat.lt_succ_of_lt lt, found⟩

theorem any_unguarded_iff (rs : Matrix) :
    __kayo_fn_any_unguarded rs = .ok true ↔ ∃ ps, (ps, false) ∈ rs := by
  induction rs with
  | nil => simp [__kayo_fn_any_unguarded, pure]
  | cons row rs ih =>
    obtain ⟨ps, g⟩ := row
    change (if !g then KayoRes.ok true else __kayo_fn_any_unguarded rs) = .ok true ↔ _
    cases g <;> simp [ih]

theorem default_rows_mem (ok : __kayo_fn_default_rows rs = .ok ds) (ps : List MPat) (g : Bool) :
    (ps, g) ∈ ds ↔ (MPat.Wild :: ps, g) ∈ rs := by
  induction rs generalizing ds with
  | nil => cases ok; simp
  | cons row rs ih =>
    obtain ⟨xs, flag⟩ := row
    cases xs with
    | nil => simpa using ih ok
    | cons x xs =>
      cases x with
      | Wild =>
        rw [__kayo_fn_default_rows] at ok
        cases r : __kayo_fn_default_rows rs with
        | refused => rw [r] at ok; contradiction
        | ok rest =>
          rw [r] at ok
          cases ok
          simp [ih r]
      | _ => simpa using ih ok

theorem specialize_rows_mem (ok : __kayo_fn_specialize_rows rs c ar names = .ok ds)
    (ps : List MPat) (g : Bool) :
    (ps, g) ∈ ds ↔ ∃ xs, (xs, g) ∈ rs ∧ __kayo_fn_specialize_pats xs c ar names = .ok (some ps) := by
  induction rs generalizing ds with
  | nil => cases ok; simp
  | cons row rs ih =>
    obtain ⟨xs, flag⟩ := row
    rw [__kayo_fn_specialize_rows] at ok
    simp only [KayoProg.run, KayoProg.eval_bind, KayoProg.eval_lift, KayoProg.eval_kLift,
      KayoProg.eval, Bind.bind, pure] at ok
    cases p : __kayo_fn_specialize_pats xs c ar names with
    | ok opt =>
      simp only [p, KayoProg.eval_bind, KayoProg.eval_lift, KayoProg.eval_kLift,
        KayoProg.eval, pure] at ok
      cases r : __kayo_fn_specialize_rows rs c ar names with
      | ok rest =>
        rw [r] at ok
        cases opt <;> cases ok <;>
          simp [or_and_right, exists_or, p, ih r, and_assoc, eq_comm (a := ps)]
        rw [and_comm]
      | _ => rw [r] at ok; cases opt <;> contradiction
    | _ => rw [p] at ok; contradiction

theorem wilds_shape (ok : __kayo_fn_wilds ar = .ok ws) :
    ws = List.replicate ar.toNat MPat.Wild := by
  unfold __kayo_fn_wilds __kayo_fn_wilds_fuel at ok
  generalize defaultFuel = n at ok
  induction n generalizing ar ws with
  | zero => contradiction
  | succ n ih =>
    rw [runFuel] at ok
    simp only [kayo_wilds_step, kayo_wilds_body, __kayo_body_wilds, KayoProg.run,
      KayoProg.eval_bind, KayoProg.eval_request, KayoProg.eval_lift, KayoProg.eval_kLift,
      KayoProg.eval, Bind.bind, pure, beq_iff_eq] at ok
    by_cases z : ar = 0
    · subst ar
      cases ok
      rfl
    have pos : 0 < ar.toNat := Nat.pos_of_ne_zero fun e => z (UInt64.toNat_inj.mp e)
    have sub : KayoInt.kSub ar 1 = .ok (UInt64.ofNat (ar.toNat - 1)) := by
      simp [KayoInt.kSub, Nat.not_lt.mpr pos]
    simp only [z, ↓reduceIte, sub, KayoProg.eval_bind, KayoProg.eval_request,
      KayoProg.eval_lift, KayoProg.eval_kLift, KayoProg.eval] at ok
    cases r : runFuel kayo_wilds_step n (.call_wilds (UInt64.ofNat (ar.toNat - 1))) with
    | ok ans =>
      rw [r] at ok
      cases ans with
      | ret_wilds tail =>
        cases ok
        have t : tail = List.replicate (UInt64.ofNat (ar.toNat - 1)).toNat MPat.Wild := by
          apply ih
          rw [r]
          rfl
        rw [show (UInt64.ofNat (ar.toNat - 1)).toNat = ar.toNat - 1 by
          exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) ar.toNat_lt)] at t
        rw [t, ← Nat.sub_add_cancel pos, List.replicate_succ]
        simp
    | _ => rw [r] at ok; contradiction

theorem specialize_wild (w : __kayo_fn_wilds ar = .ok ws) (c : String) (names : List String)
    (qs : List MPat) :
    __kayo_fn_specialize_pats (.Wild :: qs) c ar names = .ok (some (ws ++ qs)) := by
  simp only [__kayo_fn_specialize_pats, KayoProg.run, KayoProg.eval_bind, KayoProg.eval_lift,
    KayoProg.eval, Bind.bind, pure, w]

theorem wild_row_covers_all (mem : (qs, false) ∈ rs) (wild : ∀ p ∈ qs, p = MPat.Wild)
    (ok : useful fuel rs qs env = .ok b) : b = false := by
  induction fuel using Nat.strongRecOn generalizing rs qs with
  | ind fuel ih =>
    cases qs with
    | nil =>
      have h := (any_unguarded_iff rs).mpr ⟨_, mem⟩
      rw [useful_nil ok] at h
      cases b <;> first | rfl | cases h
    | cons p qs =>
      obtain rfl := wild p (by simp)
      have tail : ∀ p ∈ qs, p = MPat.Wild := fun p hp => wild p (List.mem_cons_of_mem _ hp)
      obtain ⟨k, hs, rfl, _, ⟨_, all⟩ | ⟨ds, d, next⟩⟩ := useful_wild ok
      · cases b with
        | false => rfl
        | true =>
          obtain ⟨j, c, ds, ws, lt, ⟨ar, names, _, sp, w⟩, yes⟩ := heads_true all
          apply ih j (Nat.lt_succ_of_lt lt) _ _ yes
          · exact (specialize_rows_mem sp _ _).mpr ⟨_, mem, specialize_wild w c names qs⟩
          · intro p hp
            rcases List.mem_append.mp hp with h | h
            · rw [wilds_shape w] at h
              exact (List.mem_replicate.mp h).2
            · exact tail p h
      · exact ih k (Nat.lt_succ_self k) ((default_rows_mem d _ _).mpr mem) tail next

theorem guarded_row_never_covers (guards : ∀ ps, (ps, false) ∉ rs)
    (wild : ∀ p ∈ qs, p = MPat.Wild) (ok : useful fuel rs qs env = .ok b) : b = true := by
  induction fuel using Nat.strongRecOn generalizing rs qs with
  | ind fuel ih =>
    cases qs with
    | nil =>
      cases b with
      | true => rfl
      | false =>
        obtain ⟨ps, mem⟩ := (any_unguarded_iff rs).mp (useful_nil ok)
        exact absurd mem (guards ps)
    | cons p qs =>
      obtain rfl := wild p (by simp)
      have tail : ∀ p ∈ qs, p = MPat.Wild := fun p hp => wild p (List.mem_cons_of_mem _ hp)
      obtain ⟨k, hs, rfl, _, ⟨sig, all⟩ | ⟨ds, d, next⟩⟩ := useful_wild ok
      · cases b with
        | true => rfl
        | false =>
          cases hs with
          | nil => cases sig
          | cons h hs =>
            obtain ⟨j, ds, ws, lt, ⟨ar, names, _, sp, w⟩, no⟩ := heads_false all (List.mem_cons_self ..)
            apply ih j (Nat.lt_succ_of_lt lt) _ _ no
            · intro ps mem
              obtain ⟨xs, prior, _⟩ := (specialize_rows_mem sp _ _).mp mem
              exact guards xs prior
            · intro p hp
              rcases List.mem_append.mp hp with h | h
              · rw [wilds_shape w] at h
                exact (List.mem_replicate.mp h).2
              · exact tail p h
      · exact ih k (Nat.lt_succ_self k) (fun ps m => guards _ ((default_rows_mem d _ _).mp m)) tail next

theorem listed_mem (want : List String) (h : __kayo_fn_all_listed want hs = .ok true)
    (mem : c ∈ want) : c ∈ hs := by
  have lookup (xs : List String) (ok : __kayo_fn_list_contains_str xs c = .ok true) : c ∈ xs := by
    induction xs with
    | nil => cases ok
    | cons x xs ih =>
      by_cases eq : x = c
      · simp [eq]
      change (if x == c then KayoRes.ok true else __kayo_fn_list_contains_str xs c) = .ok true at ok
      simp [eq] at ok
      exact List.mem_cons_of_mem _ (ih ok)
  induction want with
  | nil => contradiction
  | cons x xs ih =>
    rw [__kayo_fn_all_listed] at h
    cases r : __kayo_fn_list_contains_str hs x with
    | refused => rw [r] at h; contradiction
    | ok v =>
      rw [r] at h
      cases v
      · cases h
      rcases List.mem_cons.mp mem with rfl | m
      · exact lookup hs r
      · exact ih h m

def InUniverse (env : CheckEnv) (c : String) : List String → Prop
  | [] => True
  | h :: _ =>
    c = h ∨ (kayoStrStartsWith h "%" = false ∧
      ∀ fam, __kayo_fn_ctor_family h env = .ok fam →
        fam ≠ "single" ∧ ∀ cs, __kayo_fn_family_ctors fam env = .ok cs → c ∈ cs)

theorem sig_complete_sound (valid : InUniverse env c hs)
    (sig : __kayo_fn_sig_complete hs env = .ok true) : c ∈ hs := by
  cases hs with
  | nil => cases sig
  | cons h hs =>
    rcases valid with rfl | ⟨plain, same⟩
    · exact List.mem_cons_self ..
    simp only [__kayo_fn_sig_complete, KayoProg.run, KayoProg.eval_bind, KayoProg.eval_lift,
      KayoProg.eval_kLift, KayoProg.eval, Bind.bind, pure,
      plain, Bool.false_eq_true, ↓reduceIte] at sig
    cases f : __kayo_fn_ctor_family h env with
    | ok fam =>
      obtain ⟨multi, member⟩ := same fam f
      simp only [f, KayoProg.eval_bind, KayoProg.eval_lift, KayoProg.eval_kLift, KayoProg.eval,
        pure, beq_iff_eq, multi, ↓reduceIte] at sig
      cases hf : __kayo_fn_heads_in_family (h :: hs) fam env with
      | ok v =>
        rw [hf] at sig
        cases v
        · cases sig
        by_cases lit : fam = "lit"
        · subst fam; cases sig
        by_cases unk : fam = "unknown"
        · subst fam; cases sig
        simp only [lit, beq_eq_false_iff_ne.mpr unk, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          KayoProg.eval_bind, KayoProg.eval_lift, KayoProg.eval_kLift, KayoProg.eval, pure] at sig
        cases cs : __kayo_fn_family_ctors fam env with
        | ok want =>
          simp only [cs] at sig
          apply listed_mem want _ (member want cs)
          cases a : __kayo_fn_all_listed want (h :: hs) with
          | ok v => rw [a] at sig; cases v <;> first | rfl | cases sig
          | refused => rw [a] at sig; contradiction
        | refused => rw [cs] at sig; contradiction
      | _ => rw [hf] at sig; contradiction
    | _ => rw [f] at sig; contradiction

end

inductive Value where
  | node (tag : String) (fields : List String) (args : List Value)

inductive Matches : List MPat → List Value → Prop where
  | nil : Matches [] []
  | wild : Matches ps vs → Matches (.Wild :: ps) (v :: vs)
  | ctor : ps.length = args.length → Matches (ps ++ qs) (args ++ vs) →
      Matches (.Ctor c ps :: qs) (.node c [] args :: vs)
  | record : __kayo_fn_rec_compatible key c = true →
      __kayo_fn_fields_in fs names = .ok ps → ps.length = args.length →
      Matches (ps ++ qs) (args ++ vs) →
      Matches (.Rec key fs :: qs) (.node c names args :: vs)

def Covered (rs : Matrix) (vs : List Value) :=
  ∃ ps, (ps, false) ∈ rs ∧ Matches ps vs

def Layout (rs : Matrix) (c : String) (names : List String) (arity : Nat) :=
  ∀ p ps g xs, (p :: ps, g) ∈ rs → __kayo_fn_head_args p c names = .ok (some xs) →
    xs.length = arity ∧ (∀ tag args, p = .Ctor tag args → names = [])

inductive WellFormed (env : CheckEnv) : Matrix → List Value → Prop where
  | nil {rs : Matrix} (width : ∀ ps g, (ps, g) ∈ rs → ps = []) : WellFormed env rs []
  | cons {rs : Matrix} {c : String} {names : List String} {args vs : List Value}
      (family : ∀ hs, __kayo_fn_column_heads rs [] = .ok hs → InUniverse env c hs)
      (layout : Layout rs c names args.length)
      (arity : ∀ ar ns, __kayo_fn_head_arity_names c rs = .ok (ar, ns) →
        ∀ hs, __kayo_fn_column_heads rs [] = .ok hs → c ∈ hs → ar.toNat = args.length ∧ ns = names)
      (defaults : ∀ ds, __kayo_fn_default_rows rs = .ok ds → WellFormed env ds vs)
      (payload : ∀ (ar : UInt64) ds, ar.toNat = args.length →
        __kayo_fn_specialize_rows rs c ar names = .ok ds → WellFormed env ds (args ++ vs)) :
      WellFormed env rs (.node c names args :: vs)

variable {env : CheckEnv} {rs ds : Matrix} {fuel : Nat} {qs ws : List MPat}
  {names : List String} {c : String} {ar : UInt64} {vs args : List Value}

theorem drop_wilds (args : List Value) {vs : List Value}
    (h : Matches (List.replicate args.length .Wild ++ qs) (args ++ vs)) : Matches qs vs := by
  induction args with
  | nil => exact h
  | cons x xs ih =>
    rw [List.length_cons, List.replicate_succ, List.cons_append, List.cons_append] at h
    cases h with
    | wild rest => exact ih rest

theorem pad_exact (xs : List MPat) (len : xs.length = ar.toNat) :
    __kayo_fn_pad_wilds xs ar = .ok xs := by
  have take : kayoListTake xs ar = xs := List.take_of_length_le (Nat.le_of_eq len)
  have sub : KayoInt.kSub ar (UInt64.ofNat xs.length) = .ok 0 := by
    simp [len, KayoInt.kSub]
  simp only [__kayo_fn_pad_wilds, KayoProg.run, KayoProg.eval_bind, KayoProg.eval_lift,
    KayoProg.eval_kLift, KayoProg.eval, Bind.bind, pure, take, sub]
  exact congrArg Outcome.ok (List.append_nil xs)

theorem specialize_args {p : MPat} {ps : List MPat}
    (nonwild : p ≠ .Wild) (sp : __kayo_fn_specialize_pats (p :: ps) c ar names = .ok (some qs)) :
    ∃ xs ys, __kayo_fn_head_args p c names = .ok (some xs) ∧
      __kayo_fn_pad_wilds xs ar = .ok ys ∧ qs = ys ++ ps := by
  have eq : __kayo_fn_specialize_pats (p :: ps) c ar names =
      ((do
        let opt ← KayoLift.kLift (__kayo_fn_head_args p c names)
        match opt with
        | some xs => do
          let ys ← (do let us ← KayoBody.lift (__kayo_fn_pad_wilds xs ar); pure (us ++ ps))
          pure (some ys)
        | none => pure none) : KayoBody Unit Unit Empty _).run (fun _ => .timeout) := by
    cases p <;> first | contradiction | rfl
  rw [eq] at sp
  cases ha : __kayo_fn_head_args p c names with
  | refused => rw [ha] at sp; contradiction
  | ok opt =>
    rw [ha] at sp
    cases opt with
    | none => cases sp
    | some xs =>
      simp only [KayoProg.run, KayoProg.eval_bind, KayoProg.eval_lift, KayoProg.eval_kLift,
        KayoProg.eval, Bind.bind, pure] at sp
      cases pad : __kayo_fn_pad_wilds xs ar with
      | ok ys => rw [pad] at sp; cases sp; exact ⟨xs, ys, rfl, pad, rfl⟩
      | _ => rw [pad] at sp; contradiction

theorem specialize_rows_sound (layout : Layout rs c names args.length)
    (len : ar.toNat = args.length) (w : __kayo_fn_wilds ar = .ok ws)
    (sp : __kayo_fn_specialize_rows rs c ar names = .ok ds)
    (hit : Covered ds (args ++ vs)) : Covered rs (.node c names args :: vs) := by
  obtain ⟨qs, mem, hit⟩ := hit
  obtain ⟨xs, prior, pat⟩ := (specialize_rows_mem sp _ _).mp mem
  refine ⟨xs, prior, ?_⟩
  cases xs with
  | nil => cases pat
  | cons p ps =>
    by_cases wild : p = .Wild
    · subst p
      rw [specialize_wild w] at pat
      cases pat
      rw [wilds_shape w, len] at hit
      exact .wild (drop_wilds args hit)
    obtain ⟨xs, ys, ha, pad, rfl⟩ := specialize_args wild pat
    obtain ⟨width, positional⟩ := layout p ps false xs prior ha
    rw [pad_exact xs (width.trans len.symm)] at pad
    cases pad
    cases p with
    | Wild => contradiction
    | Ctor tag pats =>
      have empty := positional tag pats rfl
      subst names
      change (if tag == c then KayoRes.ok (some pats) else .ok none) = .ok (some xs) at ha
      by_cases e : tag = c
      · subst tag
        simp at ha
        subst xs
        exact .ctor width hit
      · simp [e] at ha
    | Rec key fs =>
      cases comp : __kayo_fn_rec_compatible key c with
      | false => simp [__kayo_fn_head_args, Bind.bind, pure, KayoRes.bind, comp] at ha
      | true =>
        refine .record comp ?_ width hit
        cases f : __kayo_fn_fields_in fs names with
        | refused => simp [__kayo_fn_head_args, Bind.bind, pure, KayoRes.bind, comp, KayoLift.kLift, f] at ha
        | ok fields =>
          simp [__kayo_fn_head_args, Bind.bind, pure, KayoRes.bind, comp, KayoLift.kLift, f] at ha
          rw [ha]

theorem wild_vector_sound (wf : WellFormed env rs vs)
    (ok : useful fuel rs (List.replicate vs.length .Wild) env = .ok false) : Covered rs vs := by
  induction wf generalizing fuel with
  | @nil rs width =>
    obtain ⟨ps, mem⟩ := (any_unguarded_iff rs).mp (useful_nil ok)
    exact ⟨ps, mem, width ps false mem ▸ Matches.nil⟩
  | @cons rs c names args vs family layout arity _ _ ihD ihS =>
    rw [List.length_cons, List.replicate_succ] at ok
    obtain ⟨k, hs, rfl, col, ⟨sig, all⟩ | ⟨ds, d, next⟩⟩ := useful_wild ok
    · have mem := sig_complete_sound (family hs col) sig
      obtain ⟨j, ds, ws, _, ⟨ar, ns, shape, sp, w⟩, no⟩ := heads_false all mem
      obtain ⟨len, rfl⟩ := arity ar ns shape hs col mem
      apply specialize_rows_sound layout len w sp
      apply ihS ar ds len sp (fuel := j)
      rw [wilds_shape w, len] at no
      have app (n m : Nat) : List.replicate (n + m) MPat.Wild =
          List.replicate n .Wild ++ List.replicate m .Wild := by
        induction n with
        | zero => simp
        | succ n ih => rw [Nat.succ_add, List.replicate_succ, ih, List.replicate_succ, List.cons_append]
      rw [List.length_append, app]
      exact no
    · obtain ⟨ps, mem, hit⟩ := ihD ds d next
      exact ⟨.Wild :: ps, (default_rows_mem d _ _).mp mem, .wild hit⟩

theorem match_useful_sound {v : Value} (wf : WellFormed env rs [v])
    (ok : __kayo_fn_match_useful rs [.Wild] env = .ok false) :
    ∃ p, ([p], false) ∈ rs ∧ Matches [p] [v] := by
  obtain ⟨ps, mem, hit⟩ := wild_vector_sound (fuel := defaultFuel) wf ok
  have width {xs ys} (h : Matches xs ys) : xs.length = ys.length := by
    induction h with
    | nil => rfl
    | wild _ ih => exact congrArg Nat.succ ih
    | _ => simp only [List.length_append, List.length_cons] at *; omega
  obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp (width hit)
  exact ⟨p, mem, hit⟩

inductive Normalizes : List KMatchArm → Matrix → Prop where
  | nil : Normalizes [] []
  | cons {p wh body rest alts rows tail}
      (patterns : __kayo_fn_normalize_pat p = .ok alts)
      (guards : __kayo_fn_arm_rows alts wh = .ok rows)
      (later : Normalizes rest tail) :
      Normalizes (.Arm p wh body :: rest) (rows ++ tail)

theorem coverage_rows {arms : List KMatchArm} {i : UInt64} {red out : List UInt64}
    (ok : __kayo_fn_match_coverage_loop arms i rs red env = .ok (true, out)) :
    ∃ tail, Normalizes arms tail ∧ __kayo_fn_match_useful (rs ++ tail) [.Wild] env = .ok false := by
  induction arms generalizing i rs red with
  | nil =>
    refine ⟨[], .nil, ?_⟩
    rw [List.append_nil]
    rw [__kayo_fn_match_coverage_loop] at ok
    simp only [KayoProg.run, KayoProg.eval_bind, KayoProg.eval_lift, KayoProg.eval_kLift,
      KayoProg.eval, Bind.bind, pure] at ok
    cases u : __kayo_fn_match_useful rs [.Wild] env with
    | ok v => rw [u] at ok; cases v <;> first | rfl | cases ok
    | _ => rw [u] at ok; contradiction
  | cons arm rest ih =>
    cases arm with
    | Arm p wh body =>
      rw [__kayo_fn_match_coverage_loop] at ok
      simp only [KayoProg.run, KayoProg.eval_bind, KayoProg.eval_lift, KayoProg.eval_kLift,
        KayoProg.eval, Bind.bind, pure] at ok
      cases pat : __kayo_fn_normalize_pat p with
      | ok alts =>
        simp only [pat] at ok
        cases g : __kayo_fn_arm_rows alts wh with
        | ok rows =>
          simp only [g] at ok
          cases ug : __kayo_fn_unguarded_rows rs with
          | ok prior =>
            simp only [ug] at ok
            cases u : __kayo_fn_any_row_useful rows prior env with
            | ok flag =>
              simp only [u] at ok
              cases inc : KayoInt.kAdd i 1 with
              | ok j =>
                have next : __kayo_fn_match_coverage_loop rest j (rs ++ rows)
                    (if flag then red else red ++ [i]) env = .ok (true, out) := by
                  cases flag <;> simp only [inc, Bool.false_eq_true, ↓reduceIte, KayoProg.eval] at *
                  all_goals
                    cases run : __kayo_fn_match_coverage_loop .. with
                    | ok pair => rw [run] at ok; exact ok
                    | _ => rw [run] at ok; contradiction
                obtain ⟨tail, norm, no⟩ := ih next
                exact ⟨rows ++ tail, .cons pat g norm, by rwa [← List.append_assoc]⟩
              | refused => simp only [inc] at ok; cases flag <;> contradiction
            | _ => rw [u] at ok; contradiction
          | refused => rw [ug] at ok; contradiction
        | refused => rw [g] at ok; contradiction
      | _ => rw [pat] at ok; contradiction

theorem match_coverage_sound {arms : List KMatchArm} {out : List UInt64} {v : Value}
    (wf : ∀ rows, Normalizes arms rows → WellFormed env rows [v])
    (ok : __kayo_fn_match_coverage arms env = .ok (true, out)) :
    ∃ rows p, Normalizes arms rows ∧ ([p], false) ∈ rows ∧ Matches [p] [v] := by
  have loop : __kayo_fn_match_coverage_loop arms 0 [] [] env = .ok (true, out) := by
    change (KayoBody.lift (__kayo_fn_match_coverage_loop arms 0 [] [] env) :
      KayoBody Unit Unit Empty _).run (fun _ => .timeout) = .ok (true, out) at ok
    simp only [KayoProg.run, KayoProg.eval_lift, KayoProg.eval] at ok
    cases r : __kayo_fn_match_coverage_loop arms 0 [] [] env with
    | ok pair => rw [r] at ok; exact ok
    | _ => rw [r] at ok; contradiction
  obtain ⟨rs, norm, no⟩ := coverage_rows loop
  obtain ⟨p, hit⟩ := match_useful_sound (wf rs norm) no
  exact ⟨rs, p, norm, hit⟩

end KayoLangProofs
