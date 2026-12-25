import Spec.CheckEqns
import KayoLangProofs.MatchShape
import Spec.EvalEqns

open KayoSpec
namespace KayoLangProofs
open Bridge

def nestedOr := KPat.Tuple (.Or (.Var "x") .Wild) (.Single (.Var "x"))
def duplicateField := KPat.Struct "S" (.Cons (.Field "b" .Wild) (.Single (.Field "b" .BoolTrue)))
def recordEnv : CheckEnv :=
  { emptyCheckEnv with struct_fields := KayoMap.empty.insert "S" [.Field "b" .Bool] }

set_option maxRecDepth 8192 in
theorem nested_or_rejected :
    __kayo_fn_check_match_arms_static [arm nestedOr] none emptyCheckEnv
      false false false .empty = .ok (.error "or-pat-binder-mismatch") ∧
    __kayo_fn_match_pat nestedOr (.Tuple (.Bool true) (.Bool false)) .empty = .ok none := by
  exact ⟨rfl, rfl⟩

set_option maxRecDepth 8192 in
theorem duplicate_field_rejected :
    __kayo_fn_check_match_arms_static [arm duplicateField] none recordEnv
      false false false .empty = .ok (.error "duplicate-pattern-field") ∧
    __kayo_fn_match_pat duplicateField (.Struct "S" (KayoMap.empty.insert "b" (.Bool false)))
      .empty = .ok none := by
  exact ⟨rfl, rfl⟩

variable {env : CheckEnv} {p : KPat} {v : KVal} {t : Value} {xs : Names}
  {a : Alts} {wh : Option KBlock} {rows : Matrix} {m : MPat}

theorem unguarded_origin (eq : __kayo_fn_arm_rows a wh = .ok rows)
    (mem : ([m], false) ∈ rows) : wh = none ∧ Has a m := by
  induction a generalizing rows with
  | nil => cases eq; contradiction
  | cons head tail ih =>
    obtain ⟨q, bs, op⟩ := head
    rw [__kayo_fn_arm_rows] at eq
    cases g : __kayo_fn_row_is_guarded bs op wh <;> rw [g] at eq <;> try contradiction
    cases r : __kayo_fn_arm_rows tail wh <;> rw [r] at eq <;> try contradiction
    cases eq
    rcases List.mem_cons.mp mem with e | h
    · cases e
      cases wh with
      | some => cases g
      | none => exact ⟨rfl, _, .head _⟩
    obtain ⟨w, i, hi⟩ := ih r h
    exact ⟨w, i, .tail _ hi⟩

theorem normalize_pat_matches_implies_eval_match_pat
    (wf : Fits env defaultFuel xs (pat p v t))
    (norm : __kayo_fn_normalize_pat p = .ok a)
    (guard : __kayo_fn_arm_rows a wh = .ok rows)
    (mem : ([m], false) ∈ rows) (hit : Matches [m] [t]) :
    ∃ bound, __kayo_fn_match_pat p v .empty = .ok (some bound) := by
  have origin : FromPat p m := by
    unfold __kayo_fn_normalize_pat at norm
    refine ⟨defaultFuel, a, ?_, (unguarded_origin guard mem).2⟩
    simp only [normRun, normalize_pat_dispatch, norm, tagOutcome]
  rcases fits_safe wf .empty (fun _ _ => rfl) with ⟨_, no⟩ | ⟨out, h, _⟩
  · exact False.elim (no ⟨_, origin, hit⟩)
  refine ⟨out, ?_⟩
  change runFuel kayo_match_pat_step defaultFuel (.call_match_pat p v .empty) =
    .ok (.ret_match_pat (some out)) at h
  unfold __kayo_fn_match_pat __kayo_fn_match_pat_fuel
  rw [h]
  rfl

variable {k : Nat} {arms : List KMatchArm} {rhs : KExpr} {w : EvalWorld} {e : Bindings}

def CoreArms (env : CheckEnv) (v : KVal) (t : Value) (arms : List KMatchArm) :=
  ∀ p wh rhs, KMatchArm.Arm p wh rhs ∈ arms →
    __kayo_fn_is_temporal_pat p = none ∧ ∃ xs, Fits env defaultFuel xs (pat p v t)

def Available (arms : List KMatchArm) (v : KVal) :=
  ∃ p rhs bound, KMatchArm.Arm p none rhs ∈ arms ∧
    __kayo_fn_match_pat p v .empty = .ok (some bound)

theorem covered_arm_available (core : CoreArms env v t arms) (norm : Normalizes arms rows)
    (mem : ([m], false) ∈ rows) (hit : Matches [m] [t]) : Available arms v := by
  induction norm with
  | nil => contradiction
  | @cons p wh rhs rest a rows tail patterns guards _ ih =>
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨_, xs, wf⟩ := core _ _ _ (.head _)
      obtain ⟨out, r⟩ := normalize_pat_matches_implies_eval_match_pat wf patterns guards h hit
      obtain rfl := (unguarded_origin guards h).1
      exact ⟨p, rhs, out, .head _, r⟩
    obtain ⟨q, b, out, mq, r⟩ := ih (fun _ _ _ m => core _ _ _ (.tail _ m)) h
    exact ⟨q, b, out, .tail _ mq, r⟩

inductive Choice (k : Nat) (p : KPat) (v : KVal) (w : EvalWorld) (e : Bindings) :
    Option KBlock → Except String (Option Bindings) → Prop where
  | miss {wh : Option KBlock} : __kayo_fn_match_pat p v .empty = .ok none → Choice k p v w e wh (.ok none)
  | plain {bound localEnv : KayoMap String KVal} :
      __kayo_fn_match_pat p v .empty = .ok (some bound) →
      __kayo_fn_merge_str_maps e bound = .ok localEnv → Choice k p v w e none (.ok (some localEnv))
  | guarded {bound localEnv : KayoMap String KVal} {b : KBlock}
      {result : Except String (Option (KayoMap String KVal))} :
      __kayo_fn_match_pat p v .empty = .ok (some bound) →
      __kayo_fn_merge_str_maps e bound = .ok localEnv →
      __kayo_fn_eval_where_guard_fuel k b w localEnv = .ok result →
      Choice k p v w e (some b) result

def GuardsReady (fuel : Nat) (arms : List KMatchArm) (v : KVal) (w : EvalWorld) (e : Bindings) :=
  ∀ pre p b rhs rest, arms = pre ++ .Arm p (some b) rhs :: rest →
    ∀ bound localEnv, __kayo_fn_match_pat p v .empty = .ok (some bound) →
      __kayo_fn_merge_str_maps e bound = .ok localEnv →
      ∃ result, __kayo_fn_eval_where_guard_fuel (fuel - pre.length - 1) b w localEnv = .ok result

theorem choose_arm (wf : Fits env defaultFuel xs (pat p v t))
    (ready : GuardsReady (k + 1) (.Arm p wh rhs :: arms) v w e) :
    ∃ result, Choice k p v w e wh result := by
  have merge (es : List (String × KVal)) (acc : Bindings) :
      ∃ out, __kayo_fn_merge_str_entries es acc = .ok out := by
    induction es generalizing acc with
    | nil => exact ⟨_, rfl⟩
    | cons entry _ ih => exact ih (acc.insert entry.1 entry.2)
  have run : ∃ opt, __kayo_fn_match_pat p v .empty = .ok opt := by
    have convert (o) (h : Returns defaultFuel (pat p v t) .empty o) :
        __kayo_fn_match_pat p v .empty = .ok o := by
      unfold __kayo_fn_match_pat __kayo_fn_match_pat_fuel
      simp only [Returns, pat] at h
      rw [h]; rfl
    rcases fits_safe wf .empty (fun _ _ => rfl) with ⟨h, _⟩ | ⟨_, h, _⟩
    all_goals exact ⟨_, convert _ h⟩
  obtain ⟨_ | bound, mat⟩ := run
  · exact ⟨_, .miss mat⟩
  obtain ⟨localEnv, g⟩ := merge bound.entries e
  have merged : __kayo_fn_merge_str_maps e bound = .ok localEnv := g
  cases wh with
  | none => exact ⟨_, .plain mat merged⟩
  | some b =>
    obtain ⟨_, guard⟩ := ready [] p b rhs arms rfl bound localEnv mat merged
    exact ⟨_, .guarded mat merged guard⟩

macro "dispatch_step" : tactic => `(tactic|
  (rw [eval_match_arms_eff_succ]
   simp only [__kayo_body_eval_match_arms_eff, KayoProg.run_bind, KayoBody.lift,
     KayoProg.run_lift, KayoProg.run_kLift, KayoProg.run_pure, eval_match_arms_eff_request_run,
     eval_expr_eff_request_run, eval_where_guard_request_run, *]))

theorem dispatch_choice {result} {effs : Bindings} (regular : __kayo_fn_is_temporal_pat p = none)
    (choice : Choice k p v w e wh result) :
    __kayo_fn_eval_match_arms_eff_fuel (k + 1) (.Arm p wh rhs :: arms) v w e effs =
      match result with
      | .error code => .ok (__kayo_fn_code_flow code, effs)
      | .ok none => __kayo_fn_eval_match_arms_eff_fuel k arms v w e effs
      | .ok (some locals) => __kayo_fn_eval_expr_eff_fuel k rhs w locals effs := by
  cases choice with
  | miss h => exact eval_match_arms_eff_miss _ _ _ _ _ _ _ _ _ regular h
  | plain h g => dispatch_step
  | guarded h g guard =>
    rcases result with code | (_ | locals) <;> dispatch_step

def Selected (fuel : Nat) (arms : List KMatchArm) (v : KVal) (w : EvalWorld) (e effs : Bindings)
    (result : Outcome (EvalFlow × Bindings)) :=
  ∃ pre p wh rhs rest locals, arms = pre ++ .Arm p wh rhs :: rest ∧
    Choice (fuel - pre.length - 1) p v w e wh (.ok (some locals)) ∧
    result = __kayo_fn_eval_expr_eff_fuel (fuel - pre.length - 1) rhs w locals effs

def GuardRefused (fuel : Nat) (arms : List KMatchArm) (v : KVal) (w : EvalWorld) (e : Bindings)
    (code : String) :=
  ∃ pre p b rhs rest, arms = pre ++ .Arm p (some b) rhs :: rest ∧
    Choice (fuel - pre.length - 1) p v w e (some b) (.error code)

def Dispatched (fuel : Nat) (arms : List KMatchArm) (v : KVal) (w : EvalWorld) (e effs : Bindings)
    (result : Outcome (EvalFlow × Bindings)) :=
  Selected fuel arms v w e effs result ∨
    ∃ code, GuardRefused fuel arms v w e code ∧ result = .ok (__kayo_fn_code_flow code, effs)

theorem dispatch_available {effs : Bindings} (core : CoreArms env v t arms) (avail : Available arms v)
    (fuel : arms.length ≤ k) (guards : GuardsReady k arms v w e) :
    Dispatched k arms v w e effs (__kayo_fn_eval_match_arms_eff_fuel k arms v w e effs) := by
  induction arms generalizing k with
  | nil => obtain ⟨_, _, _, mem, _⟩ := avail; contradiction
  | cons arm rest ih =>
    cases arm with
    | Arm p wh rhs =>
      cases k with
      | zero => simp at fuel
      | succ k =>
        obtain ⟨regular, _, wf⟩ := core _ _ _ (.head _)
        obtain ⟨result, choice⟩ := choose_arm wf guards
        rw [dispatch_choice regular choice]
        match result with
        | .error code =>
          cases wh with
          | none => cases choice
          | some b => exact .inr ⟨code, ⟨[], p, b, rhs, rest, rfl, choice⟩, rfl⟩
        | .ok (some out) => exact .inl ⟨[], p, wh, rhs, rest, out, rfl, choice, rfl⟩
        | .ok none =>
          have later : Available rest v := by
            obtain ⟨q, b, out, mem, r⟩ := avail
            rcases List.mem_cons.mp mem with same | tail
            · cases same
              cases choice with
              | miss h => rw [h] at r; cases r
            exact ⟨q, b, out, tail, r⟩
          have ready : GuardsReady k rest v w e := by
            intro pre q g b tail h
            simpa using guards (.Arm p wh rhs :: pre) q g b tail (by simp [h])
          rcases
            ih (fun _ _ _ m => core _ _ _ (.tail _ m)) later (Nat.le_of_succ_le_succ fuel) ready
            with ⟨pre, q, g, b, tail, out, eq, c, h⟩ | ⟨code, ⟨pre, q, g, b, tail, eq, c⟩, h⟩
          · exact .inl ⟨.Arm p wh rhs :: pre, q, g, b, tail, out, by simp [eq],
              by simpa using c, by simpa using h⟩
          · exact .inr ⟨code, ⟨.Arm p wh rhs :: pre, q, g, b, tail, by simp [eq], by simpa using c⟩, h⟩

variable {red : List UInt64}

theorem exhaustive_dispatch {effs : Bindings}
    (layout : ∀ rs, Normalizes arms rs → WellFormed env rs [t])
    (core : CoreArms env v t arms)
    (coverage : __kayo_fn_match_coverage arms env = .ok (true, red))
    (fuel : arms.length ≤ defaultFuel) (guards : GuardsReady defaultFuel arms v w e) :
    Dispatched defaultFuel arms v w e effs (__kayo_fn_eval_match_arms_eff arms v w e effs) := by
  obtain ⟨_, _, norm, mem, hit⟩ := match_coverage_sound layout coverage
  exact dispatch_available core (covered_arm_available core norm mem hit) fuel guards

def BodiesSafe (arms : List KMatchArm) (v : KVal) (w : EvalWorld) (e effs : Bindings) :=
  ∀ pre p wh rhs rest locals effs', arms = pre ++ .Arm p wh rhs :: rest →
    Choice (defaultFuel - pre.length - 1) p v w e wh (.ok (some locals)) →
    __kayo_fn_eval_expr_eff_fuel (defaultFuel - pre.length - 1) rhs w locals effs ≠
      .ok (.Refused "non-exhaustive-match", effs')

theorem exhaustive_check_never_non_exhaustive {effs effs' : Bindings}
    (layout : ∀ rs, Normalizes arms rs → WellFormed env rs [t])
    (core : CoreArms env v t arms)
    (coverage : __kayo_fn_match_coverage arms env = .ok (true, red))
    (fuel : arms.length ≤ defaultFuel) (guards : GuardsReady defaultFuel arms v w e)
    (safe : ¬ GuardRefused defaultFuel arms v w e "non-exhaustive-match")
    (bodies : BodiesSafe arms v w e effs) :
    Dispatched defaultFuel arms v w e effs (__kayo_fn_eval_match_arms_eff arms v w e effs) ∧
    __kayo_fn_eval_match_arms_eff arms v w e effs ≠ .ok (.Refused "non-exhaustive-match", effs') := by
  have dispatched := exhaustive_dispatch (effs := effs) layout core coverage fuel guards
  refine ⟨dispatched, ?_⟩
  rcases dispatched with ⟨pre, q, g, b, tail, out, eq, c, h⟩ | ⟨code, refused, h⟩
  · rw [h]
    exact bodies pre q g b tail out effs' eq c
  · rw [h]
    intro eq
    dsimp only [__kayo_fn_code_flow] at eq
    split at eq <;> cases eq
    exact safe refused

def boolArms := [arm .BoolTrue, arm .BoolFalse]

set_option maxRecDepth 8192 in
theorem boolean_dispatch (b : Bool) (w : EvalWorld) (e effs effs' : Bindings) :
    __kayo_fn_check_match_arms_static boolArms (some .Bool) emptyCheckEnv
      false false false .empty = .ok (.ok ()) ∧
    __kayo_fn_match_coverage boolArms emptyCheckEnv = .ok (true, []) ∧
    Selected defaultFuel boolArms (.Bool b) w e effs (__kayo_fn_eval_match_arms_eff boolArms (.Bool b) w e effs) ∧
    __kayo_fn_eval_match_arms_eff boolArms (.Bool b) w e effs ≠ .ok (.Refused "non-exhaustive-match", effs') := by
  have coverage : __kayo_fn_match_coverage boolArms emptyCheckEnv = .ok (true, []) := by
    decide +kernel
  have unguarded (pre p g rhs tail) (eq : boolArms = pre ++ .Arm p (some g) rhs :: tail) : False := by
    have mem : KMatchArm.Arm p (some g) rhs ∈ boolArms := eq ▸ List.mem_append_right _ (.head _)
    simp [boolArms, arm] at mem
  have safe (code) : ¬ GuardRefused defaultFuel boolArms (.Bool b) w e code := by
    rintro ⟨pre, p, g, rhs, tail, eq, _⟩
    exact unguarded pre p g rhs tail eq
  suffices Dispatched defaultFuel boolArms (.Bool b) w e effs
      (__kayo_fn_eval_match_arms_eff boolArms (.Bool b) w e effs) ∧
      __kayo_fn_eval_match_arms_eff boolArms (.Bool b) w e effs ≠ .ok (.Refused "non-exhaustive-match", effs') by
    exact ⟨rfl, coverage, this.1.resolve_right (fun ⟨code, h, _⟩ => safe code h), this.2⟩
  refine exhaustive_check_never_non_exhaustive
    (t := .node (if b then "true" else "false") [] []) ?_ ?_ coverage (by decide) ?_ (safe _) ?_
  · intro rows norm
    cases norm with
    | cons a g tail =>
      cases tail with
      | cons a' g' tail =>
        cases tail
        cases a; cases a'; cases g; cases g'
        apply WellFormed.cons
        · intro hs col
          cases col
          right
          refine ⟨by decide +kernel, ?_⟩
          intro fam eq
          cases eq
          refine ⟨by decide, ?_⟩
          intro cs c
          cases c; cases b <;> decide
        · intro p ps flag xs mem head
          simp at mem
          rcases mem with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ <;>
            cases b <;> cases head <;> exact ⟨rfl, fun _ _ _ => rfl⟩
        · intro ar ns shape hs col mem
          have plain : kayoStrStartsWith (if b then "true" else "false") "%" = false := by
            cases b <;> decide +kernel
          simp only [__kayo_fn_head_arity_names, Bind.bind, KayoRes.bind, pure, plain,
            Bool.false_eq_true, ↓reduceIte] at shape
          cases b <;> cases shape <;> exact ⟨rfl, rfl⟩
        · intro ds d; cases d; exact .nil (by simp)
        · intro ar ds len sp
          have : ar = 0 := UInt64.toNat_inj.mp len
          subst ar
          cases b <;> cases sp <;> exact .nil (by simp [kayoListTake])
  · intro p wh rhs mem
    simp [boolArms, arm] at mem
    rcases mem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, [], .yes⟩
    · exact ⟨rfl, [], .no⟩
  · exact fun pre p g rhs tail eq => (unguarded pre p g rhs tail eq).elim
  · intro pre p wh rhs tail locals effs'' eq _
    have mem : KMatchArm.Arm p wh rhs ∈ boolArms := eq ▸ List.mem_append_right _ (.head _)
    simp [boolArms, arm] at mem
    have unit : rhs = .Unit := mem.elim (·.2.2) (·.2.2)
    subst rhs
    cases defaultFuel - pre.length - 1 <;> intro h <;> cases h

end KayoLangProofs
