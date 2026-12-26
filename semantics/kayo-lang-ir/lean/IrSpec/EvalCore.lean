module
public import IrSpec.EvalCoreDecls
public import IrSpec.EvalCoreCmp
public import IrSpec.EvalCoreCanon
public import IrSpec.Types
public import IrSpec.CoreAst
public import IrSpec.Limits

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.IrSpec
def __kayo_fn_bind (env : Env) (v : VarId) (x : CoreVal) : KayoRes Env :=
  (do let __k_lv_0 ← (pure v); (match __k_lv_0 with | VarId.Id __k_cv_1 => (let i := __k_cv_1; (pure ({ env with locals := (KayoMap.insert (env).locals i x) } : Env)))))
def __kayo_fn_bit_binder_width (w : Int) : String :=
  (if (decide (w ≤ (8 : Int))) then "U8" else (if (decide (w ≤ (16 : Int))) then "U16" else (if (decide (w ≤ (32 : Int))) then "U32" else (if (decide (w ≤ (64 : Int))) then "U64" else (if (decide (w ≤ (256 : Int))) then "U256" else "Int")))))
def __kayo_fn_bit_part_width (part : BitPart) : KayoRes Int :=
  (match part with | (BitPart.Lit _ k) | (BitPart.Take _ k) => (pure k))
@[expose] section
inductive kayo_fw_pow2In where
  | call_fw_pow2 (k : Int)
inductive kayo_fw_pow2Out where
  | ret_fw_pow2 : Int → kayo_fw_pow2Out
abbrev __kayo_req_fw_pow2 {ε : Type} (k : Int) : KayoBody kayo_fw_pow2In kayo_fw_pow2Out ε Int :=
  KayoBody.bind (KayoBody.request (.call_fw_pow2 k)) fun
    | .ret_fw_pow2 v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fw_pow2 (k : Int) : KayoBody kayo_fw_pow2In kayo_fw_pow2Out Empty Int :=
  (if (decide (k <= (0 : Int))) then (pure (1 : Int)) else (do let __k_b_1 ← (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kSub k (1 : Int))); (__kayo_req_fw_pow2 __k_arg_0)); KayoLift.kLift (KayoInt.kMul (2 : Int) __k_b_1)))
def kayo_fw_pow2_body : kayo_fw_pow2In → KayoBody kayo_fw_pow2In kayo_fw_pow2Out Empty kayo_fw_pow2Out
  | .call_fw_pow2 k => do let v ← __kayo_body_fw_pow2 k; pure (.ret_fw_pow2 v)
def kayo_fw_pow2_step (r : kayo_fw_pow2In → Outcome kayo_fw_pow2Out) (s : kayo_fw_pow2In) := (kayo_fw_pow2_body s).run r
theorem kayo_fw_pow2_fuel_mono : FuelMono (runFuel kayo_fw_pow2_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fw_pow2_body)
def __kayo_fn_fw_pow2_fuel (fuel : Nat) (k : Int) : Outcome Int := do
  match ← runFuel kayo_fw_pow2_step fuel (.call_fw_pow2 k) with
  | .ret_fw_pow2 v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fw_pow2 := @__kayo_fn_fw_pow2_fuel
def __kayo_fn_fw_pow2 (k : Int) : Outcome Int := __kayo_fn_fw_pow2_fuel defaultFuel k
end
def __kayo_fn_lookup (env : Env) (v : VarId) : KayoRes (Option CoreVal) :=
  (do let __k_lv_0 ← (pure v); (match __k_lv_0 with | VarId.Id __k_cv_1 => (let i := __k_cv_1; (pure (KayoMap.get (env).locals i)))))
def __kayo_fn_bit_patterns (parts : (List BitPart)) (n : Int) (env : Env) : Outcome (Option Env) :=
  ((match parts with | [] => (pure (Option.some env)) | (part :: rest) => (do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_bit_part_width part)); (let w := __k_lv_0; (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_fw_pow2 w)); (let base := __k_lv_1; (do let __k_lv_2 ← (KayoLift.kLift (KayoInt.kRem n base)); (let digit := __k_lv_2; (match part with | (BitPart.Lit x _) => (if (digit == x) then (do let __k_arg_3 ← (KayoLift.kLift (KayoInt.kDiv n base)); KayoBody.lift (__kayo_fn_bit_patterns rest __k_arg_3 env)) else (pure Option.none)) | (BitPart.Take v _) => (let cell := (CoreVal.Num (__kayo_fn_bit_binder_width w) digit); (do let __k_scrut_5 ← (KayoLift.kLift (__kayo_fn_lookup env v)); (match __k_scrut_5 with | (Option.some prev) => (if (prev == cell) then (do let __k_arg_6 ← (KayoLift.kLift (KayoInt.kDiv n base)); KayoBody.lift (__kayo_fn_bit_patterns rest __k_arg_6 env)) else (pure Option.none)) | Option.none => (do let __k_arg_7 ← (KayoLift.kLift (KayoInt.kDiv n base)); let __k_arg_8 ← (KayoLift.kLift (__kayo_fn_bind env v cell)); KayoBody.lift (__kayo_fn_bit_patterns rest __k_arg_7 __k_arg_8))))))))))))) : KayoBody Unit Unit Empty (Option Env)).run (fun _ => .timeout)
def __kayo_fn_f32_val (x : KayoF32) : CoreVal :=
  Id.run ((pure (CoreVal.Float "F32" (Int.ofNat (KayoF32.toBits x).toNat))) : Id CoreVal)
def __kayo_fn_f64_val (x : KayoF64) : CoreVal :=
  Id.run ((pure (CoreVal.Float "F64" (Int.ofNat (KayoF64.toBits x).toNat))) : Id CoreVal)
def __kayo_fn_float_f32 (bits : Int) : KayoF32 :=
  Id.run ((pure (KayoF32.fromBits (UInt32.ofNat (UInt64.ofInt bits).toNat))) : Id KayoF32)
def __kayo_fn_float_f64 (bits : Int) : KayoF64 :=
  Id.run ((pure (KayoF64.fromBits (UInt64.ofInt bits))) : Id KayoF64)
def __kayo_fn_canon_float_val (w : String) (bits : Int) : CoreVal :=
  (if (w == "F32") then (__kayo_fn_f32_val (__kayo_fn_float_f32 bits)) else (__kayo_fn_f64_val (__kayo_fn_float_f64 bits)))
def __kayo_fn_number (n : Signed) : Int :=
  (match n with | (Signed.Positive x) => x | (Signed.Negative x) => (((0 : Int) : Int) - x))
def __kayo_checked_number (n : Signed) : KayoRes Int :=
  (match n with | (Signed.Positive x) => (pure x) | (Signed.Negative x) => (KayoLift.kLift (KayoInt.kSub (0 : Int) x)))
@[expose] section
inductive kayo_acceptsIn where
  | call_accepts (p : CorePat) (x : CoreVal) (env : Env)
  | call_fields_match (ps : (List FieldPat)) (fs : (KayoMap String CoreVal)) (env : Env)
  | call_patterns (ps : (List CorePat)) (vs : (List CoreVal)) (env : Env)
inductive kayo_acceptsOut where
  | ret_accepts : (Option Env) → kayo_acceptsOut
  | ret_fields_match : (Option Env) → kayo_acceptsOut
  | ret_patterns : (Option Env) → kayo_acceptsOut
abbrev __kayo_req_accepts {ε : Type} (p : CorePat) (x : CoreVal) (env : Env) : KayoBody kayo_acceptsIn kayo_acceptsOut ε (Option Env) :=
  KayoBody.bind (KayoBody.request (.call_accepts p x env)) fun
    | .ret_accepts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_fields_match {ε : Type} (ps : (List FieldPat)) (fs : (KayoMap String CoreVal)) (env : Env) : KayoBody kayo_acceptsIn kayo_acceptsOut ε (Option Env) :=
  KayoBody.bind (KayoBody.request (.call_fields_match ps fs env)) fun
    | .ret_fields_match v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_patterns {ε : Type} (ps : (List CorePat)) (vs : (List CoreVal)) (env : Env) : KayoBody kayo_acceptsIn kayo_acceptsOut ε (Option Env) :=
  KayoBody.bind (KayoBody.request (.call_patterns ps vs env)) fun
    | .ret_patterns v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_accepts (p : CorePat) (x : CoreVal) (env : Env) : KayoBody kayo_acceptsIn kayo_acceptsOut Empty (Option Env) :=
  KayoBody.finish ((let yes := (Option.some env); (let __k_scrut_1 := (p, x); (match __k_scrut_1 with | ((CorePat.Wild ), _) => (pure yes) | _ => (match __k_scrut_1 with | ((CorePat.Bind v), _) => (do let __k_arg_2 ← (KayoLift.kLift (__kayo_fn_bind env v x)); pure (Option.some __k_arg_2)) | _ => (match __k_scrut_1 with | ((CorePat.EqVar v), _) => (do let __k_if_5 ← (do let __k_cmp_4 ← (do let __k_tr_3 ← (KayoLift.kLift (__kayo_fn_lookup env v)); KayoBody.opt __k_tr_3); pure (__k_cmp_4 == x)); if __k_if_5 then (pure yes) else (pure Option.none)) | _ => (match __k_scrut_1 with | ((CorePat.At v sub), _) => (do let __k_scrut_6 ← (KayoLift.kLift (__kayo_fn_lookup env v)); (match __k_scrut_6 with | (Option.some prev) => (if (prev == x) then ((__kayo_req_accepts sub x env)) else (pure Option.none)) | Option.none => (do let __k_arg_7 ← (KayoLift.kLift (__kayo_fn_bind env v x)); (__kayo_req_accepts sub x __k_arg_7)))) | _ => (match __k_scrut_1 with | ((CorePat.Or a b), _) => (do let __k_scrut_8 ← ((__kayo_req_accepts a x env)); (match __k_scrut_8 with | Option.none => ((__kayo_req_accepts b x env)) | other => (pure other))) | _ => (match __k_scrut_1 with | ((CorePat.Bits parts), (CoreVal.Num w n)) => (if (w == "Int") then (pure Option.none) else (KayoBody.lift (__kayo_fn_bit_patterns (parts).reverse n env))) | _ => (match __k_scrut_1 with | ((CorePat.Num n), (CoreVal.Num _ i)) => (do let __k_if_10 ← (do let __k_cmp_9 ← (KayoLift.kLift (__kayo_checked_number n)); pure (__k_cmp_9 == i)); if __k_if_10 then (pure yes) else (pure Option.none)) | _ => (match __k_scrut_1 with | ((CorePat.Float w b), (CoreVal.Float vw vb)) => (do let __k_if_11 ← (if (w == vw) then (pure ((__kayo_fn_canon_float_val w b) == (CoreVal.Float vw vb))) else pure false); if __k_if_11 then (pure yes) else (pure Option.none)) | _ => (match __k_scrut_1 with | ((CorePat.True ), (CoreVal.Bool true)) | ((CorePat.False ), (CoreVal.Bool false)) => (pure yes) | _ => (match __k_scrut_1 with | ((CorePat.Text s), (CoreVal.Text t)) => (if ((kayoStrUnescapeLit s) == t) then (pure yes) else (pure Option.none)) | _ => (match __k_scrut_1 with | ((CorePat.Pair a b), (CoreVal.Pair l r)) => (do let __k_arg_13 ← (do let __k_tr_12 ← ((__kayo_req_accepts a l env)); KayoBody.opt __k_tr_12); (__kayo_req_accepts b r __k_arg_13)) | _ => (match __k_scrut_1 with | ((CorePat.Some a), (CoreVal.Opt (Option.some v))) | ((CorePat.Ok a), (CoreVal.Outcome (Except.ok v))) | ((CorePat.Err a), (CoreVal.Outcome (Except.error v))) => ((__kayo_req_accepts a v env)) | _ => (match __k_scrut_1 with | ((CorePat.None ), (CoreVal.Opt Option.none)) | ((CorePat.Nil ), (CoreVal.Seq [])) => (pure yes) | _ => (match __k_scrut_1 with | ((CorePat.Single a), (CoreVal.Seq [v])) => ((__kayo_req_accepts a v env)) | _ => (match __k_scrut_1 with | ((CorePat.Cons h t), (CoreVal.Seq (v :: vs))) => (do let __k_arg_15 ← (do let __k_tr_14 ← ((__kayo_req_accepts h v env)); KayoBody.opt __k_tr_14); (__kayo_req_accepts t (CoreVal.Seq vs) __k_arg_15)) | _ => (let __k_next_26 : Unit → KayoBody _ _ _ _ := fun _ => (let __k_next_17 : Unit → KayoBody _ _ _ _ := fun _ => (match __k_scrut_1 with | ((CorePat.Record n ps), (CoreVal.Record m fs)) => (do let __k_if_16 ← (if (n == "_") then pure true else (pure (n == m))); if __k_if_16 then ((__kayo_req_fields_match ps fs env)) else (pure Option.none)) | _ => (match __k_scrut_1 with | _ => (pure Option.none))); (let __k_p1_18 := (__k_scrut_1).1; let __k_p2_19 := (__k_scrut_1).2; (match __k_p1_18 with | CorePat.Variant __k_cv_23 __k_cv_24 __k_cv_25 => (let n := __k_cv_23; (let k := __k_cv_24; (let ps := __k_cv_25; (match __k_p2_19 with | CoreVal.Variant __k_cv_20 __k_cv_21 __k_cv_22 => (if __k_cv_20 == n then (if __k_cv_21 == k then (let fs := __k_cv_22; ((__kayo_req_fields_match ps fs env))) else (__k_next_17 ())) else (__k_next_17 ())) | _ => (__k_next_17 ()))))) | _ => (__k_next_17 ())))); (let __k_p1_27 := (__k_scrut_1).1; let __k_p2_28 := (__k_scrut_1).2; (match __k_p1_27 with | CorePat.Ctor __k_cv_32 __k_cv_33 __k_cv_34 => (let n := __k_cv_32; (let k := __k_cv_33; (let ps := __k_cv_34; (match __k_p2_28 with | CoreVal.Ctor __k_cv_29 __k_cv_30 __k_cv_31 => (if __k_cv_29 == n then (if __k_cv_30 == k then (let vs := __k_cv_31; ((__kayo_req_patterns ps vs env))) else (__k_next_26 ())) else (__k_next_26 ())) | _ => (__k_next_26 ()))))) | _ => (__k_next_26 ()))))))))))))))))))))) : KayoBody kayo_acceptsIn kayo_acceptsOut Unit (Option Env)) (fun _ => Option.none)
def __kayo_body_fields_match (ps : (List FieldPat)) (fs : (KayoMap String CoreVal)) (env : Env) : KayoBody kayo_acceptsIn kayo_acceptsOut Empty (Option Env) :=
  KayoBody.finish ((match ps with | [] => (pure (Option.some env)) | ((FieldPat.Rest ) :: rest) => ((__kayo_req_fields_match rest fs env)) | ((FieldPat.Field k p) :: rest) => (do let __k_arg_3 ← (do let __k_tr_0 ← (do let __k_arg_2 ← (do let __k_tr_1 ← (pure (KayoMap.get fs k)); KayoBody.opt __k_tr_1); (__kayo_req_accepts p __k_arg_2 env)); KayoBody.opt __k_tr_0); (__kayo_req_fields_match rest fs __k_arg_3))) : KayoBody kayo_acceptsIn kayo_acceptsOut Unit (Option Env)) (fun _ => Option.none)
def __kayo_body_patterns (ps : (List CorePat)) (vs : (List CoreVal)) (env : Env) : KayoBody kayo_acceptsIn kayo_acceptsOut Empty (Option Env) :=
  KayoBody.finish ((let __k_scrut_0 := (ps, vs); (match __k_scrut_0 with | ([], []) => (pure (Option.some env)) | ((p :: more), (x :: xs)) => (do let __k_arg_2 ← (do let __k_tr_1 ← ((__kayo_req_accepts p x env)); KayoBody.opt __k_tr_1); (__kayo_req_patterns more xs __k_arg_2)) | _ => (pure Option.none))) : KayoBody kayo_acceptsIn kayo_acceptsOut Unit (Option Env)) (fun _ => Option.none)
def kayo_accepts_body : kayo_acceptsIn → KayoBody kayo_acceptsIn kayo_acceptsOut Empty kayo_acceptsOut
  | .call_accepts p x env => do let v ← __kayo_body_accepts p x env; pure (.ret_accepts v)
  | .call_fields_match ps fs env => do let v ← __kayo_body_fields_match ps fs env; pure (.ret_fields_match v)
  | .call_patterns ps vs env => do let v ← __kayo_body_patterns ps vs env; pure (.ret_patterns v)
def kayo_accepts_step (r : kayo_acceptsIn → Outcome kayo_acceptsOut) (s : kayo_acceptsIn) := (kayo_accepts_body s).run r
theorem kayo_accepts_fuel_mono : FuelMono (runFuel kayo_accepts_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_accepts_body)
theorem kayo_accepts_step_eq (__r : kayo_acceptsIn → Outcome kayo_acceptsOut) (p : CorePat) (x : CoreVal) (env : Env) :
    kayo_accepts_step __r (.call_accepts p x env) =
      KayoProg.run (do let v ← __kayo_body_accepts p x env; pure (.ret_accepts v)) __r := rfl
abbrev kayo_fields_matchIn := kayo_acceptsIn
abbrev kayo_fields_matchOut := kayo_acceptsOut
abbrev kayo_fields_match_step := kayo_accepts_step
theorem kayo_fields_match_fuel_mono : FuelMono (runFuel kayo_fields_match_step) := kayo_accepts_fuel_mono
theorem kayo_fields_match_step_eq (__r : kayo_acceptsIn → Outcome kayo_acceptsOut) (ps : (List FieldPat)) (fs : (KayoMap String CoreVal)) (env : Env) :
    kayo_fields_match_step __r (.call_fields_match ps fs env) =
      KayoProg.run (do let v ← __kayo_body_fields_match ps fs env; pure (.ret_fields_match v)) __r := rfl
abbrev kayo_patternsIn := kayo_acceptsIn
abbrev kayo_patternsOut := kayo_acceptsOut
abbrev kayo_patterns_step := kayo_accepts_step
theorem kayo_patterns_fuel_mono : FuelMono (runFuel kayo_patterns_step) := kayo_accepts_fuel_mono
theorem kayo_patterns_step_eq (__r : kayo_acceptsIn → Outcome kayo_acceptsOut) (ps : (List CorePat)) (vs : (List CoreVal)) (env : Env) :
    kayo_patterns_step __r (.call_patterns ps vs env) =
      KayoProg.run (do let v ← __kayo_body_patterns ps vs env; pure (.ret_patterns v)) __r := rfl
def __kayo_fn_accepts_fuel (fuel : Nat) (p : CorePat) (x : CoreVal) (env : Env) : Outcome (Option Env) := do
  match ← runFuel kayo_accepts_step fuel (.call_accepts p x env) with
  | .ret_accepts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_accepts := @__kayo_fn_accepts_fuel
def __kayo_fn_accepts (p : CorePat) (x : CoreVal) (env : Env) : Outcome (Option Env) := __kayo_fn_accepts_fuel defaultFuel p x env
def __kayo_fn_fields_match_fuel (fuel : Nat) (ps : (List FieldPat)) (fs : (KayoMap String CoreVal)) (env : Env) : Outcome (Option Env) := do
  match ← runFuel kayo_accepts_step fuel (.call_fields_match ps fs env) with
  | .ret_fields_match v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fields_match := @__kayo_fn_fields_match_fuel
def __kayo_fn_fields_match (ps : (List FieldPat)) (fs : (KayoMap String CoreVal)) (env : Env) : Outcome (Option Env) := __kayo_fn_fields_match_fuel defaultFuel ps fs env
def __kayo_fn_patterns_fuel (fuel : Nat) (ps : (List CorePat)) (vs : (List CoreVal)) (env : Env) : Outcome (Option Env) := do
  match ← runFuel kayo_accepts_step fuel (.call_patterns ps vs env) with
  | .ret_patterns v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_patterns := @__kayo_fn_patterns_fuel
def __kayo_fn_patterns (ps : (List CorePat)) (vs : (List CoreVal)) (env : Env) : Outcome (Option Env) := __kayo_fn_patterns_fuel defaultFuel ps vs env
end
def __kayo_fn_lower (w : String) : Int :=
  (if (w == "I64") then ((-9223372036854775808) : Int) else (0 : Int))
def __kayo_fn_modulus (w : String) : Int :=
  Id.run ((match w with | "U8" => (pure (256 : Int)) | "U16" => (pure (65536 : Int)) | "U32" => (pure (4294967296 : Int)) | "I64" | "U64" => (pure (18446744073709551616 : Int)) | "U256" => (pure ((115792089237316195423570985008687907853269984665640564039457584007913129639936 : Int))) | _ => (pure (0 : Int))) : Id Int)
@[expose] def __kayo_fn_residue (n : Int) (lo : Int) (m : Int) : Int :=
  (if (m == (0 : Int)) then n else ((lo : Int) + ((((n : Int) - lo) : Int) % m)))
@[expose] def __kayo_checked_residue (n : Int) (lo : Int) (m : Int) : KayoRes Int :=
  (if (m == (0 : Int)) then (pure n) else (do let __k_b_1 ← (do let __k_a_0 ← (KayoLift.kLift (KayoInt.kSub n lo)); KayoLift.kLift (KayoInt.kRem __k_a_0 m)); KayoLift.kLift (KayoInt.kAdd lo __k_b_1)))
def __kayo_fn_cast (w : String) (n : Int) : CoreVal :=
  (CoreVal.Num w (__kayo_fn_residue n (__kayo_fn_lower w) (__kayo_fn_modulus w)))
def __kayo_checked_cast (w : String) (n : Int) : KayoRes CoreVal :=
  (do let __k_ca_0 ← (KayoLift.kLift (__kayo_checked_residue n (__kayo_fn_lower w) (__kayo_fn_modulus w))); pure (CoreVal.Num w __k_ca_0))
@[expose] section
inductive kayo_annotateIn where
  | call_annotate (t : CoreTy) (v : CoreVal)
inductive kayo_annotateOut where
  | ret_annotate : CoreVal → kayo_annotateOut
abbrev __kayo_req_annotate {ε : Type} (t : CoreTy) (v : CoreVal) : KayoBody kayo_annotateIn kayo_annotateOut ε CoreVal :=
  KayoBody.bind (KayoBody.request (.call_annotate t v)) fun
    | .ret_annotate v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_annotate (t : CoreTy) (v : CoreVal) : KayoBody kayo_annotateIn kayo_annotateOut Empty CoreVal :=
  (let __k_scrut_0 := (t, v); (match __k_scrut_0 with | ((CoreTy.Atom w), (CoreVal.Num _ n)) => (do let __k_if_1 ← (if (w == "Int") then pure true else (pure ((__kayo_fn_modulus w) != (0 : Int)))); if __k_if_1 then (KayoLift.kLift (__kayo_checked_cast w n)) else (pure v)) | ((CoreTy.App "Pair" (a :: [b])), (CoreVal.Pair x y)) => (do let __k_ca_2 ← ((__kayo_req_annotate a x)); let __k_ca_3 ← ((__kayo_req_annotate b y)); pure (CoreVal.Pair __k_ca_2 __k_ca_3)) | ((CoreTy.App "List" [a]), (CoreVal.Seq xs)) => (do let __k_ca_8 ← (do let __k_fl_4 ← (pure xs); let __k_fi_5 ← (pure ([] : List CoreVal)); __k_fl_4.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_7 ← ((__kayo_req_annotate a x)); pure (__fold_acc_0 ++ [__k_e_7])))) __k_fi_5); pure (CoreVal.Seq __k_ca_8)) | ((CoreTy.App "Option" [a]), (CoreVal.Opt (Option.some x))) => (do let __k_ca_10 ← (do let __k_arg_9 ← ((__kayo_req_annotate a x)); pure (Option.some __k_arg_9)); pure (CoreVal.Opt __k_ca_10)) | ((CoreTy.App "Result" (a :: [_])), (CoreVal.Outcome (Except.ok x))) => (do let __k_ca_12 ← (do let __k_arg_11 ← ((__kayo_req_annotate a x)); pure (Except.ok __k_arg_11)); pure (CoreVal.Outcome __k_ca_12)) | ((CoreTy.App "Result" (_ :: [b])), (CoreVal.Outcome (Except.error x))) => (do let __k_ca_14 ← (do let __k_arg_13 ← ((__kayo_req_annotate b x)); pure (Except.error __k_arg_13)); pure (CoreVal.Outcome __k_ca_14)) | _ => (pure v)))
def kayo_annotate_body : kayo_annotateIn → KayoBody kayo_annotateIn kayo_annotateOut Empty kayo_annotateOut
  | .call_annotate t v => do let v ← __kayo_body_annotate t v; pure (.ret_annotate v)
def kayo_annotate_step (r : kayo_annotateIn → Outcome kayo_annotateOut) (s : kayo_annotateIn) := (kayo_annotate_body s).run r
theorem kayo_annotate_fuel_mono : FuelMono (runFuel kayo_annotate_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_annotate_body)
def __kayo_fn_annotate_fuel (fuel : Nat) (t : CoreTy) (v : CoreVal) : Outcome CoreVal := do
  match ← runFuel kayo_annotate_step fuel (.call_annotate t v) with
  | .ret_annotate v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_annotate := @__kayo_fn_annotate_fuel
def __kayo_fn_annotate (t : CoreTy) (v : CoreVal) : Outcome CoreVal := __kayo_fn_annotate_fuel defaultFuel t v
end
@[expose] def __kayo_fn_annotate_core_val (t : CoreTy) (v : CoreVal) : Outcome CoreVal :=
  ((KayoBody.lift (__kayo_fn_annotate t v)) : KayoBody Unit Unit Empty CoreVal).run (fun _ => .timeout)
def __kayo_fn_bit_op (op : String) (w : String) (a : Int) (b : Int) : (Except Exit CoreVal) :=
  Id.run ((let x := (kayoIntToU256 a); (let y := (kayoIntToU256 b); (do let __k_lv_2 : Int ← (if (w == "U256") then (pure (256 : Int)) else (pure (64 : Int))); (let limit := __k_lv_2; (do let __k_lv_4 ← (do let __k_iv_3 ← (if (decide (b < (0 : Int))) then (pure (0 : Int)) else (if (decide (b > limit)) then (pure limit) else (pure b))); pure (kayoIntToU256 __k_iv_3)); (let k := __k_lv_4; (do let __k_lv_5 ← (match op with | "BitAnd" => (pure (KayoInt.kBitAnd x y)) | "BitOr" => (pure (KayoInt.kBitOr x y)) | "BitXor" => (pure (KayoInt.kBitXor x y)) | "Shl" => (pure (KayoInt.kShl x (KayoInt.kToNat k))) | "Shr" => (pure (KayoInt.kShr x (KayoInt.kToNat k))) | _ => (pure x)); (let bits := __k_lv_5; (do let __k_if_6 ← (if (op == "Shr") then (pure (decide (a < (0 : Int)))) else pure false); if __k_if_6 then (pure (Except.ok (__kayo_fn_cast w ((a : Int) / (Int.ofNat (KayoInt.kShl (KayoU256.ofNat (1 : UInt64).toNat) (KayoInt.kToNat k)).val))))) else (pure (Except.ok (__kayo_fn_cast w (Int.ofNat bits.val))))))))))))) : Id (Except Exit CoreVal))
def __kayo_checked_bit_op (op : String) (w : String) (a : Int) (b : Int) : KayoRes (Except Exit CoreVal) :=
  (let x := (kayoIntToU256 a); (let y := (kayoIntToU256 b); (do let __k_lv_2 : Int ← (if (w == "U256") then (pure (256 : Int)) else (pure (64 : Int))); (let limit := __k_lv_2; (do let __k_lv_4 ← (do let __k_iv_3 ← (if (decide (b < (0 : Int))) then (pure (0 : Int)) else (if (decide (b > limit)) then (pure limit) else (pure b))); pure (kayoIntToU256 __k_iv_3)); (let k := __k_lv_4; (do let __k_lv_5 ← (match op with | "BitAnd" => (pure (KayoInt.kBitAnd x y)) | "BitOr" => (pure (KayoInt.kBitOr x y)) | "BitXor" => (pure (KayoInt.kBitXor x y)) | "Shl" => (pure (KayoInt.kShl x (KayoInt.kToNat k))) | "Shr" => (pure (KayoInt.kShr x (KayoInt.kToNat k))) | _ => (pure x)); (let bits := __k_lv_5; (do let __k_if_6 ← (if (op == "Shr") then (pure (decide (a < (0 : Int)))) else pure false); if __k_if_6 then (do let __k_arg_8 ← (do let __k_arg_7 ← (KayoLift.kLift (KayoInt.kDiv a (Int.ofNat (KayoInt.kShl (KayoU256.ofNat (1 : UInt64).toNat) (KayoInt.kToNat k)).val))); KayoLift.kLift (__kayo_checked_cast w __k_arg_7)); pure (Except.ok __k_arg_8)) else (do let __k_arg_9 ← (KayoLift.kLift (__kayo_checked_cast w (Int.ofNat bits.val))); pure (Except.ok __k_arg_9)))))))))))
def __kayo_fn_checked (w : String) (n : Int) : (Except Exit CoreVal) :=
  Id.run ((let lo := (__kayo_fn_lower w); (let m := (__kayo_fn_modulus w); (do let __k_if_2 ← (if (m != (0 : Int)) then (pure (decide (n < lo))) else pure false); if __k_if_2 then (pure (Except.error (Exit.Fault "int-underflow"))) else (do let __k_if_3 ← (if (m != (0 : Int)) then (pure (decide (n >= ((lo : Int) + m)))) else pure false); if __k_if_3 then (pure (Except.error (Exit.Fault "int-overflow"))) else (pure (Except.ok (CoreVal.Num w n))))))) : Id (Except Exit CoreVal))
def __kayo_checked_checked (w : String) (n : Int) : KayoRes (Except Exit CoreVal) :=
  (let lo := (__kayo_fn_lower w); (let m := (__kayo_fn_modulus w); (do let __k_if_2 ← (if (m != (0 : Int)) then (pure (decide (n < lo))) else pure false); if __k_if_2 then (pure (Except.error (Exit.Fault "int-underflow"))) else (do let __k_if_4 ← (if (m != (0 : Int)) then (do let __k_cmp_3 ← (KayoLift.kLift (KayoInt.kAdd lo m)); pure (decide (n >= __k_cmp_3))) else pure false); if __k_if_4 then (pure (Except.error (Exit.Fault "int-overflow"))) else (pure (Except.ok (CoreVal.Num w n)))))))
def __kayo_fn_float_arith (op : String) (w : String) (a : Int) (b : Int) : CoreVal :=
  Id.run ((if (w == "F32") then (let x := (__kayo_fn_float_f32 a); (let y := (__kayo_fn_float_f32 b); (do let __k_arg_2 ← (match op with | "Add" => (pure (KayoF32.add x y)) | "Sub" => (pure (KayoF32.sub x y)) | "Mul" => (pure (KayoF32.mul x y)) | "Div" => (pure (KayoF32.div x y)) | _ => (pure (KayoF32.rem x y))); pure (__kayo_fn_f32_val __k_arg_2)))) else (let x := (__kayo_fn_float_f64 a); (let y := (__kayo_fn_float_f64 b); (do let __k_arg_5 ← (match op with | "Add" => (pure (KayoF64.add x y)) | "Sub" => (pure (KayoF64.sub x y)) | "Mul" => (pure (KayoF64.mul x y)) | "Div" => (pure (KayoF64.div x y)) | _ => (pure (KayoF64.rem x y))); pure (__kayo_fn_f64_val __k_arg_5))))) : Id CoreVal)
def __kayo_fn_float_total_order_key (w : String) (bits : Int) : Int :=
  Id.run ((if (w == "F32") then (if (decide (bits >= (2147483648 : Int))) then (pure (((4294967295 : Int) : Int) - bits)) else (pure ((bits : Int) + (2147483648 : Int)))) else (if (decide (bits >= (9223372036854775808 : Int))) then (pure (((18446744073709551615 : Int) : Int) - bits)) else (pure ((bits : Int) + (9223372036854775808 : Int))))) : Id Int)
def __kayo_checked_float_total_order_key (w : String) (bits : Int) : KayoRes Int :=
  (if (w == "F32") then (if (decide (bits >= (2147483648 : Int))) then (KayoLift.kLift (KayoInt.kSub (4294967295 : Int) bits)) else (KayoLift.kLift (KayoInt.kAdd bits (2147483648 : Int)))) else (if (decide (bits >= (9223372036854775808 : Int))) then (KayoLift.kLift (KayoInt.kSub (18446744073709551615 : Int) bits)) else (KayoLift.kLift (KayoInt.kAdd bits (9223372036854775808 : Int)))))
def __kayo_fn_binary (op : String) (mode : String) (x : CoreVal) (y : CoreVal) : (Except Exit CoreVal) :=
  Id.run ((let __k_scrut_0 := (op, (x, y)); (match __k_scrut_0 with | ("Eq", (_, _)) => (pure (Except.ok (CoreVal.Bool (x == y)))) | ("Ne", (_, _)) => (pure (Except.ok (CoreVal.Bool (x != y)))) | ("Concat", ((CoreVal.Seq a), (CoreVal.Seq b))) => (pure (Except.ok (CoreVal.Seq (KayoConcat.kConcat a b)))) | ("Concat", ((CoreVal.Raw a), (CoreVal.Raw b))) => (pure (Except.ok (CoreVal.Raw (KayoConcat.kConcat a b)))) | ("Concat", ((CoreVal.Text a), (CoreVal.Text b))) => (pure (Except.ok (CoreVal.Text (KayoConcat.kConcat a b)))) | (_, ((CoreVal.Float w a), (CoreVal.Float _ b))) => (match op with | "Add" | "Sub" | "Mul" | "Div" | "Rem" => (pure (Except.ok (__kayo_fn_float_arith op w a b))) | "Lt" => (pure (Except.ok (CoreVal.Bool (decide ((__kayo_fn_float_total_order_key w a) < (__kayo_fn_float_total_order_key w b)))))) | "Le" => (pure (Except.ok (CoreVal.Bool (decide ((__kayo_fn_float_total_order_key w a) <= (__kayo_fn_float_total_order_key w b)))))) | "Gt" => (pure (Except.ok (CoreVal.Bool (decide ((__kayo_fn_float_total_order_key w a) > (__kayo_fn_float_total_order_key w b)))))) | "Ge" => (pure (Except.ok (CoreVal.Bool (decide ((__kayo_fn_float_total_order_key w a) >= (__kayo_fn_float_total_order_key w b)))))) | _ => (pure (Except.error (Exit.Fault "type-mismatch-binop")))) | (_, ((CoreVal.Num _ a), (CoreVal.Num _ b))) => (match op with | "Add" => (pure (__kayo_fn_checked mode ((a : Int) + b))) | "Sub" => (pure (__kayo_fn_checked mode ((a : Int) - b))) | "Mul" => (pure (__kayo_fn_checked mode ((a : Int) * b))) | "Div" => (if (b == (0 : Int)) then (pure (Except.error (Exit.Fault "div-by-zero"))) else (pure (__kayo_fn_checked mode ((a : Int) / b)))) | "Rem" => (if (b == (0 : Int)) then (pure (Except.error (Exit.Fault "div-by-zero"))) else (pure (__kayo_fn_checked mode ((a : Int) % b)))) | "Lt" => (pure (Except.ok (CoreVal.Bool (decide (a < b))))) | "Le" => (pure (Except.ok (CoreVal.Bool (decide (a <= b))))) | "Gt" => (pure (Except.ok (CoreVal.Bool (decide (a > b))))) | "Ge" => (pure (Except.ok (CoreVal.Bool (decide (a >= b))))) | "Shl" | "Shr" | "BitAnd" | "BitOr" | "BitXor" => (pure (__kayo_fn_bit_op op mode a b)) | _ => (pure (Except.error (Exit.Fault "type-mismatch-binop")))) | _ => (pure (Except.error (Exit.Fault "type-mismatch-binop"))))) : Id (Except Exit CoreVal))
def __kayo_checked_binary (op : String) (mode : String) (x : CoreVal) (y : CoreVal) : KayoRes (Except Exit CoreVal) :=
  (let __k_scrut_0 := (op, (x, y)); (match __k_scrut_0 with | ("Eq", (_, _)) => (pure (Except.ok (CoreVal.Bool (x == y)))) | ("Ne", (_, _)) => (pure (Except.ok (CoreVal.Bool (x != y)))) | ("Concat", ((CoreVal.Seq a), (CoreVal.Seq b))) => (pure (Except.ok (CoreVal.Seq (KayoConcat.kConcat a b)))) | ("Concat", ((CoreVal.Raw a), (CoreVal.Raw b))) => (pure (Except.ok (CoreVal.Raw (KayoConcat.kConcat a b)))) | ("Concat", ((CoreVal.Text a), (CoreVal.Text b))) => (pure (Except.ok (CoreVal.Text (KayoConcat.kConcat a b)))) | (_, ((CoreVal.Float w a), (CoreVal.Float _ b))) => (match op with | "Add" | "Sub" | "Mul" | "Div" | "Rem" => (pure (Except.ok (__kayo_fn_float_arith op w a b))) | "Lt" => (do let __k_arg_4 ← (do let __k_ca_3 ← (do let __k_cmp_1 ← (KayoLift.kLift (__kayo_checked_float_total_order_key w a)); let __k_cmp_2 ← (KayoLift.kLift (__kayo_checked_float_total_order_key w b)); pure (decide (__k_cmp_1 < __k_cmp_2))); pure (CoreVal.Bool __k_ca_3)); pure (Except.ok __k_arg_4)) | "Le" => (do let __k_arg_8 ← (do let __k_ca_7 ← (do let __k_cmp_5 ← (KayoLift.kLift (__kayo_checked_float_total_order_key w a)); let __k_cmp_6 ← (KayoLift.kLift (__kayo_checked_float_total_order_key w b)); pure (decide (__k_cmp_5 <= __k_cmp_6))); pure (CoreVal.Bool __k_ca_7)); pure (Except.ok __k_arg_8)) | "Gt" => (do let __k_arg_12 ← (do let __k_ca_11 ← (do let __k_cmp_9 ← (KayoLift.kLift (__kayo_checked_float_total_order_key w a)); let __k_cmp_10 ← (KayoLift.kLift (__kayo_checked_float_total_order_key w b)); pure (decide (__k_cmp_9 > __k_cmp_10))); pure (CoreVal.Bool __k_ca_11)); pure (Except.ok __k_arg_12)) | "Ge" => (do let __k_arg_16 ← (do let __k_ca_15 ← (do let __k_cmp_13 ← (KayoLift.kLift (__kayo_checked_float_total_order_key w a)); let __k_cmp_14 ← (KayoLift.kLift (__kayo_checked_float_total_order_key w b)); pure (decide (__k_cmp_13 >= __k_cmp_14))); pure (CoreVal.Bool __k_ca_15)); pure (Except.ok __k_arg_16)) | _ => (pure (Except.error (Exit.Fault "type-mismatch-binop")))) | (_, ((CoreVal.Num _ a), (CoreVal.Num _ b))) => (match op with | "Add" => (do let __k_arg_17 ← (KayoLift.kLift (KayoInt.kAdd a b)); KayoLift.kLift (__kayo_checked_checked mode __k_arg_17)) | "Sub" => (do let __k_arg_18 ← (KayoLift.kLift (KayoInt.kSub a b)); KayoLift.kLift (__kayo_checked_checked mode __k_arg_18)) | "Mul" => (do let __k_arg_19 ← (KayoLift.kLift (KayoInt.kMul a b)); KayoLift.kLift (__kayo_checked_checked mode __k_arg_19)) | "Div" => (if (b == (0 : Int)) then (pure (Except.error (Exit.Fault "div-by-zero"))) else (do let __k_arg_20 ← (KayoLift.kLift (KayoInt.kDiv a b)); KayoLift.kLift (__kayo_checked_checked mode __k_arg_20))) | "Rem" => (if (b == (0 : Int)) then (pure (Except.error (Exit.Fault "div-by-zero"))) else (do let __k_arg_21 ← (KayoLift.kLift (KayoInt.kRem a b)); KayoLift.kLift (__kayo_checked_checked mode __k_arg_21))) | "Lt" => (pure (Except.ok (CoreVal.Bool (decide (a < b))))) | "Le" => (pure (Except.ok (CoreVal.Bool (decide (a <= b))))) | "Gt" => (pure (Except.ok (CoreVal.Bool (decide (a > b))))) | "Ge" => (pure (Except.ok (CoreVal.Bool (decide (a >= b))))) | "Shl" | "Shr" | "BitAnd" | "BitOr" | "BitXor" => (KayoLift.kLift (__kayo_checked_bit_op op mode a b)) | _ => (pure (Except.error (Exit.Fault "type-mismatch-binop")))) | _ => (pure (Except.error (Exit.Fault "type-mismatch-binop")))))
def __kayo_fn_index (v : CoreVal) : KayoRes UInt64 :=
  (do let __k_lv_0 ← (pure v); (match __k_lv_0 with | CoreVal.Num __k_cv_1 __k_cv_2 => (let n := __k_cv_2; (pure (UInt64.ofInt n))) | _ => (KayoLift.kRefuse "let-pattern-mismatch")))
def __kayo_fn_byte (v : CoreVal) : KayoRes UInt8 :=
  (do let __k_w0_0 ← (KayoLift.kLift (__kayo_fn_index v)); pure (UInt8.ofNat __k_w0_0.toNat))
def __kayo_fn_convert (src : String) (dst : String) (v : CoreVal) : KayoRes (Except Exit CoreVal) :=
  (do let __k_lv_0 ← (pure v); (match __k_lv_0 with | CoreVal.Num __k_cv_5 __k_cv_6 => (let n := __k_cv_6; (do let __k_lv_1 ← (KayoLift.kLift (__kayo_checked_cast src n)); (match __k_lv_1 with | CoreVal.Num __k_cv_3 __k_cv_4 => (let x := __k_cv_4; (do let __k_arg_2 ← (KayoLift.kLift (__kayo_checked_cast dst x)); pure (Except.ok __k_arg_2))) | _ => (KayoLift.kRefuse "let-pattern-mismatch")))) | _ => (KayoLift.kRefuse "let-pattern-mismatch")))
@[expose] section
inductive kayo_bytes_beforeIn where
  | call_bytes_before (a : KayoBytes) (b : KayoBytes) (i : UInt64)
inductive kayo_bytes_beforeOut where
  | ret_bytes_before : Bool → kayo_bytes_beforeOut
abbrev __kayo_req_bytes_before {ε : Type} (a : KayoBytes) (b : KayoBytes) (i : UInt64) : KayoBody kayo_bytes_beforeIn kayo_bytes_beforeOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_bytes_before a b i)) fun
    | .ret_bytes_before v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_bytes_before (a : KayoBytes) (b : KayoBytes) (i : UInt64) : KayoBody kayo_bytes_beforeIn kayo_bytes_beforeOut Empty Bool :=
  (let __k_scrut_0 := ((KayoBytes.get a i), (KayoBytes.get b i)); (match __k_scrut_0 with | ((Option.some x), (Option.some y)) => (if (x == y) then (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); (__kayo_req_bytes_before a b __k_arg_1)) else (pure (decide (x < y)))) | (Option.none, (Option.some _)) => (pure true) | _ => (pure false)))
def kayo_bytes_before_body : kayo_bytes_beforeIn → KayoBody kayo_bytes_beforeIn kayo_bytes_beforeOut Empty kayo_bytes_beforeOut
  | .call_bytes_before a b i => do let v ← __kayo_body_bytes_before a b i; pure (.ret_bytes_before v)
def kayo_bytes_before_step (r : kayo_bytes_beforeIn → Outcome kayo_bytes_beforeOut) (s : kayo_bytes_beforeIn) := (kayo_bytes_before_body s).run r
theorem kayo_bytes_before_fuel_mono : FuelMono (runFuel kayo_bytes_before_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_bytes_before_body)
def __kayo_fn_bytes_before_fuel (fuel : Nat) (a : KayoBytes) (b : KayoBytes) (i : UInt64) : Outcome Bool := do
  match ← runFuel kayo_bytes_before_step fuel (.call_bytes_before a b i) with
  | .ret_bytes_before v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_bytes_before := @__kayo_fn_bytes_before_fuel
def __kayo_fn_bytes_before (a : KayoBytes) (b : KayoBytes) (i : UInt64) : Outcome Bool := __kayo_fn_bytes_before_fuel defaultFuel a b i
end
def __kayo_fn_field_values (m : (KayoMap String CoreVal)) : (List CoreVal) :=
  Id.run ((do let __k_fl_0 ← (pure (m).entries); let __k_fi_1 ← (pure ([] : List CoreVal)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (pure (__fold_acc_0 ++ [(p).snd])))) __k_fi_1) : Id (List CoreVal))
def __kayo_fn_ordered_fields (names : (List String)) (fs : (KayoMap String CoreVal)) : (List CoreVal) :=
  Id.run ((match names with | [] => (pure (__kayo_fn_field_values fs)) | _ => (do let __k_fl_0 ← (pure names); let __k_fi_1 ← (pure ([] : List CoreVal)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (let __k_scrut_3 := (KayoMap.get fs x); (match __k_scrut_3 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1)) : Id (List CoreVal))
def __kayo_fn_field_name (f : FieldTy) : KayoRes String :=
  (do let __k_lv_0 ← (pure f); (match __k_lv_0 with | FieldTy.Field __k_cv_1 __k_cv_2 => (let x := __k_cv_1; (pure x))))
def __kayo_fn_struct_fields (ds : (List DataDecl)) (n : String) : KayoRes (List String) :=
  (match ds with | [] => (pure ([] : List String)) | ((DataDecl.Struct m _ fs) :: rest) => (if (m == n) then (do let __k_fl_0 ← (pure fs); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let f := __fold_el_1; (do let __k_e_3 ← (KayoLift.kLift (__kayo_fn_field_name f)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1) else (KayoLift.kLift (__kayo_fn_struct_fields rest n))) | (_ :: rest) => (KayoLift.kLift (__kayo_fn_struct_fields rest n)))
def __kayo_fn_variant_name (v : Variant) : KayoRes String :=
  (match v with | (Variant.Unit k) | (Variant.Tuple k _) | (Variant.Record k _) => (pure k))
def __kayo_fn_variant_rank (vs : (List Variant)) (k : String) (i : Int) : KayoRes Int :=
  (match vs with | [] => (pure ((-1) : Int)) | (v :: rest) => (do let __k_if_1 ← (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_fn_variant_name v)); pure (__k_cmp_0 == k)); if __k_if_1 then (pure i) else (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kAdd i (1 : Int))); KayoLift.kLift (__kayo_fn_variant_rank rest k __k_arg_2))))
def __kayo_fn_ctor_rank (ds : (List DataDecl)) (n : String) (k : String) : KayoRes Int :=
  (match ds with | [] => (pure ((-1) : Int)) | ((DataDecl.Enum m _ vs) :: rest) => (do let __k_lv_0 ← (if (m == n) then (KayoLift.kLift (__kayo_fn_variant_rank vs k (0 : Int))) else (pure ((-1) : Int))); (let r := __k_lv_0; (if (decide (r >= (0 : Int))) then (pure r) else (KayoLift.kLift (__kayo_fn_ctor_rank rest n k))))) | (_ :: rest) => (KayoLift.kLift (__kayo_fn_ctor_rank rest n k)))
@[expose] section
inductive kayo_text_beforeIn where
  | call_text_before (a : String) (b : String) (i : UInt64)
inductive kayo_text_beforeOut where
  | ret_text_before : Bool → kayo_text_beforeOut
abbrev __kayo_req_text_before {ε : Type} (a : String) (b : String) (i : UInt64) : KayoBody kayo_text_beforeIn kayo_text_beforeOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_text_before a b i)) fun
    | .ret_text_before v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_text_before (a : String) (b : String) (i : UInt64) : KayoBody kayo_text_beforeIn kayo_text_beforeOut Empty Bool :=
  (let __k_scrut_0 := ((kayoStrByteAt a i), (kayoStrByteAt b i)); (match __k_scrut_0 with | ((Option.some x), (Option.some y)) => (if (x == y) then (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); (__kayo_req_text_before a b __k_arg_1)) else (pure (decide (x < y)))) | (Option.none, (Option.some _)) => (pure true) | _ => (pure false)))
def kayo_text_before_body : kayo_text_beforeIn → KayoBody kayo_text_beforeIn kayo_text_beforeOut Empty kayo_text_beforeOut
  | .call_text_before a b i => do let v ← __kayo_body_text_before a b i; pure (.ret_text_before v)
def kayo_text_before_step (r : kayo_text_beforeIn → Outcome kayo_text_beforeOut) (s : kayo_text_beforeIn) := (kayo_text_before_body s).run r
theorem kayo_text_before_fuel_mono : FuelMono (runFuel kayo_text_before_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_text_before_body)
def __kayo_fn_text_before_fuel (fuel : Nat) (a : String) (b : String) (i : UInt64) : Outcome Bool := do
  match ← runFuel kayo_text_before_step fuel (.call_text_before a b i) with
  | .ret_text_before v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_text_before := @__kayo_fn_text_before_fuel
def __kayo_fn_text_before (a : String) (b : String) (i : UInt64) : Outcome Bool := __kayo_fn_text_before_fuel defaultFuel a b i
end
def __kayo_fn_tag_before (ds : (List DataDecl)) (n : String) (x : String) (m : String) (y : String) : Outcome Bool :=
  ((if (n != m) then (KayoBody.lift (__kayo_fn_text_before n m (0 : UInt64))) else (do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_ctor_rank ds n x)); (let i := __k_lv_0; (do let __k_lv_1 ← (KayoLift.kLift (__kayo_fn_ctor_rank ds m y)); (let j := __k_lv_1; (if (i != j) then (pure (decide (i < j))) else (KayoBody.lift (__kayo_fn_text_before x y (0 : UInt64))))))))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_record_fields (vs : (List Variant)) (k : String) : KayoRes (List String) :=
  (match vs with | [] => (pure ([] : List String)) | ((Variant.Record x fs) :: rest) => (if (x == k) then (do let __k_fl_0 ← (pure fs); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let f := __fold_el_1; (do let __k_e_3 ← (KayoLift.kLift (__kayo_fn_field_name f)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1) else (KayoLift.kLift (__kayo_fn_record_fields rest k))) | (_ :: rest) => (KayoLift.kLift (__kayo_fn_record_fields rest k)))
def __kayo_fn_variant_fields (ds : (List DataDecl)) (n : String) (k : String) : KayoRes (List String) :=
  (match ds with | [] => (pure ([] : List String)) | ((DataDecl.Enum m _ vs) :: rest) => (if (m == n) then (KayoLift.kLift (__kayo_fn_record_fields vs k)) else (KayoLift.kLift (__kayo_fn_variant_fields rest n k))) | (_ :: rest) => (KayoLift.kLift (__kayo_fn_variant_fields rest n k)))
@[expose] section
inductive kayo_beforeIn where
  | call_before (ds : (List DataDecl)) (a : CoreVal) (b : CoreVal)
  | call_entry_pairs (ds : (List DataDecl)) (m : (KayoMap CoreVal CoreVal))
  | call_insert_entry (ds : (List DataDecl)) (p : (CoreVal × CoreVal)) (xs : (List (CoreVal × CoreVal)))
  | call_lex_before (ds : (List DataDecl)) (xs : (List CoreVal)) (ys : (List CoreVal))
  | call_ordered (ds : (List DataDecl)) (m : (KayoMap CoreVal CoreVal))
inductive kayo_beforeOut where
  | ret_before : Bool → kayo_beforeOut
  | ret_entry_pairs : (List CoreVal) → kayo_beforeOut
  | ret_insert_entry : (List (CoreVal × CoreVal)) → kayo_beforeOut
  | ret_lex_before : Bool → kayo_beforeOut
  | ret_ordered : (List (CoreVal × CoreVal)) → kayo_beforeOut
abbrev __kayo_req_before {ε : Type} (ds : (List DataDecl)) (a : CoreVal) (b : CoreVal) : KayoBody kayo_beforeIn kayo_beforeOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_before ds a b)) fun
    | .ret_before v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_entry_pairs {ε : Type} (ds : (List DataDecl)) (m : (KayoMap CoreVal CoreVal)) : KayoBody kayo_beforeIn kayo_beforeOut ε (List CoreVal) :=
  KayoBody.bind (KayoBody.request (.call_entry_pairs ds m)) fun
    | .ret_entry_pairs v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_insert_entry {ε : Type} (ds : (List DataDecl)) (p : (CoreVal × CoreVal)) (xs : (List (CoreVal × CoreVal))) : KayoBody kayo_beforeIn kayo_beforeOut ε (List (CoreVal × CoreVal)) :=
  KayoBody.bind (KayoBody.request (.call_insert_entry ds p xs)) fun
    | .ret_insert_entry v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lex_before {ε : Type} (ds : (List DataDecl)) (xs : (List CoreVal)) (ys : (List CoreVal)) : KayoBody kayo_beforeIn kayo_beforeOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_lex_before ds xs ys)) fun
    | .ret_lex_before v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_ordered {ε : Type} (ds : (List DataDecl)) (m : (KayoMap CoreVal CoreVal)) : KayoBody kayo_beforeIn kayo_beforeOut ε (List (CoreVal × CoreVal)) :=
  KayoBody.bind (KayoBody.request (.call_ordered ds m)) fun
    | .ret_ordered v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_before (ds : (List DataDecl)) (a : CoreVal) (b : CoreVal) : KayoBody kayo_beforeIn kayo_beforeOut Empty Bool :=
  (let __k_scrut_0 := (a, b); (match __k_scrut_0 with | ((CoreVal.Num _ x), (CoreVal.Num _ y)) => (pure (decide (x < y))) | ((CoreVal.Float w x), (CoreVal.Float _ y)) => (do let __k_cmp_1 ← (KayoLift.kLift (__kayo_checked_float_total_order_key w x)); let __k_cmp_2 ← (KayoLift.kLift (__kayo_checked_float_total_order_key w y)); pure (decide (__k_cmp_1 < __k_cmp_2))) | ((CoreVal.Bool x), (CoreVal.Bool y)) => (if (!x) then (pure y) else pure false) | ((CoreVal.Text x), (CoreVal.Text y)) => (KayoBody.lift (__kayo_fn_text_before x y (0 : UInt64))) | ((CoreVal.Raw x), (CoreVal.Raw y)) => (KayoBody.lift (__kayo_fn_bytes_before x y (0 : UInt64))) | ((CoreVal.Opt (Option.some _)), (CoreVal.Opt Option.none)) => (pure true) | ((CoreVal.Outcome (Except.ok _)), (CoreVal.Outcome (Except.error _))) => (pure true) | ((CoreVal.Opt (Option.some x)), (CoreVal.Opt (Option.some y))) | ((CoreVal.Outcome (Except.ok x)), (CoreVal.Outcome (Except.ok y))) | ((CoreVal.Outcome (Except.error x)), (CoreVal.Outcome (Except.error y))) => ((__kayo_req_before ds x y)) | ((CoreVal.Pair x u), (CoreVal.Pair y v)) => (if (x == y) then ((__kayo_req_before ds u v)) else ((__kayo_req_before ds x y))) | ((CoreVal.Seq xs), (CoreVal.Seq ys)) => ((__kayo_req_lex_before ds xs ys)) | ((CoreVal.Ctor n x xs), (CoreVal.Ctor m y ys)) => (do let __k_if_3 ← (if (n == m) then (pure (x == y)) else pure false); if __k_if_3 then ((__kayo_req_lex_before ds xs ys)) else (KayoBody.lift (__kayo_fn_tag_before ds n x m y))) | ((CoreVal.Ctor n x _), (CoreVal.Variant m y _)) => (do let __k_if_4 ← (if (n == m) then (pure (x == y)) else pure false); if __k_if_4 then (pure true) else (KayoBody.lift (__kayo_fn_tag_before ds n x m y))) | ((CoreVal.Variant n x _), (CoreVal.Ctor m y _)) => (do let __k_if_5 ← (if (n == m) then (pure (x == y)) else pure false); if __k_if_5 then (pure false) else (KayoBody.lift (__kayo_fn_tag_before ds n x m y))) | ((CoreVal.Variant n x xs), (CoreVal.Variant m y ys)) => (do let __k_if_6 ← (if (n == m) then (pure (x == y)) else pure false); if __k_if_6 then (do let __k_arg_8 ← (do let __k_arg_7 ← (KayoLift.kLift (__kayo_fn_variant_fields ds n x)); pure (__kayo_fn_ordered_fields __k_arg_7 xs)); let __k_arg_10 ← (do let __k_arg_9 ← (KayoLift.kLift (__kayo_fn_variant_fields ds m y)); pure (__kayo_fn_ordered_fields __k_arg_9 ys)); (__kayo_req_lex_before ds __k_arg_8 __k_arg_10)) else (KayoBody.lift (__kayo_fn_tag_before ds n x m y))) | ((CoreVal.Record n xs), (CoreVal.Record m ys)) => (if (n == m) then (do let __k_arg_12 ← (do let __k_arg_11 ← (KayoLift.kLift (__kayo_fn_struct_fields ds n)); pure (__kayo_fn_ordered_fields __k_arg_11 xs)); let __k_arg_14 ← (do let __k_arg_13 ← (KayoLift.kLift (__kayo_fn_struct_fields ds m)); pure (__kayo_fn_ordered_fields __k_arg_13 ys)); (__kayo_req_lex_before ds __k_arg_12 __k_arg_14)) else (KayoBody.lift (__kayo_fn_text_before n m (0 : UInt64)))) | ((CoreVal.Dict xs), (CoreVal.Dict ys)) | ((CoreVal.Keys xs), (CoreVal.Keys ys)) => (do let __k_arg_15 ← ((__kayo_req_entry_pairs ds xs)); let __k_arg_16 ← ((__kayo_req_entry_pairs ds ys)); (__kayo_req_lex_before ds __k_arg_15 __k_arg_16)) | _ => (pure false)))
def __kayo_body_entry_pairs (ds : (List DataDecl)) (m : (KayoMap CoreVal CoreVal)) : KayoBody kayo_beforeIn kayo_beforeOut Empty (List CoreVal) :=
  (do let __k_fl_0 ← ((__kayo_req_ordered ds m)); let __k_fi_1 ← (pure ([] : List CoreVal)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (pure (__fold_acc_0 ++ [(CoreVal.Pair (p).fst (p).snd)])))) __k_fi_1)
def __kayo_body_insert_entry (ds : (List DataDecl)) (p : (CoreVal × CoreVal)) (xs : (List (CoreVal × CoreVal))) : KayoBody kayo_beforeIn kayo_beforeOut Empty (List (CoreVal × CoreVal)) :=
  (match xs with | [] => (pure [p]) | (head :: rest) => (do let __k_if_0 ← ((__kayo_req_before ds (p).fst (head).fst)); if __k_if_0 then (pure (p :: xs)) else (do let __k_tl_1 ← ((__kayo_req_insert_entry ds p rest)); pure (head :: __k_tl_1))))
def __kayo_body_lex_before (ds : (List DataDecl)) (xs : (List CoreVal)) (ys : (List CoreVal)) : KayoBody kayo_beforeIn kayo_beforeOut Empty Bool :=
  (let __k_scrut_0 := (xs, ys); (match __k_scrut_0 with | ((a :: xt), (b :: yt)) => (if (a == b) then ((__kayo_req_lex_before ds xt yt)) else ((__kayo_req_before ds a b))) | ([], (_ :: _)) => (pure true) | _ => (pure false)))
def __kayo_body_ordered (ds : (List DataDecl)) (m : (KayoMap CoreVal CoreVal)) : KayoBody kayo_beforeIn kayo_beforeOut Empty (List (CoreVal × CoreVal)) :=
  (do let __k_fl_0 ← (pure (m).entries); let __k_fi_1 ← (pure ([] : List (CoreVal × CoreVal))); __k_fl_0.foldlM (fun xs p => ((__kayo_req_insert_entry ds p xs))) __k_fi_1)
def kayo_before_body : kayo_beforeIn → KayoBody kayo_beforeIn kayo_beforeOut Empty kayo_beforeOut
  | .call_before ds a b => do let v ← __kayo_body_before ds a b; pure (.ret_before v)
  | .call_entry_pairs ds m => do let v ← __kayo_body_entry_pairs ds m; pure (.ret_entry_pairs v)
  | .call_insert_entry ds p xs => do let v ← __kayo_body_insert_entry ds p xs; pure (.ret_insert_entry v)
  | .call_lex_before ds xs ys => do let v ← __kayo_body_lex_before ds xs ys; pure (.ret_lex_before v)
  | .call_ordered ds m => do let v ← __kayo_body_ordered ds m; pure (.ret_ordered v)
def kayo_before_step (r : kayo_beforeIn → Outcome kayo_beforeOut) (s : kayo_beforeIn) := (kayo_before_body s).run r
theorem kayo_before_fuel_mono : FuelMono (runFuel kayo_before_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_before_body)
theorem kayo_before_step_eq (__r : kayo_beforeIn → Outcome kayo_beforeOut) (ds : (List DataDecl)) (a : CoreVal) (b : CoreVal) :
    kayo_before_step __r (.call_before ds a b) =
      KayoProg.run (do let v ← __kayo_body_before ds a b; pure (.ret_before v)) __r := rfl
abbrev kayo_entry_pairsIn := kayo_beforeIn
abbrev kayo_entry_pairsOut := kayo_beforeOut
abbrev kayo_entry_pairs_step := kayo_before_step
theorem kayo_entry_pairs_fuel_mono : FuelMono (runFuel kayo_entry_pairs_step) := kayo_before_fuel_mono
theorem kayo_entry_pairs_step_eq (__r : kayo_beforeIn → Outcome kayo_beforeOut) (ds : (List DataDecl)) (m : (KayoMap CoreVal CoreVal)) :
    kayo_entry_pairs_step __r (.call_entry_pairs ds m) =
      KayoProg.run (do let v ← __kayo_body_entry_pairs ds m; pure (.ret_entry_pairs v)) __r := rfl
abbrev kayo_insert_entryIn := kayo_beforeIn
abbrev kayo_insert_entryOut := kayo_beforeOut
abbrev kayo_insert_entry_step := kayo_before_step
theorem kayo_insert_entry_fuel_mono : FuelMono (runFuel kayo_insert_entry_step) := kayo_before_fuel_mono
theorem kayo_insert_entry_step_eq (__r : kayo_beforeIn → Outcome kayo_beforeOut) (ds : (List DataDecl)) (p : (CoreVal × CoreVal)) (xs : (List (CoreVal × CoreVal))) :
    kayo_insert_entry_step __r (.call_insert_entry ds p xs) =
      KayoProg.run (do let v ← __kayo_body_insert_entry ds p xs; pure (.ret_insert_entry v)) __r := rfl
abbrev kayo_lex_beforeIn := kayo_beforeIn
abbrev kayo_lex_beforeOut := kayo_beforeOut
abbrev kayo_lex_before_step := kayo_before_step
theorem kayo_lex_before_fuel_mono : FuelMono (runFuel kayo_lex_before_step) := kayo_before_fuel_mono
theorem kayo_lex_before_step_eq (__r : kayo_beforeIn → Outcome kayo_beforeOut) (ds : (List DataDecl)) (xs : (List CoreVal)) (ys : (List CoreVal)) :
    kayo_lex_before_step __r (.call_lex_before ds xs ys) =
      KayoProg.run (do let v ← __kayo_body_lex_before ds xs ys; pure (.ret_lex_before v)) __r := rfl
abbrev kayo_orderedIn := kayo_beforeIn
abbrev kayo_orderedOut := kayo_beforeOut
abbrev kayo_ordered_step := kayo_before_step
theorem kayo_ordered_fuel_mono : FuelMono (runFuel kayo_ordered_step) := kayo_before_fuel_mono
theorem kayo_ordered_step_eq (__r : kayo_beforeIn → Outcome kayo_beforeOut) (ds : (List DataDecl)) (m : (KayoMap CoreVal CoreVal)) :
    kayo_ordered_step __r (.call_ordered ds m) =
      KayoProg.run (do let v ← __kayo_body_ordered ds m; pure (.ret_ordered v)) __r := rfl
def __kayo_fn_before_fuel (fuel : Nat) (ds : (List DataDecl)) (a : CoreVal) (b : CoreVal) : Outcome Bool := do
  match ← runFuel kayo_before_step fuel (.call_before ds a b) with
  | .ret_before v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_before := @__kayo_fn_before_fuel
def __kayo_fn_before (ds : (List DataDecl)) (a : CoreVal) (b : CoreVal) : Outcome Bool := __kayo_fn_before_fuel defaultFuel ds a b
def __kayo_fn_entry_pairs_fuel (fuel : Nat) (ds : (List DataDecl)) (m : (KayoMap CoreVal CoreVal)) : Outcome (List CoreVal) := do
  match ← runFuel kayo_before_step fuel (.call_entry_pairs ds m) with
  | .ret_entry_pairs v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_entry_pairs := @__kayo_fn_entry_pairs_fuel
def __kayo_fn_entry_pairs (ds : (List DataDecl)) (m : (KayoMap CoreVal CoreVal)) : Outcome (List CoreVal) := __kayo_fn_entry_pairs_fuel defaultFuel ds m
def __kayo_fn_insert_entry_fuel (fuel : Nat) (ds : (List DataDecl)) (p : (CoreVal × CoreVal)) (xs : (List (CoreVal × CoreVal))) : Outcome (List (CoreVal × CoreVal)) := do
  match ← runFuel kayo_before_step fuel (.call_insert_entry ds p xs) with
  | .ret_insert_entry v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_insert_entry := @__kayo_fn_insert_entry_fuel
def __kayo_fn_insert_entry (ds : (List DataDecl)) (p : (CoreVal × CoreVal)) (xs : (List (CoreVal × CoreVal))) : Outcome (List (CoreVal × CoreVal)) := __kayo_fn_insert_entry_fuel defaultFuel ds p xs
def __kayo_fn_lex_before_fuel (fuel : Nat) (ds : (List DataDecl)) (xs : (List CoreVal)) (ys : (List CoreVal)) : Outcome Bool := do
  match ← runFuel kayo_before_step fuel (.call_lex_before ds xs ys) with
  | .ret_lex_before v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lex_before := @__kayo_fn_lex_before_fuel
def __kayo_fn_lex_before (ds : (List DataDecl)) (xs : (List CoreVal)) (ys : (List CoreVal)) : Outcome Bool := __kayo_fn_lex_before_fuel defaultFuel ds xs ys
def __kayo_fn_ordered_fuel (fuel : Nat) (ds : (List DataDecl)) (m : (KayoMap CoreVal CoreVal)) : Outcome (List (CoreVal × CoreVal)) := do
  match ← runFuel kayo_before_step fuel (.call_ordered ds m) with
  | .ret_ordered v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_ordered := @__kayo_fn_ordered_fuel
def __kayo_fn_ordered (ds : (List DataDecl)) (m : (KayoMap CoreVal CoreVal)) : Outcome (List (CoreVal × CoreVal)) := __kayo_fn_ordered_fuel defaultFuel ds m
end
@[expose] section
inductive kayo_fw_bit_lenIn where
  | call_fw_bit_len (a : Int)
inductive kayo_fw_bit_lenOut where
  | ret_fw_bit_len : Int → kayo_fw_bit_lenOut
abbrev __kayo_req_fw_bit_len {ε : Type} (a : Int) : KayoBody kayo_fw_bit_lenIn kayo_fw_bit_lenOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_fw_bit_len a)) fun
    | .ret_fw_bit_len v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fw_bit_len (a : Int) : KayoBody kayo_fw_bit_lenIn kayo_fw_bit_lenOut Empty Int :=
  (if (decide (a <= (0 : Int))) then (pure (0 : Int)) else (do let __k_b_1 ← (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kDiv a (2 : Int))); (__kayo_req_fw_bit_len __k_arg_0)); KayoLift.kLift (KayoInt.kAdd (1 : Int) __k_b_1)))
def kayo_fw_bit_len_body : kayo_fw_bit_lenIn → KayoBody kayo_fw_bit_lenIn kayo_fw_bit_lenOut Empty kayo_fw_bit_lenOut
  | .call_fw_bit_len a => do let v ← __kayo_body_fw_bit_len a; pure (.ret_fw_bit_len v)
def kayo_fw_bit_len_step (r : kayo_fw_bit_lenIn → Outcome kayo_fw_bit_lenOut) (s : kayo_fw_bit_lenIn) := (kayo_fw_bit_len_body s).run r
theorem kayo_fw_bit_len_fuel_mono : FuelMono (runFuel kayo_fw_bit_len_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fw_bit_len_body)
def __kayo_fn_fw_bit_len_fuel (fuel : Nat) (a : Int) : Outcome Int := do
  match ← runFuel kayo_fw_bit_len_step fuel (.call_fw_bit_len a) with
  | .ret_fw_bit_len v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fw_bit_len := @__kayo_fn_fw_bit_len_fuel
def __kayo_fn_fw_bit_len (a : Int) : Outcome Int := __kayo_fn_fw_bit_len_fuel defaultFuel a
end
def __kayo_fn_fw_bits (w : String) : Int :=
  (match w with | "U8" => (8 : Int) | "U16" => (16 : Int) | "U32" => (32 : Int) | "U64" => (64 : Int) | "U256" => (256 : Int) | _ => (0 : Int))
def __kayo_fn_fw_clamp_shift (n : Int) (k : Int) : Int :=
  (if (decide (k < (0 : Int))) then (0 : Int) else (if (decide (k > ((n : Int) - (1 : Int)))) then ((n : Int) - (1 : Int)) else k))
def __kayo_checked_fw_clamp_shift (n : Int) (k : Int) : KayoRes Int :=
  (if (decide (k < (0 : Int))) then (pure (0 : Int)) else (do let __k_if_1 ← (do let __k_cmp_0 ← (KayoLift.kLift (KayoInt.kSub n (1 : Int))); pure (decide (k > __k_cmp_0))); if __k_if_1 then (KayoLift.kLift (KayoInt.kSub n (1 : Int))) else (pure k)))
@[expose] section
inductive kayo_fw_ctz_loopIn where
  | call_fw_ctz_loop (a : Int)
inductive kayo_fw_ctz_loopOut where
  | ret_fw_ctz_loop : Int → kayo_fw_ctz_loopOut
abbrev __kayo_req_fw_ctz_loop {ε : Type} (a : Int) : KayoBody kayo_fw_ctz_loopIn kayo_fw_ctz_loopOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_fw_ctz_loop a)) fun
    | .ret_fw_ctz_loop v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fw_ctz_loop (a : Int) : KayoBody kayo_fw_ctz_loopIn kayo_fw_ctz_loopOut Empty Int :=
  (do let __k_if_1 ← (do let __k_cmp_0 ← (KayoLift.kLift (KayoInt.kRem a (2 : Int))); pure (__k_cmp_0 == (1 : Int))); if __k_if_1 then (pure (0 : Int)) else (do let __k_b_3 ← (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kDiv a (2 : Int))); (__kayo_req_fw_ctz_loop __k_arg_2)); KayoLift.kLift (KayoInt.kAdd (1 : Int) __k_b_3)))
def kayo_fw_ctz_loop_body : kayo_fw_ctz_loopIn → KayoBody kayo_fw_ctz_loopIn kayo_fw_ctz_loopOut Empty kayo_fw_ctz_loopOut
  | .call_fw_ctz_loop a => do let v ← __kayo_body_fw_ctz_loop a; pure (.ret_fw_ctz_loop v)
def kayo_fw_ctz_loop_step (r : kayo_fw_ctz_loopIn → Outcome kayo_fw_ctz_loopOut) (s : kayo_fw_ctz_loopIn) := (kayo_fw_ctz_loop_body s).run r
theorem kayo_fw_ctz_loop_fuel_mono : FuelMono (runFuel kayo_fw_ctz_loop_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fw_ctz_loop_body)
def __kayo_fn_fw_ctz_loop_fuel (fuel : Nat) (a : Int) : Outcome Int := do
  match ← runFuel kayo_fw_ctz_loop_step fuel (.call_fw_ctz_loop a) with
  | .ret_fw_ctz_loop v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fw_ctz_loop := @__kayo_fn_fw_ctz_loop_fuel
def __kayo_fn_fw_ctz_loop (a : Int) : Outcome Int := __kayo_fn_fw_ctz_loop_fuel defaultFuel a
end
def __kayo_fn_fw_signed (n : Int) (a : Int) : Outcome Int :=
  ((do let __k_if_2 ← (do let __k_cmp_1 ← (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kSub n (1 : Int))); KayoBody.lift (__kayo_fn_fw_pow2 __k_arg_0)); pure (decide (a >= __k_cmp_1))); if __k_if_2 then (do let __k_b_3 ← (KayoBody.lift (__kayo_fn_fw_pow2 n)); KayoLift.kLift (KayoInt.kSub a __k_b_3)) else (pure a)) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
def __kayo_fn_fw_wrap (n : Int) (x : Int) : Outcome Int :=
  ((do let __k_b_0 ← (KayoBody.lift (__kayo_fn_fw_pow2 n)); KayoLift.kLift (KayoInt.kRem x __k_b_0)) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
def __kayo_fn_fw_div_s (n : Int) (a : Int) (b : Int) : Outcome (Except String Int) :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_fw_signed n a)); (let sa := __k_lv_0; (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_fw_signed n b)); (let sb := __k_lv_1; (if (sb == (0 : Int)) then (pure (Except.error "div-by-zero")) else (do let __k_if_7 ← (do let __k_sc_5 ← (do let __k_cmp_4 ← (do let __k_b_3 ← (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kSub n (1 : Int))); KayoBody.lift (__kayo_fn_fw_pow2 __k_arg_2)); KayoLift.kLift (KayoInt.kSub (0 : Int) __k_b_3)); pure (sa == __k_cmp_4)); if __k_sc_5 then (do let __k_cmp_6 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))); pure (sb == __k_cmp_6)) else pure false); if __k_if_7 then (pure (Except.error "signed-div-overflow")) else (do let __k_arg_9 ← (do let __k_arg_8 ← (KayoLift.kLift (KayoInt.kTruncDiv sa sb)); KayoBody.lift (__kayo_fn_fw_wrap n __k_arg_8)); pure (Except.ok __k_arg_9)))))))) : KayoBody Unit Unit Empty (Except String Int)).run (fun _ => .timeout)
def __kayo_fn_fw_option (w : String) (r : (Except String Int)) : CoreVal :=
  (match r with | (Except.ok x) => (CoreVal.Opt (Option.some (CoreVal.Num w x))) | (Except.error _code) => (CoreVal.Opt Option.none))
@[expose] section
inductive kayo_fw_popcntIn where
  | call_fw_popcnt (a : Int)
inductive kayo_fw_popcntOut where
  | ret_fw_popcnt : Int → kayo_fw_popcntOut
abbrev __kayo_req_fw_popcnt {ε : Type} (a : Int) : KayoBody kayo_fw_popcntIn kayo_fw_popcntOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_fw_popcnt a)) fun
    | .ret_fw_popcnt v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fw_popcnt (a : Int) : KayoBody kayo_fw_popcntIn kayo_fw_popcntOut Empty Int :=
  (if (decide (a <= (0 : Int))) then (pure (0 : Int)) else (do let __k_a_0 ← (KayoLift.kLift (KayoInt.kRem a (2 : Int))); let __k_b_2 ← (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kDiv a (2 : Int))); (__kayo_req_fw_popcnt __k_arg_1)); KayoLift.kLift (KayoInt.kAdd __k_a_0 __k_b_2)))
def kayo_fw_popcnt_body : kayo_fw_popcntIn → KayoBody kayo_fw_popcntIn kayo_fw_popcntOut Empty kayo_fw_popcntOut
  | .call_fw_popcnt a => do let v ← __kayo_body_fw_popcnt a; pure (.ret_fw_popcnt v)
def kayo_fw_popcnt_step (r : kayo_fw_popcntIn → Outcome kayo_fw_popcntOut) (s : kayo_fw_popcntIn) := (kayo_fw_popcnt_body s).run r
theorem kayo_fw_popcnt_fuel_mono : FuelMono (runFuel kayo_fw_popcnt_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fw_popcnt_body)
def __kayo_fn_fw_popcnt_fuel (fuel : Nat) (a : Int) : Outcome Int := do
  match ← runFuel kayo_fw_popcnt_step fuel (.call_fw_popcnt a) with
  | .ret_fw_popcnt v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fw_popcnt := @__kayo_fn_fw_popcnt_fuel
def __kayo_fn_fw_popcnt (a : Int) : Outcome Int := __kayo_fn_fw_popcnt_fuel defaultFuel a
end
def __kayo_fn_fw_rem_s (n : Int) (a : Int) (b : Int) : Outcome (Except String Int) :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_fw_signed n a)); (let sa := __k_lv_0; (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_fw_signed n b)); (let sb := __k_lv_1; (if (sb == (0 : Int)) then (pure (Except.error "div-by-zero")) else (do let __k_arg_3 ← (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kTruncRem sa sb)); KayoBody.lift (__kayo_fn_fw_wrap n __k_arg_2)); pure (Except.ok __k_arg_3))))))) : KayoBody Unit Unit Empty (Except String Int)).run (fun _ => .timeout)
def __kayo_fn_fw_rotl (n : Int) (a : Int) (k : Int) : Outcome Int :=
  ((do let __k_a_3 ← (do let __k_a_1 ← (do let __k_b_0 ← (KayoBody.lift (__kayo_fn_fw_pow2 k)); KayoLift.kLift (KayoInt.kMul a __k_b_0)); let __k_b_2 ← (KayoBody.lift (__kayo_fn_fw_pow2 n)); KayoLift.kLift (KayoInt.kRem __k_a_1 __k_b_2)); let __k_b_6 ← (do let __k_b_5 ← (do let __k_arg_4 ← (KayoLift.kLift (KayoInt.kSub n k)); KayoBody.lift (__kayo_fn_fw_pow2 __k_arg_4)); KayoLift.kLift (KayoInt.kDiv a __k_b_5)); KayoLift.kLift (KayoInt.kAdd __k_a_3 __k_b_6)) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
def __kayo_fn_fw_sext (n : Int) (a : Int) (m : Int) : Outcome (Except String Int) :=
  ((if (m == (0 : Int)) then (pure (Except.error "sext-zero-width")) else (if (decide (m >= n)) then (pure (Except.ok a)) else (do let __k_lv_1 ← (do let __k_b_0 ← (KayoBody.lift (__kayo_fn_fw_pow2 m)); KayoLift.kLift (KayoInt.kRem a __k_b_0)); (let t := __k_lv_1; (do let __k_lv_6 ← (do let __k_if_4 ← (do let __k_cmp_3 ← (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kSub m (1 : Int))); KayoBody.lift (__kayo_fn_fw_pow2 __k_arg_2)); pure (decide (t >= __k_cmp_3))); if __k_if_4 then (do let __k_b_5 ← (KayoBody.lift (__kayo_fn_fw_pow2 m)); KayoLift.kLift (KayoInt.kSub t __k_b_5)) else (pure t)); (let s := __k_lv_6; (do let __k_arg_7 ← (KayoBody.lift (__kayo_fn_fw_wrap n s)); pure (Except.ok __k_arg_7)))))))) : KayoBody Unit Unit Empty (Except String Int)).run (fun _ => .timeout)
def __kayo_fn_fw_shr_s (n : Int) (a : Int) (k : Int) : Outcome Int :=
  ((do let __k_arg_2 ← (do let __k_a_0 ← (KayoBody.lift (__kayo_fn_fw_signed n a)); let __k_b_1 ← (KayoBody.lift (__kayo_fn_fw_pow2 k)); KayoLift.kLift (KayoInt.kDiv __k_a_0 __k_b_1)); KayoBody.lift (__kayo_fn_fw_wrap n __k_arg_2)) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
def __kayo_fn_fw_total (w : String) (r : (Except String Int)) : (Except Exit CoreVal) :=
  (match r with | (Except.ok x) => (Except.ok (CoreVal.Num w x)) | (Except.error code) => (Except.error (Exit.Fault code)))
def __kayo_fn_opt_byte (x : (Option UInt8)) : CoreVal :=
  Id.run ((match x with | (Option.some b) => (pure (CoreVal.Opt (Option.some (CoreVal.Num "U8" (Int.ofNat b.toNat))))) | Option.none => (pure (CoreVal.Opt Option.none))) : Id CoreVal)
def __kayo_fn_opt_text (x : (Option String)) : CoreVal :=
  (match x with | (Option.some s) => (CoreVal.Opt (Option.some (CoreVal.Text s))) | Option.none => (CoreVal.Opt Option.none))
def __kayo_fn_safe (w : String) (n : Int) : CoreVal :=
  (match (__kayo_fn_checked w n) with | (Except.ok x) => (CoreVal.Opt (Option.some x)) | (Except.error _) => (CoreVal.Opt Option.none))
def __kayo_checked_safe (w : String) (n : Int) : KayoRes CoreVal :=
  (do let __k_scrut_0 ← (KayoLift.kLift (__kayo_checked_checked w n)); (match __k_scrut_0 with | (Except.ok x) => (pure (CoreVal.Opt (Option.some x))) | (Except.error _) => (pure (CoreVal.Opt Option.none))))
def __kayo_fn_saturate (w : String) (n : Int) : CoreVal :=
  Id.run ((let lo := (__kayo_fn_lower w); (let hi := ((((lo : Int) + (__kayo_fn_modulus w)) : Int) - (1 : Int)); (do let __k_ca_2 ← (if (decide (n < lo)) then (pure lo) else (if (decide (n > hi)) then (pure hi) else (pure n))); pure (CoreVal.Num w __k_ca_2)))) : Id CoreVal)
def __kayo_checked_saturate (w : String) (n : Int) : KayoRes CoreVal :=
  (let lo := (__kayo_fn_lower w); (do let __k_lv_2 ← (do let __k_a_1 ← (KayoLift.kLift (KayoInt.kAdd lo (__kayo_fn_modulus w))); KayoLift.kLift (KayoInt.kSub __k_a_1 (1 : Int))); (let hi := __k_lv_2; (do let __k_ca_3 ← (if (decide (n < lo)) then (pure lo) else (if (decide (n > hi)) then (pure hi) else (pure n))); pure (CoreVal.Num w __k_ca_3)))))
def __kayo_fn_saturate_at (w : String) (n : Int) : CoreVal :=
  (if ((__kayo_fn_modulus w) == (0 : Int)) then (CoreVal.Num w n) else (__kayo_fn_saturate w n))
def __kayo_checked_saturate_at (w : String) (n : Int) : KayoRes CoreVal :=
  (if ((__kayo_fn_modulus w) == (0 : Int)) then (pure (CoreVal.Num w n)) else (KayoLift.kLift (__kayo_checked_saturate w n)))
def __kayo_fn_size (n : UInt64) : CoreVal :=
  Id.run ((pure (CoreVal.Num "U64" (Int.ofNat n.toNat))) : Id CoreVal)
def __kayo_fn_builtin (ds : (List DataDecl)) (op : BuiltinOp) (args : (List CoreVal)) : Outcome (Except Exit CoreVal) :=
  ((let bad := (Except.error (Exit.Fault "invalid-builtin-arguments")); (let __k_scrut_1 := (op, args); (match __k_scrut_1 with | ((BuiltinOp.MapEmpty ), []) => (pure (Except.ok (CoreVal.Dict (KayoMap.empty : KayoMap CoreVal CoreVal)))) | ((BuiltinOp.MapInsert ), ((CoreVal.Dict m) :: (k :: [v]))) => (pure (Except.ok (CoreVal.Dict (KayoMap.insert m k v)))) | ((BuiltinOp.MapGet ), ((CoreVal.Dict m) :: [k])) => (pure (Except.ok (CoreVal.Opt (KayoMap.get m k)))) | ((BuiltinOp.MapGetOr ), ((CoreVal.Dict m) :: (k :: [d]))) => (pure (Except.ok (KayoMap.getOr m k d))) | ((BuiltinOp.MapContains ), ((CoreVal.Dict m) :: [k])) => (pure (Except.ok (CoreVal.Bool (KayoMap.contains m k)))) | ((BuiltinOp.MapRemove ), ((CoreVal.Dict m) :: [k])) => (pure (Except.ok (CoreVal.Dict (KayoMap.remove m k)))) | ((BuiltinOp.MapEntries ), [(CoreVal.Dict m)]) => (do let __k_arg_3 ← (do let __k_ca_2 ← (KayoBody.lift (__kayo_fn_entry_pairs ds m)); pure (CoreVal.Seq __k_ca_2)); pure (Except.ok __k_arg_3)) | ((BuiltinOp.SetEmpty ), []) => (pure (Except.ok (CoreVal.Keys (KayoMap.empty : KayoMap CoreVal CoreVal)))) | ((BuiltinOp.SetInsert ), ((CoreVal.Keys m) :: [k])) => (pure (Except.ok (CoreVal.Keys (KayoMap.insert m k CoreVal.Unit)))) | ((BuiltinOp.SetContains ), ((CoreVal.Keys m) :: [k])) => (pure (Except.ok (CoreVal.Bool (KayoMap.contains m k)))) | ((BuiltinOp.ListLen ), [(CoreVal.Seq xs)]) => (pure (Except.ok (__kayo_fn_size (UInt64.ofNat (xs).length)))) | ((BuiltinOp.ListPush ), ((CoreVal.Seq xs) :: [x])) => (pure (Except.ok (CoreVal.Seq (xs ++ [x])))) | ((BuiltinOp.ListGet ), ((CoreVal.Seq xs) :: [i])) => (do let __k_arg_6 ← (do let __k_ca_5 ← (do let __k_i_4 ← (KayoLift.kLift (__kayo_fn_index i)); pure (kayoListGet xs __k_i_4)); pure (CoreVal.Opt __k_ca_5)); pure (Except.ok __k_arg_6)) | ((BuiltinOp.ListGetOr ), ((CoreVal.Seq xs) :: (i :: [d]))) => (do let __k_arg_8 ← (do let __k_i_7 ← (KayoLift.kLift (__kayo_fn_index i)); pure (kayoListGetOr xs __k_i_7 d)); pure (Except.ok __k_arg_8)) | ((BuiltinOp.ListSet ), ((CoreVal.Seq xs) :: (i :: [v]))) => (do let __k_arg_11 ← (do let __k_ca_10 ← (do let __k_i_9 ← (KayoLift.kLift (__kayo_fn_index i)); pure (kayoListSet xs __k_i_9 v)); pure (CoreVal.Seq __k_ca_10)); pure (Except.ok __k_arg_11)) | ((BuiltinOp.ListTake ), ((CoreVal.Seq xs) :: [i])) => (do let __k_arg_14 ← (do let __k_ca_13 ← (do let __k_n_12 ← (KayoLift.kLift (__kayo_fn_index i)); pure (kayoListTake xs __k_n_12)); pure (CoreVal.Seq __k_ca_13)); pure (Except.ok __k_arg_14)) | ((BuiltinOp.ListDrop ), ((CoreVal.Seq xs) :: [i])) => (do let __k_arg_17 ← (do let __k_ca_16 ← (do let __k_n_15 ← (KayoLift.kLift (__kayo_fn_index i)); pure (kayoListDrop xs __k_n_15)); pure (CoreVal.Seq __k_ca_16)); pure (Except.ok __k_arg_17)) | ((BuiltinOp.ListReverse ), [(CoreVal.Seq xs)]) => (pure (Except.ok (CoreVal.Seq (xs).reverse))) | ((BuiltinOp.ListConcat ), ((CoreVal.Seq xs) :: [(CoreVal.Seq ys)])) => (pure (Except.ok (CoreVal.Seq (KayoConcat.kConcat xs ys)))) | ((BuiltinOp.StrLen ), [(CoreVal.Text s)]) => (pure (Except.ok (__kayo_fn_size (UInt64.ofNat (s).utf8ByteSize)))) | ((BuiltinOp.StrConcat ), ((CoreVal.Text s) :: [(CoreVal.Text t)])) => (pure (Except.ok (CoreVal.Text (KayoConcat.kConcat s t)))) | ((BuiltinOp.StrStartsWith ), ((CoreVal.Text s) :: [(CoreVal.Text t)])) => (pure (Except.ok (CoreVal.Bool (kayoStrStartsWith s t)))) | ((BuiltinOp.StrEndsWith ), ((CoreVal.Text s) :: [(CoreVal.Text t)])) => (pure (Except.ok (CoreVal.Bool (kayoStrEndsWith s t)))) | ((BuiltinOp.StrStripPrefix ), ((CoreVal.Text s) :: [(CoreVal.Text t)])) => (pure (Except.ok (__kayo_fn_opt_text (kayoStrStripPrefix s t)))) | ((BuiltinOp.StrStripSuffix ), ((CoreVal.Text s) :: [(CoreVal.Text t)])) => (pure (Except.ok (__kayo_fn_opt_text (kayoStrStripSuffix s t)))) | ((BuiltinOp.StrSlice ), ((CoreVal.Text s) :: (i :: [j]))) => (do let __k_arg_21 ← (do let __k_ca_20 ← (do let __k_a_18 ← (KayoLift.kLift (__kayo_fn_index i)); let __k_b_19 ← (KayoLift.kLift (__kayo_fn_index j)); pure (kayoStrSlice s __k_a_18 __k_b_19)); pure (CoreVal.Text __k_ca_20)); pure (Except.ok __k_arg_21)) | ((BuiltinOp.StrByteAt ), ((CoreVal.Text s) :: [i])) => (do let __k_arg_24 ← (do let __k_arg_23 ← (do let __k_i_22 ← (KayoLift.kLift (__kayo_fn_index i)); pure (kayoStrByteAt s __k_i_22)); pure (__kayo_fn_opt_byte __k_arg_23)); pure (Except.ok __k_arg_24)) | ((BuiltinOp.StrUnescapeLit ), [(CoreVal.Text s)]) => (pure (Except.ok (CoreVal.Text (kayoStrUnescapeLit s)))) | ((BuiltinOp.BytesEmpty ), []) => (pure (Except.ok (CoreVal.Raw KayoBytes.empty))) | ((BuiltinOp.BytesFromU8 ), [x]) => (do let __k_arg_27 ← (do let __k_ca_26 ← (do let __k_b_25 ← (KayoLift.kLift (__kayo_fn_byte x)); pure (KayoBytes.fromU8 __k_b_25)); pure (CoreVal.Raw __k_ca_26)); pure (Except.ok __k_arg_27)) | ((BuiltinOp.BytesFromList ), [(CoreVal.Seq xs)]) => (do let __k_arg_34 ← (do let __k_ca_33 ← (do let __k_bl_32 ← (do let __k_fl_28 ← (pure xs); let __k_fi_29 ← (pure ([] : List UInt8)); __k_fl_28.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_31 ← (KayoLift.kLift (__kayo_fn_byte x)); pure (__fold_acc_0 ++ [__k_e_31])))) __k_fi_29); pure (KayoBytes.fromList __k_bl_32)); pure (CoreVal.Raw __k_ca_33)); pure (Except.ok __k_arg_34)) | ((BuiltinOp.BytesZeros ), [n]) => (do let __k_arg_37 ← (do let __k_ca_36 ← (do let __k_bn_35 ← (KayoLift.kLift (__kayo_fn_index n)); pure (KayoBytes.zeros __k_bn_35)); pure (CoreVal.Raw __k_ca_36)); pure (Except.ok __k_arg_37)) | ((BuiltinOp.BytesLen ), [(CoreVal.Raw bs)]) => (pure (Except.ok (__kayo_fn_size (KayoBytes.len bs)))) | ((BuiltinOp.BytesGet ), ((CoreVal.Raw bs) :: [i])) => (do let __k_arg_40 ← (do let __k_arg_39 ← (do let __k_i_38 ← (KayoLift.kLift (__kayo_fn_index i)); pure (KayoBytes.get bs __k_i_38)); pure (__kayo_fn_opt_byte __k_arg_39)); pure (Except.ok __k_arg_40)) | ((BuiltinOp.BytesGetOr ), ((CoreVal.Raw bs) :: (i :: [d]))) => (do let __k_arg_45 ← (do let __k_ca_44 ← (do let __k_w0_43 ← (do let __k_i_41 ← (KayoLift.kLift (__kayo_fn_index i)); let __k_d_42 ← (KayoLift.kLift (__kayo_fn_byte d)); pure (KayoBytes.getOr bs __k_i_41 __k_d_42)); pure (Int.ofNat __k_w0_43.toNat)); pure (CoreVal.Num "U8" __k_ca_44)); pure (Except.ok __k_arg_45)) | ((BuiltinOp.BytesSlice ), ((CoreVal.Raw bs) :: (i :: [n]))) => (do let __k_arg_49 ← (do let __k_ca_48 ← (do let __k_o_46 ← (KayoLift.kLift (__kayo_fn_index i)); let __k_l_47 ← (KayoLift.kLift (__kayo_fn_index n)); pure (KayoBytes.slice bs __k_o_46 __k_l_47)); pure (CoreVal.Raw __k_ca_48)); pure (Except.ok __k_arg_49)) | ((BuiltinOp.BytesConcat ), ((CoreVal.Raw a) :: [(CoreVal.Raw b)])) => (pure (Except.ok (CoreVal.Raw (KayoConcat.kConcat a b)))) | ((BuiltinOp.BytesToU256Be ), [(CoreVal.Raw bs)]) => (pure (Except.ok (CoreVal.Num "U256" (Int.ofNat (KayoBytes.toU256Be bs).val)))) | ((BuiltinOp.BytesFromU256Be ), [(CoreVal.Num _ n)]) => (pure (Except.ok (CoreVal.Raw (KayoBytes.fromU256Be (kayoIntToU256 n))))) | ((BuiltinOp.U256ToHex ), [(CoreVal.Num _ n)]) => (pure (Except.ok (CoreVal.Text (KayoU256.toHex (kayoIntToU256 n))))) | ((BuiltinOp.U256FromHex ), [(CoreVal.Text s)]) => (do let __k_arg_51 ← (let __k_scrut_50 := (KayoU256.fromHex s); (match __k_scrut_50 with | Option.none => (pure (CoreVal.Opt Option.none)) | (Option.some n) => (pure (CoreVal.Opt (Option.some (CoreVal.Num "U256" (Int.ofNat n.val))))))); pure (Except.ok __k_arg_51)) | ((BuiltinOp.IntToStr _), [(CoreVal.Num _ n)]) => (pure (Except.ok (CoreVal.Text (toString (n : Int))))) | ((BuiltinOp.IntCast a b), [x]) => (KayoLift.kLift (__kayo_fn_convert a b x)) | ((BuiltinOp.FloatFromBits w), [(CoreVal.Num _ b)]) => (pure (Except.ok (__kayo_fn_canon_float_val w b))) | ((BuiltinOp.FloatToBits w), [(CoreVal.Float _ b)]) => (do let __k_arg_53 ← (do let __k_ca_52 ← (if (w == "F32") then (pure "U32") else (pure "U64")); pure (CoreVal.Num __k_ca_52 b)); pure (Except.ok __k_arg_53)) | ((BuiltinOp.FloatIsNaN w), [(CoreVal.Float _ b)]) => (do let __k_arg_55 ← (do let __k_ca_54 ← (if (w == "F32") then (pure (KayoF32.isNaN (__kayo_fn_float_f32 b))) else (pure (KayoF64.isNaN (__kayo_fn_float_f64 b)))); pure (CoreVal.Bool __k_ca_54)); pure (Except.ok __k_arg_55)) | ((BuiltinOp.FloatIsInfinite w), [(CoreVal.Float _ b)]) => (do let __k_arg_57 ← (do let __k_ca_56 ← (if (w == "F32") then (pure (KayoF32.isInfinite (__kayo_fn_float_f32 b))) else (pure (KayoF64.isInfinite (__kayo_fn_float_f64 b)))); pure (CoreVal.Bool __k_ca_56)); pure (Except.ok __k_arg_57)) | ((BuiltinOp.FloatNeg w), [(CoreVal.Float _ b)]) => (do let __k_arg_58 ← (if (w == "F32") then (pure (__kayo_fn_f32_val (KayoF32.neg (__kayo_fn_float_f32 b)))) else (pure (__kayo_fn_f64_val (KayoF64.neg (__kayo_fn_float_f64 b))))); pure (Except.ok __k_arg_58)) | ((BuiltinOp.FloatAbs w), [(CoreVal.Float _ b)]) => (do let __k_arg_59 ← (if (w == "F32") then (pure (__kayo_fn_f32_val (KayoF32.abs (__kayo_fn_float_f32 b)))) else (pure (__kayo_fn_f64_val (KayoF64.abs (__kayo_fn_float_f64 b))))); pure (Except.ok __k_arg_59)) | ((BuiltinOp.FloatSqrt w), [(CoreVal.Float _ b)]) => (do let __k_arg_60 ← (if (w == "F32") then (pure (__kayo_fn_f32_val (KayoF32.sqrt (__kayo_fn_float_f32 b)))) else (pure (__kayo_fn_f64_val (KayoF64.sqrt (__kayo_fn_float_f64 b))))); pure (Except.ok __k_arg_60)) | ((BuiltinOp.FloatAdd w), ((CoreVal.Float _ a) :: [(CoreVal.Float _ b)])) => (do let __k_arg_61 ← (if (w == "F32") then (pure (__kayo_fn_f32_val (KayoF32.add (__kayo_fn_float_f32 a) (__kayo_fn_float_f32 b)))) else (pure (__kayo_fn_f64_val (KayoF64.add (__kayo_fn_float_f64 a) (__kayo_fn_float_f64 b))))); pure (Except.ok __k_arg_61)) | ((BuiltinOp.FloatSub w), ((CoreVal.Float _ a) :: [(CoreVal.Float _ b)])) => (do let __k_arg_62 ← (if (w == "F32") then (pure (__kayo_fn_f32_val (KayoF32.sub (__kayo_fn_float_f32 a) (__kayo_fn_float_f32 b)))) else (pure (__kayo_fn_f64_val (KayoF64.sub (__kayo_fn_float_f64 a) (__kayo_fn_float_f64 b))))); pure (Except.ok __k_arg_62)) | ((BuiltinOp.FloatMul w), ((CoreVal.Float _ a) :: [(CoreVal.Float _ b)])) => (do let __k_arg_63 ← (if (w == "F32") then (pure (__kayo_fn_f32_val (KayoF32.mul (__kayo_fn_float_f32 a) (__kayo_fn_float_f32 b)))) else (pure (__kayo_fn_f64_val (KayoF64.mul (__kayo_fn_float_f64 a) (__kayo_fn_float_f64 b))))); pure (Except.ok __k_arg_63)) | ((BuiltinOp.FloatDiv w), ((CoreVal.Float _ a) :: [(CoreVal.Float _ b)])) => (do let __k_arg_64 ← (if (w == "F32") then (pure (__kayo_fn_f32_val (KayoF32.div (__kayo_fn_float_f32 a) (__kayo_fn_float_f32 b)))) else (pure (__kayo_fn_f64_val (KayoF64.div (__kayo_fn_float_f64 a) (__kayo_fn_float_f64 b))))); pure (Except.ok __k_arg_64)) | ((BuiltinOp.FloatRem w), ((CoreVal.Float _ a) :: [(CoreVal.Float _ b)])) => (do let __k_arg_65 ← (if (w == "F32") then (pure (__kayo_fn_f32_val (KayoF32.rem (__kayo_fn_float_f32 a) (__kayo_fn_float_f32 b)))) else (pure (__kayo_fn_f64_val (KayoF64.rem (__kayo_fn_float_f64 a) (__kayo_fn_float_f64 b))))); pure (Except.ok __k_arg_65)) | ((BuiltinOp.FloatIeeeEq w), ((CoreVal.Float _ a) :: [(CoreVal.Float _ b)])) => (do let __k_arg_67 ← (do let __k_ca_66 ← (if (w == "F32") then (pure (KayoF32.ieeeEq (__kayo_fn_float_f32 a) (__kayo_fn_float_f32 b))) else (pure (KayoF64.ieeeEq (__kayo_fn_float_f64 a) (__kayo_fn_float_f64 b)))); pure (CoreVal.Bool __k_ca_66)); pure (Except.ok __k_arg_67)) | ((BuiltinOp.FloatIeeeLt w), ((CoreVal.Float _ a) :: [(CoreVal.Float _ b)])) => (do let __k_arg_69 ← (do let __k_ca_68 ← (if (w == "F32") then (pure (KayoF32.ieeeLt (__kayo_fn_float_f32 a) (__kayo_fn_float_f32 b))) else (pure (KayoF64.ieeeLt (__kayo_fn_float_f64 a) (__kayo_fn_float_f64 b)))); pure (CoreVal.Bool __k_ca_68)); pure (Except.ok __k_arg_69)) | ((BuiltinOp.FloatIeeeLe w), ((CoreVal.Float _ a) :: [(CoreVal.Float _ b)])) => (do let __k_arg_71 ← (do let __k_ca_70 ← (if (w == "F32") then (pure (KayoF32.ieeeLe (__kayo_fn_float_f32 a) (__kayo_fn_float_f32 b))) else (pure (KayoF64.ieeeLe (__kayo_fn_float_f64 a) (__kayo_fn_float_f64 b)))); pure (CoreVal.Bool __k_ca_70)); pure (Except.ok __k_arg_71)) | ((BuiltinOp.FloatIeeeGt w), ((CoreVal.Float _ a) :: [(CoreVal.Float _ b)])) => (do let __k_arg_73 ← (do let __k_ca_72 ← (if (w == "F32") then (pure (KayoF32.ieeeGt (__kayo_fn_float_f32 a) (__kayo_fn_float_f32 b))) else (pure (KayoF64.ieeeGt (__kayo_fn_float_f64 a) (__kayo_fn_float_f64 b)))); pure (CoreVal.Bool __k_ca_72)); pure (Except.ok __k_arg_73)) | ((BuiltinOp.FloatIeeeGe w), ((CoreVal.Float _ a) :: [(CoreVal.Float _ b)])) => (do let __k_arg_75 ← (do let __k_ca_74 ← (if (w == "F32") then (pure (KayoF32.ieeeGe (__kayo_fn_float_f32 a) (__kayo_fn_float_f32 b))) else (pure (KayoF64.ieeeGe (__kayo_fn_float_f64 a) (__kayo_fn_float_f64 b)))); pure (CoreVal.Bool __k_ca_74)); pure (Except.ok __k_arg_75)) | ((BuiltinOp.FloatCast "F32" "F64"), [(CoreVal.Float _ a)]) => (pure (Except.ok (__kayo_fn_f64_val (KayoF32.toF64 (__kayo_fn_float_f32 a))))) | ((BuiltinOp.FloatCast "F64" "F32"), [(CoreVal.Float _ a)]) => (pure (Except.ok (__kayo_fn_f32_val (KayoF64.toF32 (__kayo_fn_float_f64 a))))) | ((BuiltinOp.IntClz w), [(CoreVal.Num _ a)]) => (do let __k_arg_79 ← (do let __k_ca_78 ← (do let __k_b_77 ← (do let __k_arg_76 ← (KayoBody.lift (__kayo_fn_fw_wrap (__kayo_fn_fw_bits w) a)); KayoBody.lift (__kayo_fn_fw_bit_len __k_arg_76)); KayoLift.kLift (KayoInt.kSub (__kayo_fn_fw_bits w) __k_b_77)); pure (CoreVal.Num w __k_ca_78)); pure (Except.ok __k_arg_79)) | ((BuiltinOp.IntCtz w), [(CoreVal.Num _ a)]) => (do let __k_arg_84 ← (do let __k_ca_83 ← (do let __k_if_81 ← (do let __k_cmp_80 ← (KayoBody.lift (__kayo_fn_fw_wrap (__kayo_fn_fw_bits w) a)); pure (__k_cmp_80 == (0 : Int))); if __k_if_81 then (pure (__kayo_fn_fw_bits w)) else (do let __k_arg_82 ← (KayoBody.lift (__kayo_fn_fw_wrap (__kayo_fn_fw_bits w) a)); KayoBody.lift (__kayo_fn_fw_ctz_loop __k_arg_82))); pure (CoreVal.Num w __k_ca_83)); pure (Except.ok __k_arg_84)) | ((BuiltinOp.IntPopcnt w), [(CoreVal.Num _ a)]) => (do let __k_arg_87 ← (do let __k_ca_86 ← (do let __k_arg_85 ← (KayoBody.lift (__kayo_fn_fw_wrap (__kayo_fn_fw_bits w) a)); KayoBody.lift (__kayo_fn_fw_popcnt __k_arg_85)); pure (CoreVal.Num w __k_ca_86)); pure (Except.ok __k_arg_87)) | ((BuiltinOp.IntRotl w), ((CoreVal.Num _ a) :: [(CoreVal.Num _ b)])) => (do let __k_arg_91 ← (do let __k_ca_90 ← (do let __k_arg_88 ← (KayoBody.lift (__kayo_fn_fw_wrap (__kayo_fn_fw_bits w) a)); let __k_arg_89 ← (KayoLift.kLift (KayoInt.kRem b (__kayo_fn_fw_bits w))); KayoBody.lift (__kayo_fn_fw_rotl (__kayo_fn_fw_bits w) __k_arg_88 __k_arg_89)); pure (CoreVal.Num w __k_ca_90)); pure (Except.ok __k_arg_91)) | ((BuiltinOp.IntRotr w), ((CoreVal.Num _ a) :: [(CoreVal.Num _ b)])) => (do let __k_arg_97 ← (do let __k_ca_96 ← (do let __k_arg_92 ← (KayoBody.lift (__kayo_fn_fw_wrap (__kayo_fn_fw_bits w) a)); let __k_arg_95 ← (do let __k_a_94 ← (do let __k_b_93 ← (KayoLift.kLift (KayoInt.kRem b (__kayo_fn_fw_bits w))); KayoLift.kLift (KayoInt.kSub (__kayo_fn_fw_bits w) __k_b_93)); KayoLift.kLift (KayoInt.kRem __k_a_94 (__kayo_fn_fw_bits w))); KayoBody.lift (__kayo_fn_fw_rotl (__kayo_fn_fw_bits w) __k_arg_92 __k_arg_95)); pure (CoreVal.Num w __k_ca_96)); pure (Except.ok __k_arg_97)) | ((BuiltinOp.IntLtS w), ((CoreVal.Num _ a) :: [(CoreVal.Num _ b)])) => (do let __k_arg_101 ← (do let __k_ca_100 ← (do let __k_cmp_98 ← (KayoBody.lift (__kayo_fn_fw_signed (__kayo_fn_fw_bits w) a)); let __k_cmp_99 ← (KayoBody.lift (__kayo_fn_fw_signed (__kayo_fn_fw_bits w) b)); pure (decide (__k_cmp_98 < __k_cmp_99))); pure (CoreVal.Bool __k_ca_100)); pure (Except.ok __k_arg_101)) | ((BuiltinOp.IntLeS w), ((CoreVal.Num _ a) :: [(CoreVal.Num _ b)])) => (do let __k_arg_105 ← (do let __k_ca_104 ← (do let __k_cmp_102 ← (KayoBody.lift (__kayo_fn_fw_signed (__kayo_fn_fw_bits w) a)); let __k_cmp_103 ← (KayoBody.lift (__kayo_fn_fw_signed (__kayo_fn_fw_bits w) b)); pure (decide (__k_cmp_102 <= __k_cmp_103))); pure (CoreVal.Bool __k_ca_104)); pure (Except.ok __k_arg_105)) | ((BuiltinOp.IntGtS w), ((CoreVal.Num _ a) :: [(CoreVal.Num _ b)])) => (do let __k_arg_109 ← (do let __k_ca_108 ← (do let __k_cmp_106 ← (KayoBody.lift (__kayo_fn_fw_signed (__kayo_fn_fw_bits w) a)); let __k_cmp_107 ← (KayoBody.lift (__kayo_fn_fw_signed (__kayo_fn_fw_bits w) b)); pure (decide (__k_cmp_106 > __k_cmp_107))); pure (CoreVal.Bool __k_ca_108)); pure (Except.ok __k_arg_109)) | ((BuiltinOp.IntGeS w), ((CoreVal.Num _ a) :: [(CoreVal.Num _ b)])) => (do let __k_arg_113 ← (do let __k_ca_112 ← (do let __k_cmp_110 ← (KayoBody.lift (__kayo_fn_fw_signed (__kayo_fn_fw_bits w) a)); let __k_cmp_111 ← (KayoBody.lift (__kayo_fn_fw_signed (__kayo_fn_fw_bits w) b)); pure (decide (__k_cmp_110 >= __k_cmp_111))); pure (CoreVal.Bool __k_ca_112)); pure (Except.ok __k_arg_113)) | ((BuiltinOp.IntDivS w), ((CoreVal.Num _ a) :: [(CoreVal.Num _ b)])) => (do let __k_arg_114 ← (KayoBody.lift (__kayo_fn_fw_div_s (__kayo_fn_fw_bits w) a b)); pure (__kayo_fn_fw_total w __k_arg_114)) | ((BuiltinOp.IntRemS w), ((CoreVal.Num _ a) :: [(CoreVal.Num _ b)])) => (do let __k_arg_115 ← (KayoBody.lift (__kayo_fn_fw_rem_s (__kayo_fn_fw_bits w) a b)); pure (__kayo_fn_fw_total w __k_arg_115)) | ((BuiltinOp.IntCheckedDivS w), ((CoreVal.Num _ a) :: [(CoreVal.Num _ b)])) => (do let __k_arg_117 ← (do let __k_arg_116 ← (KayoBody.lift (__kayo_fn_fw_div_s (__kayo_fn_fw_bits w) a b)); pure (__kayo_fn_fw_option w __k_arg_116)); pure (Except.ok __k_arg_117)) | ((BuiltinOp.IntCheckedRemS w), ((CoreVal.Num _ a) :: [(CoreVal.Num _ b)])) => (do let __k_arg_119 ← (do let __k_arg_118 ← (KayoBody.lift (__kayo_fn_fw_rem_s (__kayo_fn_fw_bits w) a b)); pure (__kayo_fn_fw_option w __k_arg_118)); pure (Except.ok __k_arg_119)) | ((BuiltinOp.IntShrSMasked w), ((CoreVal.Num _ a) :: [(CoreVal.Num _ b)])) => (do let __k_arg_122 ← (do let __k_ca_121 ← (do let __k_arg_120 ← (KayoLift.kLift (KayoInt.kRem b (__kayo_fn_fw_bits w))); KayoBody.lift (__kayo_fn_fw_shr_s (__kayo_fn_fw_bits w) a __k_arg_120)); pure (CoreVal.Num w __k_ca_121)); pure (Except.ok __k_arg_122)) | ((BuiltinOp.IntShrSSat w), ((CoreVal.Num _ a) :: [(CoreVal.Num _ b)])) => (do let __k_arg_125 ← (do let __k_ca_124 ← (do let __k_arg_123 ← (KayoLift.kLift (__kayo_checked_fw_clamp_shift (__kayo_fn_fw_bits w) b)); KayoBody.lift (__kayo_fn_fw_shr_s (__kayo_fn_fw_bits w) a __k_arg_123)); pure (CoreVal.Num w __k_ca_124)); pure (Except.ok __k_arg_125)) | ((BuiltinOp.IntSext w), ((CoreVal.Num _ a) :: [(CoreVal.Num _ b)])) => (do let __k_arg_126 ← (KayoBody.lift (__kayo_fn_fw_sext (__kayo_fn_fw_bits w) a b)); pure (__kayo_fn_fw_total w __k_arg_126)) | (_, ((CoreVal.Num _ a) :: [(CoreVal.Num _ b)])) => (match op with | (BuiltinOp.IntWrappingAdd w) => (do let __k_arg_128 ← (do let __k_arg_127 ← (KayoLift.kLift (KayoInt.kAdd a b)); KayoLift.kLift (__kayo_checked_cast w __k_arg_127)); pure (Except.ok __k_arg_128)) | (BuiltinOp.IntWrappingSub w) => (do let __k_arg_130 ← (do let __k_arg_129 ← (KayoLift.kLift (KayoInt.kSub a b)); KayoLift.kLift (__kayo_checked_cast w __k_arg_129)); pure (Except.ok __k_arg_130)) | (BuiltinOp.IntWrappingMul w) => (do let __k_arg_132 ← (do let __k_arg_131 ← (KayoLift.kLift (KayoInt.kMul a b)); KayoLift.kLift (__kayo_checked_cast w __k_arg_131)); pure (Except.ok __k_arg_132)) | (BuiltinOp.IntSaturatingAdd w) => (do let __k_arg_134 ← (do let __k_arg_133 ← (KayoLift.kLift (KayoInt.kAdd a b)); KayoLift.kLift (__kayo_checked_saturate_at w __k_arg_133)); pure (Except.ok __k_arg_134)) | (BuiltinOp.IntSaturatingSub w) => (do let __k_arg_136 ← (do let __k_arg_135 ← (KayoLift.kLift (KayoInt.kSub a b)); KayoLift.kLift (__kayo_checked_saturate_at w __k_arg_135)); pure (Except.ok __k_arg_136)) | (BuiltinOp.IntSaturatingMul w) => (do let __k_arg_138 ← (do let __k_arg_137 ← (KayoLift.kLift (KayoInt.kMul a b)); KayoLift.kLift (__kayo_checked_saturate_at w __k_arg_137)); pure (Except.ok __k_arg_138)) | (BuiltinOp.IntCheckedAdd w) => (do let __k_arg_140 ← (do let __k_arg_139 ← (KayoLift.kLift (KayoInt.kAdd a b)); KayoLift.kLift (__kayo_checked_safe w __k_arg_139)); pure (Except.ok __k_arg_140)) | (BuiltinOp.IntCheckedSub w) => (do let __k_arg_142 ← (do let __k_arg_141 ← (KayoLift.kLift (KayoInt.kSub a b)); KayoLift.kLift (__kayo_checked_safe w __k_arg_141)); pure (Except.ok __k_arg_142)) | (BuiltinOp.IntCheckedMul w) => (do let __k_arg_144 ← (do let __k_arg_143 ← (KayoLift.kLift (KayoInt.kMul a b)); KayoLift.kLift (__kayo_checked_safe w __k_arg_143)); pure (Except.ok __k_arg_144)) | (BuiltinOp.IntCheckedDiv w) => (do let __k_arg_146 ← (if (b == (0 : Int)) then (pure (CoreVal.Opt Option.none)) else (do let __k_arg_145 ← (KayoLift.kLift (KayoInt.kDiv a b)); KayoLift.kLift (__kayo_checked_safe w __k_arg_145))); pure (Except.ok __k_arg_146)) | (BuiltinOp.IntCheckedRem w) => (do let __k_arg_148 ← (if (b == (0 : Int)) then (pure (CoreVal.Opt Option.none)) else (do let __k_arg_147 ← (KayoLift.kLift (KayoInt.kRem a b)); KayoLift.kLift (__kayo_checked_safe w __k_arg_147))); pure (Except.ok __k_arg_148)) | (BuiltinOp.IntTruncDiv w) => (if (b == (0 : Int)) then (pure (Except.error (Exit.Fault "div-by-zero"))) else (do let __k_arg_149 ← (KayoLift.kLift (KayoInt.kTruncDiv a b)); KayoLift.kLift (__kayo_checked_checked w __k_arg_149))) | (BuiltinOp.IntTruncRem w) => (if (b == (0 : Int)) then (pure (Except.error (Exit.Fault "div-by-zero"))) else (do let __k_arg_150 ← (KayoLift.kLift (KayoInt.kTruncRem a b)); KayoLift.kLift (__kayo_checked_checked w __k_arg_150))) | _ => (pure bad)) | _ => (pure bad)))) : KayoBody Unit Unit Empty (Except Exit CoreVal)).run (fun _ => .timeout)
def __kayo_fn_empty_env : Env :=
  Id.run ((pure ({ locals := (KayoMap.empty : KayoMap Int CoreVal), measure := Option.none, depth := (0 : Int) } : Env)) : Id Env)
def __kayo_fn_contain (out : (Except Exit CoreVal)) (code : String) : (Except Exit CoreVal) :=
  (match out with | (Except.error (Exit.Return _)) => (Except.error (Exit.Fault code)) | _ => out)
def __kayo_fn_finish (out : (Except Exit CoreVal)) : (Except Exit CoreVal) :=
  (match out with | (Except.error (Exit.Return v)) => (Except.ok v) | _ => out)
def __kayo_fn_frame_depth (caller : Env) (tail : Bool) : Int :=
  Id.run ((if tail then (pure (caller).depth) else (pure (((caller).depth : Int) + (1 : Int)))) : Id Int)
def __kayo_checked_frame_depth (caller : Env) (tail : Bool) : KayoRes Int :=
  (if tail then (pure (caller).depth) else (KayoLift.kLift (KayoInt.kAdd (caller).depth (1 : Int))))
@[expose] section
inductive kayo_paramsIn where
  | call_params (ps : (List Param)) (args : (List CoreVal)) (env : Env)
inductive kayo_paramsOut where
  | ret_params : (Except Exit Env) → kayo_paramsOut
abbrev __kayo_req_params {ε : Type} (ps : (List Param)) (args : (List CoreVal)) (env : Env) : KayoBody kayo_paramsIn kayo_paramsOut ε (Except Exit Env) :=
  KayoBody.bind (KayoBody.request (.call_params ps args env)) fun
    | .ret_params v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_params (ps : (List Param)) (args : (List CoreVal)) (env : Env) : KayoBody kayo_paramsIn kayo_paramsOut Empty (Except Exit Env) :=
  (let __k_scrut_0 := (ps, args); (match __k_scrut_0 with | ([], []) => (pure (Except.ok env)) | (((Param.Arg v t) :: rest), (x :: xs)) => (do let __k_arg_2 ← (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_annotate t x)); KayoLift.kLift (__kayo_fn_bind env v __k_arg_1)); (__kayo_req_params rest xs __k_arg_2)) | _ => (pure (Except.error (Exit.Fault "arity-mismatch")))))
def kayo_params_body : kayo_paramsIn → KayoBody kayo_paramsIn kayo_paramsOut Empty kayo_paramsOut
  | .call_params ps args env => do let v ← __kayo_body_params ps args env; pure (.ret_params v)
def kayo_params_step (r : kayo_paramsIn → Outcome kayo_paramsOut) (s : kayo_paramsIn) := (kayo_params_body s).run r
theorem kayo_params_fuel_mono : FuelMono (runFuel kayo_params_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_params_body)
def __kayo_fn_params_fuel (fuel : Nat) (ps : (List Param)) (args : (List CoreVal)) (env : Env) : Outcome (Except Exit Env) := do
  match ← runFuel kayo_params_step fuel (.call_params ps args env) with
  | .ret_params v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_params := @__kayo_fn_params_fuel
def __kayo_fn_params (ps : (List Param)) (args : (List CoreVal)) (env : Env) : Outcome (Except Exit Env) := __kayo_fn_params_fuel defaultFuel ps args env
end
@[expose] def __kayo_fn_lookup_hook_bind (entries : (List EvalHookEntry)) (hook_ns : String) (op_name : String) (args : (List CoreVal)) : KayoRes (Option CoreVal) :=
  (match entries with | [] => (pure Option.none) | (h :: rest) => (do let __k_if_1 ← (do let __k_sc_0 ← (if ((h).hook_ns == hook_ns) then (pure ((h).op_name == op_name)) else pure false); if __k_sc_0 then (pure ((h).args == args)) else pure false); if __k_if_1 then (pure (Option.some (h).result)) else (KayoLift.kLift (__kayo_fn_lookup_hook_bind rest hook_ns op_name args))))
def __kayo_fn_need (o : (Option CoreVal)) (code : String) : (Except Exit CoreVal) :=
  (match o with | (Option.some x) => (Except.ok x) | Option.none => (Except.error (Exit.Fault code)))
def __kayo_fn_project (v : CoreVal) (k : String) : (Except Exit CoreVal) :=
  Id.run ((do let __k_lv_1 ← (let __k_scrut_0 := (v, k); (match __k_scrut_0 with | ((CoreVal.Pair x _), "0") | ((CoreVal.Pair _ x), "1") => (pure (Option.some x)) | ((CoreVal.Seq (x :: _)), "first") => (pure (Option.some x)) | ((CoreVal.Seq (x :: xs)), "last") => (pure (kayoListGet (x :: xs) (UInt64.ofNat (xs).length))) | ((CoreVal.Record _ fs), _) | ((CoreVal.Variant _ _ fs), _) => (pure (KayoMap.get fs k)) | _ => (pure Option.none))); (let value := __k_lv_1; (pure (__kayo_fn_need value "missing-field")))) : Id (Except Exit CoreVal))
def __kayo_fn_width (t : CoreTy) : String :=
  (match t with | (CoreTy.Atom w) => w | _ => "Unknown")
@[expose] section
inductive kayo_argumentsIn where
  | call_arguments (xs : (List CoreExpr)) (e : Env) (w : World)
  | call_assign (fs : (List FieldExpr)) (m : (KayoMap String CoreVal)) (e : Env) (w : World)
  | call_eval (x : CoreExpr) (e : Env) (w : World)
  | call_eval_tail (x : CoreExpr) (e : Env) (w : World) (me : String)
  | call_invoke (n : String) (args : (List CoreVal)) (caller : Env) (w : World) (tail : Bool)
  | call_invoke_frame (n : String) (args : (List CoreVal)) (caller : Env) (w : World) (tail : Bool)
  | call_quantify (all : Bool) (xs : (List CoreVal)) (v : VarId) (b : CoreExpr) (e : Env) (w : World)
  | call_reduce (xs : (List CoreVal)) (z : CoreVal) (a : VarId) (v : VarId) (b : CoreExpr) (e : Env) (w : World)
  | call_select (arms : (List Arm)) (v : CoreVal) (e : Env) (w : World)
  | call_select_tail (arms : (List Arm)) (v : CoreVal) (e : Env) (w : World) (me : String)
inductive kayo_argumentsOut where
  | ret_arguments : (Except Exit (List CoreVal)) → kayo_argumentsOut
  | ret_assign : (Except Exit (KayoMap String CoreVal)) → kayo_argumentsOut
  | ret_eval : (Except Exit CoreVal) → kayo_argumentsOut
  | ret_eval_tail : (Except Exit CoreVal) → kayo_argumentsOut
  | ret_invoke : (Except Exit CoreVal) → kayo_argumentsOut
  | ret_invoke_frame : (Except Exit CoreVal) → kayo_argumentsOut
  | ret_quantify : (Except Exit CoreVal) → kayo_argumentsOut
  | ret_reduce : (Except Exit CoreVal) → kayo_argumentsOut
  | ret_select : (Except Exit CoreVal) → kayo_argumentsOut
  | ret_select_tail : (Except Exit CoreVal) → kayo_argumentsOut
abbrev __kayo_req_arguments {ε : Type} (xs : (List CoreExpr)) (e : Env) (w : World) : KayoBody kayo_argumentsIn kayo_argumentsOut ε (Except Exit (List CoreVal)) :=
  KayoBody.bind (KayoBody.request (.call_arguments xs e w)) fun
    | .ret_arguments v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_assign {ε : Type} (fs : (List FieldExpr)) (m : (KayoMap String CoreVal)) (e : Env) (w : World) : KayoBody kayo_argumentsIn kayo_argumentsOut ε (Except Exit (KayoMap String CoreVal)) :=
  KayoBody.bind (KayoBody.request (.call_assign fs m e w)) fun
    | .ret_assign v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval {ε : Type} (x : CoreExpr) (e : Env) (w : World) : KayoBody kayo_argumentsIn kayo_argumentsOut ε (Except Exit CoreVal) :=
  KayoBody.bind (KayoBody.request (.call_eval x e w)) fun
    | .ret_eval v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_tail {ε : Type} (x : CoreExpr) (e : Env) (w : World) (me : String) : KayoBody kayo_argumentsIn kayo_argumentsOut ε (Except Exit CoreVal) :=
  KayoBody.bind (KayoBody.request (.call_eval_tail x e w me)) fun
    | .ret_eval_tail v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_invoke {ε : Type} (n : String) (args : (List CoreVal)) (caller : Env) (w : World) (tail : Bool) : KayoBody kayo_argumentsIn kayo_argumentsOut ε (Except Exit CoreVal) :=
  KayoBody.bind (KayoBody.request (.call_invoke n args caller w tail)) fun
    | .ret_invoke v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_invoke_frame {ε : Type} (n : String) (args : (List CoreVal)) (caller : Env) (w : World) (tail : Bool) : KayoBody kayo_argumentsIn kayo_argumentsOut ε (Except Exit CoreVal) :=
  KayoBody.bind (KayoBody.request (.call_invoke_frame n args caller w tail)) fun
    | .ret_invoke_frame v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_quantify {ε : Type} (all : Bool) (xs : (List CoreVal)) (v : VarId) (b : CoreExpr) (e : Env) (w : World) : KayoBody kayo_argumentsIn kayo_argumentsOut ε (Except Exit CoreVal) :=
  KayoBody.bind (KayoBody.request (.call_quantify all xs v b e w)) fun
    | .ret_quantify v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_reduce {ε : Type} (xs : (List CoreVal)) (z : CoreVal) (a : VarId) (v : VarId) (b : CoreExpr) (e : Env) (w : World) : KayoBody kayo_argumentsIn kayo_argumentsOut ε (Except Exit CoreVal) :=
  KayoBody.bind (KayoBody.request (.call_reduce xs z a v b e w)) fun
    | .ret_reduce v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_select {ε : Type} (arms : (List Arm)) (v : CoreVal) (e : Env) (w : World) : KayoBody kayo_argumentsIn kayo_argumentsOut ε (Except Exit CoreVal) :=
  KayoBody.bind (KayoBody.request (.call_select arms v e w)) fun
    | .ret_select v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_select_tail {ε : Type} (arms : (List Arm)) (v : CoreVal) (e : Env) (w : World) (me : String) : KayoBody kayo_argumentsIn kayo_argumentsOut ε (Except Exit CoreVal) :=
  KayoBody.bind (KayoBody.request (.call_select_tail arms v e w me)) fun
    | .ret_select_tail v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_arguments (xs : (List CoreExpr)) (e : Env) (w : World) : KayoBody kayo_argumentsIn kayo_argumentsOut Empty (Except Exit (List CoreVal)) :=
  KayoBody.finish ((match xs with | [] => (pure (Except.ok ([] : List CoreVal))) | (x :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_eval x e w)); KayoBody.err __k_tr_0); (let v := __k_lv_1; (do let __k_arg_4 ← (do let __k_tl_3 ← (do let __k_tr_2 ← ((__kayo_req_arguments rest e w)); KayoBody.err __k_tr_2); pure (v :: __k_tl_3)); pure (Except.ok __k_arg_4))))) : KayoBody kayo_argumentsIn kayo_argumentsOut Exit (Except Exit (List CoreVal))) Except.error
def __kayo_body_assign (fs : (List FieldExpr)) (m : (KayoMap String CoreVal)) (e : Env) (w : World) : KayoBody kayo_argumentsIn kayo_argumentsOut Empty (Except Exit (KayoMap String CoreVal)) :=
  KayoBody.finish ((match fs with | [] => (pure (Except.ok m)) | ((FieldExpr.Field k x) :: rest) => (do let __k_arg_2 ← (do let __k_v_1 ← (do let __k_tr_0 ← ((__kayo_req_eval x e w)); KayoBody.err __k_tr_0); pure (KayoMap.insert m k __k_v_1)); (__kayo_req_assign rest __k_arg_2 e w))) : KayoBody kayo_argumentsIn kayo_argumentsOut Exit (Except Exit (KayoMap String CoreVal))) Except.error
def __kayo_body_eval (x : CoreExpr) (e : Env) (w : World) : KayoBody kayo_argumentsIn kayo_argumentsOut Empty (Except Exit CoreVal) :=
  KayoBody.finish ((do let __k_lv_0 ← (pure x); (match __k_lv_0 with | CoreExpr.Typed __k_cv_91 __k_cv_92 => (let t := __k_cv_91; (let node := __k_cv_92; (match node with | (Node.Unconstrained ) => (pure (Except.error (Exit.Fault "unconstrained"))) | (Node.Unit ) => (pure (Except.ok CoreVal.Unit)) | (Node.True ) => (pure (Except.ok (CoreVal.Bool true))) | (Node.False ) => (pure (Except.ok (CoreVal.Bool false))) | (Node.Text s) => (pure (Except.ok (CoreVal.Text (kayoStrUnescapeLit s)))) | (Node.Num n) => (do let __k_arg_3 ← (do let __k_arg_2 ← (do let __k_ca_1 ← (KayoLift.kLift (__kayo_checked_number n)); pure (CoreVal.Num "Int" __k_ca_1)); KayoBody.lift (__kayo_fn_annotate t __k_arg_2)); pure (Except.ok __k_arg_3)) | (Node.Float w b) => (pure (Except.ok (__kayo_fn_canon_float_val w b))) | (Node.Var v) => (do let __k_arg_4 ← (KayoLift.kLift (__kayo_fn_lookup e v)); pure (__kayo_fn_need __k_arg_4 "unbound-var")) | (Node.Const n) => (pure (__kayo_fn_need (KayoMap.get (w).constants n) "unbound-var")) | (Node.ConstParam _) => (pure (Except.error (Exit.Fault "unbound-const-param"))) | (Node.Coerce src a) => (do let __k_arg_6 ← (do let __k_tr_5 ← ((__kayo_req_eval a e w)); KayoBody.err __k_tr_5); KayoLift.kLift (__kayo_fn_convert src (__kayo_fn_width t) __k_arg_6)) | (Node.Pair a b) => (do let __k_arg_11 ← (do let __k_ca_8 ← (do let __k_tr_7 ← ((__kayo_req_eval a e w)); KayoBody.err __k_tr_7); let __k_ca_10 ← (do let __k_tr_9 ← ((__kayo_req_eval b e w)); KayoBody.err __k_tr_9); pure (CoreVal.Pair __k_ca_8 __k_ca_10)); pure (Except.ok __k_arg_11)) | (Node.Some a) => (do let __k_arg_15 ← (do let __k_ca_14 ← (do let __k_arg_13 ← (do let __k_tr_12 ← ((__kayo_req_eval a e w)); KayoBody.err __k_tr_12); pure (Option.some __k_arg_13)); pure (CoreVal.Opt __k_ca_14)); pure (Except.ok __k_arg_15)) | (Node.None ) => (pure (Except.ok (CoreVal.Opt Option.none))) | (Node.Ok a) => (do let __k_arg_19 ← (do let __k_ca_18 ← (do let __k_arg_17 ← (do let __k_tr_16 ← ((__kayo_req_eval a e w)); KayoBody.err __k_tr_16); pure (Except.ok __k_arg_17)); pure (CoreVal.Outcome __k_ca_18)); pure (Except.ok __k_arg_19)) | (Node.Err a) => (do let __k_arg_23 ← (do let __k_ca_22 ← (do let __k_arg_21 ← (do let __k_tr_20 ← ((__kayo_req_eval a e w)); KayoBody.err __k_tr_20); pure (Except.error __k_arg_21)); pure (CoreVal.Outcome __k_ca_22)); pure (Except.ok __k_arg_23)) | (Node.List xs) => (do let __k_arg_26 ← (do let __k_ca_25 ← (do let __k_tr_24 ← ((__kayo_req_arguments xs e w)); KayoBody.err __k_tr_24); pure (CoreVal.Seq __k_ca_25)); pure (Except.ok __k_arg_26)) | (Node.Cons h tail) => (do let __k_lv_28 ← (do let __k_tr_27 ← ((__kayo_req_eval h e w)); KayoBody.err __k_tr_27); (let v := __k_lv_28; (do let __k_lv_30 ← (do let __k_tr_29 ← ((__kayo_req_eval tail e w)); KayoBody.err __k_tr_29); (match __k_lv_30 with | CoreVal.Seq __k_cv_31 => (let xs := __k_cv_31; (pure (Except.ok (CoreVal.Seq (v :: xs))))) | _ => (KayoLift.kRefuse "let-pattern-mismatch"))))) | (Node.Fold xs z a v b) => (do let __k_lv_33 ← (do let __k_tr_32 ← ((__kayo_req_eval xs e w)); KayoBody.err __k_tr_32); (match __k_lv_33 with | CoreVal.Seq __k_cv_36 => (let vs := __k_cv_36; (do let __k_arg_35 ← (do let __k_tr_34 ← ((__kayo_req_eval z e w)); KayoBody.err __k_tr_34); (__kayo_req_reduce vs __k_arg_35 a v b e w))) | _ => (KayoLift.kRefuse "let-pattern-mismatch"))) | (Node.Quant q v list b) => (do let __k_lv_39 ← (do let __k_tr_37 ← (do let __k_arg_38 ← (KayoLift.kLift (__kayo_fn_lookup e list)); pure (__kayo_fn_need __k_arg_38 "unbound-var")); KayoBody.err __k_tr_37); (match __k_lv_39 with | CoreVal.Seq __k_cv_40 => (let xs := __k_cv_40; ((__kayo_req_quantify (q == "true") xs v b e w))) | _ => (KayoLift.kRefuse "let-pattern-mismatch"))) | (Node.Call n xs) | (Node.CallInst n _ _ xs) => (do let __k_arg_42 ← (do let __k_tr_41 ← ((__kayo_req_arguments xs e w)); KayoBody.err __k_tr_41); (__kayo_req_invoke n __k_arg_42 e w false)) | (Node.Builtin op xs) => (do let __k_arg_44 ← (do let __k_tr_43 ← ((__kayo_req_arguments xs e w)); KayoBody.err __k_tr_43); KayoBody.lift (__kayo_fn_builtin (w).decls op __k_arg_44)) | (Node.Ctor n k xs) => (do let __k_arg_47 ← (do let __k_ca_46 ← (do let __k_tr_45 ← ((__kayo_req_arguments xs e w)); KayoBody.err __k_tr_45); pure (CoreVal.Ctor n k __k_ca_46)); pure (Except.ok __k_arg_47)) | (Node.Variant n k fs) => (do let __k_arg_50 ← (do let __k_ca_49 ← (do let __k_tr_48 ← ((__kayo_req_assign fs (KayoMap.empty : KayoMap String CoreVal) e w)); KayoBody.err __k_tr_48); pure (CoreVal.Variant n k __k_ca_49)); pure (Except.ok __k_arg_50)) | (Node.Record n base fs) => (do let __k_lv_55 ← (match base with | (MaybeExpr.Absent ) => (pure (KayoMap.empty : KayoMap String CoreVal)) | (MaybeExpr.Present a) => (do let __k_lv_52 ← (do let __k_tr_51 ← ((__kayo_req_eval a e w)); KayoBody.err __k_tr_51); (match __k_lv_52 with | CoreVal.Record __k_cv_53 __k_cv_54 => (let old := __k_cv_54; (pure old)) | _ => (KayoLift.kRefuse "let-pattern-mismatch")))); (let m := __k_lv_55; (do let __k_arg_58 ← (do let __k_ca_57 ← (do let __k_tr_56 ← ((__kayo_req_assign fs m e w)); KayoBody.err __k_tr_56); pure (CoreVal.Record n __k_ca_57)); pure (Except.ok __k_arg_58)))) | (Node.Field k a) => (do let __k_arg_60 ← (do let __k_tr_59 ← ((__kayo_req_eval a e w)); KayoBody.err __k_tr_59); pure (__kayo_fn_project __k_arg_60 (kayoStrUnescapeLit k))) | (Node.Try k a) => (do let __k_lv_62 ← (do let __k_tr_61 ← ((__kayo_req_eval a e w)); KayoBody.err __k_tr_61); (let v := __k_lv_62; (let __k_scrut_63 := (k, v); (match __k_scrut_63 with | ("Option", (CoreVal.Opt (Option.some y))) | ("Result", (CoreVal.Outcome (Except.ok y))) => (pure (Except.ok y)) | ("Option", (CoreVal.Opt Option.none)) | ("Result", (CoreVal.Outcome (Except.error _))) => (pure (Except.error (Exit.Return v))) | _ => (pure (Except.error (Exit.Fault "try-non-option-result"))))))) | (Node.Assert c b) => (do let __k_scrut_65 ← (do let __k_tr_64 ← ((__kayo_req_eval c e w)); KayoBody.err __k_tr_64); (match __k_scrut_65 with | (CoreVal.Bool true) => (match b with | (MaybeExpr.Absent ) => (pure (Except.ok CoreVal.Unit)) | (MaybeExpr.Present a) => ((__kayo_req_eval a e w))) | (CoreVal.Bool false) => (pure (Except.error (Exit.Fault "assertion-failed"))) | _ => (pure (Except.error (Exit.Fault "assert-non-bool"))))) | (Node.Let p ty a b) => (do let __k_scrut_69 ← (do let __k_arg_68 ← (do let __k_arg_67 ← (do let __k_tr_66 ← ((__kayo_req_eval a e w)); KayoBody.err __k_tr_66); KayoBody.lift (__kayo_fn_annotate ty __k_arg_67)); KayoBody.lift (__kayo_fn_accepts p __k_arg_68 e)); (match __k_scrut_69 with | (Option.some next) => ((__kayo_req_eval b next w)) | Option.none => (pure (Except.error (Exit.Fault "let-pattern-mismatch"))))) | (Node.If c a b) => (do let __k_scrut_71 ← (do let __k_tr_70 ← ((__kayo_req_eval c e w)); KayoBody.err __k_tr_70); (match __k_scrut_71 with | (CoreVal.Bool true) => ((__kayo_req_eval a e w)) | (CoreVal.Bool false) => ((__kayo_req_eval b e w)) | _ => (pure (Except.error (Exit.Fault "if-non-bool"))))) | (Node.Match a arms) => (do let __k_arg_73 ← (do let __k_tr_72 ← ((__kayo_req_eval a e w)); KayoBody.err __k_tr_72); (__kayo_req_select arms __k_arg_73 e w)) | (Node.Is a p) => (do let __k_arg_78 ← (do let __k_ca_77 ← (do let __k_cmp_76 ← (do let __k_arg_75 ← (do let __k_tr_74 ← ((__kayo_req_eval a e w)); KayoBody.err __k_tr_74); KayoBody.lift (__kayo_fn_accepts p __k_arg_75 (__kayo_fn_empty_env ))); pure (__k_cmp_76 != Option.none)); pure (CoreVal.Bool __k_ca_77)); pure (Except.ok __k_arg_78)) | (Node.Unary op a) => (do let __k_scrut_81 ← (do let __k_t2_80 ← (do let __k_tr_79 ← ((__kayo_req_eval a e w)); KayoBody.err __k_tr_79); pure (op, __k_t2_80)); (match __k_scrut_81 with | ("Not", (CoreVal.Bool b)) => (pure (Except.ok (CoreVal.Bool (!b)))) | ("Neg", (CoreVal.Num "U256" _)) => (pure (Except.error (Exit.Fault "neg-non-int"))) | ("Neg", (CoreVal.Num k i)) => (do let __k_arg_82 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) i)); KayoLift.kLift (__kayo_checked_checked k __k_arg_82)) | ("Neg", (CoreVal.Float "F32" b)) => (pure (Except.ok (__kayo_fn_f32_val (KayoF32.neg (__kayo_fn_float_f32 b))))) | ("Neg", (CoreVal.Float "F64" b)) => (pure (Except.ok (__kayo_fn_f64_val (KayoF64.neg (__kayo_fn_float_f64 b))))) | _ => (pure (Except.error (Exit.Fault "invalid-unary"))))) | (Node.Binary op mode a b) => (do let __k_lv_84 ← (do let __k_tr_83 ← ((__kayo_req_eval a e w)); KayoBody.err __k_tr_83); (let l := __k_lv_84; (let __k_scrut_85 := (op, l); (match __k_scrut_85 with | ("And", (CoreVal.Bool false)) => (pure (Except.ok l)) | ("Or", (CoreVal.Bool true)) | ("Implies", (CoreVal.Bool false)) => (pure (Except.ok (CoreVal.Bool true))) | ("And", (CoreVal.Bool true)) | ("Or", (CoreVal.Bool false)) | ("Implies", (CoreVal.Bool true)) => ((__kayo_req_eval b e w)) | ("And", _) => (pure (Except.error (Exit.Fault "and-non-bool"))) | ("Or", _) => (pure (Except.error (Exit.Fault "or-non-bool"))) | ("Implies", _) => (pure (Except.error (Exit.Fault "implies-non-bool"))) | _ => (do let __k_arg_87 ← (do let __k_tr_86 ← ((__kayo_req_eval b e w)); KayoBody.err __k_tr_86); KayoLift.kLift (__kayo_checked_binary op mode l __k_arg_87)))))) | (Node.HookCall ns op xs) => (do let __k_lv_89 ← (do let __k_tr_88 ← ((__kayo_req_arguments xs e w)); KayoBody.err __k_tr_88); (let vs := __k_lv_89; (do let __k_arg_90 ← (KayoLift.kLift (__kayo_fn_lookup_hook_bind (w).hooks ns op vs)); pure (__kayo_fn_need __k_arg_90 "hook-unbound"))))))))) : KayoBody kayo_argumentsIn kayo_argumentsOut Exit (Except Exit CoreVal)) Except.error
def __kayo_body_eval_tail (x : CoreExpr) (e : Env) (w : World) (me : String) : KayoBody kayo_argumentsIn kayo_argumentsOut Empty (Except Exit CoreVal) :=
  KayoBody.finish ((do let __k_lv_0 ← (pure x); (match __k_lv_0 with | CoreExpr.Typed __k_cv_11 __k_cv_12 => (let node := __k_cv_12; (match node with | (Node.Call n xs) | (Node.CallInst n _ _ xs) => (if (n == me) then (do let __k_arg_2 ← (do let __k_tr_1 ← ((__kayo_req_arguments xs e w)); KayoBody.err __k_tr_1); (__kayo_req_invoke n __k_arg_2 e w true)) else ((__kayo_req_eval x e w))) | (Node.If c a b) => (do let __k_scrut_4 ← (do let __k_tr_3 ← ((__kayo_req_eval c e w)); KayoBody.err __k_tr_3); (match __k_scrut_4 with | (CoreVal.Bool true) => ((__kayo_req_eval_tail a e w me)) | (CoreVal.Bool false) => ((__kayo_req_eval_tail b e w me)) | _ => (pure (Except.error (Exit.Fault "if-non-bool"))))) | (Node.Let p ty a b) => (do let __k_scrut_8 ← (do let __k_arg_7 ← (do let __k_arg_6 ← (do let __k_tr_5 ← ((__kayo_req_eval a e w)); KayoBody.err __k_tr_5); KayoBody.lift (__kayo_fn_annotate ty __k_arg_6)); KayoBody.lift (__kayo_fn_accepts p __k_arg_7 e)); (match __k_scrut_8 with | (Option.some next) => ((__kayo_req_eval_tail b next w me)) | Option.none => (pure (Except.error (Exit.Fault "let-pattern-mismatch"))))) | (Node.Match a arms) => (do let __k_arg_10 ← (do let __k_tr_9 ← ((__kayo_req_eval a e w)); KayoBody.err __k_tr_9); (__kayo_req_select_tail arms __k_arg_10 e w me)) | _ => ((__kayo_req_eval x e w)))))) : KayoBody kayo_argumentsIn kayo_argumentsOut Exit (Except Exit CoreVal)) Except.error
def __kayo_body_invoke (n : String) (args : (List CoreVal)) (caller : Env) (w : World) (tail : Bool) : KayoBody kayo_argumentsIn kayo_argumentsOut Empty (Except Exit CoreVal) :=
  (do let __k_if_0 ← (if (!tail) then (pure (decide ((caller).depth >= (__kayo_fn_call_depth_limit )))) else pure false); if __k_if_0 then (pure (Except.error (Exit.Fault (__kayo_fn_incomplete_call_depth )))) else ((__kayo_req_invoke_frame n args caller w tail)))
def __kayo_body_invoke_frame (n : String) (args : (List CoreVal)) (caller : Env) (w : World) (tail : Bool) : KayoBody kayo_argumentsIn kayo_argumentsOut Empty (Except Exit CoreVal) :=
  KayoBody.finish ((let __k_scrut_0 := (KayoMap.get (w).functions n); (match __k_scrut_0 with | Option.none => (pure (Except.error (Exit.Fault "unknown-fn"))) | (Option.some (CoreFn.Fn _ _ _ ps ty pre dec body)) => (do let __k_lv_2 ← (do let __k_tr_1 ← (KayoBody.lift (__kayo_fn_params ps args (__kayo_fn_empty_env ))); KayoBody.err __k_tr_1); (let bound := __k_lv_2; (do let __k_lv_4 ← (do let __k_sf_3 ← (KayoLift.kLift (__kayo_checked_frame_depth caller tail)); pure ({ bound with depth := __k_sf_3 } : Env)); (let «local» := __k_lv_4; (do let __k_lv_8 ← (match pre with | (MaybeExpr.Absent ) => (pure true) | (MaybeExpr.Present c) => (do let __k_cmp_7 ← (do let __k_tr_5 ← (do let __k_arg_6 ← ((__kayo_req_eval c «local» w)); pure (__kayo_fn_contain __k_arg_6 "fn-requires-failed")); KayoBody.err __k_tr_5); pure (__k_cmp_7 == (CoreVal.Bool true)))); (let valid := __k_lv_8; (if (!valid) then (pure (Except.error (Exit.Fault "fn-requires-failed"))) else (do let __k_lv_15 ← (match dec with | (MaybeExpr.Absent ) => (pure (Except.ok Option.none)) | (MaybeExpr.Present d) => (do let __k_lv_12 ← (do let __k_scrut_11 ← (do let __k_tr_9 ← (do let __k_arg_10 ← ((__kayo_req_eval d «local» w)); pure (__kayo_fn_contain __k_arg_10 "decreases-eval-error")); KayoBody.err __k_tr_9); (match __k_scrut_11 with | (CoreVal.Num _ i) => (pure i) | (CoreVal.Seq xs) => (pure (Int.ofNat (UInt64.ofNat (xs).length).toNat)) | _ => (pure ((-1) : Int)))); (let m := __k_lv_12; (do let __k_lv_14 ← (let __k_scrut_13 := (caller).measure; (match __k_scrut_13 with | (Option.some (name, old)) => (if (name != n) then pure true else (pure (decide (m < old)))) | _ => (pure true))); (let smaller := __k_lv_14; (if (decide (m < (0 : Int))) then (pure (Except.error (Exit.Fault "decreases-negative"))) else (if (!smaller) then (pure (Except.error (Exit.Fault "decreases-not-decreasing"))) else (pure (Except.ok (Option.some (n, m))))))))))); (let measure := __k_lv_15; (do let __k_lv_18 ← (do let __k_sf_17 ← (do let __k_tr_16 ← (pure measure); KayoBody.err __k_tr_16); pure ({ «local» with measure := __k_sf_17 } : Env)); (let frame := __k_lv_18; (do let __k_arg_22 ← (do let __k_arg_21 ← (do let __k_tr_19 ← (do let __k_arg_20 ← ((__kayo_req_eval_tail body frame w n)); pure (__kayo_fn_finish __k_arg_20)); KayoBody.err __k_tr_19); KayoBody.lift (__kayo_fn_annotate ty __k_arg_21)); pure (Except.ok __k_arg_22))))))))))))))) : KayoBody kayo_argumentsIn kayo_argumentsOut Exit (Except Exit CoreVal)) Except.error
def __kayo_body_quantify (all : Bool) (xs : (List CoreVal)) (v : VarId) (b : CoreExpr) (e : Env) (w : World) : KayoBody kayo_argumentsIn kayo_argumentsOut Empty (Except Exit CoreVal) :=
  KayoBody.finish ((match xs with | [] => (pure (Except.ok (CoreVal.Bool all))) | (x :: rest) => (do let __k_lv_2 ← (do let __k_tr_0 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_bind e v x)); (__kayo_req_eval b __k_arg_1 w)); KayoBody.err __k_tr_0); (match __k_lv_2 with | CoreVal.Bool __k_cv_3 => (let ok := __k_cv_3; (if (ok == all) then ((__kayo_req_quantify all rest v b e w)) else (pure (Except.ok (CoreVal.Bool ok))))) | _ => (KayoLift.kRefuse "let-pattern-mismatch")))) : KayoBody kayo_argumentsIn kayo_argumentsOut Exit (Except Exit CoreVal)) Except.error
def __kayo_body_reduce (xs : (List CoreVal)) (z : CoreVal) (a : VarId) (v : VarId) (b : CoreExpr) (e : Env) (w : World) : KayoBody kayo_argumentsIn kayo_argumentsOut Empty (Except Exit CoreVal) :=
  KayoBody.finish ((match xs with | [] => (pure (Except.ok z)) | (x :: rest) => (do let __k_lv_3 ← (do let __k_tr_0 ← (do let __k_arg_2 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_bind e a z)); KayoLift.kLift (__kayo_fn_bind __k_arg_1 v x)); (__kayo_req_eval b __k_arg_2 w)); KayoBody.err __k_tr_0); (let next := __k_lv_3; ((__kayo_req_reduce rest next a v b e w))))) : KayoBody kayo_argumentsIn kayo_argumentsOut Exit (Except Exit CoreVal)) Except.error
def __kayo_body_select (arms : (List Arm)) (v : CoreVal) (e : Env) (w : World) : KayoBody kayo_argumentsIn kayo_argumentsOut Empty (Except Exit CoreVal) :=
  (match arms with | [] => (pure (Except.error (Exit.Fault "non-exhaustive-match"))) | ((Arm.Case p b) :: rest) => (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_accepts p v e)); (match __k_scrut_0 with | Option.none => ((__kayo_req_select rest v e w)) | (Option.some next) => ((__kayo_req_eval b next w)))))
def __kayo_body_select_tail (arms : (List Arm)) (v : CoreVal) (e : Env) (w : World) (me : String) : KayoBody kayo_argumentsIn kayo_argumentsOut Empty (Except Exit CoreVal) :=
  (match arms with | [] => (pure (Except.error (Exit.Fault "non-exhaustive-match"))) | ((Arm.Case p b) :: rest) => (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_accepts p v e)); (match __k_scrut_0 with | Option.none => ((__kayo_req_select_tail rest v e w me)) | (Option.some next) => ((__kayo_req_eval_tail b next w me)))))
def kayo_arguments_body : kayo_argumentsIn → KayoBody kayo_argumentsIn kayo_argumentsOut Empty kayo_argumentsOut
  | .call_arguments xs e w => do let v ← __kayo_body_arguments xs e w; pure (.ret_arguments v)
  | .call_assign fs m e w => do let v ← __kayo_body_assign fs m e w; pure (.ret_assign v)
  | .call_eval x e w => do let v ← __kayo_body_eval x e w; pure (.ret_eval v)
  | .call_eval_tail x e w me => do let v ← __kayo_body_eval_tail x e w me; pure (.ret_eval_tail v)
  | .call_invoke n args caller w tail => do let v ← __kayo_body_invoke n args caller w tail; pure (.ret_invoke v)
  | .call_invoke_frame n args caller w tail => do let v ← __kayo_body_invoke_frame n args caller w tail; pure (.ret_invoke_frame v)
  | .call_quantify all xs v b e w => do let v ← __kayo_body_quantify all xs v b e w; pure (.ret_quantify v)
  | .call_reduce xs z a v b e w => do let v ← __kayo_body_reduce xs z a v b e w; pure (.ret_reduce v)
  | .call_select arms v e w => do let v ← __kayo_body_select arms v e w; pure (.ret_select v)
  | .call_select_tail arms v e w me => do let v ← __kayo_body_select_tail arms v e w me; pure (.ret_select_tail v)
def kayo_arguments_step (r : kayo_argumentsIn → Outcome kayo_argumentsOut) (s : kayo_argumentsIn) := (kayo_arguments_body s).run r
theorem kayo_arguments_fuel_mono : FuelMono (runFuel kayo_arguments_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_arguments_body)
theorem kayo_arguments_step_eq (__r : kayo_argumentsIn → Outcome kayo_argumentsOut) (xs : (List CoreExpr)) (e : Env) (w : World) :
    kayo_arguments_step __r (.call_arguments xs e w) =
      KayoProg.run (do let v ← __kayo_body_arguments xs e w; pure (.ret_arguments v)) __r := rfl
abbrev kayo_assignIn := kayo_argumentsIn
abbrev kayo_assignOut := kayo_argumentsOut
abbrev kayo_assign_step := kayo_arguments_step
theorem kayo_assign_fuel_mono : FuelMono (runFuel kayo_assign_step) := kayo_arguments_fuel_mono
theorem kayo_assign_step_eq (__r : kayo_argumentsIn → Outcome kayo_argumentsOut) (fs : (List FieldExpr)) (m : (KayoMap String CoreVal)) (e : Env) (w : World) :
    kayo_assign_step __r (.call_assign fs m e w) =
      KayoProg.run (do let v ← __kayo_body_assign fs m e w; pure (.ret_assign v)) __r := rfl
abbrev kayo_evalIn := kayo_argumentsIn
abbrev kayo_evalOut := kayo_argumentsOut
abbrev kayo_eval_step := kayo_arguments_step
theorem kayo_eval_fuel_mono : FuelMono (runFuel kayo_eval_step) := kayo_arguments_fuel_mono
theorem kayo_eval_step_eq (__r : kayo_argumentsIn → Outcome kayo_argumentsOut) (x : CoreExpr) (e : Env) (w : World) :
    kayo_eval_step __r (.call_eval x e w) =
      KayoProg.run (do let v ← __kayo_body_eval x e w; pure (.ret_eval v)) __r := rfl
abbrev kayo_eval_tailIn := kayo_argumentsIn
abbrev kayo_eval_tailOut := kayo_argumentsOut
abbrev kayo_eval_tail_step := kayo_arguments_step
theorem kayo_eval_tail_fuel_mono : FuelMono (runFuel kayo_eval_tail_step) := kayo_arguments_fuel_mono
theorem kayo_eval_tail_step_eq (__r : kayo_argumentsIn → Outcome kayo_argumentsOut) (x : CoreExpr) (e : Env) (w : World) (me : String) :
    kayo_eval_tail_step __r (.call_eval_tail x e w me) =
      KayoProg.run (do let v ← __kayo_body_eval_tail x e w me; pure (.ret_eval_tail v)) __r := rfl
abbrev kayo_invokeIn := kayo_argumentsIn
abbrev kayo_invokeOut := kayo_argumentsOut
abbrev kayo_invoke_step := kayo_arguments_step
theorem kayo_invoke_fuel_mono : FuelMono (runFuel kayo_invoke_step) := kayo_arguments_fuel_mono
theorem kayo_invoke_step_eq (__r : kayo_argumentsIn → Outcome kayo_argumentsOut) (n : String) (args : (List CoreVal)) (caller : Env) (w : World) (tail : Bool) :
    kayo_invoke_step __r (.call_invoke n args caller w tail) =
      KayoProg.run (do let v ← __kayo_body_invoke n args caller w tail; pure (.ret_invoke v)) __r := rfl
abbrev kayo_invoke_frameIn := kayo_argumentsIn
abbrev kayo_invoke_frameOut := kayo_argumentsOut
abbrev kayo_invoke_frame_step := kayo_arguments_step
theorem kayo_invoke_frame_fuel_mono : FuelMono (runFuel kayo_invoke_frame_step) := kayo_arguments_fuel_mono
theorem kayo_invoke_frame_step_eq (__r : kayo_argumentsIn → Outcome kayo_argumentsOut) (n : String) (args : (List CoreVal)) (caller : Env) (w : World) (tail : Bool) :
    kayo_invoke_frame_step __r (.call_invoke_frame n args caller w tail) =
      KayoProg.run (do let v ← __kayo_body_invoke_frame n args caller w tail; pure (.ret_invoke_frame v)) __r := rfl
abbrev kayo_quantifyIn := kayo_argumentsIn
abbrev kayo_quantifyOut := kayo_argumentsOut
abbrev kayo_quantify_step := kayo_arguments_step
theorem kayo_quantify_fuel_mono : FuelMono (runFuel kayo_quantify_step) := kayo_arguments_fuel_mono
theorem kayo_quantify_step_eq (__r : kayo_argumentsIn → Outcome kayo_argumentsOut) (all : Bool) (xs : (List CoreVal)) (v : VarId) (b : CoreExpr) (e : Env) (w : World) :
    kayo_quantify_step __r (.call_quantify all xs v b e w) =
      KayoProg.run (do let v ← __kayo_body_quantify all xs v b e w; pure (.ret_quantify v)) __r := rfl
abbrev kayo_reduceIn := kayo_argumentsIn
abbrev kayo_reduceOut := kayo_argumentsOut
abbrev kayo_reduce_step := kayo_arguments_step
theorem kayo_reduce_fuel_mono : FuelMono (runFuel kayo_reduce_step) := kayo_arguments_fuel_mono
theorem kayo_reduce_step_eq (__r : kayo_argumentsIn → Outcome kayo_argumentsOut) (xs : (List CoreVal)) (z : CoreVal) (a : VarId) (v : VarId) (b : CoreExpr) (e : Env) (w : World) :
    kayo_reduce_step __r (.call_reduce xs z a v b e w) =
      KayoProg.run (do let v ← __kayo_body_reduce xs z a v b e w; pure (.ret_reduce v)) __r := rfl
abbrev kayo_selectIn := kayo_argumentsIn
abbrev kayo_selectOut := kayo_argumentsOut
abbrev kayo_select_step := kayo_arguments_step
theorem kayo_select_fuel_mono : FuelMono (runFuel kayo_select_step) := kayo_arguments_fuel_mono
theorem kayo_select_step_eq (__r : kayo_argumentsIn → Outcome kayo_argumentsOut) (arms : (List Arm)) (v : CoreVal) (e : Env) (w : World) :
    kayo_select_step __r (.call_select arms v e w) =
      KayoProg.run (do let v ← __kayo_body_select arms v e w; pure (.ret_select v)) __r := rfl
abbrev kayo_select_tailIn := kayo_argumentsIn
abbrev kayo_select_tailOut := kayo_argumentsOut
abbrev kayo_select_tail_step := kayo_arguments_step
theorem kayo_select_tail_fuel_mono : FuelMono (runFuel kayo_select_tail_step) := kayo_arguments_fuel_mono
theorem kayo_select_tail_step_eq (__r : kayo_argumentsIn → Outcome kayo_argumentsOut) (arms : (List Arm)) (v : CoreVal) (e : Env) (w : World) (me : String) :
    kayo_select_tail_step __r (.call_select_tail arms v e w me) =
      KayoProg.run (do let v ← __kayo_body_select_tail arms v e w me; pure (.ret_select_tail v)) __r := rfl
def __kayo_fn_arguments_fuel (fuel : Nat) (xs : (List CoreExpr)) (e : Env) (w : World) : Outcome (Except Exit (List CoreVal)) := do
  match ← runFuel kayo_arguments_step fuel (.call_arguments xs e w) with
  | .ret_arguments v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_arguments := @__kayo_fn_arguments_fuel
def __kayo_fn_arguments (xs : (List CoreExpr)) (e : Env) (w : World) : Outcome (Except Exit (List CoreVal)) := __kayo_fn_arguments_fuel defaultFuel xs e w
def __kayo_fn_assign_fuel (fuel : Nat) (fs : (List FieldExpr)) (m : (KayoMap String CoreVal)) (e : Env) (w : World) : Outcome (Except Exit (KayoMap String CoreVal)) := do
  match ← runFuel kayo_arguments_step fuel (.call_assign fs m e w) with
  | .ret_assign v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_assign := @__kayo_fn_assign_fuel
def __kayo_fn_assign (fs : (List FieldExpr)) (m : (KayoMap String CoreVal)) (e : Env) (w : World) : Outcome (Except Exit (KayoMap String CoreVal)) := __kayo_fn_assign_fuel defaultFuel fs m e w
def __kayo_fn_eval_fuel (fuel : Nat) (x : CoreExpr) (e : Env) (w : World) : Outcome (Except Exit CoreVal) := do
  match ← runFuel kayo_arguments_step fuel (.call_eval x e w) with
  | .ret_eval v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval := @__kayo_fn_eval_fuel
def __kayo_fn_eval (x : CoreExpr) (e : Env) (w : World) : Outcome (Except Exit CoreVal) := __kayo_fn_eval_fuel defaultFuel x e w
def __kayo_fn_eval_tail_fuel (fuel : Nat) (x : CoreExpr) (e : Env) (w : World) (me : String) : Outcome (Except Exit CoreVal) := do
  match ← runFuel kayo_arguments_step fuel (.call_eval_tail x e w me) with
  | .ret_eval_tail v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_tail := @__kayo_fn_eval_tail_fuel
def __kayo_fn_eval_tail (x : CoreExpr) (e : Env) (w : World) (me : String) : Outcome (Except Exit CoreVal) := __kayo_fn_eval_tail_fuel defaultFuel x e w me
def __kayo_fn_invoke_fuel (fuel : Nat) (n : String) (args : (List CoreVal)) (caller : Env) (w : World) (tail : Bool) : Outcome (Except Exit CoreVal) := do
  match ← runFuel kayo_arguments_step fuel (.call_invoke n args caller w tail) with
  | .ret_invoke v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_invoke := @__kayo_fn_invoke_fuel
def __kayo_fn_invoke (n : String) (args : (List CoreVal)) (caller : Env) (w : World) (tail : Bool) : Outcome (Except Exit CoreVal) := __kayo_fn_invoke_fuel defaultFuel n args caller w tail
def __kayo_fn_invoke_frame_fuel (fuel : Nat) (n : String) (args : (List CoreVal)) (caller : Env) (w : World) (tail : Bool) : Outcome (Except Exit CoreVal) := do
  match ← runFuel kayo_arguments_step fuel (.call_invoke_frame n args caller w tail) with
  | .ret_invoke_frame v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_invoke_frame := @__kayo_fn_invoke_frame_fuel
def __kayo_fn_invoke_frame (n : String) (args : (List CoreVal)) (caller : Env) (w : World) (tail : Bool) : Outcome (Except Exit CoreVal) := __kayo_fn_invoke_frame_fuel defaultFuel n args caller w tail
def __kayo_fn_quantify_fuel (fuel : Nat) (all : Bool) (xs : (List CoreVal)) (v : VarId) (b : CoreExpr) (e : Env) (w : World) : Outcome (Except Exit CoreVal) := do
  match ← runFuel kayo_arguments_step fuel (.call_quantify all xs v b e w) with
  | .ret_quantify v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_quantify := @__kayo_fn_quantify_fuel
def __kayo_fn_quantify (all : Bool) (xs : (List CoreVal)) (v : VarId) (b : CoreExpr) (e : Env) (w : World) : Outcome (Except Exit CoreVal) := __kayo_fn_quantify_fuel defaultFuel all xs v b e w
def __kayo_fn_reduce_fuel (fuel : Nat) (xs : (List CoreVal)) (z : CoreVal) (a : VarId) (v : VarId) (b : CoreExpr) (e : Env) (w : World) : Outcome (Except Exit CoreVal) := do
  match ← runFuel kayo_arguments_step fuel (.call_reduce xs z a v b e w) with
  | .ret_reduce v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_reduce := @__kayo_fn_reduce_fuel
def __kayo_fn_reduce (xs : (List CoreVal)) (z : CoreVal) (a : VarId) (v : VarId) (b : CoreExpr) (e : Env) (w : World) : Outcome (Except Exit CoreVal) := __kayo_fn_reduce_fuel defaultFuel xs z a v b e w
def __kayo_fn_select_fuel (fuel : Nat) (arms : (List Arm)) (v : CoreVal) (e : Env) (w : World) : Outcome (Except Exit CoreVal) := do
  match ← runFuel kayo_arguments_step fuel (.call_select arms v e w) with
  | .ret_select v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_select := @__kayo_fn_select_fuel
def __kayo_fn_select (arms : (List Arm)) (v : CoreVal) (e : Env) (w : World) : Outcome (Except Exit CoreVal) := __kayo_fn_select_fuel defaultFuel arms v e w
def __kayo_fn_select_tail_fuel (fuel : Nat) (arms : (List Arm)) (v : CoreVal) (e : Env) (w : World) (me : String) : Outcome (Except Exit CoreVal) := do
  match ← runFuel kayo_arguments_step fuel (.call_select_tail arms v e w me) with
  | .ret_select_tail v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_select_tail := @__kayo_fn_select_tail_fuel
def __kayo_fn_select_tail (arms : (List Arm)) (v : CoreVal) (e : Env) (w : World) (me : String) : Outcome (Except Exit CoreVal) := __kayo_fn_select_tail_fuel defaultFuel arms v e w me
end
@[expose] def __kayo_fn_eval_core_expr_flow (x : CoreExpr) (locals : (KayoMap Int CoreVal)) (w : World) : Outcome CoreFlow :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_eval x ({ locals := locals, measure := Option.none, depth := (0 : Int) } : Env) w)); (match __k_scrut_0 with | (Except.ok v) => (pure (CoreFlow.Value v)) | (Except.error (Exit.Return v)) => (pure (CoreFlow.Escape v)) | (Except.error (Exit.Fault code)) => (pure (CoreFlow.Fault code)))) : KayoBody Unit Unit Empty CoreFlow).run (fun _ => .timeout)
@[expose] section
inductive kayo_escapeIn where
  | call_escape (s : String) (start : UInt64) (i : UInt64)
inductive kayo_escapeOut where
  | ret_escape : String → kayo_escapeOut
abbrev __kayo_req_escape {ε : Type} (s : String) (start : UInt64) (i : UInt64) : KayoBody kayo_escapeIn kayo_escapeOut ε String :=
  KayoBody.bind (KayoBody.request (.call_escape s start i)) fun
    | .ret_escape v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_escape (s : String) (start : UInt64) (i : UInt64) : KayoBody kayo_escapeIn kayo_escapeOut Empty String :=
  (if (decide (i >= (UInt64.ofNat (s).utf8ByteSize))) then (pure (kayoStrSlice s start i)) else (do let __k_lv_1 ← (let __k_scrut_0 := (kayoStrByteAt s i); (match __k_scrut_0 with | (Option.some 34) => (pure "\\\"") | (Option.some 92) => (pure "\\\\") | (Option.some 10) => (pure "\\n") | (Option.some 13) => (pure "\\r") | (Option.some 9) => (pure "\\t") | (Option.some 0) => (pure "\\0") | _ => (pure ""))); (let code := __k_lv_1; (if (code == "") then (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); (__kayo_req_escape s start __k_arg_2)) else (do let __k_b_5 ← (do let __k_arg_3 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); let __k_arg_4 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); (__kayo_req_escape s __k_arg_3 __k_arg_4)); pure (KayoConcat.kConcat (KayoConcat.kConcat (kayoStrSlice s start i) code) __k_b_5))))))
def kayo_escape_body : kayo_escapeIn → KayoBody kayo_escapeIn kayo_escapeOut Empty kayo_escapeOut
  | .call_escape s start i => do let v ← __kayo_body_escape s start i; pure (.ret_escape v)
def kayo_escape_step (r : kayo_escapeIn → Outcome kayo_escapeOut) (s : kayo_escapeIn) := (kayo_escape_body s).run r
theorem kayo_escape_fuel_mono : FuelMono (runFuel kayo_escape_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_escape_body)
def __kayo_fn_escape_fuel (fuel : Nat) (s : String) (start : UInt64) (i : UInt64) : Outcome String := do
  match ← runFuel kayo_escape_step fuel (.call_escape s start i) with
  | .ret_escape v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_escape := @__kayo_fn_escape_fuel
def __kayo_fn_escape (s : String) (start : UInt64) (i : UInt64) : Outcome String := __kayo_fn_escape_fuel defaultFuel s start i
end
@[expose] def __kayo_fn_eval_core_expr_with_locals (x : CoreExpr) (locals : (KayoMap Int CoreVal)) (w : World) : Outcome (Except String CoreVal) :=
  ((let e := ({ locals := locals, measure := Option.none, depth := (0 : Int) } : Env); (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_eval x e w)); (match __k_scrut_1 with | (Except.ok v) | (Except.error (Exit.Return v)) => (pure (Except.ok v)) | (Except.error (Exit.Fault code)) => (pure (Except.error code))))) : KayoBody Unit Unit Empty (Except String CoreVal)).run (fun _ => .timeout)
@[expose] def __kayo_fn_eval_core_consts (cs : (List CoreConst)) (w : World) : Outcome (Except String World) :=
  (KayoBody.finish ((match cs with | [] => (pure (Except.ok w)) | ((CoreConst.Const n t a) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_eval_core_expr_with_locals a (KayoMap.empty : KayoMap Int CoreVal) w)); KayoBody.err __k_tr_0); (let v := __k_lv_1; (do let __k_lv_2 ← (KayoBody.lift (__kayo_fn_annotate t v)); (let av := __k_lv_2; (KayoBody.lift (__kayo_fn_eval_core_consts rest ({ w with constants := (KayoMap.insert (w).constants n av) } : World)))))))) : KayoBody Unit Unit String (Except String World)) Except.error : KayoBody Unit Unit Empty (Except String World)).run (fun _ => .timeout)
def __kayo_fn_execute (cs : (List CoreConst)) (ts : (List CoreTest)) (w : World) : Outcome (Except Exit CoreVal) :=
  (KayoBody.finish ((match cs with | ((CoreConst.Const n t a) :: rest) => (do let __k_lv_2 ← (do let __k_arg_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_eval a (__kayo_fn_empty_env ) w)); KayoBody.err __k_tr_0); KayoBody.lift (__kayo_fn_annotate t __k_arg_1)); (let v := __k_lv_2; (KayoBody.lift (__kayo_fn_execute rest ts ({ w with constants := (KayoMap.insert (w).constants n v) } : World))))) | [] => (match ts with | [] => (pure (Except.ok CoreVal.Unit)) | ((CoreTest.Test _ body) :: _) => (KayoBody.lift (__kayo_fn_eval body (__kayo_fn_empty_env ) w)))) : KayoBody Unit Unit Exit (Except Exit CoreVal)) Except.error : KayoBody Unit Unit Empty (Except Exit CoreVal)).run (fun _ => .timeout)
@[expose] def __kayo_fn_make_world (ds : (List DataDecl)) (fs : (List CoreFn)) (cs : (KayoMap String CoreVal)) : KayoRes World :=
  (do let __k_lv_11 : (KayoMap String CoreFn) ← (do let __k_fl_0 ← (pure fs); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String CoreFn)); __k_fl_0.foldlM (fun m f => (do let __k_lv_2 ← (pure f); (match __k_lv_2 with | CoreFn.Fn __k_cv_3 __k_cv_4 __k_cv_5 __k_cv_6 __k_cv_7 __k_cv_8 __k_cv_9 __k_cv_10 => (let n := __k_cv_3; (pure (KayoMap.insert m n f)))))) __k_fi_1); (let fns := __k_lv_11; (pure ({ constants := cs, functions := fns, hooks := ([] : List EvalHookEntry), decls := ds } : World))))
def __kayo_fn_hex_digit_lower (d : Int) : String :=
  (match d with | 0 => "0" | 1 => "1" | 2 => "2" | 3 => "3" | 4 => "4" | 5 => "5" | 6 => "6" | 7 => "7" | 8 => "8" | 9 => "9" | 10 => "a" | 11 => "b" | 12 => "c" | 13 => "d" | 14 => "e" | _ => "f")
@[expose] section
inductive kayo_hex_fixedIn where
  | call_hex_fixed (n : Int) (digits : Int)
inductive kayo_hex_fixedOut where
  | ret_hex_fixed : String → kayo_hex_fixedOut
abbrev __kayo_req_hex_fixed {ε : Type} (n : Int) (digits : Int) : KayoBody kayo_hex_fixedIn kayo_hex_fixedOut ε String :=
  KayoBody.bind (KayoBody.request (.call_hex_fixed n digits)) fun
    | .ret_hex_fixed v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_hex_fixed (n : Int) (digits : Int) : KayoBody kayo_hex_fixedIn kayo_hex_fixedOut Empty String :=
  (if (decide (digits <= (0 : Int))) then (pure "") else (do let __k_a_2 ← (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kDiv n (16 : Int))); let __k_arg_1 ← (KayoLift.kLift (KayoInt.kSub digits (1 : Int))); (__kayo_req_hex_fixed __k_arg_0 __k_arg_1)); let __k_b_4 ← (do let __k_arg_3 ← (KayoLift.kLift (KayoInt.kRem n (16 : Int))); pure (__kayo_fn_hex_digit_lower __k_arg_3)); pure (KayoConcat.kConcat __k_a_2 __k_b_4)))
def kayo_hex_fixed_body : kayo_hex_fixedIn → KayoBody kayo_hex_fixedIn kayo_hex_fixedOut Empty kayo_hex_fixedOut
  | .call_hex_fixed n digits => do let v ← __kayo_body_hex_fixed n digits; pure (.ret_hex_fixed v)
def kayo_hex_fixed_step (r : kayo_hex_fixedIn → Outcome kayo_hex_fixedOut) (s : kayo_hex_fixedIn) := (kayo_hex_fixed_body s).run r
theorem kayo_hex_fixed_fuel_mono : FuelMono (runFuel kayo_hex_fixed_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_hex_fixed_body)
def __kayo_fn_hex_fixed_fuel (fuel : Nat) (n : Int) (digits : Int) : Outcome String := do
  match ← runFuel kayo_hex_fixed_step fuel (.call_hex_fixed n digits) with
  | .ret_hex_fixed v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_hex_fixed := @__kayo_fn_hex_fixed_fuel
def __kayo_fn_hex_fixed (n : Int) (digits : Int) : Outcome String := __kayo_fn_hex_fixed_fuel defaultFuel n digits
end
def __kayo_fn_join (xs : (List String)) : String :=
  Id.run ((do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure ""); __k_fl_0.foldlM (fun acc s => (if (acc == "") then (pure s) else (pure (KayoConcat.kConcat (KayoConcat.kConcat acc ", ") s)))) __k_fi_1) : Id String)
@[expose] section
inductive kayo_render_bytesIn where
  | call_render_bytes (bs : KayoBytes) (i : UInt64)
inductive kayo_render_bytesOut where
  | ret_render_bytes : String → kayo_render_bytesOut
abbrev __kayo_req_render_bytes {ε : Type} (bs : KayoBytes) (i : UInt64) : KayoBody kayo_render_bytesIn kayo_render_bytesOut ε String :=
  KayoBody.bind (KayoBody.request (.call_render_bytes bs i)) fun
    | .ret_render_bytes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_render_bytes (bs : KayoBytes) (i : UInt64) : KayoBody kayo_render_bytesIn kayo_render_bytesOut Empty String :=
  (let __k_scrut_0 := (KayoBytes.get bs i); (match __k_scrut_0 with | Option.none => (pure "") | (Option.some b) => (do let __k_a_2 ← (do let __k_a_1 ← (if (i == (0 : UInt64)) then (pure "") else (pure ", ")); pure (KayoConcat.kConcat __k_a_1 (toString (b : UInt8)))); let __k_b_4 ← (do let __k_arg_3 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); (__kayo_req_render_bytes bs __k_arg_3)); pure (KayoConcat.kConcat __k_a_2 __k_b_4))))
def kayo_render_bytes_body : kayo_render_bytesIn → KayoBody kayo_render_bytesIn kayo_render_bytesOut Empty kayo_render_bytesOut
  | .call_render_bytes bs i => do let v ← __kayo_body_render_bytes bs i; pure (.ret_render_bytes v)
def kayo_render_bytes_step (r : kayo_render_bytesIn → Outcome kayo_render_bytesOut) (s : kayo_render_bytesIn) := (kayo_render_bytes_body s).run r
theorem kayo_render_bytes_fuel_mono : FuelMono (runFuel kayo_render_bytes_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_render_bytes_body)
def __kayo_fn_render_bytes_fuel (fuel : Nat) (bs : KayoBytes) (i : UInt64) : Outcome String := do
  match ← runFuel kayo_render_bytes_step fuel (.call_render_bytes bs i) with
  | .ret_render_bytes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_render_bytes := @__kayo_fn_render_bytes_fuel
def __kayo_fn_render_bytes (bs : KayoBytes) (i : UInt64) : Outcome String := __kayo_fn_render_bytes_fuel defaultFuel bs i
end
@[expose] section
inductive kayo_renderIn where
  | call_render (ds : (List DataDecl)) (v : CoreVal)
  | call_render_fields (ds : (List DataDecl)) (fs : (KayoMap String CoreVal))
  | call_render_list (ds : (List DataDecl)) (xs : (List CoreVal))
inductive kayo_renderOut where
  | ret_render : String → kayo_renderOut
  | ret_render_fields : String → kayo_renderOut
  | ret_render_list : String → kayo_renderOut
abbrev __kayo_req_render {ε : Type} (ds : (List DataDecl)) (v : CoreVal) : KayoBody kayo_renderIn kayo_renderOut ε String :=
  KayoBody.bind (KayoBody.request (.call_render ds v)) fun
    | .ret_render v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_render_fields {ε : Type} (ds : (List DataDecl)) (fs : (KayoMap String CoreVal)) : KayoBody kayo_renderIn kayo_renderOut ε String :=
  KayoBody.bind (KayoBody.request (.call_render_fields ds fs)) fun
    | .ret_render_fields v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_render_list {ε : Type} (ds : (List DataDecl)) (xs : (List CoreVal)) : KayoBody kayo_renderIn kayo_renderOut ε String :=
  KayoBody.bind (KayoBody.request (.call_render_list ds xs)) fun
    | .ret_render_list v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_render (ds : (List DataDecl)) (v : CoreVal) : KayoBody kayo_renderIn kayo_renderOut Empty String :=
  (match v with | (CoreVal.Unit ) => (pure "unit") | (CoreVal.Bool b) => (if b then (pure "bool(true)") else (pure "bool(false)")) | (CoreVal.Num _ n) => (pure (KayoConcat.kConcat (KayoConcat.kConcat "int(" (toString (n : Int))) ")")) | (CoreVal.Float "F32" b) => (do let __k_a_1 ← (do let __k_b_0 ← (KayoBody.lift (__kayo_fn_hex_fixed b (8 : Int))); pure (KayoConcat.kConcat "f32(0x" __k_b_0)); pure (KayoConcat.kConcat __k_a_1 ")")) | (CoreVal.Float _ b) => (do let __k_a_3 ← (do let __k_b_2 ← (KayoBody.lift (__kayo_fn_hex_fixed b (16 : Int))); pure (KayoConcat.kConcat "f64(0x" __k_b_2)); pure (KayoConcat.kConcat __k_a_3 ")")) | (CoreVal.Text s) => (do let __k_a_5 ← (do let __k_b_4 ← (KayoBody.lift (__kayo_fn_escape s (0 : UInt64) (0 : UInt64))); pure (KayoConcat.kConcat "str(\"" __k_b_4)); pure (KayoConcat.kConcat __k_a_5 "\")")) | (CoreVal.Raw bs) => (do let __k_a_7 ← (do let __k_b_6 ← (KayoBody.lift (__kayo_fn_render_bytes bs (0 : UInt64))); pure (KayoConcat.kConcat "bytes([" __k_b_6)); pure (KayoConcat.kConcat __k_a_7 "])")) | (CoreVal.Pair a b) => (do let __k_a_12 ← (do let __k_a_10 ← (do let __k_a_9 ← (do let __k_b_8 ← ((__kayo_req_render ds a)); pure (KayoConcat.kConcat "tuple(" __k_b_8)); pure (KayoConcat.kConcat __k_a_9 ", ")); let __k_b_11 ← ((__kayo_req_render ds b)); pure (KayoConcat.kConcat __k_a_10 __k_b_11)); pure (KayoConcat.kConcat __k_a_12 ")")) | (CoreVal.Opt (Option.some x)) => (do let __k_a_14 ← (do let __k_b_13 ← ((__kayo_req_render ds x)); pure (KayoConcat.kConcat "some(" __k_b_13)); pure (KayoConcat.kConcat __k_a_14 ")")) | (CoreVal.Opt Option.none) => (pure "none") | (CoreVal.Outcome (Except.ok x)) => (do let __k_a_16 ← (do let __k_b_15 ← ((__kayo_req_render ds x)); pure (KayoConcat.kConcat "ok(" __k_b_15)); pure (KayoConcat.kConcat __k_a_16 ")")) | (CoreVal.Outcome (Except.error x)) => (do let __k_a_18 ← (do let __k_b_17 ← ((__kayo_req_render ds x)); pure (KayoConcat.kConcat "err(" __k_b_17)); pure (KayoConcat.kConcat __k_a_18 ")")) | (CoreVal.Seq xs) => (do let __k_a_20 ← (do let __k_b_19 ← ((__kayo_req_render_list ds xs)); pure (KayoConcat.kConcat "list([" __k_b_19)); pure (KayoConcat.kConcat __k_a_20 "])")) | (CoreVal.Dict m) => (do let __k_a_30 ← (do let __k_b_29 ← (do let __k_arg_28 ← (do let __k_fl_21 ← (KayoBody.lift (__kayo_fn_ordered ds m)); let __k_fi_22 ← (pure ([] : List String)); __k_fl_21.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_e_27 ← (do let __k_a_25 ← (do let __k_a_24 ← ((__kayo_req_render ds (p).fst)); pure (KayoConcat.kConcat __k_a_24 " => ")); let __k_b_26 ← ((__kayo_req_render ds (p).snd)); pure (KayoConcat.kConcat __k_a_25 __k_b_26)); pure (__fold_acc_0 ++ [__k_e_27])))) __k_fi_22); pure (__kayo_fn_join __k_arg_28)); pure (KayoConcat.kConcat "map({" __k_b_29)); pure (KayoConcat.kConcat __k_a_30 "})")) | (CoreVal.Keys m) => (do let __k_a_37 ← (do let __k_b_36 ← (do let __k_arg_35 ← (do let __k_fl_31 ← (KayoBody.lift (__kayo_fn_ordered ds m)); let __k_fi_32 ← (pure ([] : List String)); __k_fl_31.foldlM (fun __fold_acc_2 __fold_el_3 => (let p := __fold_el_3; (do let __k_e_34 ← ((__kayo_req_render ds (p).fst)); pure (__fold_acc_2 ++ [__k_e_34])))) __k_fi_32); pure (__kayo_fn_join __k_arg_35)); pure (KayoConcat.kConcat "set({" __k_b_36)); pure (KayoConcat.kConcat __k_a_37 "})")) | (CoreVal.Ctor n k xs) => (do let __k_a_41 ← (do let __k_b_40 ← (if (xs == ([] : List CoreVal)) then (pure "") else (do let __k_a_39 ← (do let __k_b_38 ← ((__kayo_req_render_list ds xs)); pure (KayoConcat.kConcat "(" __k_b_38)); pure (KayoConcat.kConcat __k_a_39 ")"))); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "ctor(" n) "::") k) __k_b_40)); pure (KayoConcat.kConcat __k_a_41 ")")) | (CoreVal.Record n fs) => (do let __k_a_43 ← (do let __k_b_42 ← ((__kayo_req_render_fields ds fs)); pure (KayoConcat.kConcat (KayoConcat.kConcat "struct(" n) __k_b_42)); pure (KayoConcat.kConcat __k_a_43 ")")) | (CoreVal.Variant n k fs) => (do let __k_a_45 ← (do let __k_b_44 ← ((__kayo_req_render_fields ds fs)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "ctor_struct(" n) "::") k) __k_b_44)); pure (KayoConcat.kConcat __k_a_45 ")")))
def __kayo_body_render_fields (ds : (List DataDecl)) (fs : (KayoMap String CoreVal)) : KayoBody kayo_renderIn kayo_renderOut Empty String :=
  (do let __k_a_7 ← (do let __k_b_6 ← (do let __k_arg_5 ← (do let __k_fl_0 ← (pure (fs).entries); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_e_4 ← (do let __k_b_3 ← ((__kayo_req_render ds (p).snd)); pure (KayoConcat.kConcat (KayoConcat.kConcat (p).fst ": ") __k_b_3)); pure (__fold_acc_0 ++ [__k_e_4])))) __k_fi_1); pure (__kayo_fn_join __k_arg_5)); pure (KayoConcat.kConcat "{" __k_b_6)); pure (KayoConcat.kConcat __k_a_7 "}"))
def __kayo_body_render_list (ds : (List DataDecl)) (xs : (List CoreVal)) : KayoBody kayo_renderIn kayo_renderOut Empty String :=
  (do let __k_arg_4 ← (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_3 ← ((__kayo_req_render ds x)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1); pure (__kayo_fn_join __k_arg_4))
def kayo_render_body : kayo_renderIn → KayoBody kayo_renderIn kayo_renderOut Empty kayo_renderOut
  | .call_render ds v => do let v ← __kayo_body_render ds v; pure (.ret_render v)
  | .call_render_fields ds fs => do let v ← __kayo_body_render_fields ds fs; pure (.ret_render_fields v)
  | .call_render_list ds xs => do let v ← __kayo_body_render_list ds xs; pure (.ret_render_list v)
def kayo_render_step (r : kayo_renderIn → Outcome kayo_renderOut) (s : kayo_renderIn) := (kayo_render_body s).run r
theorem kayo_render_fuel_mono : FuelMono (runFuel kayo_render_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_render_body)
theorem kayo_render_step_eq (__r : kayo_renderIn → Outcome kayo_renderOut) (ds : (List DataDecl)) (v : CoreVal) :
    kayo_render_step __r (.call_render ds v) =
      KayoProg.run (do let v ← __kayo_body_render ds v; pure (.ret_render v)) __r := rfl
abbrev kayo_render_fieldsIn := kayo_renderIn
abbrev kayo_render_fieldsOut := kayo_renderOut
abbrev kayo_render_fields_step := kayo_render_step
theorem kayo_render_fields_fuel_mono : FuelMono (runFuel kayo_render_fields_step) := kayo_render_fuel_mono
theorem kayo_render_fields_step_eq (__r : kayo_renderIn → Outcome kayo_renderOut) (ds : (List DataDecl)) (fs : (KayoMap String CoreVal)) :
    kayo_render_fields_step __r (.call_render_fields ds fs) =
      KayoProg.run (do let v ← __kayo_body_render_fields ds fs; pure (.ret_render_fields v)) __r := rfl
abbrev kayo_render_listIn := kayo_renderIn
abbrev kayo_render_listOut := kayo_renderOut
abbrev kayo_render_list_step := kayo_render_step
theorem kayo_render_list_fuel_mono : FuelMono (runFuel kayo_render_list_step) := kayo_render_fuel_mono
theorem kayo_render_list_step_eq (__r : kayo_renderIn → Outcome kayo_renderOut) (ds : (List DataDecl)) (xs : (List CoreVal)) :
    kayo_render_list_step __r (.call_render_list ds xs) =
      KayoProg.run (do let v ← __kayo_body_render_list ds xs; pure (.ret_render_list v)) __r := rfl
def __kayo_fn_render_fuel (fuel : Nat) (ds : (List DataDecl)) (v : CoreVal) : Outcome String := do
  match ← runFuel kayo_render_step fuel (.call_render ds v) with
  | .ret_render v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_render := @__kayo_fn_render_fuel
def __kayo_fn_render (ds : (List DataDecl)) (v : CoreVal) : Outcome String := __kayo_fn_render_fuel defaultFuel ds v
def __kayo_fn_render_fields_fuel (fuel : Nat) (ds : (List DataDecl)) (fs : (KayoMap String CoreVal)) : Outcome String := do
  match ← runFuel kayo_render_step fuel (.call_render_fields ds fs) with
  | .ret_render_fields v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_render_fields := @__kayo_fn_render_fields_fuel
def __kayo_fn_render_fields (ds : (List DataDecl)) (fs : (KayoMap String CoreVal)) : Outcome String := __kayo_fn_render_fields_fuel defaultFuel ds fs
def __kayo_fn_render_list_fuel (fuel : Nat) (ds : (List DataDecl)) (xs : (List CoreVal)) : Outcome String := do
  match ← runFuel kayo_render_step fuel (.call_render_list ds xs) with
  | .ret_render_list v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_render_list := @__kayo_fn_render_list_fuel
def __kayo_fn_render_list (ds : (List DataDecl)) (xs : (List CoreVal)) : Outcome String := __kayo_fn_render_list_fuel defaultFuel ds xs
end
@[expose] def __kayo_fn_eval_program (program : CoreProgram) : Outcome (Except String String) :=
  ((do let __k_lv_0 ← (pure program); (match __k_lv_0 with | CoreProgram.Program __k_cv_4 __k_cv_5 __k_cv_6 __k_cv_7 => (let ds := __k_cv_4; (let cs := __k_cv_5; (let fs := __k_cv_6; (let ts := __k_cv_7; (do let __k_lv_1 ← (KayoLift.kLift (__kayo_fn_make_world ds fs (KayoMap.empty : KayoMap String CoreVal))); (let w := __k_lv_1; (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_execute cs ts w)); (match __k_scrut_2 with | (Except.ok v) | (Except.error (Exit.Return v)) => (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_render ds v)); pure (Except.ok __k_arg_3)) | (Except.error (Exit.Fault code)) => (pure (Except.error code)))))))))))) : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
@[expose] def __kayo_fn_match_core_pat (p : CorePat) (v : CoreVal) (locals : (KayoMap Int CoreVal)) : Outcome (Option (KayoMap Int CoreVal)) :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_accepts p v ({ locals := locals, measure := Option.none, depth := (0 : Int) } : Env))); (match __k_scrut_0 with | (Option.some e) => (pure (Option.some (e).locals)) | Option.none => (pure Option.none))) : KayoBody Unit Unit Empty (Option (KayoMap Int CoreVal))).run (fun _ => .timeout)
@[expose] def __kayo_fn_render_core_val (w : World) (v : CoreVal) : Outcome String :=
  ((KayoBody.lift (__kayo_fn_render (w).decls v)) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)

theorem annotate_raw_succ (__k : Nat) (t : CoreTy) (v : CoreVal) :
    runFuel kayo_annotate_step (__k + 1) (.call_annotate t v) =
      tagOutcome kayo_annotateOut.ret_annotate (KayoProg.run (__kayo_body_annotate t v) (runFuel kayo_annotate_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_annotate t v) (runFuel kayo_annotate_step __k) kayo_annotateOut.ret_annotate

theorem annotate_succ (__k : Nat) (t : CoreTy) (v : CoreVal) :
    __kayo_fn_annotate_fuel (__k + 1) t v = KayoProg.run (__kayo_body_annotate t v) (runFuel kayo_annotate_step __k) := by
  unfold __kayo_fn_annotate_fuel
  rw [annotate_raw_succ]
  cases KayoProg.run (__kayo_body_annotate t v) (runFuel kayo_annotate_step __k) <;> rfl

theorem eval_zero (x : CoreExpr) (e : Env) (w : World) :
    __kayo_fn_eval_fuel 0 x e w = .timeout := rfl

theorem eval_raw_succ (__k : Nat) (x : CoreExpr) (e : Env) (w : World) :
    runFuel kayo_arguments_step (__k + 1) (.call_eval x e w) =
      tagOutcome kayo_argumentsOut.ret_eval (KayoProg.run (__kayo_body_eval x e w) (runFuel kayo_arguments_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval x e w) (runFuel kayo_arguments_step __k) kayo_argumentsOut.ret_eval

theorem eval_succ (__k : Nat) (x : CoreExpr) (e : Env) (w : World) :
    __kayo_fn_eval_fuel (__k + 1) x e w = KayoProg.run (__kayo_body_eval x e w) (runFuel kayo_arguments_step __k) := by
  unfold __kayo_fn_eval_fuel
  rw [eval_raw_succ]
  cases KayoProg.run (__kayo_body_eval x e w) (runFuel kayo_arguments_step __k) <;> rfl

theorem eval_dispatch (__k : Nat) (x : CoreExpr) (e : Env) (w : World) :
    runFuel kayo_arguments_step __k (.call_eval x e w) = tagOutcome kayo_argumentsOut.ret_eval (__kayo_fn_eval_fuel __k x e w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_raw_succ, eval_succ]

theorem eval_request_eval {ε : Type} (__k : Nat) (x : CoreExpr) (e : Env) (w : World) :
    KayoProg.eval (__kayo_req_eval (ε := ε) x e w) (runFuel kayo_arguments_step __k) =
      match __kayo_fn_eval_fuel __k x e w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_dispatch]
  cases __kayo_fn_eval_fuel __k x e w <;> rfl

end KayoSpec.IrSpec
