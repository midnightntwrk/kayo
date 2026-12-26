module
public import Spec.ProbeCmp
public import Spec.ProbeCanon
public import Spec.Rulings
public import Spec.Points

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
@[expose] section
inductive kayo_innerIn where
  | call_inner (p : KorePattern)
inductive kayo_innerOut where
  | ret_inner : KorePattern → kayo_innerOut
abbrev __kayo_req_inner {ε : Type} (p : KorePattern) : KayoBody kayo_innerIn kayo_innerOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_inner p)) fun
    | .ret_inner v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_inner (p : KorePattern) : KayoBody kayo_innerIn kayo_innerOut Empty KorePattern :=
  (match p with | (KorePattern.Exists _ _ q) => ((__kayo_req_inner q)) | _ => (pure p))
def kayo_inner_body : kayo_innerIn → KayoBody kayo_innerIn kayo_innerOut Empty kayo_innerOut
  | .call_inner p => do let v ← __kayo_body_inner p; pure (.ret_inner v)
def kayo_inner_step (r : kayo_innerIn → Outcome kayo_innerOut) (s : kayo_innerIn) := (kayo_inner_body s).run r
theorem kayo_inner_fuel_mono : FuelMono (runFuel kayo_inner_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_inner_body)
def __kayo_fn_inner_fuel (fuel : Nat) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_inner_step fuel (.call_inner p) with
  | .ret_inner v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_inner := @__kayo_fn_inner_fuel
def __kayo_fn_inner (p : KorePattern) : Outcome KorePattern := __kayo_fn_inner_fuel defaultFuel p
end
@[expose] section
inductive kayo_may_meetIn where
  | call_may_meet (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (l : KorePattern) (r : KorePattern)
  | call_meet_all (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (ps : (List KorePattern)) (qs : (List KorePattern))
inductive kayo_may_meetOut where
  | ret_may_meet : (Option (KayoMap String KorePattern)) → kayo_may_meetOut
  | ret_meet_all : (Option (KayoMap String KorePattern)) → kayo_may_meetOut
abbrev __kayo_req_may_meet {ε : Type} (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (l : KorePattern) (r : KorePattern) : KayoBody kayo_may_meetIn kayo_may_meetOut ε (Option (KayoMap String KorePattern)) :=
  KayoBody.bind (KayoBody.request (.call_may_meet apart bound l r)) fun
    | .ret_may_meet v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_meet_all {ε : Type} (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (ps : (List KorePattern)) (qs : (List KorePattern)) : KayoBody kayo_may_meetIn kayo_may_meetOut ε (Option (KayoMap String KorePattern)) :=
  KayoBody.bind (KayoBody.request (.call_meet_all apart bound ps qs)) fun
    | .ret_meet_all v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_may_meet (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (l : KorePattern) (r : KorePattern) : KayoBody kayo_may_meetIn kayo_may_meetOut Empty (Option (KayoMap String KorePattern)) :=
  (let __k_scrut_0 := (l, r); (match __k_scrut_0 with | (_, (KorePattern.ElemVar (KoreElemVar.ElemVar x _))) => (let __k_scrut_1 := (KayoMap.get bound x); (match __k_scrut_1 with | (Option.some t) => ((__kayo_req_may_meet apart bound l t)) | Option.none => (pure (Option.some (KayoMap.insert bound x l))))) | ((KorePattern.App (KoreApp.App f _ ps)), (KorePattern.App (KoreApp.App g _ qs))) => (if (f != g) then (if (KayoSet.contains apart (KayoConcat.kConcat (KayoConcat.kConcat f " ") g)) then (pure Option.none) else (pure (Option.some bound))) else (do let __k_scrut_2 ← ((__kayo_req_meet_all apart bound ps qs)); (match __k_scrut_2 with | (Option.some m) => (pure (Option.some m)) | Option.none => (let __k_scrut_3 := (ps, qs); (match __k_scrut_3 with | ((a :: [b]), (c :: [d])) => (do let __k_if_4 ← (if (a == b) then pure true else (pure (c == d))); if __k_if_4 then (pure Option.none) else ((__kayo_req_meet_all apart bound [a, b] [d, c]))) | _ => (pure Option.none)))))) | _ => (pure (Option.some bound))))
def __kayo_body_meet_all (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (ps : (List KorePattern)) (qs : (List KorePattern)) : KayoBody kayo_may_meetIn kayo_may_meetOut Empty (Option (KayoMap String KorePattern)) :=
  (let __k_scrut_0 := (ps, qs); (match __k_scrut_0 with | ((p :: more), (q :: rest)) => (do let __k_scrut_1 ← ((__kayo_req_may_meet apart bound p q)); (match __k_scrut_1 with | (Option.some m) => ((__kayo_req_meet_all apart m more rest)) | Option.none => (pure Option.none))) | _ => (pure (Option.some bound))))
def kayo_may_meet_body : kayo_may_meetIn → KayoBody kayo_may_meetIn kayo_may_meetOut Empty kayo_may_meetOut
  | .call_may_meet apart bound l r => do let v ← __kayo_body_may_meet apart bound l r; pure (.ret_may_meet v)
  | .call_meet_all apart bound ps qs => do let v ← __kayo_body_meet_all apart bound ps qs; pure (.ret_meet_all v)
def kayo_may_meet_step (r : kayo_may_meetIn → Outcome kayo_may_meetOut) (s : kayo_may_meetIn) := (kayo_may_meet_body s).run r
theorem kayo_may_meet_fuel_mono : FuelMono (runFuel kayo_may_meet_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_may_meet_body)
theorem kayo_may_meet_step_eq (__r : kayo_may_meetIn → Outcome kayo_may_meetOut) (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (l : KorePattern) (r : KorePattern) :
    kayo_may_meet_step __r (.call_may_meet apart bound l r) =
      KayoProg.run (do let v ← __kayo_body_may_meet apart bound l r; pure (.ret_may_meet v)) __r := rfl
abbrev kayo_meet_allIn := kayo_may_meetIn
abbrev kayo_meet_allOut := kayo_may_meetOut
abbrev kayo_meet_all_step := kayo_may_meet_step
theorem kayo_meet_all_fuel_mono : FuelMono (runFuel kayo_meet_all_step) := kayo_may_meet_fuel_mono
theorem kayo_meet_all_step_eq (__r : kayo_may_meetIn → Outcome kayo_may_meetOut) (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    kayo_meet_all_step __r (.call_meet_all apart bound ps qs) =
      KayoProg.run (do let v ← __kayo_body_meet_all apart bound ps qs; pure (.ret_meet_all v)) __r := rfl
def __kayo_fn_may_meet_fuel (fuel : Nat) (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (l : KorePattern) (r : KorePattern) : Outcome (Option (KayoMap String KorePattern)) := do
  match ← runFuel kayo_may_meet_step fuel (.call_may_meet apart bound l r) with
  | .ret_may_meet v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_may_meet := @__kayo_fn_may_meet_fuel
def __kayo_fn_may_meet (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (l : KorePattern) (r : KorePattern) : Outcome (Option (KayoMap String KorePattern)) := __kayo_fn_may_meet_fuel defaultFuel apart bound l r
def __kayo_fn_meet_all_fuel (fuel : Nat) (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (ps : (List KorePattern)) (qs : (List KorePattern)) : Outcome (Option (KayoMap String KorePattern)) := do
  match ← runFuel kayo_may_meet_step fuel (.call_meet_all apart bound ps qs) with
  | .ret_meet_all v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_meet_all := @__kayo_fn_meet_all_fuel
def __kayo_fn_meet_all (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (ps : (List KorePattern)) (qs : (List KorePattern)) : Outcome (Option (KayoMap String KorePattern)) := __kayo_fn_meet_all_fuel defaultFuel apart bound ps qs
end
@[expose] section
inductive kayo_can_holdIn where
  | call_can_hold (apart : (KayoSet String)) (p : KorePattern)
inductive kayo_can_holdOut where
  | ret_can_hold : Bool → kayo_can_holdOut
abbrev __kayo_req_can_hold {ε : Type} (apart : (KayoSet String)) (p : KorePattern) : KayoBody kayo_can_holdIn kayo_can_holdOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_can_hold apart p)) fun
    | .ret_can_hold v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_can_hold (apart : (KayoSet String)) (p : KorePattern) : KayoBody kayo_can_holdIn kayo_can_holdOut Empty Bool :=
  (match p with | (KorePattern.And _ xs) => (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc x => (if acc then ((__kayo_req_can_hold apart x)) else pure false)) __k_fi_1) | (KorePattern.Ceil _ _ (KorePattern.And _ (l :: [r]))) => (match l with | (KorePattern.Exists _ _ _) => (do let __k_cmp_3 ← (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_inner l)); KayoBody.lift (__kayo_fn_may_meet apart (KayoMap.empty : KayoMap String KorePattern) r __k_arg_2)); pure (__k_cmp_3 != Option.none)) | _ => (do let __k_cmp_5 ← (do let __k_arg_4 ← (KayoBody.lift (__kayo_fn_inner r)); KayoBody.lift (__kayo_fn_may_meet apart (KayoMap.empty : KayoMap String KorePattern) l __k_arg_4)); pure (__k_cmp_5 != Option.none))) | _ => (pure true))
def kayo_can_hold_body : kayo_can_holdIn → KayoBody kayo_can_holdIn kayo_can_holdOut Empty kayo_can_holdOut
  | .call_can_hold apart p => do let v ← __kayo_body_can_hold apart p; pure (.ret_can_hold v)
def kayo_can_hold_step (r : kayo_can_holdIn → Outcome kayo_can_holdOut) (s : kayo_can_holdIn) := (kayo_can_hold_body s).run r
theorem kayo_can_hold_fuel_mono : FuelMono (runFuel kayo_can_hold_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_can_hold_body)
def __kayo_fn_can_hold_fuel (fuel : Nat) (apart : (KayoSet String)) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_can_hold_step fuel (.call_can_hold apart p) with
  | .ret_can_hold v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_can_hold := @__kayo_fn_can_hold_fuel
def __kayo_fn_can_hold (apart : (KayoSet String)) (p : KorePattern) : Outcome Bool := __kayo_fn_can_hold_fuel defaultFuel apart p
end
@[expose] section
inductive kayo_is_conditionIn where
  | call_is_condition (p : KorePattern)
inductive kayo_is_conditionOut where
  | ret_is_condition : Bool → kayo_is_conditionOut
abbrev __kayo_req_is_condition {ε : Type} (p : KorePattern) : KayoBody kayo_is_conditionIn kayo_is_conditionOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_is_condition p)) fun
    | .ret_is_condition v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_is_condition (p : KorePattern) : KayoBody kayo_is_conditionIn kayo_is_conditionOut Empty Bool :=
  (match p with | (KorePattern.App _) => (pure false) | (KorePattern.Dv _ _) => (pure false) | (KorePattern.And _ xs) => (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc x => (if acc then ((__kayo_req_is_condition x)) else pure false)) __k_fi_1) | _ => (pure true))
def kayo_is_condition_body : kayo_is_conditionIn → KayoBody kayo_is_conditionIn kayo_is_conditionOut Empty kayo_is_conditionOut
  | .call_is_condition p => do let v ← __kayo_body_is_condition p; pure (.ret_is_condition v)
def kayo_is_condition_step (r : kayo_is_conditionIn → Outcome kayo_is_conditionOut) (s : kayo_is_conditionIn) := (kayo_is_condition_body s).run r
theorem kayo_is_condition_fuel_mono : FuelMono (runFuel kayo_is_condition_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_is_condition_body)
def __kayo_fn_is_condition_fuel (fuel : Nat) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_is_condition_step fuel (.call_is_condition p) with
  | .ret_is_condition v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_is_condition := @__kayo_fn_is_condition_fuel
def __kayo_fn_is_condition (p : KorePattern) : Outcome Bool := __kayo_fn_is_condition_fuel defaultFuel p
end
@[expose] section
inductive kayo_core_ofIn where
  | call_core_of (p : KorePattern)
inductive kayo_core_ofOut where
  | ret_core_of : KorePattern → kayo_core_ofOut
abbrev __kayo_req_core_of {ε : Type} (p : KorePattern) : KayoBody kayo_core_ofIn kayo_core_ofOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_core_of p)) fun
    | .ret_core_of v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_core_of (p : KorePattern) : KayoBody kayo_core_ofIn kayo_core_ofOut Empty KorePattern :=
  (match p with | (KorePattern.And _ xs) => (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure p); __k_fl_0.foldlM (fun acc x => (do let __k_if_2 ← (if (acc != p) then pure true else (KayoBody.lift (__kayo_fn_is_condition x))); if __k_if_2 then (pure acc) else ((__kayo_req_core_of x)))) __k_fi_1) | _ => (pure p))
def kayo_core_of_body : kayo_core_ofIn → KayoBody kayo_core_ofIn kayo_core_ofOut Empty kayo_core_ofOut
  | .call_core_of p => do let v ← __kayo_body_core_of p; pure (.ret_core_of v)
def kayo_core_of_step (r : kayo_core_ofIn → Outcome kayo_core_ofOut) (s : kayo_core_ofIn) := (kayo_core_of_body s).run r
theorem kayo_core_of_fuel_mono : FuelMono (runFuel kayo_core_of_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_core_of_body)
def __kayo_fn_core_of_fuel (fuel : Nat) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_core_of_step fuel (.call_core_of p) with
  | .ret_core_of v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_core_of := @__kayo_fn_core_of_fuel
def __kayo_fn_core_of (p : KorePattern) : Outcome KorePattern := __kayo_fn_core_of_fuel defaultFuel p
end
def __kayo_fn_adds_end (apart : (KayoSet String)) (base : KoreEnd) (e : KoreEnd) : Outcome Bool :=
  ((let __k_scrut_0 := (base, e); (match __k_scrut_0 with | ((KoreEnd.Finals xs), (KoreEnd.Finals ys)) => (do let __k_sc_8 ← (do let __k_fl_1 ← (pure ys); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc y => (if acc then pure true else (do let __k_sc_3 ← (KayoBody.lift (__kayo_fn_can_hold apart y)); if __k_sc_3 then (do let __k_nb_7 ← (do let __k_fl_4 ← (pure xs); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun b x => (if b then pure true else (do let __k_cmp_6 ← (KayoBody.lift (__kayo_fn_core_of y)); pure (x == __k_cmp_6)))) __k_fi_5); pure (!__k_nb_7)) else pure false))) __k_fi_2); if __k_sc_8 then pure true else (pure (decide ((UInt64.ofNat (ys).length) < (UInt64.ofNat (xs).length))))) | _ => (pure true))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_all_alikeIn where
  | call_all_alike (ps : (List KorePattern)) (qs : (List KorePattern))
  | call_spelled_alike (p : KorePattern) (q : KorePattern)
inductive kayo_all_alikeOut where
  | ret_all_alike : Bool → kayo_all_alikeOut
  | ret_spelled_alike : Bool → kayo_all_alikeOut
abbrev __kayo_req_all_alike {ε : Type} (ps : (List KorePattern)) (qs : (List KorePattern)) : KayoBody kayo_all_alikeIn kayo_all_alikeOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_all_alike ps qs)) fun
    | .ret_all_alike v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_spelled_alike {ε : Type} (p : KorePattern) (q : KorePattern) : KayoBody kayo_all_alikeIn kayo_all_alikeOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_spelled_alike p q)) fun
    | .ret_spelled_alike v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_all_alike (ps : (List KorePattern)) (qs : (List KorePattern)) : KayoBody kayo_all_alikeIn kayo_all_alikeOut Empty Bool :=
  (let __k_scrut_0 := (ps, qs); (match __k_scrut_0 with | ([], []) => (pure true) | ((p :: pr), (q :: qr)) => (do let __k_sc_1 ← ((__kayo_req_spelled_alike p q)); if __k_sc_1 then ((__kayo_req_all_alike pr qr)) else pure false) | _ => (pure false)))
def __kayo_body_spelled_alike (p : KorePattern) (q : KorePattern) : KayoBody kayo_all_alikeIn kayo_all_alikeOut Empty Bool :=
  (let __k_scrut_0 := (p, q); (match __k_scrut_0 with | ((KorePattern.Dv s x), (KorePattern.Dv t y)) => (if (s == t) then (if (x == y) then pure true else (do let __k_cmp_1 ← (KayoBody.lift (__kayo_fn_respelled (KayoMap.insert (KayoMap.empty : KayoMap String String) ZERO "written-sign") x)); pure (__k_cmp_1 == (Option.some y)))) else pure false) | ((KorePattern.App (KoreApp.App f ss ps)), (KorePattern.App (KoreApp.App g ts qs))) => (do let __k_sc_2 ← (if (f == g) then (pure (ss == ts)) else pure false); if __k_sc_2 then ((__kayo_req_all_alike ps qs)) else pure false) | ((KorePattern.And s ps), (KorePattern.And t qs)) => (if (s == t) then ((__kayo_req_all_alike ps qs)) else pure false) | ((KorePattern.Not s x), (KorePattern.Not t y)) => (if (s == t) then ((__kayo_req_spelled_alike x y)) else pure false) | ((KorePattern.Ceil a s x), (KorePattern.Ceil b t y)) => (do let __k_sc_3 ← (if (a == b) then (pure (s == t)) else pure false); if __k_sc_3 then ((__kayo_req_spelled_alike x y)) else pure false) | _ => (pure (p == q))))
def kayo_all_alike_body : kayo_all_alikeIn → KayoBody kayo_all_alikeIn kayo_all_alikeOut Empty kayo_all_alikeOut
  | .call_all_alike ps qs => do let v ← __kayo_body_all_alike ps qs; pure (.ret_all_alike v)
  | .call_spelled_alike p q => do let v ← __kayo_body_spelled_alike p q; pure (.ret_spelled_alike v)
def kayo_all_alike_step (r : kayo_all_alikeIn → Outcome kayo_all_alikeOut) (s : kayo_all_alikeIn) := (kayo_all_alike_body s).run r
theorem kayo_all_alike_fuel_mono : FuelMono (runFuel kayo_all_alike_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_all_alike_body)
theorem kayo_all_alike_step_eq (__r : kayo_all_alikeIn → Outcome kayo_all_alikeOut) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    kayo_all_alike_step __r (.call_all_alike ps qs) =
      KayoProg.run (do let v ← __kayo_body_all_alike ps qs; pure (.ret_all_alike v)) __r := rfl
abbrev kayo_spelled_alikeIn := kayo_all_alikeIn
abbrev kayo_spelled_alikeOut := kayo_all_alikeOut
abbrev kayo_spelled_alike_step := kayo_all_alike_step
theorem kayo_spelled_alike_fuel_mono : FuelMono (runFuel kayo_spelled_alike_step) := kayo_all_alike_fuel_mono
theorem kayo_spelled_alike_step_eq (__r : kayo_all_alikeIn → Outcome kayo_all_alikeOut) (p : KorePattern) (q : KorePattern) :
    kayo_spelled_alike_step __r (.call_spelled_alike p q) =
      KayoProg.run (do let v ← __kayo_body_spelled_alike p q; pure (.ret_spelled_alike v)) __r := rfl
def __kayo_fn_all_alike_fuel (fuel : Nat) (ps : (List KorePattern)) (qs : (List KorePattern)) : Outcome Bool := do
  match ← runFuel kayo_all_alike_step fuel (.call_all_alike ps qs) with
  | .ret_all_alike v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_all_alike := @__kayo_fn_all_alike_fuel
def __kayo_fn_all_alike (ps : (List KorePattern)) (qs : (List KorePattern)) : Outcome Bool := __kayo_fn_all_alike_fuel defaultFuel ps qs
def __kayo_fn_spelled_alike_fuel (fuel : Nat) (p : KorePattern) (q : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_all_alike_step fuel (.call_spelled_alike p q) with
  | .ret_spelled_alike v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_spelled_alike := @__kayo_fn_spelled_alike_fuel
def __kayo_fn_spelled_alike (p : KorePattern) (q : KorePattern) : Outcome Bool := __kayo_fn_spelled_alike_fuel defaultFuel p q
end
@[expose] section
inductive kayo_asks_valueIn where
  | call_asks_value (p : KorePattern)
inductive kayo_asks_valueOut where
  | ret_asks_value : Bool → kayo_asks_valueOut
abbrev __kayo_req_asks_value {ε : Type} (p : KorePattern) : KayoBody kayo_asks_valueIn kayo_asks_valueOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_asks_value p)) fun
    | .ret_asks_value v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_asks_value (p : KorePattern) : KayoBody kayo_asks_valueIn kayo_asks_valueOut Empty Bool :=
  (match p with | (KorePattern.Ceil _ _ _) => (pure true) | _ => (do let __k_fl_0 ← (pure (__kayo_fn_children p)); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_asks_value x)))) __k_fi_1))
def kayo_asks_value_body : kayo_asks_valueIn → KayoBody kayo_asks_valueIn kayo_asks_valueOut Empty kayo_asks_valueOut
  | .call_asks_value p => do let v ← __kayo_body_asks_value p; pure (.ret_asks_value v)
def kayo_asks_value_step (r : kayo_asks_valueIn → Outcome kayo_asks_valueOut) (s : kayo_asks_valueIn) := (kayo_asks_value_body s).run r
theorem kayo_asks_value_fuel_mono : FuelMono (runFuel kayo_asks_value_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_asks_value_body)
def __kayo_fn_asks_value_fuel (fuel : Nat) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_asks_value_step fuel (.call_asks_value p) with
  | .ret_asks_value v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_asks_value := @__kayo_fn_asks_value_fuel
def __kayo_fn_asks_value (p : KorePattern) : Outcome Bool := __kayo_fn_asks_value_fuel defaultFuel p
end
def __kayo_fn_base_spelling (base : KoreEnd) (e : KoreEnd) : Outcome KoreEnd :=
  ((let __k_scrut_0 := (e, base); (match __k_scrut_0 with | ((KoreEnd.Finals ps), (KoreEnd.Finals qs)) => (do let __k_if_1 ← (KayoBody.lift (__kayo_fn_all_alike ps qs)); if __k_if_1 then (pure base) else (pure e)) | _ => (pure e))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
def __kayo_fn_may_lack (v : String) : Bool :=
  (v == "unnamed-or-none")
def __kayo_fn_others (key : String) : KayoRes (List String) :=
  (let __k_scrut_0 := (__kayo_fn_find_param key); (match __k_scrut_0 with | (Option.some p) => (do let __k_fl_1 ← (pure (__kayo_fn_param_alternatives p)); kayoFilterMapGather (β := String) __k_fl_1 (fun __fold_el_1 => (let v := __fold_el_1; (do let __k_keep_5 ← (do let __k_cmp_4 ← (KayoLift.kLift (__kayo_fn_param_default p)); pure ((Option.some v) != __k_cmp_4)); pure (if __k_keep_5 then Option.some __fold_el_1 else Option.none))))) | Option.none => (pure ([] : List String))))
def __kayo_fn_end_under (nmods : (List KoreModule)) (root : String) (mode : KoreMode) (resolved : (KayoMap String String)) (start : KorePattern) : Outcome KoreEnd :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_build_theory nmods root mode resolved start)); (match __k_scrut_0 with | (Built.Stop e) => (pure e) | (Built.Ready built ss) => (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_alias_closed nmods root start)); (match __k_scrut_1 with | Option.none => (pure (KoreEnd.Unsupported "alias-rec")) | (Option.some s0) => (do let __k_lv_4 ← (do let __k_arg_3 ← (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_with_families built ss)); KayoBody.lift (__kayo_fn_settled_rules __k_arg_2)); KayoBody.lift (__kayo_fn_valued_rules __k_arg_3)); (let settled := __k_lv_4; (do let __k_lv_6 ← (do let __k_arg_5 ← (KayoBody.lift (__kayo_fn_respell (settled).words (settled).readings s0)); KayoBody.lift (__kayo_fn_on_sole_values settled __k_arg_5)); (let __k_p1_14 := (__k_lv_6).1; let __k_p2_15 := (__k_lv_6).2; (let th := __k_p1_14; (let s1 := __k_p2_15; (do let __k_scrut_7 ← (KayoBody.lift (__kayo_fn_before_search th ss s1)); (match __k_scrut_7 with | (Option.some e) => (pure e) | Option.none => (do let __k_arg_13 ← (do let __k_arg_12 ← (let __k_scrut_8 := (th).stop; (match __k_scrut_8 with | (Option.some e) => (KayoBody.lift (__kayo_fn_after_search th s1 e)) | Option.none => (do let __k_lv_9 ← (KayoBody.lift (__kayo_fn_mark_start s1)); (let s2 := __k_lv_9; (do let __k_arg_11 ← (do let __k_arg_10 ← (KayoBody.lift (__kayo_fn_evaluate th s2)); KayoBody.lift (__kayo_fn_after_search th s2 __k_arg_10)); KayoBody.lift (__kayo_fn_unmark_end s1 __k_arg_11)))))); KayoBody.lift (__kayo_fn_end_form __k_arg_12)); KayoBody.lift (__kayo_fn_told ss __k_arg_13)))))))))))))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
def __kayo_fn_over_end (a : Ask) (mode : KoreMode) (over : (List (String × String))) (start : KorePattern) : Outcome KoreEnd :=
  ((do let __k_scrut_0 ← (KayoLift.kLift (__kayo_fn_resolve_readings mode (a).rs)); (match __k_scrut_0 with | (Except.error ticket) => (pure (KoreEnd.Unsupported ticket)) | (Except.ok rs) => (do let __k_arg_9 ← (do let __k_m_8 ← (do let __k_arg_7 ← (do let __k_fl_1 ← (pure over); let __k_fi_2 ← (pure rs); __k_fl_1.foldlM (fun __fold_acc __fold_elem => (let m := __fold_acc; (do let __k_lv_4 ← (pure __fold_elem); (let __k_p1_5 := (__k_lv_4).1; let __k_p2_6 := (__k_lv_4).2; (let k := __k_p1_5; (let v := __k_p2_6; (pure (KayoMap.insert m k v)))))))) __k_fi_2); KayoLift.kLift (__kayo_fn_marked_unnamed __k_arg_7)); pure (KayoMap.insert __k_m_8 PROBING "on")); KayoBody.lift (__kayo_fn_end_under (a).nmods (a).root mode __k_arg_9 start)))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
def __kayo_fn_moves_alone (a : Ask) (p : KoreParam) : Outcome Bool :=
  ((let key := (__kayo_fn_param_key p); (do let __k_fl_1 ← (KayoLift.kLift (__kayo_fn_others key)); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc v => (do let __k_sc_3 ← (if acc then pure true else (pure (__kayo_fn_may_lack v))); if __k_sc_3 then pure true else (do let __k_cmp_4 ← (KayoBody.lift (__kayo_fn_over_end a KoreMode.Default [(key, v)] (a).start)); pure (__k_cmp_4 != (a).base)))) __k_fi_2)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_moves_beside (a : Ask) (p : KoreParam) (q : KoreParam) : Outcome Bool :=
  ((let key := (__kayo_fn_param_key p); (let other := (__kayo_fn_param_key q); (do let __k_fl_2 ← (KayoLift.kLift (__kayo_fn_others other)); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun acc w => (if acc then pure true else (do let __k_lv_4 ← (KayoBody.lift (__kayo_fn_over_end a KoreMode.Default [(other, w)] (a).start)); (let e := __k_lv_4; (do let __k_fl_5 ← (KayoLift.kLift (__kayo_fn_others key)); let __k_fi_6 ← (pure false); __k_fl_5.foldlM (fun b v => (if b then pure true else (do let __k_cmp_7 ← (KayoBody.lift (__kayo_fn_over_end a KoreMode.Default [(other, w), (key, v)] (a).start)); pure (__k_cmp_7 != e)))) __k_fi_6))))) __k_fi_3))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_bearing (a : Ask) (ps : (List KoreParam)) : Outcome (List KoreParam) :=
  ((do let __k_lv_4 ← (do let __k_fl_0 ← (pure ps); kayoFilterMapGather (β := KoreParam) __k_fl_0 (fun __fold_el_1 => (let p := __fold_el_1; (do let __k_keep_3 ← (KayoBody.lift (__kayo_fn_moves_alone a p)); pure (if __k_keep_3 then Option.some __fold_el_1 else Option.none))))); (let alone := __k_lv_4; (do let __k_fl_5 ← (pure ps); kayoFilterMapGather (β := KoreParam) __k_fl_5 (fun __fold_el_3 => (let p := __fold_el_3; (do let __k_keep_15 ← (do let __k_sc_12 ← (do let __k_arg_11 ← (do let __k_fl_8 ← (pure alone); kayoFilterMapGather (β := String) __k_fl_8 (fun __fold_el_5 => (let q := __fold_el_5; (pure (Option.some (__kayo_fn_param_key q)))))); pure (__kayo_fn_has __k_arg_11 (__kayo_fn_param_key p))); if __k_sc_12 then pure true else (do let __k_fl_13 ← (pure alone); let __k_fi_14 ← (pure false); __k_fl_13.foldlM (fun acc q => (if acc then pure true else (KayoBody.lift (__kayo_fn_moves_beside a p q)))) __k_fi_14)); pure (if __k_keep_15 then Option.some __fold_el_3 else Option.none))))))) : KayoBody Unit Unit Empty (List KoreParam)).run (fun _ => .timeout)
def __kayo_fn_blocked_by_choice (e : KoreEnd) : Bool :=
  (e == (KoreEnd.Finals []))
def __kayo_fn_has_end (e : KoreEnd) : Bool :=
  (match e with | (KoreEnd.Finals []) => false | (KoreEnd.Finals _) => true | _ => false)
def __kayo_fn_hooked_key (a : Ask) (f : String) : KayoRes String :=
  (do let __k_fl_0 ← (KayoLift.kLift (__kayo_fn_scope_sentences (a).nmods (a).root)); let __k_fi_1 ← (pure ""); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.HookedSymbolDecl (KoreHead.Head g _) _ _ attrs) => (if (g == f) then (do let __k_scrut_2 ← (KayoLift.kLift (__kayo_fn_hook_name attrs)); (match __k_scrut_2 with | (Option.some h) => (pure h) | Option.none => (pure acc))) else (pure acc)) | _ => (pure acc))) __k_fi_1)
def __kayo_fn_may_be_unprinted (a : Ask) (t : Traits) : KayoRes Bool :=
  (do let __k_fl_0 ← (pure (t).loose_hook); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc f => (if acc then pure true else (do let __k_sc_3 ← (do let __k_cmp_2 ← (KayoLift.kLift (__kayo_fn_hooked_key a f)); pure (__k_cmp_2 == "KREFLECTION.printKORE")); if __k_sc_3 then (pure (!(KayoSet.contains (t).valued f))) else pure false))) __k_fi_1)
def __kayo_fn_brief_end (nmods : (List KoreModule)) (root : String) (rs : (List KoreReading)) (start : KorePattern) : Outcome KoreEnd :=
  ((do let __k_scrut_0 ← (KayoLift.kLift (__kayo_fn_resolve_readings KoreMode.Default rs)); (match __k_scrut_0 with | (Except.error ticket) => (pure (KoreEnd.Unsupported ticket)) | (Except.ok resolved) => (do let __k_arg_2 ← (do let __k_m_1 ← (KayoLift.kLift (__kayo_fn_marked_unnamed resolved)); pure (KayoMap.insert __k_m_1 BRIEF "on")); KayoBody.lift (__kayo_fn_end_under nmods root KoreMode.Default __k_arg_2 start)))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
def __kayo_fn_is_given (rs : (List KoreReading)) (key : String) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure rs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc r => (if acc then pure true else (match r with | (KoreReading.Reading k _) => (pure (k == key))))) __k_fi_1) : Id Bool)
def __kayo_fn_probe_of (e : KoreEnd) : Probe :=
  (match e with | (KoreEnd.Unsupported _) => (Probe.Unknown ) | (KoreEnd.Open _) => (Probe.Unknown ) | _ => (Probe.Settled e))
def __kayo_fn_probe_with (a : Ask) (more : (List KoreReading)) : Outcome Probe :=
  ((if (__kayo_fn_is_given more DOMAIN) then (do let __k_if_3 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_scope_sentences (a).nmods (a).root)); let __k_arg_2 ← (do let __k_scrut_1 ← (KayoLift.kLift (__kayo_fn_resolve_readings KoreMode.Default (a).rs)); (match __k_scrut_1 with | (Except.ok resolved) => (pure resolved) | (Except.error _) => (pure (KayoMap.empty : KayoMap String String)))); KayoBody.lift (__kayo_fn_domain_ok (__kayo_fn_sig_of_module (a).nmods (a).root) __k_arg_0 (Option.some "not-valid") __k_arg_2 (a).start)); if __k_if_3 then (pure (Probe.Settled (a).base)) else (pure Probe.Refused)) else (let rs := ((a).rs ++ more); (do let __k_if_6 ← (if (__kayo_fn_is_given more NUMERAL) then (do let __k_arg_5 ← (KayoLift.kLift (__kayo_fn_scope_sentences (a).nmods (a).root)); KayoBody.lift (__kayo_fn_priority_differs __k_arg_5 KoreMode.Default rs (a).start)) else pure false); if __k_if_6 then (pure Probe.Refused) else (do let __k_arg_7 ← (KayoBody.lift (__kayo_fn_brief_end (a).nmods (a).root rs (a).start)); pure (__kayo_fn_probe_of __k_arg_7))))) : KayoBody Unit Unit Empty Probe).run (fun _ => .timeout)
def __kayo_fn_blocking_alike (a : Ask) (t : Traits) : Outcome Bool :=
  ((do let __k_sc_1 ← (if (__kayo_fn_has_end (a).base) then (do let __k_nb_0 ← (KayoLift.kLift (__kayo_fn_may_be_unprinted a t)); pure (!__k_nb_0)) else pure false); if __k_sc_1 then (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_probe_with a [(KoreReading.Reading BLOCKS "undefined-rhs-does-not-block")])); (match __k_scrut_2 with | (Probe.Settled e) => (pure (e == (a).base)) | _ => (pure false))) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_differs (a : KoreEnd) (b : KoreEnd) : Bool :=
  (match (a, b) with | ((KoreEnd.NoModel _), (KoreEnd.NoModel _)) => false | ((KoreEnd.Undetermined _), _) => false | (_, (KoreEnd.Undetermined _)) => false | _ => (a != b))
def __kayo_fn_blocks_differ (a : Ask) (r : KoreReading) (e : KoreEnd) : Outcome Bool :=
  ((if (!(__kayo_fn_is_given (a).rs BLOCKS)) then (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_probe_with a [r, (KoreReading.Reading BLOCKS "undefined-rhs-does-not-block")])); (match __k_scrut_0 with | (Probe.Settled e2) => (pure (__kayo_fn_differs e e2)) | _ => (pure false))) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_ids_of (e : KoreEnd) : (List String) :=
  (match e with | (KoreEnd.Open ids) => ids | _ => [])
def __kayo_fn_blocks_only (e : KoreEnd) (plain : KoreEnd) : Bool :=
  Id.run ((match e with | (KoreEnd.Open ids) => (if (__kayo_fn_has ids T03) then (do let __k_fl_0 ← (pure ids); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc id => (if acc then (if (id == T03) then pure true else (pure (__kayo_fn_has (__kayo_fn_ids_of plain) id))) else pure false)) __k_fi_1) else pure false) | _ => (pure false)) : Id Bool)
@[expose] section
inductive kayo_calls_anyIn where
  | call_calls_any (fs : (List String)) (p : KorePattern)
inductive kayo_calls_anyOut where
  | ret_calls_any : Bool → kayo_calls_anyOut
abbrev __kayo_req_calls_any {ε : Type} (fs : (List String)) (p : KorePattern) : KayoBody kayo_calls_anyIn kayo_calls_anyOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_calls_any fs p)) fun
    | .ret_calls_any v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_calls_any (fs : (List String)) (p : KorePattern) : KayoBody kayo_calls_anyIn kayo_calls_anyOut Empty Bool :=
  (do let __k_sc_0 ← (match p with | (KorePattern.App (KoreApp.App f _ _)) => (pure (__kayo_fn_has fs f)) | _ => (pure false)); if __k_sc_0 then pure true else (do let __k_fl_1 ← (pure (__kayo_fn_children p)); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_calls_any fs x)))) __k_fi_2))
def kayo_calls_any_body : kayo_calls_anyIn → KayoBody kayo_calls_anyIn kayo_calls_anyOut Empty kayo_calls_anyOut
  | .call_calls_any fs p => do let v ← __kayo_body_calls_any fs p; pure (.ret_calls_any v)
def kayo_calls_any_step (r : kayo_calls_anyIn → Outcome kayo_calls_anyOut) (s : kayo_calls_anyIn) := (kayo_calls_any_body s).run r
theorem kayo_calls_any_fuel_mono : FuelMono (runFuel kayo_calls_any_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_calls_any_body)
def __kayo_fn_calls_any_fuel (fuel : Nat) (fs : (List String)) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_calls_any_step fuel (.call_calls_any fs p) with
  | .ret_calls_any v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_calls_any := @__kayo_fn_calls_any_fuel
def __kayo_fn_calls_any (fs : (List String)) (p : KorePattern) : Outcome Bool := __kayo_fn_calls_any_fuel defaultFuel fs p
end
@[expose] section
inductive kayo_pat_has_hookIn where
  | call_pat_has_hook (a : Ask) (p : KorePattern)
inductive kayo_pat_has_hookOut where
  | ret_pat_has_hook : Bool → kayo_pat_has_hookOut
abbrev __kayo_req_pat_has_hook {ε : Type} (a : Ask) (p : KorePattern) : KayoBody kayo_pat_has_hookIn kayo_pat_has_hookOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_pat_has_hook a p)) fun
    | .ret_pat_has_hook v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_pat_has_hook (a : Ask) (p : KorePattern) : KayoBody kayo_pat_has_hookIn kayo_pat_has_hookOut Empty Bool :=
  (do let __k_sc_1 ← (match p with | (KorePattern.App (KoreApp.App f _ _)) => (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_fn_hooked_key a f)); pure (__k_cmp_0 != "")) | _ => (pure false)); if __k_sc_1 then pure true else (do let __k_fl_2 ← (pure (__kayo_fn_children p)); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_pat_has_hook a x)))) __k_fi_3))
def kayo_pat_has_hook_body : kayo_pat_has_hookIn → KayoBody kayo_pat_has_hookIn kayo_pat_has_hookOut Empty kayo_pat_has_hookOut
  | .call_pat_has_hook a p => do let v ← __kayo_body_pat_has_hook a p; pure (.ret_pat_has_hook v)
def kayo_pat_has_hook_step (r : kayo_pat_has_hookIn → Outcome kayo_pat_has_hookOut) (s : kayo_pat_has_hookIn) := (kayo_pat_has_hook_body s).run r
theorem kayo_pat_has_hook_fuel_mono : FuelMono (runFuel kayo_pat_has_hook_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_pat_has_hook_body)
def __kayo_fn_pat_has_hook_fuel (fuel : Nat) (a : Ask) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_pat_has_hook_step fuel (.call_pat_has_hook a p) with
  | .ret_pat_has_hook v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_pat_has_hook := @__kayo_fn_pat_has_hook_fuel
def __kayo_fn_pat_has_hook (a : Ask) (p : KorePattern) : Outcome Bool := __kayo_fn_pat_has_hook_fuel defaultFuel a p
end
def __kayo_fn_has_hook_call (a : Ask) (e : KoreEnd) : Outcome Bool :=
  ((match e with | (KoreEnd.Finals ps) => (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc p => (if acc then pure true else (KayoBody.lift (__kayo_fn_pat_has_hook a p)))) __k_fi_1) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_idle (points : (List Point)) (seen : Seen) (id : String) : Bool :=
  Id.run ((do let __k_sc_4 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_fl_0 ← (pure points); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc p => (if acc then pure true else (match p with | (Point.Point _ q vs _) => (if (q == id) then (pure (vs != ([] : List String))) else pure false)))) __k_fi_1); if __k_sc_2 then (pure (!(__kayo_fn_has (seen).parts id))) else pure false); if __k_sc_3 then (pure (!(__kayo_fn_has (seen).«open» id))) else pure false); if __k_sc_4 then (pure (!(__kayo_fn_has [T03, T13, T396, T397, T400, T411, T493, T332, T818, T801_m5probe, T770_m5probe, "kk:t710-ctor-terms-finite", "kk:t711-ctor-cycle-through-inj"] id))) else pure false) : Id Bool)
def __kayo_fn_refuting (e : KoreEnd) : (List String) :=
  (match e with | (KoreEnd.NoModel ids) => ids | _ => [])
def __kayo_fn_conclude (a : Ask) (old : KoreEnd) (base : KoreEnd) (points : (List Point)) (seen : Seen) : Outcome KoreEnd :=
  ((match old with | (KoreEnd.Undetermined _) => (if (__kayo_fn_has (seen).parts "kk:t815-dv-outside-domain") then (pure (KoreEnd.Open ["kk:t815-dv-outside-domain"])) else (pure old)) | (KoreEnd.Open ids) => (do let __k_lv_2 ← (do let __k_sc_0 ← (if (ids == ["kk:t790-hook-constant-recognition"]) then (pure (__kayo_fn_has (seen).parts T03)) else pure false); if __k_sc_0 then (do let __k_nb_1 ← (KayoBody.lift (__kayo_fn_has_hook_call a base)); pure (!__k_nb_1)) else pure false); (let drop_t790 := __k_lv_2; (do let __k_scrut_20 ← (do let __k_arg_11 ← (do let __k_fl_3 ← (pure (seen).parts); kayoFilterMapGather (β := String) __k_fl_3 (fun __fold_el_1 => (let id := __fold_el_1; (do let __k_keep_10 ← (do let __k_sc_8 ← (if (id != T396) then pure true else (do let __k_fl_6 ← (pure (__kayo_fn_refuting base)); let __k_fi_7 ← (pure false); __k_fl_6.foldlM (fun acc x => (if acc then pure true else (pure (x == T396)))) __k_fi_7)); if __k_sc_8 then (do let __k_nb_9 ← (if drop_t790 then (pure (id == "kk:t790-hook-constant-recognition")) else pure false); pure (!__k_nb_9)) else pure false); pure (if __k_keep_10 then Option.some __fold_el_1 else Option.none))))); let __k_arg_19 ← (do let __k_fl_12 ← (pure ids); kayoFilterMapGather (β := String) __k_fl_12 (fun __fold_el_3 => (let id := __fold_el_3; (do let __k_keep_18 ← (do let __k_sc_16 ← (do let __k_nb_15 ← (if (__kayo_fn_idle points seen id) then pure true else (if drop_t790 then (pure (id == "kk:t790-hook-constant-recognition")) else pure false)); pure (!__k_nb_15)); if __k_sc_16 then pure true else (do let __k_sc_17 ← (if (id == "kk:t790-hook-constant-recognition") then (pure ((seen).parts == ([] : List String))) else pure false); if __k_sc_17 then (KayoBody.lift (__kayo_fn_has_hook_call a base)) else pure false)); pure (if __k_keep_18 then Option.some __fold_el_3 else Option.none))))); KayoBody.lift (__kayo_fn_cite __k_arg_11 __k_arg_19)); (match __k_scrut_20 with | [] => (pure base) | more => (pure (KoreEnd.Open more)))))) | _ => (if ((seen).parts == ([] : List String)) then (match base with | (KoreEnd.Undetermined _) => (pure base) | (KoreEnd.NoModel ["kk:t207-hook-result-sort"]) => (if (__kayo_fn_has_end old) then (pure (KoreEnd.Open ["kk:t207-hook-result-sort"])) else (pure old)) | _ => (pure old)) else (pure (KoreEnd.Open (seen).parts)))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
def __kayo_fn_core_point (key : String) : Bool :=
  (__kayo_fn_has [BLOCKS, "function-application-without-equation", "constructor-attribute-meaning", "constructor-term-value-count", "functional-attribute-meaning", "injective-attribute-meaning", "kore-anywhere-apart", "overload-uncovered-arguments", "overloading-constructor-in-left-side", "rewrite-free-set-variable", "rule-with-two-priorities", "rule-owise-beside-priority", "equation-owise-beside-priority", "constructor-cycle-through-injection", "constructor-terms-finite", "injective-function-symbol-meaning", "io-result-sort-membership", "k-sequence-freeness", "total-attribute-meaning", NUMERAL, DOMAIN] key)
def __kayo_fn_parts_end (a : Ask) (more : (List KoreReading)) : Outcome Bool :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_probe_with a more)); (match __k_scrut_0 with | (Probe.Settled e) => (pure (__kayo_fn_differs (a).base e)) | _ => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_same_probe (p : Probe) (q : Probe) : Bool :=
  Id.run ((let __k_scrut_0 := (p, q); (match __k_scrut_0 with | ((Probe.Settled d), (Probe.Settled e)) => (pure (!(__kayo_fn_differs d e))) | _ => (pure false))) : Id Bool)
def __kayo_fn_count_points (a : Ask) (seen : Seen) : Outcome Seen :=
  ((do let __k_lv_3 ← (do let __k_fl_0 ← (pure ["constructor-term-value-count", "functional-attribute-meaning"]); kayoFilterMapGather (β := String) __k_fl_0 (fun __fold_el_1 => (let k := __fold_el_1; (pure (if (!(__kayo_fn_is_given (a).rs k)) then Option.some __fold_el_1 else Option.none))))); (let keys := __k_lv_3; (let dead := (__kayo_fn_no_model (a).base); (do let __k_if_8 ← (if (decide ((UInt64.ofNat (keys).length) < (2 : UInt64))) then pure true else (do let __k_nb_7 ← (if dead then pure true else (do let __k_cmp_6 ← (do let __k_arg_5 ← (KayoLift.kLift (__kayo_fn_scope_sentences (a).nmods (a).root)); KayoBody.lift (__kayo_fn_never_one __k_arg_5 true)); pure (__k_cmp_6 != ([] : List String)))); pure (!__k_nb_7))); if __k_if_8 then (pure seen) else (let several := (KoreReading.Reading "constructor-term-value-count" "at-least-one"); (do let __k_if_10 ← (if dead then (KayoBody.lift (__kayo_fn_parts_end a [several])) else pure false); if __k_if_10 then (do let __k_sf_11 ← (KayoBody.lift (__kayo_fn_insert_sorted_uniq T400 (seen).parts)); pure ({ seen with parts := __k_sf_11 } : Seen)) else (let bare := (KoreReading.Reading "functional-attribute-meaning" "stated-laws-only"); (do let __k_if_16 ← (do let __k_sc_13 ← (if (__kayo_fn_has (seen).parts T397) then (pure (!(__kayo_fn_has (seen).parts T400))) else pure false); if __k_sc_13 then (do let __k_arg_14 ← (KayoBody.lift (__kayo_fn_probe_with a [bare])); let __k_arg_15 ← (KayoBody.lift (__kayo_fn_probe_with a [several, bare])); pure (__kayo_fn_same_probe __k_arg_14 __k_arg_15)) else pure false); if __k_if_16 then (pure seen) else (do let __k_if_17 ← (KayoBody.lift (__kayo_fn_parts_end a [several, bare])); if __k_if_17 then (do let __k_sf_19 ← (do let __k_arg_18 ← (KayoBody.lift (__kayo_fn_insert_sorted_uniq T400 (seen).parts)); KayoBody.lift (__kayo_fn_insert_sorted_uniq T397 __k_arg_18)); pure ({ seen with parts := __k_sf_19 } : Seen)) else (pure seen)))))))))) : KayoBody Unit Unit Empty Seen).run (fun _ => .timeout)
def __kayo_fn_default_text (key : String) : KayoRes String :=
  (let __k_scrut_0 := (__kayo_fn_find_param key); (match __k_scrut_0 with | (Option.some p) => (do let __k_scrut_1 ← (KayoLift.kLift (__kayo_fn_param_default p)); (match __k_scrut_1 with | (Option.some v) => (pure v) | Option.none => (pure ""))) | Option.none => (pure "")))
@[expose] section
inductive kayo_deniesIn where
  | call_denies (p : KorePattern)
inductive kayo_deniesOut where
  | ret_denies : Bool → kayo_deniesOut
abbrev __kayo_req_denies {ε : Type} (p : KorePattern) : KayoBody kayo_deniesIn kayo_deniesOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_denies p)) fun
    | .ret_denies v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_denies (p : KorePattern) : KayoBody kayo_deniesIn kayo_deniesOut Empty Bool :=
  (match p with | (KorePattern.And _ xs) => (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_denies x)))) __k_fi_1) | (KorePattern.Not _ (KorePattern.Ceil _ _ (KorePattern.And _ _))) => (pure true) | _ => (pure false))
def kayo_denies_body : kayo_deniesIn → KayoBody kayo_deniesIn kayo_deniesOut Empty kayo_deniesOut
  | .call_denies p => do let v ← __kayo_body_denies p; pure (.ret_denies v)
def kayo_denies_step (r : kayo_deniesIn → Outcome kayo_deniesOut) (s : kayo_deniesIn) := (kayo_denies_body s).run r
theorem kayo_denies_fuel_mono : FuelMono (runFuel kayo_denies_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_denies_body)
def __kayo_fn_denies_fuel (fuel : Nat) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_denies_step fuel (.call_denies p) with
  | .ret_denies v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_denies := @__kayo_fn_denies_fuel
def __kayo_fn_denies (p : KorePattern) : Outcome Bool := __kayo_fn_denies_fuel defaultFuel p
end
def __kayo_fn_denies_meet (e : KoreEnd) : Outcome Bool :=
  ((match e with | (KoreEnd.Finals ps) => (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc p => (if acc then pure true else (KayoBody.lift (__kayo_fn_denies p)))) __k_fi_1) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_doubts_literalIn where
  | call_doubts_literal (p : KorePattern)
inductive kayo_doubts_literalOut where
  | ret_doubts_literal : Bool → kayo_doubts_literalOut
abbrev __kayo_req_doubts_literal {ε : Type} (p : KorePattern) : KayoBody kayo_doubts_literalIn kayo_doubts_literalOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_doubts_literal p)) fun
    | .ret_doubts_literal v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_doubts_literal (p : KorePattern) : KayoBody kayo_doubts_literalIn kayo_doubts_literalOut Empty Bool :=
  (match p with | (KorePattern.And _ ps) => (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_doubts_literal x)))) __k_fi_1) | (KorePattern.Ceil _ _ (KorePattern.Dv _ _)) => (pure true) | _ => (pure false))
def kayo_doubts_literal_body : kayo_doubts_literalIn → KayoBody kayo_doubts_literalIn kayo_doubts_literalOut Empty kayo_doubts_literalOut
  | .call_doubts_literal p => do let v ← __kayo_body_doubts_literal p; pure (.ret_doubts_literal v)
def kayo_doubts_literal_step (r : kayo_doubts_literalIn → Outcome kayo_doubts_literalOut) (s : kayo_doubts_literalIn) := (kayo_doubts_literal_body s).run r
theorem kayo_doubts_literal_fuel_mono : FuelMono (runFuel kayo_doubts_literal_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_doubts_literal_body)
def __kayo_fn_doubts_literal_fuel (fuel : Nat) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_doubts_literal_step fuel (.call_doubts_literal p) with
  | .ret_doubts_literal v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_doubts_literal := @__kayo_fn_doubts_literal_fuel
def __kayo_fn_doubts_literal (p : KorePattern) : Outcome Bool := __kayo_fn_doubts_literal_fuel defaultFuel p
end
@[expose] def __kayo_fn_end_at (nmods : (List KoreModule)) (root : String) (mode : KoreMode) (rs : (List KoreReading)) (start : KorePattern) : Outcome KoreEnd :=
  ((do let __k_scrut_0 ← (KayoLift.kLift (__kayo_fn_resolve_readings mode rs)); (match __k_scrut_0 with | (Except.error ticket) => (pure (KoreEnd.Unsupported ticket)) | (Except.ok resolved) => (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_marked_unnamed resolved)); KayoBody.lift (__kayo_fn_end_under nmods root mode __k_arg_1 start)))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
def __kayo_fn_end_known (e : KoreEnd) : Bool :=
  (match e with | (KoreEnd.Unsupported _) => false | (KoreEnd.Open _) => false | _ => true)
def __kayo_fn_end_settles (e : KoreEnd) : Bool :=
  (match e with | (KoreEnd.Finals _) => true | (KoreEnd.Open _) => true | _ => false)
def __kayo_fn_probing_end (nmods : (List KoreModule)) (root : String) (rs : (List KoreReading)) (start : KorePattern) : Outcome KoreEnd :=
  ((do let __k_scrut_0 ← (KayoLift.kLift (__kayo_fn_resolve_readings KoreMode.Default rs)); (match __k_scrut_0 with | (Except.error ticket) => (pure (KoreEnd.Unsupported ticket)) | (Except.ok resolved) => (do let __k_arg_2 ← (do let __k_m_1 ← (KayoLift.kLift (__kayo_fn_marked_unnamed resolved)); pure (KayoMap.insert __k_m_1 PROBING "on")); KayoBody.lift (__kayo_fn_end_under nmods root KoreMode.Default __k_arg_2 start)))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
def __kayo_fn_probe (nmods : (List KoreModule)) (root : String) (rs : (List KoreReading)) (start : KorePattern) (checked : Bool) : Outcome Probe :=
  ((do let __k_if_1 ← (if checked then (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_scope_sentences nmods root)); KayoBody.lift (__kayo_fn_priority_differs __k_arg_0 KoreMode.Default rs start)) else pure false); if __k_if_1 then (pure Probe.Refused) else (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_probing_end nmods root rs start)); pure (__kayo_fn_probe_of __k_arg_2))) : KayoBody Unit Unit Empty Probe).run (fun _ => .timeout)
def __kayo_fn_ends_from (a : Ask) (more : (List KoreReading)) (ps : (List KorePattern)) : Outcome (Option (List KorePattern)) :=
  ((do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure (Option.some ([] : List KorePattern))); __k_fl_0.foldlM (fun acc p => (match acc with | Option.none => (pure acc) | (Option.some done) => (do let __k_scrut_3 ← (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_norm_pat p)); KayoBody.lift (__kayo_fn_probe (a).nmods (a).root ((a).rs ++ more) __k_arg_2 false)); (match __k_scrut_3 with | (Probe.Settled (KoreEnd.Finals qs)) => (do let __k_arg_9 ← (do let __k_fl_4 ← (pure qs); let __k_fi_5 ← (pure done); __k_fl_4.foldlM (fun ds q => (do let __k_if_8 ← (do let __k_fl_6 ← (pure ds); let __k_fi_7 ← (pure false); __k_fl_6.foldlM (fun b d => (if b then pure true else (pure (d == q)))) __k_fi_7); if __k_if_8 then (pure ds) else (pure (ds ++ [q])))) __k_fi_5); pure (Option.some __k_arg_9)) | _ => (pure Option.none))))) __k_fi_1) : KayoBody Unit Unit Empty (Option (List KorePattern))).run (fun _ => .timeout)
@[expose] section
inductive kayo_may_lack_valueIn where
  | call_may_lack_value (a : Ask) (t : Traits) (p : KorePattern)
inductive kayo_may_lack_valueOut where
  | ret_may_lack_value : Bool → kayo_may_lack_valueOut
abbrev __kayo_req_may_lack_value {ε : Type} (a : Ask) (t : Traits) (p : KorePattern) : KayoBody kayo_may_lack_valueIn kayo_may_lack_valueOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_may_lack_value a t p)) fun
    | .ret_may_lack_value v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_may_lack_value (a : Ask) (t : Traits) (p : KorePattern) : KayoBody kayo_may_lack_valueIn kayo_may_lack_valueOut Empty Bool :=
  (do let __k_sc_2 ← (match p with | (KorePattern.App (KoreApp.App f _ _)) => (do let __k_sc_0 ← (if (__kayo_fn_has (t).loose_hook f) then (pure (!(KayoSet.contains (t).valued f))) else pure false); if __k_sc_0 then (do let __k_lv_1 ← (KayoLift.kLift (__kayo_fn_hooked_key a f)); (let k := __k_lv_1; (if (!(kayoStrStartsWith k "BYTES.pad")) then (pure (k != "BYTES.concat")) else pure false))) else pure false) | _ => (pure false)); if __k_sc_2 then pure true else (do let __k_fl_3 ← (pure (__kayo_fn_children p)); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_may_lack_value a t x)))) __k_fi_4))
def kayo_may_lack_value_body : kayo_may_lack_valueIn → KayoBody kayo_may_lack_valueIn kayo_may_lack_valueOut Empty kayo_may_lack_valueOut
  | .call_may_lack_value a t p => do let v ← __kayo_body_may_lack_value a t p; pure (.ret_may_lack_value v)
def kayo_may_lack_value_step (r : kayo_may_lack_valueIn → Outcome kayo_may_lack_valueOut) (s : kayo_may_lack_valueIn) := (kayo_may_lack_value_body s).run r
theorem kayo_may_lack_value_fuel_mono : FuelMono (runFuel kayo_may_lack_value_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_may_lack_value_body)
def __kayo_fn_may_lack_value_fuel (fuel : Nat) (a : Ask) (t : Traits) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_may_lack_value_step fuel (.call_may_lack_value a t p) with
  | .ret_may_lack_value v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_may_lack_value := @__kayo_fn_may_lack_value_fuel
def __kayo_fn_may_lack_value (a : Ask) (t : Traits) (p : KorePattern) : Outcome Bool := __kayo_fn_may_lack_value_fuel defaultFuel a t p
end
def __kayo_fn_held_blocks (a : Ask) (t : Traits) (rest : KoreEnd) : Outcome (List String) :=
  ((match rest with | (KoreEnd.Finals ps) => (do let __k_if_3 ← (do let __k_sc_0 ← (if (decide ((t).steps > (0 : Int))) then (pure (!(__kayo_fn_is_given (a).rs BLOCKS))) else pure false); if __k_sc_0 then (do let __k_fl_1 ← (pure ps); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc p => (if acc then pure true else (KayoBody.lift (__kayo_fn_may_lack_value a t p)))) __k_fi_2) else pure false); if __k_if_3 then (pure [T03]) else (pure ([] : List String))) | (KoreEnd.Open ids) => (do let __k_fl_4 ← (pure ids); kayoFilterMapGather (β := String) __k_fl_4 (fun __fold_el_1 => (let id := __fold_el_1; (pure (if (id != T207_m5probe) then Option.some __fold_el_1 else Option.none))))) | (KoreEnd.Unsupported "residual-dropped") => (pure [T03]) | _ => (pure ([] : List String))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
def __kayo_fn_joined_end (a : Ask) (t : Traits) (carried : KoreEnd) (rest : KoreEnd) : Outcome KoreEnd :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_held_blocks a t rest)); (let blocks := __k_lv_0; (match carried with | (KoreEnd.Finals _) => (if (blocks == ([] : List String)) then (pure rest) else (pure (KoreEnd.Open blocks))) | (KoreEnd.Open ids) => (do let __k_ca_4 ← (do let __k_arg_2 ← (do let __k_if_1 ← (if (__kayo_fn_has ids T495_m5probe) then pure true else (pure ((a).base == (KoreEnd.Unsupported "coll-unwritten")))); if __k_if_1 then (pure [T207_m5probe]) else (pure ([] : List String))); let __k_arg_3 ← (KayoBody.lift (__kayo_fn_cite blocks ids)); KayoBody.lift (__kayo_fn_cite __k_arg_2 __k_arg_3)); pure (KoreEnd.Open __k_ca_4)) | _ => (pure carried)))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
def __kayo_fn_off_library_sorts (ss : (List KoreSentence)) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.HookedSymbolDecl _ args _ attrs) => (do let __k_scrut_2 ← (KayoLift.kLift (__kayo_fn_hook_name attrs)); (match __k_scrut_2 with | (Option.some key) => (KayoBody.lift (__kayo_fn_off_enum_sorts key args)) | Option.none => (pure false))) | _ => (pure false)))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_off_set_element (ss : (List KoreSentence)) : KayoRes Bool :=
  (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.HookedSymbolDecl _ [arg] _ attrs) => (do let __k_sc_3 ← (do let __k_cmp_2 ← (KayoLift.kLift (__kayo_fn_hook_name attrs)); pure (__k_cmp_2 == (Option.some "SET.element"))); if __k_sc_3 then (pure (arg != (KoreSort.App "SortKItem" ([] : List KoreSort)))) else pure false) | _ => (pure false)))) __k_fi_1)
def __kayo_fn_families (ticket : String) : (List String) :=
  Id.run ((let numbers := ["float", "atan2", "rat2float"]; (let texts := ["substr", "count-", "replace-", "rfind", "search-", "string-", "base2string"]; (let bytes := ["bytes-", "memset", "replaceat", "decodebytes"]; (let words := ["mint-", "list-mint", "bytes-mint"]; (let __k_scrut_4 := (kayoStrStripPrefix ticket "reading:"); (match __k_scrut_4 with | (Option.some k) => (do let __k_fl_5 ← (pure (numbers ++ (texts ++ (bytes ++ (words ++ ["rangemap-", "list-", "collection-", "json", "int-", k]))))); kayoFilterMapGather (β := String) __k_fl_5 (fun __fold_el_1 => (let f := __fold_el_1; (pure (if (kayoStrStartsWith k f) then Option.some __fold_el_1 else Option.none))))) | Option.none => (do let __k_if_8 ← (if (__kayo_fn_has ["hook:LIST.getMInt", "hook:LIST.sizeMInt", "hook:LIST.updateMInt", "hook:LIST.setMInt", "hook:BYTES.lengthMInt", "mint-width"] ticket) then pure true else (pure (kayoStrStartsWith ticket "hook:MINT."))); if __k_if_8 then (pure words) else (do let __k_if_9 ← (if (kayoStrStartsWith ticket "hook:FLOAT.") then pure true else (pure (__kayo_fn_has ["hook:STRING.floatFormat", "hook:STRING.string2float", "hook:STRING.float2string", "hook:KEQUAL.eq", "hook:KEQUAL.ne"] ticket))); if __k_if_9 then (pure numbers) else (if (ticket == "float-match") then (pure (numbers ++ ["list-", "collection-"])) else (if (kayoStrStartsWith ticket "hook:STRING.") then (pure texts) else (if (kayoStrStartsWith ticket "hook:BYTES.") then (pure bytes) else (if (kayoStrStartsWith ticket "hook:JSON.") then (pure ["json"]) else (do let __k_if_10 ← (if (kayoStrStartsWith ticket "hook:RANGEMAP.") then pure true else (pure (ticket == "range-match"))); if __k_if_10 then (pure ["rangemap-"]) else (if (ticket == "coll-key") then (pure ["list-", "collection-", "hookless-token"]) else (do let __k_if_13 ← (do let __k_sc_12 ← (do let __k_sc_11 ← (if (kayoStrStartsWith ticket "hook:LIST.") then pure true else (pure (kayoStrStartsWith ticket "hook:SET."))); if __k_sc_11 then pure true else (pure (kayoStrStartsWith ticket "hook:MAP."))); if __k_sc_12 then pure true else (pure (kayoStrStartsWith ticket "coll-"))); if __k_if_13 then (pure ["list-", "collection-"]) else (pure ([] : List String))))))))))))))))) : Id (List String))
def __kayo_fn_family_end (a : Ask) (base : KoreEnd) (e : KoreEnd) : Outcome KoreEnd :=
  ((let key := "overload-uncovered-arguments"; (let rests := (__kayo_fn_refuting base); (do let __k_if_2 ← (if (!(__kayo_fn_has rests T407_m5probe)) then pure true else (pure (__kayo_fn_is_given (a).rs key))); if __k_if_2 then (pure e) else (do let __k_lv_3 ← (KayoLift.kLift (__kayo_fn_scope_sentences (a).nmods (a).root)); (let ss := __k_lv_3; (do let __k_lv_14 ← (do let __k_arg_8 ← (do let __k_if_7 ← (do let __k_sc_4 ← (if (__kayo_fn_has rests T396) then (pure (!(__kayo_fn_is_given (a).rs "constructor-attribute-meaning"))) else pure false); if __k_sc_4 then (do let __k_nb_6 ← (do let __k_arg_5 ← (KayoBody.lift (__kayo_fn_over_end a KoreMode.Default [("constructor-attribute-meaning", "stated-laws-only")] (a).start)); pure (__kayo_fn_no_model __k_arg_5)); pure (!__k_nb_6)) else pure false); if __k_if_7 then (pure [T396]) else (pure ([] : List String))); let __k_arg_13 ← (do let __k_if_12 ← (do let __k_sc_9 ← (if (__kayo_fn_has rests T493) then (pure (!(__kayo_fn_is_given (a).rs "injective-attribute-meaning"))) else pure false); if __k_sc_9 then (do let __k_nb_11 ← (do let __k_arg_10 ← (KayoBody.lift (__kayo_fn_over_end a KoreMode.Default [("injective-attribute-meaning", "attribute-only")] (a).start)); pure (__kayo_fn_no_model __k_arg_10)); pure (!__k_nb_11)) else pure false); if __k_if_12 then (pure [T493]) else (pure ([] : List String))); KayoBody.lift (__kayo_fn_cite __k_arg_8 __k_arg_13)); (let extra := __k_lv_14; (do let __k_scrut_15 ← (KayoBody.lift (__kayo_fn_over_end a KoreMode.Default [(key, "overload-equal-covered-only")] (a).start)); (match __k_scrut_15 with | (KoreEnd.Finals ps) => (do let __k_lv_16 ← (KayoBody.lift (__kayo_fn_cite (__kayo_fn_ids_of e) extra)); (let with_extra := __k_lv_16; (do let __k_if_19 ← (do let __k_fl_17 ← (pure [T396, T493]); let __k_fi_18 ← (pure false); __k_fl_17.foldlM (fun acc id => (if acc then pure true else (if (__kayo_fn_has rests id) then (pure (!(__kayo_fn_has with_extra id))) else pure false))) __k_fi_18); if __k_if_19 then (pure (KoreEnd.Unsupported "overload-unclean")) else (if (ps == [(a).start]) then (pure (KoreEnd.Open with_extra)) else (do let __k_ca_21 ← (do let __k_arg_20 ← (KayoBody.lift (__kayo_fn_uncounted_ids ss (a).start)); KayoBody.lift (__kayo_fn_cite with_extra __k_arg_20)); pure (KoreEnd.Open __k_ca_21)))))) | (KoreEnd.Unsupported _) => (pure (KoreEnd.Unsupported "overload-unclean")) | _ => (pure e)))))))))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
def __kayo_fn_standing_point (key : String) : Bool :=
  (__kayo_fn_has ["hook-at-declared-sort", "hook-constant-recognition", "bytes-conversion-added-enum-constructor", "array-value-identity"] key)
def __kayo_fn_family_params (rs : (List KoreReading)) (old : KoreEnd) : KayoRes (List KoreParam) :=
  (do let __k_lv_0 ← (match old with | (KoreEnd.Unsupported t) => (pure (__kayo_fn_families t)) | _ => (pure ([] : List String))); (let fams := __k_lv_0; (do let __k_lv_1 ← (match old with | (KoreEnd.Open ids) => (pure ids) | _ => (pure ([] : List String))); (let cited := __k_lv_1; (do let __k_fl_2 ← (pure (__kayo_fn_registry )); kayoFilterMapGather (β := KoreParam) __k_fl_2 (fun __fold_el_1 => (let p := __fold_el_1; (do let __k_keep_11 ← (do let __k_sc_8 ← (do let __k_sc_6 ← (do let __k_sc_5 ← (if (!(__kayo_fn_is_given rs (__kayo_fn_param_key p))) then (pure (!(__kayo_fn_standing_point (__kayo_fn_param_key p)))) else pure false); if __k_sc_5 then (pure (!(__kayo_fn_core_point (__kayo_fn_param_key p)))) else pure false); if __k_sc_6 then (do let __k_cmp_7 ← (KayoLift.kLift (__kayo_fn_param_default p)); pure (__k_cmp_7 != Option.none)) else pure false); if __k_sc_8 then (if (__kayo_fn_has cited (__kayo_fn_param_entry p)) then pure true else (do let __k_fl_9 ← (pure fams); let __k_fi_10 ← (pure false); __k_fl_9.foldlM (fun acc f => (if acc then pure true else (pure (kayoStrStartsWith (__kayo_fn_param_key p) f)))) __k_fi_10)) else pure false); pure (if __k_keep_11 then Option.some __fold_el_1 else Option.none)))))))))
def __kayo_fn_leaves_unnamed_at (key : String) (v : String) : Bool :=
  Id.run ((if (__kayo_fn_leaves_unnamed v) then pure true else (if (key == "float-format-nonpositive-field") then (if (v == "productions") then pure true else (pure (v == "prose-form"))) else pure false)) : Id Bool)
def __kayo_fn_literal_point (key : String) : Bool :=
  (__kayo_fn_has ["float-infinity-token-order", "float-zero-literal-sign", "float-literal-forms", "float-nan-literal-identity"] key)
def __kayo_fn_free_open_ids (n : Named) : Outcome (List String) :=
  ((do let __k_fl_0 ← (pure (n).keys); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun acc k => (do let __k_if_5 ← (do let __k_sc_2 ← (if (!(__kayo_fn_literal_point k)) then (pure (k != "float-zero-result-sign")) else pure false); if __k_sc_2 then (do let __k_fl_3 ← (KayoLift.kLift (__kayo_fn_others k)); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun b v => (if b then pure true else (pure (__kayo_fn_leaves_unnamed_at k v)))) __k_fi_4) else pure false); if __k_if_5 then (let __k_scrut_6 := (__kayo_fn_find_param k); (match __k_scrut_6 with | (Option.some p) => (KayoBody.lift (__kayo_fn_insert_sorted_uniq (__kayo_fn_param_entry p) acc)) | Option.none => (pure acc))) else (pure acc))) __k_fi_1) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
def __kayo_fn_lacks_value (n : Named) : KayoRes Bool :=
  (do let __k_fl_0 ← (pure (n).keys); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc k => (if acc then (do let __k_sc_3 ← (do let __k_cmp_2 ← (KayoLift.kLift (__kayo_fn_default_text k)); pure (__k_cmp_2 == "no-value")); if __k_sc_3 then pure true else (do let __k_cmp_4 ← (KayoLift.kLift (__kayo_fn_default_text k)); pure (__k_cmp_4 == "scalar-values-only"))) else pure false)) __k_fi_1)
def __kayo_fn_length_free (keys : (List String)) : Bool :=
  Id.run ((do let __k_sc_1 ← (do let __k_sc_0 ← (if (keys == ["memset-empty-off-range"]) then pure true else (pure (keys == ["bytes-pad-added-length"]))); if __k_sc_0 then pure true else (pure (keys == ["replaceat-end-bound"]))); if __k_sc_1 then pure true else (pure (keys == ["replaceat-empty-off-range"]))) : Id Bool)
def __kayo_fn_loose_float_match (_a : Ask) (_old : KoreEnd) : Bool :=
  false
def __kayo_fn_sized_key (h : String) : Bool :=
  Id.run ((do let __k_sc_1 ← (do let __k_sc_0 ← (if (h == "BYTES.memset") then pure true else (pure (h == "BYTES.padLeft"))); if __k_sc_0 then pure true else (pure (h == "BYTES.padRight"))); if __k_sc_1 then pure true else (pure (h == "BYTES.replaceAt"))) : Id Bool)
@[expose] section
inductive kayo_read_insideIn where
  | call_read_inside (a : Ask) (p : KorePattern)
inductive kayo_read_insideOut where
  | ret_read_inside : Bool → kayo_read_insideOut
abbrev __kayo_req_read_inside {ε : Type} (a : Ask) (p : KorePattern) : KayoBody kayo_read_insideIn kayo_read_insideOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_read_inside a p)) fun
    | .ret_read_inside v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_read_inside (a : Ask) (p : KorePattern) : KayoBody kayo_read_insideIn kayo_read_insideOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f _ ps)) => (do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_hooked_key a f)); (let h := __k_lv_0; (do let __k_fl_1 ← (pure ps); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc x => (do let __k_sc_5 ← (if acc then pure true else (do let __k_sc_3 ← (if (h != "") then (pure (!(__kayo_fn_sized_key h))) else pure false); if __k_sc_3 then (match x with | (KorePattern.App (KoreApp.App g _ _)) => (do let __k_arg_4 ← (KayoLift.kLift (__kayo_fn_hooked_key a g)); pure (__kayo_fn_sized_key __k_arg_4)) | _ => (pure false)) else pure false)); if __k_sc_5 then pure true else ((__kayo_req_read_inside a x)))) __k_fi_2))) | _ => (do let __k_fl_6 ← (pure (__kayo_fn_children p)); let __k_fi_7 ← (pure false); __k_fl_6.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_read_inside a x)))) __k_fi_7))
def kayo_read_inside_body : kayo_read_insideIn → KayoBody kayo_read_insideIn kayo_read_insideOut Empty kayo_read_insideOut
  | .call_read_inside a p => do let v ← __kayo_body_read_inside a p; pure (.ret_read_inside v)
def kayo_read_inside_step (r : kayo_read_insideIn → Outcome kayo_read_insideOut) (s : kayo_read_insideIn) := (kayo_read_inside_body s).run r
theorem kayo_read_inside_fuel_mono : FuelMono (runFuel kayo_read_inside_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_read_inside_body)
def __kayo_fn_read_inside_fuel (fuel : Nat) (a : Ask) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_read_inside_step fuel (.call_read_inside a p) with
  | .ret_read_inside v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_read_inside := @__kayo_fn_read_inside_fuel
def __kayo_fn_read_inside (a : Ask) (p : KorePattern) : Outcome Bool := __kayo_fn_read_inside_fuel defaultFuel a p
end
def __kayo_fn_names_apart (a : Ask) (e : KoreEnd) : Outcome Bool :=
  ((match e with | (KoreEnd.Finals ps) => (do let __k_nb_2 ← (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc p => (if acc then pure true else (KayoBody.lift (__kayo_fn_read_inside a p)))) __k_fi_1); pure (!__k_nb_2)) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_names_nan (v : String) : Bool :=
  Id.run ((if (v == "nan-propagates") then pure true else (pure (kayoStrEndsWith v "-nan"))) : Id Bool)
def __kayo_fn_naming_alone (n : Named) : KayoRes Bool :=
  (do let __k_fl_0 ← (pure (n).keys); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc k => (do let __k_sc_2 ← (if acc then (pure (k != "mint-kore-width")) else pure false); if __k_sc_2 then (if (__kayo_fn_literal_point k) then pure true else (do let __k_fl_3 ← (do let __k_l_5 ← (KayoLift.kLift (__kayo_fn_others k)); let __k_e_6 ← (KayoLift.kLift (__kayo_fn_default_text k)); pure (__k_l_5 ++ [__k_e_6])); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun b v => (do let __k_sc_7 ← (if b then pure true else (pure (__kayo_fn_leaves_unnamed v))); if __k_sc_7 then pure true else (pure (__kayo_fn_names_nan v)))) __k_fi_4)) else pure false)) __k_fi_1)
def __kayo_fn_hooked_result (a : Ask) (f : String) : KayoRes (Option KoreSort) :=
  (do let __k_fl_0 ← (KayoLift.kLift (__kayo_fn_scope_sentences (a).nmods (a).root)); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.HookedSymbolDecl (KoreHead.Head g []) _ r _) => (if (g == f) then (pure (Option.some r)) else (pure acc)) | _ => (pure acc))) __k_fi_1)
def __kayo_fn_pad_past_width (a : Ask) (t : Traits) (f : String) (x : KorePattern) : Outcome Bool :=
  ((do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_fn_hooked_key a f)); pure (__k_cmp_0 == "BYTES.lengthMInt")); if __k_sc_1 then (pure (KayoSet.contains (t).valued f)) else pure false); if __k_sc_2 then (match x with | (KorePattern.App (KoreApp.App g _ (_ :: ((KorePattern.Dv _ nraw) :: [_])))) => (do let __k_lv_3 ← (KayoLift.kLift (__kayo_fn_hooked_key a g)); (let gh := __k_lv_3; (do let __k_sc_4 ← (if (gh == "BYTES.padRight") then pure true else (pure (gh == "BYTES.padLeft"))); if __k_sc_4 then (do let __k_scrut_10 ← (do let __k_t1_6 ← (do let __k_arg_5 ← (KayoLift.kLift (__kayo_fn_lit_body nraw)); KayoBody.lift (__kayo_fn_int_literal __k_arg_5)); let __k_t2_9 ← (do let __k_t1_7 ← (KayoLift.kLift (__kayo_fn_hooked_result a f)); let __k_t2_8 ← (KayoLift.kLift (__kayo_fn_resolve_readings KoreMode.Default (a).rs)); pure (__k_t1_7, __k_t2_8)); pure (__k_t1_6, __k_t2_9)); (match __k_scrut_10 with | ((Option.some n), ((Option.some r), (Except.ok rs))) => (do let __k_scrut_13 ← (do let __k_arg_12 ← (do let __k_arg_11 ← (KayoLift.kLift (__kayo_fn_scope_sentences (a).nmods (a).root)); KayoBody.lift (__kayo_fn_word_table __k_arg_11 (a).start rs)); KayoBody.lift (__kayo_fn_width_of __k_arg_12 r)); (match __k_scrut_13 with | (Option.some w) => (do let __k_sc_14 ← (if (decide (w > (0 : Int))) then (pure (decide (w <= (256 : Int)))) else pure false); if __k_sc_14 then (do let __k_cmp_15 ← (KayoBody.lift (__kayo_fn_pow2 w)); pure (decide (n >= __k_cmp_15))) else pure false) | Option.none => (pure false))) | _ => (pure false))) else pure false))) | _ => (pure false)) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_read_inside_openIn where
  | call_read_inside_open (a : Ask) (t : Traits) (p : KorePattern)
inductive kayo_read_inside_openOut where
  | ret_read_inside_open : Bool → kayo_read_inside_openOut
abbrev __kayo_req_read_inside_open {ε : Type} (a : Ask) (t : Traits) (p : KorePattern) : KayoBody kayo_read_inside_openIn kayo_read_inside_openOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_read_inside_open a t p)) fun
    | .ret_read_inside_open v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_read_inside_open (a : Ask) (t : Traits) (p : KorePattern) : KayoBody kayo_read_inside_openIn kayo_read_inside_openOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f _ ps)) => (do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_hooked_key a f)); (let h := __k_lv_0; (do let __k_fl_1 ← (pure ps); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc x => (do let __k_sc_7 ← (if acc then pure true else (do let __k_sc_5 ← (do let __k_sc_3 ← (if (h != "") then (pure (!(__kayo_fn_sized_key h))) else pure false); if __k_sc_3 then (do let __k_nb_4 ← (KayoBody.lift (__kayo_fn_pad_past_width a t f x)); pure (!__k_nb_4)) else pure false); if __k_sc_5 then (match x with | (KorePattern.App (KoreApp.App g _ _)) => (do let __k_arg_6 ← (KayoLift.kLift (__kayo_fn_hooked_key a g)); pure (__kayo_fn_sized_key __k_arg_6)) | _ => (pure false)) else pure false)); if __k_sc_7 then pure true else (do let __k_sc_9 ← (do let __k_nb_8 ← (KayoBody.lift (__kayo_fn_pad_past_width a t f x)); pure (!__k_nb_8)); if __k_sc_9 then ((__kayo_req_read_inside_open a t x)) else pure false))) __k_fi_2))) | _ => (do let __k_fl_10 ← (pure (__kayo_fn_children p)); let __k_fi_11 ← (pure false); __k_fl_10.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_read_inside_open a t x)))) __k_fi_11))
def kayo_read_inside_open_body : kayo_read_inside_openIn → KayoBody kayo_read_inside_openIn kayo_read_inside_openOut Empty kayo_read_inside_openOut
  | .call_read_inside_open a t p => do let v ← __kayo_body_read_inside_open a t p; pure (.ret_read_inside_open v)
def kayo_read_inside_open_step (r : kayo_read_inside_openIn → Outcome kayo_read_inside_openOut) (s : kayo_read_inside_openIn) := (kayo_read_inside_open_body s).run r
theorem kayo_read_inside_open_fuel_mono : FuelMono (runFuel kayo_read_inside_open_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_read_inside_open_body)
def __kayo_fn_read_inside_open_fuel (fuel : Nat) (a : Ask) (t : Traits) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_read_inside_open_step fuel (.call_read_inside_open a t p) with
  | .ret_read_inside_open v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_read_inside_open := @__kayo_fn_read_inside_open_fuel
def __kayo_fn_read_inside_open (a : Ask) (t : Traits) (p : KorePattern) : Outcome Bool := __kayo_fn_read_inside_open_fuel defaultFuel a t p
end
def __kayo_fn_pad_past_word (a : Ask) (t : Traits) (e : KoreEnd) : Outcome Bool :=
  ((match e with | (KoreEnd.Finals ps) => (do let __k_nb_2 ← (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc p => (if acc then pure true else (KayoBody.lift (__kayo_fn_read_inside_open a t p)))) __k_fi_1); pure (!__k_nb_2)) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_rangemap_ticket (e : KoreEnd) : Bool :=
  Id.run ((match e with | (KoreEnd.Unsupported t) => (if (t == "range-match") then pure true else (pure (kayoStrStartsWith t "hook:RANGEMAP."))) | _ => (pure false)) : Id Bool)
@[expose] section
inductive kayo_read_paramsIn where
  | call_read_params (a : Ask) (ps : (List KoreParam))
inductive kayo_read_paramsOut where
  | ret_read_params : (List KoreParam) → kayo_read_paramsOut
abbrev __kayo_req_read_params {ε : Type} (a : Ask) (ps : (List KoreParam)) : KayoBody kayo_read_paramsIn kayo_read_paramsOut ε (List KoreParam) :=
  KayoBody.bind (KayoBody.request (.call_read_params a ps)) fun
    | .ret_read_params v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_read_params (a : Ask) (ps : (List KoreParam)) : KayoBody kayo_read_paramsIn kayo_read_paramsOut Empty (List KoreParam) :=
  (let n := (Int.ofNat (UInt64.ofNat (ps).length).toNat); (do let __k_if_6 ← (if (n == (0 : Int)) then pure true else (do let __k_cmp_5 ← (do let __k_arg_4 ← (do let __k_fl_1 ← (pure ps); kayoFilterMapGather (β := (String × String)) __k_fl_1 (fun __fold_el_1 => (let p := __fold_el_1; (pure (Option.some ((__kayo_fn_param_key p), "#probe")))))); KayoBody.lift (__kayo_fn_over_end a KoreMode.Default __k_arg_4 (a).start)); pure (__k_cmp_5 == (a).base))); if __k_if_6 then (pure ([] : List KoreParam)) else (if (n == (1 : Int)) then (pure ps) else (do let __k_a_10 ← (do let __k_arg_9 ← (do let __k_n_8 ← (do let __k_iv_7 ← (KayoLift.kLift (KayoInt.kDiv n (2 : Int))); pure (UInt64.ofInt __k_iv_7)); pure (kayoListTake ps __k_n_8)); (__kayo_req_read_params a __k_arg_9)); let __k_b_14 ← (do let __k_arg_13 ← (do let __k_n_12 ← (do let __k_iv_11 ← (KayoLift.kLift (KayoInt.kDiv n (2 : Int))); pure (UInt64.ofInt __k_iv_11)); pure (kayoListDrop ps __k_n_12)); (__kayo_req_read_params a __k_arg_13)); pure (__k_a_10 ++ __k_b_14)))))
def kayo_read_params_body : kayo_read_paramsIn → KayoBody kayo_read_paramsIn kayo_read_paramsOut Empty kayo_read_paramsOut
  | .call_read_params a ps => do let v ← __kayo_body_read_params a ps; pure (.ret_read_params v)
def kayo_read_params_step (r : kayo_read_paramsIn → Outcome kayo_read_paramsOut) (s : kayo_read_paramsIn) := (kayo_read_params_body s).run r
theorem kayo_read_params_fuel_mono : FuelMono (runFuel kayo_read_params_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_read_params_body)
def __kayo_fn_read_params_fuel (fuel : Nat) (a : Ask) (ps : (List KoreParam)) : Outcome (List KoreParam) := do
  match ← runFuel kayo_read_params_step fuel (.call_read_params a ps) with
  | .ret_read_params v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_read_params := @__kayo_fn_read_params_fuel
def __kayo_fn_read_params (a : Ask) (ps : (List KoreParam)) : Outcome (List KoreParam) := __kayo_fn_read_params_fuel defaultFuel a ps
end
def __kayo_fn_read_point (a : Ask) (acc : Named) (p : KoreParam) : Outcome Named :=
  ((let key := (__kayo_fn_param_key p); (let id := (__kayo_fn_param_entry p); (do let __k_lv_3 ← (do let __k_sf_2 ← (KayoBody.lift (__kayo_fn_insert_sorted_uniq id (acc).ids)); pure ({ acc with keys := ((acc).keys ++ [key]), ids := __k_sf_2 } : Named)); (let seen := __k_lv_3; (do let __k_fl_4 ← (KayoLift.kLift (__kayo_fn_others key)); let __k_fi_5 ← (pure seen); __k_fl_4.foldlM (fun n v => (do let __k_if_7 ← (do let __k_sc_6 ← (if (__kayo_fn_leaves_unnamed_at key v) then (pure (!(__kayo_fn_has_end (a).base))) else pure false); if __k_sc_6 then (pure (!(__kayo_fn_literal_point key))) else pure false); if __k_if_7 then (do let __k_sf_8 ← (KayoBody.lift (__kayo_fn_insert_sorted_uniq id (n).none)); pure ({ n with none := __k_sf_8, blocks := true } : Named)) else (if (__kayo_fn_leaves_unnamed_at key v) then (do let __k_sf_9 ← (if (n).free then pure true else (pure (key != "float-zero-literal-sign"))); let __k_sf_10 ← (if (n).«open» then pure true else (if (!(__kayo_fn_literal_point key)) then (pure (key != "float-zero-result-sign")) else pure false)); pure ({ n with free := __k_sf_9, «open» := __k_sf_10 } : Named)) else (do let __k_if_12 ← (do let __k_sc_11 ← (if (key == "json-subsort-extension") then (pure (v == "inherited-constructors")) else pure false); if __k_sc_11 then (pure (!(__kayo_fn_is_given (a).rs "function-application-without-equation"))) else pure false); if __k_if_12 then (do let __k_lv_13 ← (KayoBody.lift (__kayo_fn_over_end a KoreMode.Default [(key, v), ("function-application-without-equation", "closure-none")] (a).start)); (let c0 := __k_lv_13; (do let __k_lv_14 ← (KayoBody.lift (__kayo_fn_over_end a KoreMode.Default [(key, v), ("function-application-without-equation", "any-member")] (a).start)); (let c1 := __k_lv_14; (do let __k_if_16 ← (do let __k_sc_15 ← (if (__kayo_fn_end_known c0) then (pure (__kayo_fn_end_known c1)) else pure false); if __k_sc_15 then (pure (c0 != c1)) else pure false); if __k_if_16 then (do let __k_lv_18 ← (do let __k_cmp_17 ← (KayoBody.lift (__kayo_fn_over_end a KoreMode.Default [(key, v), ("function-application-without-equation", "closure-none"), (BLOCKS, "undefined-rhs-does-not-block")] (a).start)); pure (__k_cmp_17 != c0)); (let b := __k_lv_18; (do let __k_sf_19 ← (KayoBody.lift (__kayo_fn_insert_sorted_uniq id (n).none)); let __k_sf_20 ← (KayoBody.lift (__kayo_fn_insert_sorted_uniq T13 (n).valued)); let __k_sf_21 ← (if (n).blocks then pure true else (pure b)); pure ({ n with none := __k_sf_19, valued := __k_sf_20, blocks := __k_sf_21 } : Named)))) else (pure ({ n with unsure := true } : Named))))))) else (do let __k_lv_22 ← (KayoBody.lift (__kayo_fn_over_end a KoreMode.Default [(key, v)] (a).start)); (let e := __k_lv_22; (if (e == (a).base) then (pure n) else (if (!(__kayo_fn_end_known e)) then (pure ({ n with unsure := true } : Named)) else (if ((__kayo_fn_has_end e) != (__kayo_fn_has_end (a).base)) then (do let __k_sf_23 ← (KayoBody.lift (__kayo_fn_insert_sorted_uniq id (n).none)); let __k_sf_24 ← (if (n).blocks then pure true else (KayoBody.lift (__kayo_fn_blocks_differ a (KoreReading.Reading key v) e))); pure ({ n with none := __k_sf_23, blocks := __k_sf_24 } : Named)) else (do let __k_sf_25 ← (KayoBody.lift (__kayo_fn_insert_sorted_uniq id (n).valued)); let __k_sf_27 ← (if (n).blocks then pure true else (do let __k_sc_26 ← (if (__kayo_fn_blocked_by_choice e) then (pure (!(__kayo_fn_blocked_by_choice (a).base))) else pure false); if __k_sc_26 then (KayoBody.lift (__kayo_fn_blocks_differ a (KoreReading.Reading key v) e)) else pure false)); pure ({ n with valued := __k_sf_25, blocks := __k_sf_27 } : Named))))))))))) __k_fi_5))))) : KayoBody Unit Unit Empty Named).run (fun _ => .timeout)
@[expose] section
inductive kayo_same_head_listIn where
  | call_same_head_list (ps : (List KorePattern)) (qs : (List KorePattern))
  | call_same_head_pat (p : KorePattern) (q : KorePattern)
inductive kayo_same_head_listOut where
  | ret_same_head_list : Bool → kayo_same_head_listOut
  | ret_same_head_pat : Bool → kayo_same_head_listOut
abbrev __kayo_req_same_head_list {ε : Type} (ps : (List KorePattern)) (qs : (List KorePattern)) : KayoBody kayo_same_head_listIn kayo_same_head_listOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_same_head_list ps qs)) fun
    | .ret_same_head_list v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_same_head_pat {ε : Type} (p : KorePattern) (q : KorePattern) : KayoBody kayo_same_head_listIn kayo_same_head_listOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_same_head_pat p q)) fun
    | .ret_same_head_pat v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_same_head_list (ps : (List KorePattern)) (qs : (List KorePattern)) : KayoBody kayo_same_head_listIn kayo_same_head_listOut Empty Bool :=
  (let __k_scrut_0 := (ps, qs); (match __k_scrut_0 with | ([], []) => (pure true) | ((p :: pr), (q :: qr)) => (do let __k_sc_1 ← ((__kayo_req_same_head_pat p q)); if __k_sc_1 then ((__kayo_req_same_head_list pr qr)) else pure false) | _ => (pure false)))
def __kayo_body_same_head_pat (p : KorePattern) (q : KorePattern) : KayoBody kayo_same_head_listIn kayo_same_head_listOut Empty Bool :=
  (let __k_scrut_0 := (p, q); (match __k_scrut_0 with | ((KorePattern.Dv s _), (KorePattern.Dv t _)) => (pure (s == t)) | ((KorePattern.App (KoreApp.App f ss ps)), (KorePattern.App (KoreApp.App g ts qs))) => (do let __k_sc_1 ← (if (f == g) then (pure (ss == ts)) else pure false); if __k_sc_1 then ((__kayo_req_same_head_list ps qs)) else pure false) | ((KorePattern.And s ps), (KorePattern.And t qs)) => (if (s == t) then ((__kayo_req_same_head_list ps qs)) else pure false) | ((KorePattern.Not s x), (KorePattern.Not t y)) => (if (s == t) then ((__kayo_req_same_head_pat x y)) else pure false) | ((KorePattern.Ceil a s x), (KorePattern.Ceil b t y)) => (do let __k_sc_2 ← (if (a == b) then (pure (s == t)) else pure false); if __k_sc_2 then ((__kayo_req_same_head_pat x y)) else pure false) | _ => (pure (p == q))))
def kayo_same_head_list_body : kayo_same_head_listIn → KayoBody kayo_same_head_listIn kayo_same_head_listOut Empty kayo_same_head_listOut
  | .call_same_head_list ps qs => do let v ← __kayo_body_same_head_list ps qs; pure (.ret_same_head_list v)
  | .call_same_head_pat p q => do let v ← __kayo_body_same_head_pat p q; pure (.ret_same_head_pat v)
def kayo_same_head_list_step (r : kayo_same_head_listIn → Outcome kayo_same_head_listOut) (s : kayo_same_head_listIn) := (kayo_same_head_list_body s).run r
theorem kayo_same_head_list_fuel_mono : FuelMono (runFuel kayo_same_head_list_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_same_head_list_body)
theorem kayo_same_head_list_step_eq (__r : kayo_same_head_listIn → Outcome kayo_same_head_listOut) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    kayo_same_head_list_step __r (.call_same_head_list ps qs) =
      KayoProg.run (do let v ← __kayo_body_same_head_list ps qs; pure (.ret_same_head_list v)) __r := rfl
abbrev kayo_same_head_patIn := kayo_same_head_listIn
abbrev kayo_same_head_patOut := kayo_same_head_listOut
abbrev kayo_same_head_pat_step := kayo_same_head_list_step
theorem kayo_same_head_pat_fuel_mono : FuelMono (runFuel kayo_same_head_pat_step) := kayo_same_head_list_fuel_mono
theorem kayo_same_head_pat_step_eq (__r : kayo_same_head_listIn → Outcome kayo_same_head_listOut) (p : KorePattern) (q : KorePattern) :
    kayo_same_head_pat_step __r (.call_same_head_pat p q) =
      KayoProg.run (do let v ← __kayo_body_same_head_pat p q; pure (.ret_same_head_pat v)) __r := rfl
def __kayo_fn_same_head_list_fuel (fuel : Nat) (ps : (List KorePattern)) (qs : (List KorePattern)) : Outcome Bool := do
  match ← runFuel kayo_same_head_list_step fuel (.call_same_head_list ps qs) with
  | .ret_same_head_list v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_same_head_list := @__kayo_fn_same_head_list_fuel
def __kayo_fn_same_head_list (ps : (List KorePattern)) (qs : (List KorePattern)) : Outcome Bool := __kayo_fn_same_head_list_fuel defaultFuel ps qs
def __kayo_fn_same_head_pat_fuel (fuel : Nat) (p : KorePattern) (q : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_same_head_list_step fuel (.call_same_head_pat p q) with
  | .ret_same_head_pat v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_same_head_pat := @__kayo_fn_same_head_pat_fuel
def __kayo_fn_same_head_pat (p : KorePattern) (q : KorePattern) : Outcome Bool := __kayo_fn_same_head_pat_fuel defaultFuel p q
end
def __kayo_fn_same_heads (a : KoreEnd) (b : KoreEnd) : Outcome Bool :=
  ((let __k_scrut_0 := (a, b); (match __k_scrut_0 with | ((KoreEnd.Finals ps), (KoreEnd.Finals qs)) => (KayoBody.lift (__kayo_fn_same_head_list ps qs)) | _ => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_holds_rounded_zeroIn where
  | call_holds_rounded_zero (a : Ask) (floats : (List String)) (p : KorePattern)
inductive kayo_holds_rounded_zeroOut where
  | ret_holds_rounded_zero : Bool → kayo_holds_rounded_zeroOut
abbrev __kayo_req_holds_rounded_zero {ε : Type} (a : Ask) (floats : (List String)) (p : KorePattern) : KayoBody kayo_holds_rounded_zeroIn kayo_holds_rounded_zeroOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_holds_rounded_zero a floats p)) fun
    | .ret_holds_rounded_zero v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_holds_rounded_zero (a : Ask) (floats : (List String)) (p : KorePattern) : KayoBody kayo_holds_rounded_zeroIn kayo_holds_rounded_zeroOut Empty Bool :=
  (match p with | (KorePattern.Dv (KoreSort.App s _) raw) => (if (__kayo_fn_has floats s) then (KayoBody.lift (__kayo_fn_rounds_to_zero raw)) else pure false) | (KorePattern.App (KoreApp.App f _ ps)) => (do let __k_sc_1 ← (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_fn_hooked_key a f)); pure (__k_cmp_0 == "")); if __k_sc_1 then (do let __k_fl_2 ← (pure ps); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_holds_rounded_zero a floats x)))) __k_fi_3) else pure false) | _ => (do let __k_fl_4 ← (pure (__kayo_fn_children p)); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_holds_rounded_zero a floats x)))) __k_fi_5))
def kayo_holds_rounded_zero_body : kayo_holds_rounded_zeroIn → KayoBody kayo_holds_rounded_zeroIn kayo_holds_rounded_zeroOut Empty kayo_holds_rounded_zeroOut
  | .call_holds_rounded_zero a floats p => do let v ← __kayo_body_holds_rounded_zero a floats p; pure (.ret_holds_rounded_zero v)
def kayo_holds_rounded_zero_step (r : kayo_holds_rounded_zeroIn → Outcome kayo_holds_rounded_zeroOut) (s : kayo_holds_rounded_zeroIn) := (kayo_holds_rounded_zero_body s).run r
theorem kayo_holds_rounded_zero_fuel_mono : FuelMono (runFuel kayo_holds_rounded_zero_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_holds_rounded_zero_body)
def __kayo_fn_holds_rounded_zero_fuel (fuel : Nat) (a : Ask) (floats : (List String)) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_holds_rounded_zero_step fuel (.call_holds_rounded_zero a floats p) with
  | .ret_holds_rounded_zero v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_holds_rounded_zero := @__kayo_fn_holds_rounded_zero_fuel
def __kayo_fn_holds_rounded_zero (a : Ask) (floats : (List String)) (p : KorePattern) : Outcome Bool := __kayo_fn_holds_rounded_zero_fuel defaultFuel a floats p
end
def __kayo_fn_signed_zeros (a : Ask) (e : KoreEnd) : Outcome KoreEnd :=
  ((do let __k_lv_5 ← (do let __k_fl_0 ← (KayoLift.kLift (__kayo_fn_scope_sentences (a).nmods (a).root)); kayoFilterMapGather (β := String) __k_fl_0 (fun __fold_el_1 => (let s := __fold_el_1; (match s with | (KoreSentence.HookedSortDecl n _ attrs) => (do let __k_if_4 ← (do let __k_cmp_3 ← (KayoLift.kLift (__kayo_fn_hook_name attrs)); pure (__k_cmp_3 == (Option.some "FLOAT.Float"))); if __k_if_4 then (pure (Option.some n)) else (pure Option.none)) | _ => (pure Option.none))))); (let floats := __k_lv_5; (match e with | (KoreEnd.Finals ps) => (do let __k_if_8 ← (if (!(__kayo_fn_is_given (a).rs ZERO)) then (do let __k_fl_6 ← (pure ps); let __k_fi_7 ← (pure false); __k_fl_6.foldlM (fun acc p => (if acc then pure true else (KayoBody.lift (__kayo_fn_holds_rounded_zero a floats p)))) __k_fi_7) else pure false); if __k_if_8 then (pure (KoreEnd.Open [T290])) else (pure e)) | _ => (pure e)))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
@[expose] section
inductive kayo_writes_infinityIn where
  | call_writes_infinity (p : KorePattern)
inductive kayo_writes_infinityOut where
  | ret_writes_infinity : Bool → kayo_writes_infinityOut
abbrev __kayo_req_writes_infinity {ε : Type} (p : KorePattern) : KayoBody kayo_writes_infinityIn kayo_writes_infinityOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_writes_infinity p)) fun
    | .ret_writes_infinity v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_writes_infinity (p : KorePattern) : KayoBody kayo_writes_infinityIn kayo_writes_infinityOut Empty Bool :=
  (match p with | (KorePattern.Dv _ raw) => (do let __k_fl_0 ← (pure ["Infinity", "+Infinity", "-Infinity"]); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc w => (if acc then pure true else (do let __k_sa_2 ← (KayoLift.kLift (__kayo_fn_lit_body raw)); pure (kayoStrStartsWith __k_sa_2 w)))) __k_fi_1) | _ => (do let __k_fl_3 ← (pure (__kayo_fn_children p)); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_writes_infinity x)))) __k_fi_4))
def kayo_writes_infinity_body : kayo_writes_infinityIn → KayoBody kayo_writes_infinityIn kayo_writes_infinityOut Empty kayo_writes_infinityOut
  | .call_writes_infinity p => do let v ← __kayo_body_writes_infinity p; pure (.ret_writes_infinity v)
def kayo_writes_infinity_step (r : kayo_writes_infinityIn → Outcome kayo_writes_infinityOut) (s : kayo_writes_infinityIn) := (kayo_writes_infinity_body s).run r
theorem kayo_writes_infinity_fuel_mono : FuelMono (runFuel kayo_writes_infinity_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_writes_infinity_body)
def __kayo_fn_writes_infinity_fuel (fuel : Nat) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_writes_infinity_step fuel (.call_writes_infinity p) with
  | .ret_writes_infinity v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_writes_infinity := @__kayo_fn_writes_infinity_fuel
def __kayo_fn_writes_infinity (p : KorePattern) : Outcome Bool := __kayo_fn_writes_infinity_fuel defaultFuel p
end
@[expose] section
inductive kayo_writes_zeroIn where
  | call_writes_zero (t : Traits) (p : KorePattern)
inductive kayo_writes_zeroOut where
  | ret_writes_zero : Bool → kayo_writes_zeroOut
abbrev __kayo_req_writes_zero {ε : Type} (t : Traits) (p : KorePattern) : KayoBody kayo_writes_zeroIn kayo_writes_zeroOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_writes_zero t p)) fun
    | .ret_writes_zero v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_writes_zero (t : Traits) (p : KorePattern) : KayoBody kayo_writes_zeroIn kayo_writes_zeroOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f _ ps)) => (if (!(__kayo_fn_has (t).loose_hook f)) then (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_writes_zero t x)))) __k_fi_1) else pure false) | (KorePattern.Dv _ raw) => (do let __k_sc_3 ← (do let __k_sa_2 ← (KayoLift.kLift (__kayo_fn_lit_body raw)); pure (kayoStrStartsWith __k_sa_2 "0.0p")); if __k_sc_3 then pure true else (do let __k_sa_4 ← (KayoLift.kLift (__kayo_fn_lit_body raw)); pure (kayoStrStartsWith __k_sa_4 "-0.0p"))) | _ => (do let __k_fl_5 ← (pure (__kayo_fn_children p)); let __k_fi_6 ← (pure false); __k_fl_5.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_writes_zero t x)))) __k_fi_6))
def kayo_writes_zero_body : kayo_writes_zeroIn → KayoBody kayo_writes_zeroIn kayo_writes_zeroOut Empty kayo_writes_zeroOut
  | .call_writes_zero t p => do let v ← __kayo_body_writes_zero t p; pure (.ret_writes_zero v)
def kayo_writes_zero_step (r : kayo_writes_zeroIn → Outcome kayo_writes_zeroOut) (s : kayo_writes_zeroIn) := (kayo_writes_zero_body s).run r
theorem kayo_writes_zero_fuel_mono : FuelMono (runFuel kayo_writes_zero_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_writes_zero_body)
def __kayo_fn_writes_zero_fuel (fuel : Nat) (t : Traits) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_writes_zero_step fuel (.call_writes_zero t p) with
  | .ret_writes_zero v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_writes_zero := @__kayo_fn_writes_zero_fuel
def __kayo_fn_writes_zero (t : Traits) (p : KorePattern) : Outcome Bool := __kayo_fn_writes_zero_fuel defaultFuel t p
end
def __kayo_fn_spelled_ids (a : Ask) (t : Traits) (n : Named) : Outcome (List String) :=
  ((do let __k_lv_0 ← (if (__kayo_fn_has (n).keys "float-infinity-token-order") then (pure ["kk:t144-float-comparisons"]) else (pure ([] : List String))); (let infinite := __k_lv_0; (let __k_scrut_1 := (a).base; (match __k_scrut_1 with | (KoreEnd.Finals ps) => (do let __k_if_5 ← (if (__kayo_fn_has (n).keys ZERO) then (do let __k_fl_2 ← (pure ps); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun acc p => (do let __k_sc_4 ← (if acc then pure true else (KayoBody.lift (__kayo_fn_writes_zero t p))); if __k_sc_4 then pure true else (KayoBody.lift (__kayo_fn_writes_infinity p)))) __k_fi_3) else pure false); if __k_if_5 then (KayoBody.lift (__kayo_fn_insert_sorted_uniq T290 infinite)) else (pure infinite)) | _ => (pure infinite))))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
def __kayo_fn_unread_params (rs : (List KoreReading)) (old : KoreEnd) : (List KoreParam) :=
  Id.run ((do let __k_lv_1 ← (match old with | (KoreEnd.Unsupported t) => (do let __k_sc_0 ← (if (kayoStrStartsWith t "hook:") then pure true else (pure (t == "range-match"))); if __k_sc_0 then pure true else (pure (t == "coll-key"))) | _ => (pure false)); (let swept := __k_lv_1; (do let __k_fl_2 ← (pure (__kayo_fn_registry )); kayoFilterMapGather (β := KoreParam) __k_fl_2 (fun __fold_el_1 => (let p := __fold_el_1; (do let __k_keep_6 ← (if (!(__kayo_fn_is_given rs (__kayo_fn_param_key p))) then (do let __k_nb_5 ← (if swept then (pure (__kayo_fn_core_point (__kayo_fn_param_key p))) else pure false); pure (!__k_nb_5)) else pure false); pure (if __k_keep_6 then Option.some __fold_el_1 else Option.none))))))) : Id (List KoreParam))
def __kayo_fn_world_named (k : String) : Bool :=
  (__kayo_fn_has ["io-world-results", "ffi-world-results", "log-string-not-total-results"] k)
def __kayo_fn_hook_stage (a : Ask) (t : Traits) (old : KoreEnd) : Outcome KoreEnd :=
  ((do let __k_lv_3 ← (do let __k_fl_0 ← (KayoLift.kLift (__kayo_fn_family_params (a).rs old)); kayoFilterMapGather (β := KoreParam) __k_fl_0 (fun __fold_el_1 => (let p := __fold_el_1; (pure (if (!(__kayo_fn_world_named (__kayo_fn_param_key p))) then Option.some __fold_el_1 else Option.none))))); (let params := __k_lv_3; (do let __k_lv_9 ← (do let __k_fl_4 ← (pure params); kayoFilterMapGather (β := (String × String)) __k_fl_4 (fun __fold_el_3 => (let p := __fold_el_3; (do let __k_item_8 ← (do let __k_t2_7 ← (KayoLift.kLift (__kayo_fn_default_text (__kayo_fn_param_key p))); pure ((__kayo_fn_param_key p), __k_t2_7)); pure (Option.some __k_item_8))))); (let family := __k_lv_9; (if (params == ([] : List KoreParam)) then (KayoBody.lift (__kayo_fn_signed_zeros a old)) else (if (__kayo_fn_loose_float_match a old) then (pure old) else (do let __k_lv_13 ← (do let __k_fl_10 ← (do let __k_arg_12 ← (KayoBody.lift (__kayo_fn_read_params a params)); KayoBody.lift (__kayo_fn_bearing a __k_arg_12)); let __k_fi_11 ← (pure ({ keys := ([] : List String), ids := ([] : List String), valued := ([] : List String), none := ([] : List String), blocks := false, unsure := false, free := false, «open» := false } : Named)); __k_fl_10.foldlM (fun acc p => (KayoBody.lift (__kayo_fn_read_point a acc p))) __k_fi_11); (let n := __k_lv_13; (do let __k_lv_14 ← (KayoBody.lift (__kayo_fn_over_end a KoreMode.Explicit family (a).start)); (let plain := __k_lv_14; (do let __k_lv_20 ← (do let __k_if_19 ← (if (n).«open» then pure true else (do let __k_sc_15 ← (KayoLift.kLift (__kayo_fn_naming_alone n)); if __k_sc_15 then (do let __k_nb_18 ← (do let __k_fl_16 ← (pure (n).keys); let __k_fi_17 ← (pure true); __k_fl_16.foldlM (fun acc k => (if acc then (if (__kayo_fn_literal_point k) then pure true else (pure (k == "float-zero-result-sign"))) else pure false)) __k_fi_17); pure (!__k_nb_18)) else pure false)); if __k_if_19 then (pure HELD) else (pure "unnamed")); (let mark := __k_lv_20; (do let __k_lv_24 ← (do let __k_fl_21 ← (pure (n).valued); kayoFilterMapGather (β := String) __k_fl_21 (fun __fold_el_5 => (let id := __fold_el_5; (pure (if (id != T290) then Option.some __fold_el_5 else Option.none))))); (let valued := __k_lv_24; (do let __k_lv_36 ← (do let __k_arg_35 ← (do let __k_l_29 ← (do let __k_b_28 ← (do let __k_fl_25 ← (pure (n).keys); kayoFilterMapGather (β := (String × String)) __k_fl_25 (fun __fold_el_7 => (let k := __fold_el_7; (pure (Option.some (k, mark)))))); pure (family ++ __k_b_28)); let __k_e_34 ← (do let __k_t1_33 ← (do let __k_if_32 ← (do let __k_fl_30 ← (pure (a).rs); let __k_fi_31 ← (pure false); __k_fl_30.foldlM (fun acc r => (if acc then pure true else (match r with | (KoreReading.Reading _ v) => (pure (__kayo_fn_leaves_unnamed v))))) __k_fi_31); if __k_if_32 then (pure "#spelled") else (pure AS_WRITTEN)); pure (__k_t1_33, "on")); pure (__k_l_29 ++ [__k_e_34])); KayoBody.lift (__kayo_fn_over_end a KoreMode.Explicit __k_arg_35 (a).start)); (let written := __k_lv_36; (do let __k_lv_42 ← (do let __k_arg_41 ← (do let __k_l_40 ← (do let __k_fl_37 ← (pure (n).keys); kayoFilterMapGather (β := (String × String)) __k_fl_37 (fun __fold_el_9 => (let k := __fold_el_9; (pure (Option.some (k, mark)))))); pure (__k_l_40 ++ [(AS_WRITTEN, "on")])); KayoBody.lift (__kayo_fn_over_end a KoreMode.Default __k_arg_41 (a).start)); (let fixed := __k_lv_42; (do let __k_if_47 ← (do let __k_sc_45 ← (do let __k_sc_44 ← (do let __k_sc_43 ← (if ((t).steps == (0 : Int)) then (pure ((a).base == (KoreEnd.Finals ([] : List KorePattern)))) else pure false); if __k_sc_43 then (pure (old == (KoreEnd.Unsupported "hook:SET.unit"))) else pure false); if __k_sc_44 then (pure (!(__kayo_fn_is_given (a).rs DECLARED))) else pure false); if __k_sc_45 then (do let __k_arg_46 ← (KayoBody.lift (__kayo_fn_over_end a KoreMode.Default [(DECLARED, "rest")] (a).start)); pure (__kayo_fn_has_end __k_arg_46)) else pure false); if __k_if_47 then (do let __k_ca_49 ← (do let __k_el_48 ← (KayoBody.lift (__kayo_fn_norm_pat (a).start)); pure [__k_el_48]); pure (KoreEnd.Finals __k_ca_49)) else (do let __k_if_52 ← (do let __k_sc_51 ← (do let __k_sc_50 ← (if (old == (KoreEnd.Unsupported "hook:KEQUAL.eq")) then pure true else (pure (old == (KoreEnd.Unsupported "hook:KEQUAL.ne")))); if __k_sc_50 then (pure ((n).keys != ([] : List String))) else pure false); if __k_sc_51 then (pure (fixed != (a).base)) else pure false); if __k_if_52 then (do let __k_ca_53 ← (KayoBody.lift (__kayo_fn_cite (n).ids (__kayo_fn_ids_of plain))); pure (KoreEnd.Open __k_ca_53)) else (do let __k_if_58 ← (do let __k_sc_56 ← (do let __k_sc_55 ← (do let __k_sc_54 ← (if ((n).keys == ([] : List String)) then (pure (decide ((t).steps > (0 : Int)))) else pure false); if __k_sc_54 then (pure (__kayo_fn_leaves_ticket plain)) else pure false); if __k_sc_55 then (pure (__kayo_fn_end_known (a).base)) else pure false); if __k_sc_56 then (do let __k_cmp_57 ← (KayoBody.lift (__kayo_fn_read_params a (__kayo_fn_unread_params (a).rs old))); pure (__k_cmp_57 == ([] : List KoreParam))) else pure false); if __k_if_58 then (pure (a).base) else (if ((n).keys == ([] : List String)) then (pure plain) else (do let __k_if_59 ← (if (__kayo_fn_length_free (n).keys) then (pure (!(__kayo_fn_leaves_ticket plain))) else pure false); if __k_if_59 then (do let __k_if_61 ← (do let __k_nb_60 ← (KayoBody.lift (__kayo_fn_names_apart a fixed)); pure (!__k_nb_60)); if __k_if_61 then (do let __k_if_65 ← (do let __k_sc_64 ← (do let __k_sc_63 ← (do let __k_sc_62 ← (if ((n).keys == ["bytes-pad-added-length"]) then (pure ((t).steps == (0 : Int))) else pure false); if __k_sc_62 then (pure (plain == (a).base)) else pure false); if __k_sc_63 then (pure (__kayo_fn_has_end plain)) else pure false); if __k_sc_64 then (KayoBody.lift (__kayo_fn_pad_past_word a t fixed)) else pure false); if __k_if_65 then (pure plain) else (do let __k_ca_66 ← (KayoBody.lift (__kayo_fn_cite (n).ids (__kayo_fn_ids_of plain))); pure (KoreEnd.Open __k_ca_66))) else (if ((t).steps == (0 : Int)) then (pure fixed) else (do let __k_ca_67 ← (KayoBody.lift (__kayo_fn_insert_sorted_uniq T03 (__kayo_fn_ids_of plain))); pure (KoreEnd.Open __k_ca_67)))) else (do let __k_if_73 ← (do let __k_sc_71 ← (do let __k_sc_70 ← (do let __k_sc_69 ← (do let __k_sc_68 ← (if (__kayo_fn_has_end fixed) then (pure (__kayo_fn_has_end (a).base)) else pure false); if __k_sc_68 then (pure (!(n).unsure)) else pure false); if __k_sc_69 then (KayoLift.kLift (__kayo_fn_naming_alone n)) else pure false); if __k_sc_70 then (KayoLift.kLift (__kayo_fn_lacks_value n)) else pure false); if __k_sc_71 then (do let __k_nb_72 ← (KayoBody.lift (__kayo_fn_parts_end a [(KoreReading.Reading BLOCKS "undefined-rhs-does-not-block")])); pure (!__k_nb_72)) else pure false); if __k_if_73 then (pure fixed) else (do let __k_if_75 ← (do let __k_sc_74 ← (if ((t).steps == (0 : Int)) then (pure (__kayo_fn_has_end fixed)) else pure false); if __k_sc_74 then (pure (!(__kayo_fn_leaves_ticket plain))) else pure false); if __k_if_75 then (match plain with | (KoreEnd.Open ids) => (pure (KoreEnd.Open ids)) | _ => (pure fixed)) else (do let __k_if_86 ← (do let __k_sc_82 ← (do let __k_sc_81 ← (do let __k_sc_80 ← (do let __k_sc_79 ← (do let __k_sc_78 ← (do let __k_sc_76 ← (if (__kayo_fn_has_end fixed) then (pure (!(__kayo_fn_leaves_ticket plain))) else pure false); if __k_sc_76 then (do let __k_nb_77 ← (if (n).unsure then (pure (__kayo_fn_leaves_ticket old)) else pure false); pure (!__k_nb_77)) else pure false); if __k_sc_78 then (KayoLift.kLift (__kayo_fn_naming_alone n)) else pure false); if __k_sc_79 then (pure (!(__kayo_fn_no_model (a).base))) else pure false); if __k_sc_80 then (pure (__kayo_fn_blocks_only written plain)) else pure false); if __k_sc_81 then (pure (!(__kayo_fn_has valued T13))) else pure false); if __k_sc_82 then (do let __k_nb_85 ← (do let __k_sc_83 ← (KayoBody.lift (__kayo_fn_has_hook_call a (a).base)); if __k_sc_83 then (do let __k_nb_84 ← (KayoBody.lift (__kayo_fn_same_heads (a).base fixed)); pure (!__k_nb_84)) else pure false); pure (!__k_nb_85)) else pure false); if __k_if_86 then (pure written) else (if (n).unsure then (pure old) else (if ((n).none != ([] : List String)) then (match plain with | (KoreEnd.Unsupported _) => (pure old) | _ => (do let __k_ca_97 ← (do let __k_arg_96 ← (do let __k_arg_95 ← (do let __k_arg_87 ← (KayoBody.lift (__kayo_fn_spelled_ids a t n)); let __k_arg_94 ← (do let __k_arg_93 ← (do let __k_if_92 ← (do let __k_sc_89 ← (do let __k_sc_88 ← (if (n).blocks then (pure (decide ((t).steps > (0 : Int)))) else pure false); if __k_sc_88 then (pure (!(__kayo_fn_is_given (a).rs BLOCKS))) else pure false); if __k_sc_89 then (if (__kayo_fn_has (n).keys "mint-literal-out-of-range") then pure true else (do let __k_fl_90 ← (pure (t).loose_hook); let __k_fi_91 ← (pure false); __k_fl_90.foldlM (fun acc f => (if acc then pure true else (pure (!(KayoSet.contains (t).valued f))))) __k_fi_91)) else pure false); if __k_if_92 then (pure [T03]) else (pure ([] : List String))); KayoBody.lift (__kayo_fn_cite __k_arg_93 (__kayo_fn_ids_of plain))); KayoBody.lift (__kayo_fn_cite __k_arg_87 __k_arg_94)); KayoBody.lift (__kayo_fn_cite valued __k_arg_95)); KayoBody.lift (__kayo_fn_cite (n).none __k_arg_96)); pure (KoreEnd.Open __k_ca_97))) else (do let __k_if_103 ← (do let __k_sc_102 ← (do let __k_sc_100 ← (if (!(t).zeros) then (do let __k_fl_98 ← (pure (n).keys); let __k_fi_99 ← (pure true); __k_fl_98.foldlM (fun acc k => (if acc then (pure (k == ZERO)) else pure false)) __k_fi_99) else pure false); if __k_sc_100 then (do let __k_cmp_101 ← (KayoBody.lift (__kayo_fn_spelled_ids a t n)); pure (__k_cmp_101 != ([] : List String))) else pure false); if __k_sc_102 then (pure (!(__kayo_fn_leaves_ticket plain))) else pure false); if __k_if_103 then (do let __k_ca_104 ← (KayoBody.lift (__kayo_fn_insert_sorted_uniq T290 (__kayo_fn_ids_of plain))); pure (KoreEnd.Open __k_ca_104)) else (do let __k_if_114 ← (do let __k_sc_108 ← (do let __k_sc_107 ← (do let __k_sc_106 ← (do let __k_sc_105 ← (if (n).free then (pure (n).«open») else pure false); if __k_sc_105 then (pure (!(__kayo_fn_has (n).keys "mint-kore-width"))) else pure false); if __k_sc_106 then (pure (!(__kayo_fn_has (n).keys "mint-literal-out-of-range"))) else pure false); if __k_sc_107 then (pure (!(__kayo_fn_rangemap_ticket old))) else pure false); if __k_sc_108 then (do let __k_sc_112 ← (do let __k_sc_109 ← (if (written == (KoreEnd.Unsupported UNDECIDED_MATCH)) then pure true else (pure (written == (KoreEnd.Unsupported FLOAT_MATCH)))); if __k_sc_109 then pure true else (do let __k_sc_110 ← (if (__kayo_fn_has_end written) then (KayoBody.lift (__kayo_fn_has_hook_call a (a).base)) else pure false); if __k_sc_110 then (do let __k_nb_111 ← (KayoBody.lift (__kayo_fn_same_heads (a).base written)); pure (!__k_nb_111)) else pure false)); if __k_sc_112 then pure true else (if (__kayo_fn_has (n).keys "float-isinfinite-at-infinity-tokens") then (do let __k_nb_113 ← (KayoBody.lift (__kayo_fn_same_heads (a).base written)); pure (!__k_nb_113)) else pure false)) else pure false); if __k_if_114 then (do let __k_ca_119 ← (do let __k_arg_115 ← (if (__kayo_fn_has (n).keys "float-isinfinite-at-infinity-tokens") then (KayoBody.lift (__kayo_fn_spelled_ids a t n)) else (pure ([] : List String))); let __k_arg_118 ← (do let __k_arg_116 ← (KayoBody.lift (__kayo_fn_free_open_ids n)); let __k_arg_117 ← (KayoBody.lift (__kayo_fn_cite valued (__kayo_fn_ids_of plain))); KayoBody.lift (__kayo_fn_cite __k_arg_116 __k_arg_117)); KayoBody.lift (__kayo_fn_cite __k_arg_115 __k_arg_118)); pure (KoreEnd.Open __k_ca_119)) else (do let __k_if_126 ← (do let __k_sc_123 ← (do let __k_sc_121 ← (do let __k_sc_120 ← (if (n).free then (pure (!(__kayo_fn_has (n).keys "mint-kore-width"))) else pure false); if __k_sc_120 then (pure (!(__kayo_fn_has (n).keys "mint-literal-out-of-range"))) else pure false); if __k_sc_121 then (do let __k_sc_122 ← (KayoLift.kLift (__kayo_fn_naming_alone n)); if __k_sc_122 then pure true else (pure (!(__kayo_fn_rangemap_ticket old)))) else pure false); if __k_sc_123 then pure true else (do let __k_sc_125 ← (do let __k_sc_124 ← (if (!(__kayo_fn_rangemap_ticket old)) then (pure (valued == ([] : List String))) else pure false); if __k_sc_124 then (pure (__kayo_fn_end_known written)) else pure false); if __k_sc_125 then (pure (written != plain)) else pure false)); if __k_if_126 then (match written with | (KoreEnd.Open ids) => (do let __k_ca_135 ← (do let __k_if_127 ← (if (valued == ([] : List String)) then pure true else (pure (!(__kayo_fn_has ids T03)))); if __k_if_127 then (pure ids) else (do let __k_if_130 ← (do let __k_sc_129 ← (do let __k_nb_128 ← (KayoLift.kLift (__kayo_fn_naming_alone n)); pure (!__k_nb_128)); if __k_sc_129 then (pure (__kayo_fn_has (n).keys "floatformat-input-precision")) else pure false); if __k_if_130 then (do let __k_arg_132 ← (do let __k_arg_131 ← (KayoBody.lift (__kayo_fn_spelled_ids a t n)); KayoBody.lift (__kayo_fn_cite __k_arg_131 (__kayo_fn_ids_of plain))); KayoBody.lift (__kayo_fn_cite valued __k_arg_132)) else (do let __k_arg_134 ← (do let __k_arg_133 ← (KayoBody.lift (__kayo_fn_spelled_ids a t n)); KayoBody.lift (__kayo_fn_cite __k_arg_133 ids)); KayoBody.lift (__kayo_fn_cite valued __k_arg_134)))); pure (KoreEnd.Open __k_ca_135)) | (KoreEnd.Finals ps) => (pure (KoreEnd.Finals ps)) | (KoreEnd.Unsupported "hook:KEQUAL.eq") => (if (__kayo_fn_has_end plain) then (pure plain) else (pure old)) | (KoreEnd.Unsupported "residual-dropped") => (if (__kayo_fn_is_given (a).rs BLOCKS) then (do let __k_lv_140 ← (do let __k_fl_136 ← (pure (a).rs); kayoFilterMapGather (β := KoreReading) __k_fl_136 (fun __fold_el_11 => (let r := __fold_el_11; (do let __k_keep_139 ← (match r with | (KoreReading.Reading k _) => (pure (k != BLOCKS))); pure (if __k_keep_139 then Option.some __fold_el_11 else Option.none))))); (let without_blocks := __k_lv_140; (do let __k_scrut_141 ← (KayoBody.lift (__kayo_fn_over_end ({ a with rs := without_blocks } : Ask) KoreMode.Explicit family (a).start)); (match __k_scrut_141 with | (KoreEnd.Open ids) => (do let __k_scrut_145 ← (do let __k_fl_142 ← (pure ids); kayoFilterMapGather (β := String) __k_fl_142 (fun __fold_el_13 => (let id := __fold_el_13; (pure (if (id != T03) then Option.some __fold_el_13 else Option.none))))); (match __k_scrut_145 with | [] => (pure old) | more => (pure (KoreEnd.Open more)))) | _ => (pure old))))) else (pure old)) | _ => (pure old)) else (match plain with | (KoreEnd.Unsupported _) => (pure old) | _ => (do let __k_scrut_151 ← (do let __k_arg_147 ← (do let __k_if_146 ← (if (n).blocks then (pure (decide ((t).steps > (0 : Int)))) else pure false); if __k_if_146 then (pure [T03]) else (pure ([] : List String))); let __k_arg_150 ← (do let __k_arg_149 ← (do let __k_arg_148 ← (KayoBody.lift (__kayo_fn_spelled_ids a t n)); KayoBody.lift (__kayo_fn_cite __k_arg_148 (__kayo_fn_ids_of plain))); KayoBody.lift (__kayo_fn_cite valued __k_arg_149)); KayoBody.lift (__kayo_fn_cite __k_arg_147 __k_arg_150)); (match __k_scrut_151 with | [] => (pure plain) | ids => (pure (KoreEnd.Open ids)))))))))))))))))))))))))))))))))))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
def __kayo_fn_token_written_m5probe (a : Ask) (key : String) : Outcome Bool :=
  ((do let __k_sc_0 ← (if (key != "float-infinity-token-order") then pure true else (KayoBody.lift (__kayo_fn_writes_infinity (a).start))); if __k_sc_0 then pure true else (do let __k_fl_1 ← (KayoLift.kLift (__kayo_fn_scope_sentences (a).nmods (a).root)); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.Axiom _ p _) => (KayoBody.lift (__kayo_fn_writes_infinity p)) | _ => (pure false)))) __k_fi_2)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_literal_stage (a : Ask) (old : KoreEnd) : Outcome KoreEnd :=
  ((do let __k_lv_3 ← (do let __k_fl_0 ← (KayoLift.kLift (__kayo_fn_family_params (a).rs old)); kayoFilterMapGather (β := KoreParam) __k_fl_0 (fun __fold_el_1 => (let p := __fold_el_1; (pure (if (!(__kayo_fn_world_named (__kayo_fn_param_key p))) then Option.some __fold_el_1 else Option.none))))); (let params := __k_lv_3; (do let __k_lv_8 ← (do let __k_fl_4 ← (KayoBody.lift (__kayo_fn_read_params a params)); kayoFilterMapGather (β := KoreParam) __k_fl_4 (fun __fold_el_3 => (let p := __fold_el_3; (do let __k_keep_7 ← (KayoBody.lift (__kayo_fn_token_written_m5probe a (__kayo_fn_param_key p))); pure (if __k_keep_7 then Option.some __fold_el_3 else Option.none))))); (let read := __k_lv_8; (do let __k_lv_16 ← (do let __k_fl_9 ← (pure read); let __k_fi_10 ← (pure (Option.some ([] : List String))); __k_fl_9.foldlM (fun acc p => (do let __k_fl_11 ← (KayoLift.kLift (__kayo_fn_others (__kayo_fn_param_key p))); let __k_fi_12 ← (pure acc); __k_fl_11.foldlM (fun seen v => (match seen with | Option.none => (pure Option.none) | (Option.some ids) => (do let __k_lv_13 ← (KayoBody.lift (__kayo_fn_over_end a KoreMode.Default [((__kayo_fn_param_key p), v)] (a).start)); (let e := __k_lv_13; (if (e == (a).base) then (pure seen) else (do let __k_if_14 ← (if (__kayo_fn_end_known e) then pure true else (pure (__kayo_fn_leaves_unnamed v))); if __k_if_14 then (do let __k_arg_15 ← (KayoBody.lift (__kayo_fn_insert_sorted_uniq (__kayo_fn_param_entry p) ids)); pure (Option.some __k_arg_15)) else (pure Option.none))))))) __k_fi_12)) __k_fi_10); (let moved := __k_lv_16; (do let __k_lv_23 ← (do let __k_arg_22 ← (do let __k_fl_17 ← (pure params); kayoFilterMapGather (β := (String × String)) __k_fl_17 (fun __fold_el_5 => (let p := __fold_el_5; (do let __k_item_21 ← (do let __k_t2_20 ← (KayoLift.kLift (__kayo_fn_default_text (__kayo_fn_param_key p))); pure ((__kayo_fn_param_key p), __k_t2_20)); pure (Option.some __k_item_21))))); KayoBody.lift (__kayo_fn_over_end a KoreMode.Explicit __k_arg_22 (a).start)); (let plain := __k_lv_23; (match moved with | Option.none => (pure old) | (Option.some ids) => (do let __k_if_27 ← (if (__kayo_fn_leaves_ticket plain) then pure true else (do let __k_nb_26 ← (do let __k_fl_24 ← (pure read); let __k_fi_25 ← (pure true); __k_fl_24.foldlM (fun acc p => (if acc then (if (__kayo_fn_literal_point (__kayo_fn_param_key p)) then pure true else (pure ((__kayo_fn_param_key p) == "float-literal-above-range"))) else pure false)) __k_fi_25); pure (!__k_nb_26))); if __k_if_27 then (pure old) else (do let __k_scrut_28 ← (KayoBody.lift (__kayo_fn_cite ids (__kayo_fn_ids_of plain))); (match __k_scrut_28 with | [] => (do let __k_if_29 ← (if (__kayo_fn_has_end plain) then (pure (__kayo_fn_has_end (a).base)) else pure false); if __k_if_29 then (pure (a).base) else (pure plain)) | all => (pure (KoreEnd.Open all)))))))))))))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
def __kayo_fn_unmet_keys (rs : (List KoreReading)) (held : (List String)) (e : KoreEnd) : KayoRes (List String) :=
  (do let __k_lv_1 ← (match e with | (KoreEnd.Unsupported "overload-points") => (pure ["overload-covered-arguments", "overload-uncovered-arguments"]) | (KoreEnd.Unsupported t) => (let __k_scrut_0 := (kayoStrStripPrefix t "reading:"); (match __k_scrut_0 with | (Option.some k) => (pure [k]) | Option.none => (pure ([] : List String)))) | _ => (pure ([] : List String))); (let named := __k_lv_1; (do let __k_fl_2 ← (pure named); kayoFilterMapGather (β := String) __k_fl_2 (fun __fold_el_1 => (let k := __fold_el_1; (do let __k_keep_7 ← (do let __k_sc_5 ← (if (!(__kayo_fn_is_given rs k)) then (pure (!(__kayo_fn_has held k))) else pure false); if __k_sc_5 then (do let __k_cmp_6 ← (KayoLift.kLift (__kayo_fn_default_text k)); pure (__k_cmp_6 != "")) else pure false); pure (if __k_keep_7 then Option.some __fold_el_1 else Option.none)))))))
@[expose] section
inductive kayo_met_m5probeIn where
  | call_met_m5probe (a : Ask) (held : (List String)) (e : KoreEnd)
inductive kayo_met_m5probeOut where
  | ret_met_m5probe : ((List String) × KoreEnd) → kayo_met_m5probeOut
abbrev __kayo_req_met_m5probe {ε : Type} (a : Ask) (held : (List String)) (e : KoreEnd) : KayoBody kayo_met_m5probeIn kayo_met_m5probeOut ε ((List String) × KoreEnd) :=
  KayoBody.bind (KayoBody.request (.call_met_m5probe a held e)) fun
    | .ret_met_m5probe v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_met_m5probe (a : Ask) (held : (List String)) (e : KoreEnd) : KayoBody kayo_met_m5probeIn kayo_met_m5probeOut Empty ((List String) × KoreEnd) :=
  (do let __k_scrut_0 ← (KayoLift.kLift (__kayo_fn_unmet_keys (a).rs held e)); (match __k_scrut_0 with | [] => (pure (held, e)) | more => (let all := (held ++ more); (do let __k_arg_8 ← (do let __k_arg_7 ← (do let __k_fl_2 ← (pure all); kayoFilterMapGather (β := (String × String)) __k_fl_2 (fun __fold_el_1 => (let k := __fold_el_1; (do let __k_item_6 ← (do let __k_t2_5 ← (KayoLift.kLift (__kayo_fn_default_text k)); pure (k, __k_t2_5)); pure (Option.some __k_item_6))))); KayoBody.lift (__kayo_fn_over_end a KoreMode.Explicit __k_arg_7 (a).start)); (__kayo_req_met_m5probe a all __k_arg_8)))))
def kayo_met_m5probe_body : kayo_met_m5probeIn → KayoBody kayo_met_m5probeIn kayo_met_m5probeOut Empty kayo_met_m5probeOut
  | .call_met_m5probe a held e => do let v ← __kayo_body_met_m5probe a held e; pure (.ret_met_m5probe v)
def kayo_met_m5probe_step (r : kayo_met_m5probeIn → Outcome kayo_met_m5probeOut) (s : kayo_met_m5probeIn) := (kayo_met_m5probe_body s).run r
theorem kayo_met_m5probe_fuel_mono : FuelMono (runFuel kayo_met_m5probe_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_met_m5probe_body)
def __kayo_fn_met_m5probe_fuel (fuel : Nat) (a : Ask) (held : (List String)) (e : KoreEnd) : Outcome ((List String) × KoreEnd) := do
  match ← runFuel kayo_met_m5probe_step fuel (.call_met_m5probe a held e) with
  | .ret_met_m5probe v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_met_m5probe := @__kayo_fn_met_m5probe_fuel
def __kayo_fn_met_m5probe (a : Ask) (held : (List String)) (e : KoreEnd) : Outcome ((List String) × KoreEnd) := __kayo_fn_met_m5probe_fuel defaultFuel a held e
end
def __kayo_fn_met_points (a : Ask) (held : (List String)) (points : (List Point)) : KayoRes (List Point) :=
  (do let __k_lv_4 ← (do let __k_fl_0 ← (pure points); kayoFilterMapGather (β := String) __k_fl_0 (fun __fold_el_1 => (let p := __fold_el_1; (do let __k_item_3 ← (match p with | (Point.Point k _ _ _) => (pure k)); pure (Option.some __k_item_3))))); (let known := __k_lv_4; (do let __k_b_12 ← (do let __k_fl_5 ← (pure held); kayoFilterMapGather (β := Point) __k_fl_5 (fun __fold_el_3 => (let k := __fold_el_3; (do let __k_if_8 ← (if (__kayo_fn_has known k) then pure true else (pure (__kayo_fn_world_named k))); if __k_if_8 then (pure Option.none) else (do let __k_scrut_9 ← (if (kayoStrStartsWith k "overload-") then (pure Option.none) else (pure (__kayo_fn_find_param k))); (match __k_scrut_9 with | (Option.some p) => (do let __k_arg_11 ← (do let __k_ca_10 ← (KayoLift.kLift (__kayo_fn_others k)); pure (Point.Point k (__kayo_fn_param_entry p) __k_ca_10 true)); pure (Option.some __k_arg_11)) | Option.none => (pure Option.none))))))); pure (points ++ __k_b_12))))
@[expose] section
inductive kayo_occurrencesIn where
  | call_occurrences (p : KorePattern) (f : String)
inductive kayo_occurrencesOut where
  | ret_occurrences : Int → kayo_occurrencesOut
abbrev __kayo_req_occurrences {ε : Type} (p : KorePattern) (f : String) : KayoBody kayo_occurrencesIn kayo_occurrencesOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_occurrences p f)) fun
    | .ret_occurrences v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_occurrences (p : KorePattern) (f : String) : KayoBody kayo_occurrencesIn kayo_occurrencesOut Empty Int :=
  (do let __k_fl_0 ← (pure (__kayo_fn_children p)); let __k_fi_1 ← (match p with | (KorePattern.App (KoreApp.App g _ _)) => (if (f == g) then (pure (1 : Int)) else (pure (0 : Int))) | _ => (pure (0 : Int))); __k_fl_0.foldlM (fun acc x => (do let __k_b_2 ← ((__kayo_req_occurrences x f)); KayoLift.kLift (KayoInt.kAdd acc __k_b_2))) __k_fi_1)
def kayo_occurrences_body : kayo_occurrencesIn → KayoBody kayo_occurrencesIn kayo_occurrencesOut Empty kayo_occurrencesOut
  | .call_occurrences p f => do let v ← __kayo_body_occurrences p f; pure (.ret_occurrences v)
def kayo_occurrences_step (r : kayo_occurrencesIn → Outcome kayo_occurrencesOut) (s : kayo_occurrencesIn) := (kayo_occurrences_body s).run r
theorem kayo_occurrences_fuel_mono : FuelMono (runFuel kayo_occurrences_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_occurrences_body)
def __kayo_fn_occurrences_fuel (fuel : Nat) (p : KorePattern) (f : String) : Outcome Int := do
  match ← runFuel kayo_occurrences_step fuel (.call_occurrences p f) with
  | .ret_occurrences v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_occurrences := @__kayo_fn_occurrences_fuel
def __kayo_fn_occurrences (p : KorePattern) (f : String) : Outcome Int := __kayo_fn_occurrences_fuel defaultFuel p f
end
def __kayo_fn_starts_at (start : KorePattern) (l : KoreApp) : Bool :=
  (match start with | (KorePattern.App a) => ((__kayo_fn_app_name a) == (__kayo_fn_app_name l)) | _ => false)
def __kayo_fn_repeats_uncounted (ss : (List KoreSentence)) (t : Traits) (start : KorePattern) : Outcome Bool :=
  ((do let __k_lv_2 ← (match start with | (KorePattern.App (KoreApp.App r _ _)) => (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.SymbolDecl (KoreHead.Head f _) _ _ attrs) => (if (f == r) then (pure (__kayo_fn_has_attr attrs "function")) else pure false) | _ => (pure false)))) __k_fi_1) | _ => (pure false)); (let calls := __k_lv_2; (do let __k_sc_8 ← (if calls then (do let __k_fl_3 ← (pure ss); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.SymbolDecl (KoreHead.Head f _) _ _ attrs) => (do let __k_sc_6 ← (do let __k_sc_5 ← (if (__kayo_fn_has_attr attrs "constructor") then (pure (!(__kayo_fn_has_attr attrs "function"))) else pure false); if __k_sc_5 then (pure (!(KayoSet.contains (t).valued f))) else pure false); if __k_sc_6 then (do let __k_cmp_7 ← (KayoBody.lift (__kayo_fn_occurrences start f)); pure (decide (__k_cmp_7 > (1 : Int)))) else pure false) | _ => (pure false)))) __k_fi_4) else pure false); if __k_sc_8 then (do let __k_fl_9 ← (pure ss); let __k_fi_10 ← (pure false); __k_fl_9.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.Axiom _ (KorePattern.Implies _ _ (KorePattern.Equals _ _ (KorePattern.App l) _)) _) => (if (__kayo_fn_starts_at start l) then (KayoBody.lift (__kayo_fn_has_vars (KorePattern.App l))) else pure false) | (KoreSentence.Axiom _ (KorePattern.Equals _ _ (KorePattern.App l) _) _) => (if (__kayo_fn_starts_at start l) then (KayoBody.lift (__kayo_fn_has_vars (KorePattern.App l))) else pure false) | _ => (pure false)))) __k_fi_10) else pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_joint_block (a : Ask) (t : Traits) (seen : Seen) : Outcome Seen :=
  ((let bare := (KoreReading.Reading "functional-attribute-meaning" "stated-laws-only"); (let passes := (KoreReading.Reading BLOCKS "undefined-rhs-does-not-block"); (do let __k_if_7 ← (do let __k_sc_6 ← (do let __k_sc_5 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (if (!(t).lone_functional) then pure true else (pure ((a).base != (KoreEnd.Finals ([] : List KorePattern))))); if __k_sc_2 then pure true else (pure ((seen).parts != ([] : List String)))); if __k_sc_3 then pure true else (pure ((seen).«open» != ([] : List String)))); if __k_sc_4 then pure true else (pure (__kayo_fn_is_given (a).rs "functional-attribute-meaning"))); if __k_sc_5 then pure true else (pure (__kayo_fn_is_given (a).rs "constructor-term-value-count"))); if __k_sc_6 then pure true else (pure (__kayo_fn_is_given (a).rs BLOCKS))); if __k_if_7 then (pure seen) else (do let __k_if_10 ← (do let __k_sc_8 ← (KayoBody.lift (__kayo_fn_parts_end a [bare, passes])); if __k_sc_8 then (do let __k_nb_9 ← (KayoBody.lift (__kayo_fn_parts_end a [passes])); pure (!__k_nb_9)) else pure false); if __k_if_10 then (pure ({ seen with parts := [T03, T397, T400] } : Seen)) else (pure seen))))) : KayoBody Unit Unit Empty Seen).run (fun _ => .timeout)
def __kayo_fn_same_ends_m5probe (xs : (List KorePattern)) (ys : (List KorePattern)) : Bool :=
  Id.run ((if ((UInt64.ofNat (xs).length) == (UInt64.ofNat (ys).length)) then (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc x => (if acc then (do let __k_fl_2 ← (pure ys); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun b y => (if b then pure true else (pure (x == y)))) __k_fi_3) else pure false)) __k_fi_1) else pure false) : Id Bool)
def __kayo_fn_only_names (a : Ask) (r : KoreReading) (e : KoreEnd) : Outcome Bool :=
  ((let __k_scrut_0 := ((a).base, e); (match __k_scrut_0 with | ((KoreEnd.Finals []), _) => (pure false) | (_, (KoreEnd.Finals [])) => (pure false) | ((KoreEnd.Finals xs), (KoreEnd.Finals ys)) => (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_ends_from a ([] : List KoreReading) ys)); (match __k_scrut_1 with | (Option.some zs) => (if (__kayo_fn_same_ends_m5probe zs xs) then pure true else (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_ends_from a [r] xs)); (match __k_scrut_2 with | (Option.some ws) => (pure (__kayo_fn_same_ends_m5probe ws ys)) | Option.none => (pure false)))) | Option.none => (do let __k_scrut_3 ← (KayoBody.lift (__kayo_fn_ends_from a [r] xs)); (match __k_scrut_3 with | (Option.some ws) => (pure (__kayo_fn_same_ends_m5probe ws ys)) | Option.none => (pure false))))) | _ => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_stated_apart_m5probe (ss : (List KoreSentence)) : (KayoSet String) :=
  Id.run ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.Axiom _ (KorePattern.Not _ (KorePattern.And _ ((KorePattern.App (KoreApp.App f _ _)) :: [(KorePattern.App (KoreApp.App g _ _))]))) _) => (pure (KayoSet.insert (KayoSet.insert acc (KayoConcat.kConcat (KayoConcat.kConcat f " ") g)) (KayoConcat.kConcat (KayoConcat.kConcat g " ") f))) | _ => (pure acc))) __k_fi_1) : Id (KayoSet String))
def __kayo_fn_try_value (a : Ask) (seen : Seen) (id : String) (hooked : Bool) (r : KoreReading) (steps : Int) : Outcome Seen :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_probe_with a [r])); (match __k_scrut_0 with | (Probe.Refused ) => (do let __k_sf_1 ← (KayoBody.lift (__kayo_fn_insert_sorted_uniq id (seen).parts)); pure ({ seen with parts := __k_sf_1 } : Seen)) | (Probe.Unknown ) => (do let __k_if_5 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (if (id == T396) then pure true else (pure (id == T493))); if __k_sc_2 then (pure (__kayo_fn_has_end (a).base)) else pure false); if __k_sc_3 then (do let __k_cmp_4 ← (KayoBody.lift (__kayo_fn_end_at (a).nmods (a).root KoreMode.Default ((a).rs ++ [r]) (a).start)); pure (__k_cmp_4 == (KoreEnd.Unsupported UNDECIDED_MATCH))) else pure false); if __k_if_5 then (do let __k_sf_6 ← (KayoBody.lift (__kayo_fn_insert_sorted_uniq id (seen).parts)); pure ({ seen with parts := __k_sf_6 } : Seen)) else (do let __k_sf_7 ← (KayoBody.lift (__kayo_fn_insert_sorted_uniq id (seen).«open»)); pure ({ seen with «open» := __k_sf_7 } : Seen))) | (Probe.Settled e) => (do let __k_if_11 ← (if (!(__kayo_fn_differs (a).base e)) then pure true else (if (id == T396) then (do let __k_nb_10 ← (do let __k_arg_9 ← (do let __k_arg_8 ← (KayoLift.kLift (__kayo_fn_scope_sentences (a).nmods (a).root)); pure (__kayo_fn_stated_apart_m5probe __k_arg_8)); KayoBody.lift (__kayo_fn_adds_end __k_arg_9 (a).base e)); pure (!__k_nb_10)) else pure false)); if __k_if_11 then (pure seen) else (do let __k_lv_14 ← (do let __k_if_12 ← (if hooked then (KayoBody.lift (__kayo_fn_only_names a r e)) else pure false); if __k_if_12 then (pure seen) else (do let __k_sf_13 ← (KayoBody.lift (__kayo_fn_insert_sorted_uniq id (seen).parts)); pure ({ seen with parts := __k_sf_13 } : Seen))); (let out := __k_lv_14; (do let __k_if_17 ← (do let __k_sc_16 ← (do let __k_sc_15 ← (if (decide (steps >= (2 : Int))) then pure true else (if (decide (steps >= (1 : Int))) then (pure (__kayo_fn_blocked_by_choice e)) else pure false)); if __k_sc_15 then (pure (id != T03)) else pure false); if __k_sc_16 then (KayoBody.lift (__kayo_fn_blocks_differ a r e)) else pure false); if __k_if_17 then (do let __k_sf_18 ← (KayoBody.lift (__kayo_fn_insert_sorted_uniq T03 (out).parts)); pure ({ out with parts := __k_sf_18 } : Seen)) else (pure out))))))) : KayoBody Unit Unit Empty Seen).run (fun _ => .timeout)
def __kayo_fn_sweep_each (a : Ask) (t : Traits) (points : (List Point)) : Outcome Seen :=
  ((do let __k_fl_0 ← (pure points); let __k_fi_1 ← (pure ({ parts := ([] : List String), «open» := ([] : List String) } : Seen)); __k_fl_0.foldlM (fun acc p => (match p with | (Point.Point k id vs hooked) => (do let __k_fl_2 ← (pure vs); let __k_fi_3 ← (pure acc); __k_fl_2.foldlM (fun s v => (if (__kayo_fn_has (s).parts id) then (pure s) else (KayoBody.lift (__kayo_fn_try_value a s id hooked (KoreReading.Reading k v) (t).steps)))) __k_fi_3))) __k_fi_1) : KayoBody Unit Unit Empty Seen).run (fun _ => .timeout)
def __kayo_fn_sweep (a : Ask) (t : Traits) (points : (List Point)) : Outcome Seen :=
  ((do let __k_arg_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_sweep_each a t points)); KayoBody.lift (__kayo_fn_count_points a __k_arg_0)); KayoBody.lift (__kayo_fn_joint_block a t __k_arg_1)) : KayoBody Unit Unit Empty Seen).run (fun _ => .timeout)
def __kayo_fn_needs_literal (e : KoreEnd) : Outcome Bool :=
  ((match e with | (KoreEnd.Finals ps) => (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc p => (if acc then pure true else (KayoBody.lift (__kayo_fn_doubts_literal p)))) __k_fi_1) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_plain_end (a : Ask) (over : (List (String × String))) : Outcome KoreEnd :=
  ((do let __k_scrut_0 ← (KayoLift.kLift (__kayo_fn_resolve_readings KoreMode.Default (a).rs)); (match __k_scrut_0 with | (Except.error ticket) => (pure (KoreEnd.Unsupported ticket)) | (Except.ok rs) => (do let __k_arg_8 ← (do let __k_arg_7 ← (do let __k_fl_1 ← (pure over); let __k_fi_2 ← (pure rs); __k_fl_1.foldlM (fun __fold_acc __fold_elem => (let m := __fold_acc; (do let __k_lv_4 ← (pure __fold_elem); (let __k_p1_5 := (__k_lv_4).1; let __k_p2_6 := (__k_lv_4).2; (let k := __k_p1_5; (let v := __k_p2_6; (pure (KayoMap.insert m k v)))))))) __k_fi_2); KayoLift.kLift (__kayo_fn_marked_unnamed __k_arg_7)); KayoBody.lift (__kayo_fn_end_under (a).nmods (a).root KoreMode.Default __k_arg_8 (a).start)))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
@[expose] section
inductive kayo_plain_readsIn where
  | call_plain_reads (a : Ask) (ps : (List KoreParam))
inductive kayo_plain_readsOut where
  | ret_plain_reads : Bool → kayo_plain_readsOut
abbrev __kayo_req_plain_reads {ε : Type} (a : Ask) (ps : (List KoreParam)) : KayoBody kayo_plain_readsIn kayo_plain_readsOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_plain_reads a ps)) fun
    | .ret_plain_reads v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_plain_reads (a : Ask) (ps : (List KoreParam)) : KayoBody kayo_plain_readsIn kayo_plain_readsOut Empty Bool :=
  (let n := (Int.ofNat (UInt64.ofNat (ps).length).toNat); (if (decide (n > (0 : Int))) then (do let __k_cmp_6 ← (do let __k_arg_5 ← (do let __k_arg_4 ← (do let __k_fl_1 ← (pure ps); kayoFilterMapGather (β := (String × String)) __k_fl_1 (fun __fold_el_1 => (let p := __fold_el_1; (pure (Option.some ((__kayo_fn_param_key p), "#probe")))))); KayoBody.lift (__kayo_fn_plain_end a __k_arg_4)); KayoBody.lift (__kayo_fn_base_spelling (a).base __k_arg_5)); pure (__k_cmp_6 != (a).base)) else pure false))
def kayo_plain_reads_body : kayo_plain_readsIn → KayoBody kayo_plain_readsIn kayo_plain_readsOut Empty kayo_plain_readsOut
  | .call_plain_reads a ps => do let v ← __kayo_body_plain_reads a ps; pure (.ret_plain_reads v)
def kayo_plain_reads_step (r : kayo_plain_readsIn → Outcome kayo_plain_readsOut) (s : kayo_plain_readsIn) := (kayo_plain_reads_body s).run r
theorem kayo_plain_reads_fuel_mono : FuelMono (runFuel kayo_plain_reads_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_plain_reads_body)
def __kayo_fn_plain_reads_fuel (fuel : Nat) (a : Ask) (ps : (List KoreParam)) : Outcome Bool := do
  match ← runFuel kayo_plain_reads_step fuel (.call_plain_reads a ps) with
  | .ret_plain_reads v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_plain_reads := @__kayo_fn_plain_reads_fuel
def __kayo_fn_plain_reads (a : Ask) (ps : (List KoreParam)) : Outcome Bool := __kayo_fn_plain_reads_fuel defaultFuel a ps
end
def __kayo_fn_unnamed_point (a : Ask) (seen : Seen) (id : String) (key : String) (v : String) : Outcome Seen :=
  ((if (key == DOMAIN) then (KayoBody.lift (__kayo_fn_try_value a seen id false (KoreReading.Reading key v) (0 : Int))) else (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_plain_end a [(key, v)])); (match __k_scrut_0 with | (KoreEnd.Unsupported _) => (do let __k_sf_1 ← (KayoBody.lift (__kayo_fn_insert_sorted_uniq id (seen).«open»)); pure ({ seen with «open» := __k_sf_1 } : Seen)) | e => (do let __k_if_5 ← (if (!(__kayo_fn_differs (a).base e)) then pure true else (if (id == T396) then (do let __k_nb_4 ← (do let __k_arg_3 ← (do let __k_arg_2 ← (KayoLift.kLift (__kayo_fn_scope_sentences (a).nmods (a).root)); pure (__kayo_fn_stated_apart_m5probe __k_arg_2)); KayoBody.lift (__kayo_fn_adds_end __k_arg_3 (a).base e)); pure (!__k_nb_4)) else pure false)); if __k_if_5 then (pure seen) else (do let __k_sf_6 ← (KayoBody.lift (__kayo_fn_insert_sorted_uniq id (seen).parts)); pure ({ seen with parts := __k_sf_6 } : Seen)))))) : KayoBody Unit Unit Empty Seen).run (fun _ => .timeout)
def __kayo_fn_rests_on (e : KoreEnd) (id : String) : Bool :=
  (match e with | (KoreEnd.NoModel ids) => (__kayo_fn_has ids id) | _ => true)
def __kayo_fn_tried (t : Traits) (base : KoreEnd) (key : String) : Outcome (List String) :=
  ((let dead := (__kayo_fn_no_model base); (do let __k_if_3 ← (do let __k_sc_2 ← (if (key == BLOCKS) then (if (decide ((t).steps >= (2 : Int))) then pure true else (if ((t).steps == (1 : Int)) then (do let __k_sc_1 ← (KayoBody.lift (__kayo_fn_needs_literal base)); if __k_sc_1 then pure true else (KayoBody.lift (__kayo_fn_denies_meet base))) else pure false)) else pure false); if __k_sc_2 then (pure (!dead)) else pure false); if __k_if_3 then (pure ["undefined-rhs-does-not-block"]) else (do let __k_if_5 ← (do let __k_sc_4 ← (if (key == "constructor-attribute-meaning") then (pure (t).ctors) else pure false); if __k_sc_4 then (pure (__kayo_fn_rests_on base T396)) else pure false); if __k_if_5 then (if (__kayo_fn_has_end base) then (pure ["stated-laws-only"]) else (if dead then (pure ["no-confusion", "stated-laws-only"]) else (pure ["no-confusion"]))) else (do let __k_if_7 ← (do let __k_sc_6 ← (if (key == "constructor-terms-finite") then (pure dead) else pure false); if __k_sc_6 then (pure (__kayo_fn_rests_on base "kk:t710-ctor-terms-finite")) else pure false); if __k_if_7 then (pure ["one-step"]) else (do let __k_if_11 ← (do let __k_sc_8 ← (if (key == "functional-attribute-meaning") then (pure dead) else pure false); if __k_sc_8 then (do let __k_fl_9 ← (pure (t).unvalued); let __k_fi_10 ← (pure false); __k_fl_9.foldlM (fun acc f => (if acc then pure true else (pure (!(KayoSet.contains (t).valued f))))) __k_fi_10) else pure false); if __k_if_11 then (pure ["stated-laws-only"]) else (do let __k_if_15 ← (do let __k_sc_12 ← (if (key == "functional-attribute-meaning") then (pure (!dead)) else pure false); if __k_sc_12 then (do let __k_fl_13 ← (pure (t).unvalued); let __k_fi_14 ← (pure false); __k_fl_13.foldlM (fun acc f => (if acc then pure true else (pure (!(KayoSet.contains (t).valued f))))) __k_fi_14) else pure false); if __k_if_15 then (pure ["stated-laws-only"]) else (do let __k_if_19 ← (do let __k_sc_16 ← (if (key == "total-attribute-meaning") then (pure (!dead)) else pure false); if __k_sc_16 then (do let __k_fl_17 ← (pure (t).bare_total); let __k_fi_18 ← (pure false); __k_fl_17.foldlM (fun acc f => (if acc then pure true else (pure (!(KayoSet.contains (t).valued f))))) __k_fi_18) else pure false); if __k_if_19 then (pure ["states-nothing"]) else (do let __k_if_21 ← (do let __k_sc_20 ← (if (key == "injective-attribute-meaning") then (pure (t).injective) else pure false); if __k_sc_20 then (pure (!dead)) else pure false); if __k_if_21 then (pure ["injectivity-axiom"]) else (do let __k_if_24 ← (do let __k_sc_23 ← (do let __k_sc_22 ← (if (key == "injective-attribute-meaning") then (pure (t).injective) else pure false); if __k_sc_22 then (pure dead) else pure false); if __k_sc_23 then (pure (__kayo_fn_rests_on base T493)) else pure false); if __k_if_24 then (pure ["attribute-only"]) else (do let __k_if_26 ← (do let __k_sc_25 ← (if (key == "overload-uncovered-arguments") then (pure dead) else pure false); if __k_sc_25 then (pure (__kayo_fn_rests_on base "kk:t407-overload-uncovered")) else pure false); if __k_if_26 then (pure ["as-written"]) else (do let __k_if_29 ← (do let __k_sc_28 ← (do let __k_sc_27 ← (if (key == "rule-with-two-priorities") then pure true else (pure (key == "rule-owise-beside-priority"))); if __k_sc_27 then pure true else (pure (key == "equation-owise-beside-priority"))); if __k_sc_28 then (pure (t).two) else pure false); if __k_if_29 then (KayoLift.kLift (__kayo_fn_others key)) else (do let __k_if_30 ← (if (key == NUMERAL) then (pure (t).odd) else pure false); if __k_if_30 then (KayoLift.kLift (__kayo_fn_others key)) else (do let __k_if_31 ← (if (key == DOMAIN) then (pure (t).dvs) else pure false); if __k_if_31 then (KayoLift.kLift (__kayo_fn_others key)) else (pure ([] : List String))))))))))))))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
def __kayo_fn_unread_points (rs : (List KoreReading)) (t : Traits) (base : KoreEnd) (cited : (List String)) : Outcome (List Point) :=
  ((do let __k_fl_0 ← (pure (__kayo_fn_registry )); kayoFilterMapGather (β := Point) __k_fl_0 (fun __fold_el_1 => (let p := __fold_el_1; (let key := (__kayo_fn_param_key p); (if (__kayo_fn_is_given rs key) then (pure Option.none) else (do let __k_scrut_4 ← (KayoBody.lift (__kayo_fn_tried t base key)); (match __k_scrut_4 with | [] => (do let __k_if_5 ← (if (__kayo_fn_has cited (__kayo_fn_param_entry p)) then (if (__kayo_fn_core_point key) then pure true else (pure (__kayo_fn_standing_point key))) else pure false); if __k_if_5 then (do let __k_arg_7 ← (do let __k_ca_6 ← (KayoLift.kLift (__kayo_fn_others key)); pure (Point.Point key (__kayo_fn_param_entry p) __k_ca_6 true)); pure (Option.some __k_arg_7)) else (pure Option.none)) | vs => (pure (Option.some (Point.Point key (__kayo_fn_param_entry p) vs false)))))))))) : KayoBody Unit Unit Empty (List Point)).run (fun _ => .timeout)
def __kayo_fn_void_points (a : Ask) (t : Traits) : Outcome (List String) :=
  ((let key := "injective-attribute-meaning"; (let «axiom» := (KoreReading.Reading key "injectivity-axiom"); (do let __k_lv_2 ← (if (t).injective then (pure (!(__kayo_fn_is_given (a).rs key))) else pure false); (let marked := __k_lv_2; (let __k_scrut_3 := (a).base; (match __k_scrut_3 with | (KoreEnd.Finals _) => (do let __k_if_5 ← (if marked then (do let __k_arg_4 ← (KayoBody.lift (__kayo_fn_brief_end (a).nmods (a).root ((a).rs ++ [«axiom»]) (a).start)); pure (__kayo_fn_no_model __k_arg_4)) else pure false); if __k_if_5 then (pure [T493]) else (pure ([] : List String))) | (KoreEnd.NoModel ids) => (let laws := (KoreReading.Reading "constructor-attribute-meaning" "stated-laws-only"); (do let __k_if_7 ← (if (!(__kayo_fn_has ids T396)) then pure true else (pure (__kayo_fn_is_given (a).rs "constructor-attribute-meaning"))); if __k_if_7 then (pure ([] : List String)) else (do let __k_scrut_8 ← (KayoBody.lift (__kayo_fn_probe_with a [laws])); (match __k_scrut_8 with | (Probe.Settled (KoreEnd.Finals _)) => (do let __k_if_10 ← (if marked then (do let __k_arg_9 ← (KayoBody.lift (__kayo_fn_brief_end (a).nmods (a).root ((a).rs ++ [laws, «axiom»]) (a).start)); pure (__kayo_fn_no_model __k_arg_9)) else pure false); if __k_if_10 then (pure [T396, T493]) else (pure [T396])) | _ => (pure ([] : List String)))))) | _ => (pure ([] : List String)))))))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
def __kayo_fn_swept_end (a : Ask) (t : Traits) (old : KoreEnd) : Outcome KoreEnd :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_void_points a t)); (let void := __k_lv_0; (let __k_scrut_1 := (a).base; (match __k_scrut_1 with | (KoreEnd.NoModel _) => (if (void == ([] : List String)) then (pure old) else (pure (KoreEnd.Open void))) | (KoreEnd.Undetermined _) => (do let __k_if_7 ← (do let __k_arg_6 ← (do let __k_fl_2 ← (pure (__kayo_fn_registry )); kayoFilterMapGather (β := KoreParam) __k_fl_2 (fun __fold_el_1 => (let p := __fold_el_1; (do let __k_keep_5 ← (if (!(__kayo_fn_is_given (a).rs (__kayo_fn_param_key p))) then (pure (!(__kayo_fn_core_point (__kayo_fn_param_key p)))) else pure false); pure (if __k_keep_5 then Option.some __fold_el_1 else Option.none))))); KayoBody.lift (__kayo_fn_plain_reads a __k_arg_6)); if __k_if_7 then (pure old) else (pure (a).base)) | (KoreEnd.Finals ps) => (if (old == (KoreEnd.Unsupported "unwritten-step")) then (do let __k_lv_12 ← (do let __k_fl_8 ← (pure (__kayo_fn_registry )); kayoFilterMapGather (β := KoreParam) __k_fl_8 (fun __fold_el_3 => (let p := __fold_el_3; (do let __k_keep_11 ← (if (!(__kayo_fn_is_given (a).rs (__kayo_fn_param_key p))) then (pure (!(__kayo_fn_core_point (__kayo_fn_param_key p)))) else pure false); pure (if __k_keep_11 then Option.some __fold_el_3 else Option.none))))); (let non_core := __k_lv_12; (do let __k_if_15 ← (do let __k_sc_14 ← (do let __k_nb_13 ← (KayoBody.lift (__kayo_fn_needs_literal (a).base)); pure (!__k_nb_13)); if __k_sc_14 then pure true else (KayoBody.lift (__kayo_fn_plain_reads a non_core))); if __k_if_15 then (pure old) else (do let __k_lv_17 ← (do let __k_arg_16 ← (KayoBody.lift (__kayo_fn_unread_points (a).rs t (a).base ([] : List String))); KayoBody.lift (__kayo_fn_sweep a t __k_arg_16)); (let seen := __k_lv_17; (if ((seen).«open» != ([] : List String)) then (pure old) else (do let __k_if_18 ← (if ((seen).parts == ([] : List String)) then (pure (void == ([] : List String))) else pure false); if __k_if_18 then (pure (a).base) else (do let __k_ca_19 ← (KayoBody.lift (__kayo_fn_cite void (seen).parts)); pure (KoreEnd.Open __k_ca_19))))))))) else (do let __k_if_21 ← (do let __k_sc_20 ← (if (__kayo_fn_split_list ps) then (pure (t).dvs) else pure false); if __k_sc_20 then (pure (!(__kayo_fn_is_given (a).rs DOMAIN))) else pure false); if __k_if_21 then (pure old) else (do let __k_lv_25 ← (do let __k_if_22 ← (if (t).dvs then (pure (!(__kayo_fn_is_given (a).rs DOMAIN))) else pure false); if __k_if_22 then (do let __k_fl_23 ← (KayoLift.kLift (__kayo_fn_others DOMAIN)); let __k_fi_24 ← (pure ({ parts := ([] : List String), «open» := ([] : List String) } : Seen)); __k_fl_23.foldlM (fun s v => (KayoBody.lift (__kayo_fn_unnamed_point a s "kk:t815-dv-outside-domain" DOMAIN v))) __k_fi_24) else (pure ({ parts := ([] : List String), «open» := ([] : List String) } : Seen))); (let seen := __k_lv_25; (do let __k_if_30 ← (if ((seen).«open» != ([] : List String)) then pure true else (do let __k_arg_29 ← (do let __k_fl_26 ← (pure (__kayo_fn_registry )); kayoFilterMapGather (β := KoreParam) __k_fl_26 (fun __fold_el_5 => (let p := __fold_el_5; (pure (if (!(__kayo_fn_is_given (a).rs (__kayo_fn_param_key p))) then Option.some __fold_el_5 else Option.none))))); KayoBody.lift (__kayo_fn_plain_reads a __k_arg_29))); if __k_if_30 then (pure old) else (do let __k_if_31 ← (if ((seen).parts == ([] : List String)) then (pure (void == ([] : List String))) else pure false); if __k_if_31 then (pure (a).base) else (do let __k_ca_32 ← (KayoBody.lift (__kayo_fn_cite void (seen).parts)); pure (KoreEnd.Open __k_ca_32)))))))) | _ => (pure old))))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
@[expose] section
inductive kayo_has_dvIn where
  | call_has_dv (p : KorePattern)
inductive kayo_has_dvOut where
  | ret_has_dv : Bool → kayo_has_dvOut
abbrev __kayo_req_has_dv {ε : Type} (p : KorePattern) : KayoBody kayo_has_dvIn kayo_has_dvOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_has_dv p)) fun
    | .ret_has_dv v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_has_dv (p : KorePattern) : KayoBody kayo_has_dvIn kayo_has_dvOut Empty Bool :=
  (match p with | (KorePattern.Dv _ _) => (pure true) | _ => (do let __k_fl_0 ← (pure (__kayo_fn_children p)); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_has_dv x)))) __k_fi_1))
def kayo_has_dv_body : kayo_has_dvIn → KayoBody kayo_has_dvIn kayo_has_dvOut Empty kayo_has_dvOut
  | .call_has_dv p => do let v ← __kayo_body_has_dv p; pure (.ret_has_dv v)
def kayo_has_dv_step (r : kayo_has_dvIn → Outcome kayo_has_dvOut) (s : kayo_has_dvIn) := (kayo_has_dv_body s).run r
theorem kayo_has_dv_fuel_mono : FuelMono (runFuel kayo_has_dv_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_has_dv_body)
def __kayo_fn_has_dv_fuel (fuel : Nat) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_has_dv_step fuel (.call_has_dv p) with
  | .ret_has_dv v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_has_dv := @__kayo_fn_has_dv_fuel
def __kayo_fn_has_dv (p : KorePattern) : Outcome Bool := __kayo_fn_has_dv_fuel defaultFuel p
end
def __kayo_fn_symbol_traits (t : Traits) (name : String) (attrs : (List KoreApp)) : Traits :=
  Id.run ((do let __k_sf_0 ← (if (t).ctors then pure true else (pure (__kayo_fn_has_attr attrs "constructor"))); let __k_sf_1 ← (if (__kayo_fn_has_attr attrs "functional") then (pure ((t).unvalued ++ [name])) else (pure (t).unvalued)); let __k_sf_4 ← (if (t).lone_functional then pure true else (if (__kayo_fn_has_attr attrs "functional") then (do let __k_fl_2 ← (pure ["constructor", "function", "sortInjection", "hook"]); let __k_fi_3 ← (pure true); __k_fl_2.foldlM (fun acc m => (if acc then (pure (!(__kayo_fn_has_attr attrs m))) else pure false)) __k_fi_3) else pure false)); let __k_sf_7 ← (do let __k_if_6 ← (do let __k_sc_5 ← (if (__kayo_fn_has_attr attrs "total") then (pure (!(__kayo_fn_has_attr attrs "functional"))) else pure false); if __k_sc_5 then (pure (!(__kayo_fn_has (t).covers name))) else pure false); if __k_if_6 then (pure ((t).bare_total ++ [name])) else (pure (t).bare_total)); let __k_sf_8 ← (if (t).injective then pure true else (pure (__kayo_fn_has_attr attrs "injective"))); pure ({ t with ctors := __k_sf_0, unvalued := __k_sf_1, lone_functional := __k_sf_4, bare_total := __k_sf_7, injective := __k_sf_8 } : Traits)) : Id Traits)
def __kayo_fn_zero_literal (raw : String) : KayoRes Bool :=
  (do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_lit_body raw)); (let text := __k_lv_0; (do let __k_lv_2 ← (let __k_scrut_1 := (kayoStrStripPrefix text "-"); (match __k_scrut_1 with | (Option.some rest) => (pure rest) | Option.none => (pure text))); (let bare := __k_lv_2; (if (kayoStrStartsWith bare "0.0") then (do let __k_nb_5 ← (do let __k_fl_3 ← (pure ["1", "2", "3", "4", "5", "6", "7", "8", "9"]); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc d => (if acc then pure true else (pure (kayoStrStartsWith bare (KayoConcat.kConcat "0.0" d))))) __k_fi_4); pure (!__k_nb_5)) else pure false)))))
@[expose] section
inductive kayo_takes_zeroIn where
  | call_takes_zero (fs : (List String)) (p : KorePattern)
inductive kayo_takes_zeroOut where
  | ret_takes_zero : Bool → kayo_takes_zeroOut
abbrev __kayo_req_takes_zero {ε : Type} (fs : (List String)) (p : KorePattern) : KayoBody kayo_takes_zeroIn kayo_takes_zeroOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_takes_zero fs p)) fun
    | .ret_takes_zero v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_takes_zero (fs : (List String)) (p : KorePattern) : KayoBody kayo_takes_zeroIn kayo_takes_zeroOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f _ ps)) => (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (do let __k_sc_2 ← (if acc then pure true else (if (__kayo_fn_has fs f) then (match x with | (KorePattern.Dv _ raw) => (KayoLift.kLift (__kayo_fn_zero_literal raw)) | _ => (pure false)) else pure false)); if __k_sc_2 then pure true else ((__kayo_req_takes_zero fs x)))) __k_fi_1) | _ => (do let __k_fl_3 ← (pure (__kayo_fn_children p)); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_takes_zero fs x)))) __k_fi_4))
def kayo_takes_zero_body : kayo_takes_zeroIn → KayoBody kayo_takes_zeroIn kayo_takes_zeroOut Empty kayo_takes_zeroOut
  | .call_takes_zero fs p => do let v ← __kayo_body_takes_zero fs p; pure (.ret_takes_zero v)
def kayo_takes_zero_step (r : kayo_takes_zeroIn → Outcome kayo_takes_zeroOut) (s : kayo_takes_zeroIn) := (kayo_takes_zero_body s).run r
theorem kayo_takes_zero_fuel_mono : FuelMono (runFuel kayo_takes_zero_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_takes_zero_body)
def __kayo_fn_takes_zero_fuel (fuel : Nat) (fs : (List String)) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_takes_zero_step fuel (.call_takes_zero fs p) with
  | .ret_takes_zero v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_takes_zero := @__kayo_fn_takes_zero_fuel
def __kayo_fn_takes_zero (fs : (List String)) (p : KorePattern) : Outcome Bool := __kayo_fn_takes_zero_fuel defaultFuel fs p
end
def __kayo_fn_zero_select_syms (ss : (List KoreSentence)) : KayoRes (List String) :=
  (do let __k_fl_0 ← (pure ss); kayoFilterMapGather (β := String) __k_fl_0 (fun __fold_el_1 => (let s := __fold_el_1; (match s with | (KoreSentence.HookedSymbolDecl (KoreHead.Head f _) _ _ attrs) => (do let __k_scrut_3 ← (KayoLift.kLift (__kayo_fn_hook_name attrs)); (match __k_scrut_3 with | (Option.some h) => (do let __k_if_4 ← (if (h == "FLOAT.max") then pure true else (pure (h == "FLOAT.min"))); if __k_if_4 then (pure (Option.some f)) else (pure Option.none)) | Option.none => (pure Option.none))) | _ => (pure Option.none)))))
def __kayo_fn_traits_of (ss : (List KoreSentence)) (start : KorePattern) : Outcome Traits :=
  ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_zero_select_syms ss)); (let selects := __k_lv_0; (do let __k_lv_11 ← (do let __k_sf_8 ← (do let __k_fl_1 ← (KayoBody.lift (__kayo_fn_covering ss)); kayoFilterMapGather (β := String) __k_fl_1 (fun __fold_el_1 => (do let __k_lv_3 ← (pure __fold_el_1); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let __k_p1_6 := (__k_p2_5).1; let __k_p2_7 := (__k_p2_5).2; (let f := __k_p1_6; (pure (Option.some f)))))))); let __k_sf_9 ← (KayoBody.lift (__kayo_fn_has_dv start)); let __k_sf_10 ← (KayoBody.lift (__kayo_fn_takes_zero selects start)); pure ({ ctors := false, unvalued := ([] : List String), lone_functional := false, bare_total := ([] : List String), covers := __k_sf_8, injective := false, two := false, odd := false, steps := (0 : Int), dvs := __k_sf_9, zeros := __k_sf_10, loose_hook := ([] : List String), valued := (KayoSet.empty : KayoSet String) } : Traits)); (let none := __k_lv_11; (do let __k_fl_12 ← (pure ss); let __k_fi_13 ← (pure none); __k_fl_12.foldlM (fun t s => (match s with | (KoreSentence.SymbolDecl (KoreHead.Head f _) _ _ attrs) => (pure (__kayo_fn_symbol_traits t f attrs)) | (KoreSentence.HookedSymbolDecl (KoreHead.Head f _) _ _ attrs) => (let more := (__kayo_fn_symbol_traits t f attrs); (if (__kayo_fn_has_attr attrs "total") then (pure more) else (pure ({ more with loose_hook := ((more).loose_hook ++ [f]) } : Traits)))) | (KoreSentence.Axiom _ body attrs) => (let ms := (__kayo_fn_marks attrs); (do let __k_sf_16 ← (if (t).two then pure true else (pure (decide ((Int.ofNat (UInt64.ofNat (ms).length).toNat) >= (2 : Int))))); let __k_sf_20 ← (if (t).odd then pure true else (do let __k_fl_17 ← (pure ms); let __k_fi_18 ← (pure false); __k_fl_17.foldlM (fun acc m => (if acc then pure true else (if ((__kayo_fn_app_name m) == "priority") then (do let __k_cmp_19 ← (KayoBody.lift (__kayo_fn_mark_digits m)); pure (__k_cmp_19 == Option.none)) else pure false))) __k_fi_18)); let __k_sf_21 ← (match body with | (KorePattern.Rewrites _ _ _) => (KayoLift.kLift (KayoInt.kAdd (t).steps (1 : Int))) | _ => (pure (t).steps)); let __k_sf_22 ← (if (t).dvs then pure true else (KayoBody.lift (__kayo_fn_has_dv body))); let __k_sf_23 ← (if (t).zeros then pure true else (KayoBody.lift (__kayo_fn_takes_zero selects body))); let __k_sf_24 ← (match body with | (KorePattern.Exists _ (KoreElemVar.ElemVar x _) (KorePattern.Equals _ _ (KorePattern.ElemVar (KoreElemVar.ElemVar y _)) (KorePattern.App (KoreApp.App f _ _)))) => (if (x == y) then (pure (KayoSet.insert (t).valued f)) else (pure (t).valued)) | _ => (pure (t).valued)); pure ({ t with two := __k_sf_16, odd := __k_sf_20, steps := __k_sf_21, dvs := __k_sf_22, zeros := __k_sf_23, valued := __k_sf_24 } : Traits))) | _ => (pure t))) __k_fi_13))))) : KayoBody Unit Unit Empty Traits).run (fun _ => .timeout)
def __kayo_fn_unnamed_reading_parts (a : Ask) (ps : (List KorePattern)) (key : String) : Outcome (Option (List String)) :=
  ((let __k_scrut_0 := (__kayo_fn_find_param key); (match __k_scrut_0 with | Option.none => (pure Option.none) | (Option.some p) => (let id := (__kayo_fn_param_entry p); (do let __k_lv_4 ← (do let __k_fl_2 ← (pure ps); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun acc x => (if acc then pure true else (KayoBody.lift (__kayo_fn_asks_value x)))) __k_fi_3); (let asked := __k_lv_4; (if (key == "bytes-pad-added-length") then (do let __k_lv_8 ← (do let __k_fl_5 ← (KayoLift.kLift (__kayo_fn_others key)); let __k_fi_6 ← (pure true); __k_fl_5.foldlM (fun acc v => (if acc then (do let __k_cmp_7 ← (KayoBody.lift (__kayo_fn_plain_end a [(key, v)])); pure (__k_cmp_7 == (a).base)) else pure false)) __k_fi_6); (let all_same := __k_lv_8; (if all_same then (pure (Option.some ([] : List String))) else (pure Option.none)))) else (if asked then (do let __k_lv_12 ← (do let __k_fl_9 ← (KayoLift.kLift (__kayo_fn_others key)); let __k_fi_10 ← (pure ([] : List String)); __k_fl_9.foldlM (fun acc v => (do let __k_scrut_11 ← (KayoBody.lift (__kayo_fn_plain_end a [(key, v)])); (match __k_scrut_11 with | (KoreEnd.Unsupported _) => (pure acc) | e => (if (__kayo_fn_differs (a).base e) then (KayoBody.lift (__kayo_fn_insert_sorted_uniq id acc)) else (pure acc))))) __k_fi_10); (let parts := __k_lv_12; (pure (Option.some parts)))) else (pure (Option.some ([] : List String)))))))))) : KayoBody Unit Unit Empty (Option (List String))).run (fun _ => .timeout)
def __kayo_fn_loose_of (ss : (List KoreSentence)) (t : Traits) : KayoRes Loose :=
  (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure ({ calls := ([] : List String), marked := ([] : List String), plain := ([] : List String) } : Loose)); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.HookedSymbolDecl (KoreHead.Head f _) _ _ attrs) => (do let __k_lv_3 ← (do let __k_scrut_2 ← (KayoLift.kLift (__kayo_fn_hook_name attrs)); (match __k_scrut_2 with | (Option.some h) => (pure h) | Option.none => (pure ""))); (let key := __k_lv_3; (do let __k_if_6 ← (do let __k_sc_5 ← (do let __k_sc_4 ← (if (__kayo_fn_has_attr attrs "total") then pure true else (pure (KayoSet.contains (t).valued f))); if __k_sc_4 then pure true else (pure (__kayo_fn_has NAMELESS key))); if __k_sc_5 then pure true else (pure (__kayo_fn_is_coll_ctor key))); if __k_if_6 then (pure acc) else (if (__kayo_fn_has_attr attrs "functional") then (pure ({ acc with marked := ((acc).marked ++ [f]) } : Loose)) else (pure ({ acc with calls := ((acc).calls ++ [f]) } : Loose)))))) | (KoreSentence.SymbolDecl (KoreHead.Head f _) _ _ attrs) => (do let __k_if_9 ← (do let __k_sc_8 ← (do let __k_sc_7 ← (if (__kayo_fn_has_attr attrs "function") then (pure (!(__kayo_fn_has_attr attrs "total"))) else pure false); if __k_sc_7 then (pure (!(__kayo_fn_has_attr attrs "functional"))) else pure false); if __k_sc_8 then (pure (!(KayoSet.contains (t).valued f))) else pure false); if __k_if_9 then (pure ({ acc with plain := ((acc).plain ++ [f]) } : Loose)) else (pure acc)) | _ => (pure acc))) __k_fi_1)
def __kayo_fn_unnamed_settle (a : Ask) (t : Traits) (old : KoreEnd) (ps : (List KorePattern)) (extra : (List String)) : Outcome KoreEnd :=
  ((do let __k_lv_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_scope_sentences (a).nmods (a).root)); KayoLift.kLift (__kayo_fn_loose_of __k_arg_0 t)); (let loose := __k_lv_1; (do let __k_lv_13 ← (do let __k_arg_12 ← (do let __k_arg_6 ← (do let __k_if_5 ← (do let __k_sc_2 ← (if (decide ((t).steps > (0 : Int))) then (pure (!(__kayo_fn_is_given (a).rs BLOCKS))) else pure false); if __k_sc_2 then (do let __k_fl_3 ← (pure ps); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc p => (if acc then pure true else (KayoBody.lift (__kayo_fn_calls_any (loose).calls p)))) __k_fi_4) else pure false); if __k_if_5 then (pure [T03]) else (pure ([] : List String))); let __k_arg_11 ← (do let __k_if_10 ← (do let __k_sc_7 ← (if (decide ((t).steps > (0 : Int))) then (pure (!(__kayo_fn_is_given (a).rs "functional-attribute-meaning"))) else pure false); if __k_sc_7 then (do let __k_fl_8 ← (pure ps); let __k_fi_9 ← (pure false); __k_fl_8.foldlM (fun acc p => (if acc then pure true else (KayoBody.lift (__kayo_fn_calls_any (loose).marked p)))) __k_fi_9) else pure false); if __k_if_10 then (pure [T397]) else (pure ([] : List String))); KayoBody.lift (__kayo_fn_cite __k_arg_6 __k_arg_11)); KayoBody.lift (__kayo_fn_cite extra __k_arg_12)); (let blocks := __k_lv_13; (do let __k_lv_18 ← (do let __k_fl_14 ← (KayoBody.lift (__kayo_fn_unread_points (a).rs t (a).base ([] : List String))); let __k_fi_15 ← (pure ({ parts := blocks, «open» := ([] : List String) } : Seen)); __k_fl_14.foldlM (fun acc point => (match point with | (Point.Point key id vs _) => (do let __k_fl_16 ← (pure vs); let __k_fi_17 ← (pure acc); __k_fl_16.foldlM (fun s v => (KayoBody.lift (__kayo_fn_unnamed_point a s id key v))) __k_fi_17))) __k_fi_15); (let seen := __k_lv_18; (do let __k_if_24 ← (do let __k_sc_19 ← (if ((seen).«open» != ([] : List String)) then pure true else (if ((seen).parts != ([] : List String)) then (pure ((t).steps == (0 : Int))) else pure false)); if __k_sc_19 then pure true else (do let __k_fl_20 ← (pure ps); let __k_fi_21 ← (pure false); __k_fl_20.foldlM (fun acc p => (do let __k_sc_23 ← (if acc then pure true else (do let __k_sc_22 ← (KayoBody.lift (__kayo_fn_asks_value p)); if __k_sc_22 then (pure ((seen).parts == ([] : List String))) else pure false)); if __k_sc_23 then pure true else (KayoBody.lift (__kayo_fn_calls_any (loose).plain p)))) __k_fi_21)); if __k_if_24 then (pure old) else (if ((seen).parts == ([] : List String)) then (pure (a).base) else (pure (KoreEnd.Open (seen).parts)))))))))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
def __kayo_fn_unnamed_ticket_key (ticket : String) : (Option String) :=
  Id.run ((let __k_scrut_0 := (kayoStrStripPrefix ticket "reading:"); (match __k_scrut_0 with | (Option.some k) => (do let __k_if_1 ← (if (k == "string-category-results") then pure true else (pure (k == "bytes-pad-added-length"))); if __k_if_1 then (pure (Option.some k)) else (pure Option.none)) | Option.none => (pure Option.none))) : Id (Option String))
def __kayo_fn_unnamed_end (a : Ask) (t : Traits) (old : KoreEnd) : Outcome KoreEnd :=
  ((do let __k_lv_4 ← (do let __k_fl_0 ← (pure (__kayo_fn_registry )); kayoFilterMapGather (β := KoreParam) __k_fl_0 (fun __fold_el_1 => (let p := __fold_el_1; (do let __k_keep_3 ← (if (!(__kayo_fn_is_given (a).rs (__kayo_fn_param_key p))) then (pure (!(__kayo_fn_core_point (__kayo_fn_param_key p)))) else pure false); pure (if __k_keep_3 then Option.some __fold_el_1 else Option.none))))); (let named := __k_lv_4; (let __k_scrut_5 := (old, (a).base); (match __k_scrut_5 with | ((KoreEnd.Unsupported ticket), (KoreEnd.Finals ps)) => (let __k_scrut_6 := (__kayo_fn_unnamed_ticket_key ticket); (match __k_scrut_6 with | (Option.some key) => (do let __k_lv_10 ← (do let __k_fl_7 ← (pure named); kayoFilterMapGather (β := KoreParam) __k_fl_7 (fun __fold_el_3 => (let p := __fold_el_3; (pure (if ((__kayo_fn_param_key p) != key) then Option.some __fold_el_3 else Option.none))))); (let others_named := __k_lv_10; (do let __k_if_11 ← (KayoBody.lift (__kayo_fn_plain_reads a others_named)); if __k_if_11 then (pure old) else (do let __k_scrut_12 ← (KayoBody.lift (__kayo_fn_unnamed_reading_parts a ps key)); (match __k_scrut_12 with | Option.none => (pure old) | (Option.some extra) => (KayoBody.lift (__kayo_fn_unnamed_settle a t old ps extra))))))) | Option.none => (do let __k_if_14 ← (do let __k_sc_13 ← (if (!(kayoStrStartsWith ticket "hook:")) then pure true else (pure (__kayo_fn_loose_float_match a old))); if __k_sc_13 then pure true else (KayoBody.lift (__kayo_fn_plain_reads a named))); if __k_if_14 then (pure old) else (KayoBody.lift (__kayo_fn_unnamed_settle a t old ps ([] : List String)))))) | _ => (pure old))))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
def __kayo_fn_unparted (a : Ask) : Outcome Bool :=
  ((do let __k_lv_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_scope_sentences (a).nmods (a).root)); pure (__kayo_fn_stated_apart_m5probe __k_arg_0)); (let apart := __k_lv_1; (let key := "equation-owise-beside-priority"; (do let __k_fl_3 ← (KayoLift.kLift (__kayo_fn_others key)); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc v => (if acc then pure true else (do let __k_scrut_6 ← (do let __k_t2_5 ← (KayoBody.lift (__kayo_fn_probe_with a [(KoreReading.Reading key v)])); pure ((a).base, __k_t2_5)); (match __k_scrut_6 with | ((KoreEnd.Finals [(KorePattern.App (KoreApp.App f _ []))]), (Probe.Settled (KoreEnd.Finals [(KorePattern.App (KoreApp.App g _ []))]))) => (do let __k_sc_7 ← (if (f != g) then (pure (!(KayoSet.contains apart (KayoConcat.kConcat (KayoConcat.kConcat f " ") g)))) else pure false); if __k_sc_7 then (do let __k_fl_8 ← (KayoLift.kLift (__kayo_fn_scope_sentences (a).nmods (a).root)); let __k_fi_9 ← (pure false); __k_fl_8.foldlM (fun b s => (if b then pure true else (match s with | (KoreSentence.SymbolDecl (KoreHead.Head h _) _ _ attrs) => (if (h == f) then (pure (!(__kayo_fn_has_attr attrs "constructor"))) else pure false) | _ => (pure false)))) __k_fi_9) else pure false) | _ => (pure false))))) __k_fi_4)))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_unswept_scope (ss : (List KoreSentence)) : Bool :=
  Id.run ((do let __k_lv_3 ← (do let __k_fl_0 ← (pure ss); kayoFilterMapGather (β := String) __k_fl_0 (fun __fold_el_1 => (let s := __fold_el_1; (match s with | (KoreSentence.SymbolDecl (KoreHead.Head f _) _ _ attrs) => (if (__kayo_fn_has_attr attrs "constructor") then (pure (Option.some f)) else (pure Option.none)) | _ => (pure Option.none))))); (let ctors := __k_lv_3; (do let __k_fl_4 ← (pure ss); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.SymbolDecl _ _ _ attrs) => (do let __k_sc_8 ← (if (__kayo_fn_has_attr attrs "constructor") then (do let __k_sc_7 ← (do let __k_sc_6 ← (if (__kayo_fn_has_attr attrs "comm") then pure true else (pure (__kayo_fn_has_attr attrs "assoc"))); if __k_sc_6 then pure true else (pure (__kayo_fn_has_attr attrs "idem"))); if __k_sc_7 then pure true else (pure (__kayo_fn_has_attr attrs "unit"))) else pure false); if __k_sc_8 then pure true else (do let __k_sc_9 ← (if (__kayo_fn_has_attr attrs "function") then (pure (__kayo_fn_has_attr attrs "injective")) else pure false); if __k_sc_9 then (pure (__kayo_fn_has_attr attrs "comm")) else pure false)) | (KoreSentence.Axiom _ body attrs) => (do let __k_sc_10 ← (if (__kayo_fn_has_attr attrs "symbol-overload") then pure true else (pure (__kayo_fn_has_attr attrs "overload"))); if __k_sc_10 then pure true else (match body with | (KorePattern.Equals _ _ (KorePattern.App (KoreApp.App f _ _)) _) => (pure (__kayo_fn_has ctors f)) | (KorePattern.Implies _ _ (KorePattern.Equals _ _ (KorePattern.App (KoreApp.App f _ _)) _)) => (pure (__kayo_fn_has ctors f)) | _ => (pure false))) | _ => (pure false)))) __k_fi_5))) : Id Bool)
def __kayo_fn_worded (ss : (List KoreSentence)) : KayoRes Bool :=
  (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.HookedSortDecl _ _ attrs) => (do let __k_cmp_2 ← (KayoLift.kLift (__kayo_fn_hook_name attrs)); pure (__k_cmp_2 == (Option.some "MINT.MInt"))) | _ => (pure false)))) __k_fi_1)
def __kayo_fn_probed_ends (nmods : (List KoreModule)) (root : String) (rs : (List KoreReading)) (start : KorePattern) (written : KoreEnd) : Outcome (KoreEnd × KoreEnd) :=
  ((do let __k_lv_0 ← (match written with | (KoreEnd.Unsupported t) => (if (t == "overload-points") then pure true else (pure ((__kayo_fn_families t) != ([] : List String)))) | (KoreEnd.Unwritable _ _) => (pure false) | _ => (pure true)); (let reachable := __k_lv_0; (if (!reachable) then (do let __k_t2_8 ← (match written with | (KoreEnd.Unsupported ticket) => (do let __k_if_3 ← (if (__kayo_fn_has SWEPT ticket) then (do let __k_nb_2 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_scope_sentences nmods root)); pure (__kayo_fn_unswept_scope __k_arg_1)); pure (!__k_nb_2)) else pure false); if __k_if_3 then (do let __k_arg_5 ← (do let __k_sf_4 ← (KayoBody.lift (__kayo_fn_end_at nmods root KoreMode.Default rs start)); pure ({ nmods := nmods, root := root, rs := rs, start := start, base := __k_sf_4 } : Ask)); let __k_arg_7 ← (do let __k_arg_6 ← (KayoLift.kLift (__kayo_fn_scope_sentences nmods root)); KayoBody.lift (__kayo_fn_traits_of __k_arg_6 start)); KayoBody.lift (__kayo_fn_swept_end __k_arg_5 __k_arg_7 written)) else (pure written)) | _ => (pure written)); pure (written, __k_t2_8)) else (do let __k_lv_10 ← (do let __k_arg_9 ← (KayoLift.kLift (__kayo_fn_scope_sentences nmods root)); KayoBody.lift (__kayo_fn_traits_of __k_arg_9 start)); (let t := __k_lv_10; (do let __k_scrut_11 ← (KayoBody.lift (__kayo_fn_probe nmods root rs start (t).odd)); (match __k_scrut_11 with | (Probe.Settled base) => (let a := ({ nmods := nmods, root := root, rs := rs, start := start, base := base } : Ask); (do let __k_lv_20 ← (do let __k_if_13 ← (if (written == (KoreEnd.Open [T03])) then (KayoBody.lift (__kayo_fn_blocking_alike a t)) else pure false); if __k_if_13 then (pure base) else (do let __k_if_17 ← (do let __k_sc_15 ← (do let __k_sc_14 ← (if ((t).steps == (0 : Int)) then (pure (__kayo_fn_has_end base)) else pure false); if __k_sc_14 then (pure (written == base)) else pure false); if __k_sc_15 then (do let __k_arg_16 ← (KayoLift.kLift (__kayo_fn_scope_sentences nmods root)); KayoBody.lift (__kayo_fn_repeats_uncounted __k_arg_16 t start)) else pure false); if __k_if_17 then (do let __k_ca_19 ← (do let __k_el_18 ← (KayoBody.lift (__kayo_fn_norm_pat start)); pure [__k_el_18]); pure (KoreEnd.Finals __k_ca_19)) else (if (written == (KoreEnd.Unsupported FLOAT_MATCH)) then (KayoBody.lift (__kayo_fn_literal_stage a written)) else (KayoBody.lift (__kayo_fn_hook_stage a t written))))); (let old := __k_lv_20; (do let __k_lv_21 ← (KayoBody.lift (__kayo_fn_met_m5probe a ([] : List String) old)); (let __k_p1_43 := (__k_lv_21).1; let __k_p2_44 := (__k_lv_21).2; (let held := __k_p1_43; (let old := __k_p2_44; (match old with | (KoreEnd.Unsupported _) => (pure (base, old)) | (KoreEnd.Unwritable _ _) => (pure (base, old)) | _ => (do let __k_lv_23 ← (do let __k_arg_22 ← (KayoBody.lift (__kayo_fn_unread_points rs t base (__kayo_fn_ids_of old))); KayoLift.kLift (__kayo_fn_met_points a held __k_arg_22)); (let points := __k_lv_23; (do let __k_lv_25 ← (do let __k_arg_24 ← (KayoBody.lift (__kayo_fn_sweep a t points)); KayoBody.lift (__kayo_fn_conclude a old base points __k_arg_24)); (let swept := __k_lv_25; (do let __k_lv_32 ← (do let __k_if_27 ← (do let __k_sc_26 ← (if (__kayo_fn_has held "overload-uncovered-arguments") then (pure (!(__kayo_fn_no_model base))) else pure false); if __k_sc_26 then (pure (__kayo_fn_end_settles swept)) else pure false); if __k_if_27 then (do let __k_lv_28 ← (KayoBody.lift (__kayo_fn_over_end a KoreMode.Default [("overload-uncovered-arguments", "overload-equal-covered-only")] start)); (let covered := __k_lv_28; (do let __k_ca_31 ← (do let __k_arg_30 ← (do let __k_arg_29 ← (KayoLift.kLift (__kayo_fn_scope_sentences nmods root)); KayoBody.lift (__kayo_fn_overload_ids __k_arg_29 start base (covered == (KoreEnd.Finals [start])))); KayoBody.lift (__kayo_fn_cite __k_arg_30 (__kayo_fn_ids_of swept))); pure (KoreEnd.Open __k_ca_31)))) else (pure swept)); (let e := __k_lv_32; (do let __k_if_37 ← (do let __k_sc_35 ← (do let __k_sc_34 ← (do let __k_sc_33 ← (if (e == written) then (pure (__kayo_fn_has_end e)) else pure false); if __k_sc_33 then (pure (__kayo_fn_has_end base)) else pure false); if __k_sc_34 then (pure (decide ((t).steps > (0 : Int)))) else pure false); if __k_sc_35 then (do let __k_arg_36 ← (KayoLift.kLift (__kayo_fn_scope_sentences nmods root)); KayoLift.kLift (__kayo_fn_worded __k_arg_36)) else pure false); if __k_if_37 then (pure (base, base)) else (do let __k_if_38 ← (if (e == (KoreEnd.Open ["kk:t425-eq-owise-beside-another-priority"])) then (KayoBody.lift (__kayo_fn_unparted a)) else pure false); if __k_if_38 then (pure (base, (KoreEnd.Unsupported "eq-ends-undecided"))) else (do let __k_if_39 ← (if (t).zeros then (KayoBody.lift (__kayo_fn_has_hook_call a e)) else pure false); if __k_if_39 then (do let __k_t2_40 ← (KayoBody.lift (__kayo_fn_family_end a base e)); pure (base, __k_t2_40)) else (do let __k_t2_42 ← (do let __k_arg_41 ← (KayoBody.lift (__kayo_fn_family_end a base e)); KayoBody.lift (__kayo_fn_base_spelling base __k_arg_41)); pure (base, __k_t2_42))))))))))))))))))) | _ => (do let __k_t2_47 ← (do let __k_arg_46 ← (do let __k_sf_45 ← (KayoBody.lift (__kayo_fn_end_at nmods root KoreMode.Default rs start)); pure ({ nmods := nmods, root := root, rs := rs, start := start, base := __k_sf_45 } : Ask)); KayoBody.lift (__kayo_fn_unnamed_end __k_arg_46 t written)); pure (written, __k_t2_47))))))))) : KayoBody Unit Unit Empty (KoreEnd × KoreEnd)).run (fun _ => .timeout)
def __kayo_fn_probed_once (nmods : (List KoreModule)) (root : String) (rs : (List KoreReading)) (start : KorePattern) (written : KoreEnd) : Outcome KoreEnd :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_probed_ends nmods root rs start written)); (match __k_scrut_0 with | (base, e) => (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_scope_sentences nmods root)); let __k_arg_5 ← (do let __k_fl_2 ← (pure (__kayo_fn_registry )); kayoFilterMapGather (β := (String × String)) __k_fl_2 (fun __fold_el_1 => (let p := __fold_el_1; (pure (Option.some ((__kayo_fn_param_key p), (__kayo_fn_param_entry p))))))); KayoBody.lift (__kayo_fn_with_points __k_arg_1 start rs __k_arg_5 base e)))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
def __kayo_fn_joined_m5probe (nmods : (List KoreModule)) (root : String) (rs : (List KoreReading)) (start : KorePattern) (written : KoreEnd) : Outcome KoreEnd :=
  ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_scope_sentences nmods root)); (let ss := __k_lv_0; (do let __k_if_3 ← (if (__kayo_fn_is_given rs DECLARED) then pure true else (do let __k_nb_2 ← (do let __k_sc_1 ← (KayoBody.lift (__kayo_fn_off_library_sorts ss)); if __k_sc_1 then pure true else (if (written == (KoreEnd.Unsupported "coll-unwritten")) then (KayoLift.kLift (__kayo_fn_off_set_element ss)) else pure false)); pure (!__k_nb_2))); if __k_if_3 then (KayoBody.lift (__kayo_fn_probed_once nmods root rs start written)) else (let carry := (rs ++ [(KoreReading.Reading DECLARED "hook-carries")]); (do let __k_lv_5 ← (KayoBody.lift (__kayo_fn_end_at nmods root KoreMode.Explicit carry start)); (let plain := __k_lv_5; (do let __k_lv_6 ← (KayoBody.lift (__kayo_fn_probed_once nmods root carry start plain)); (let carried := __k_lv_6; (let a := ({ nmods := nmods, root := root, rs := rs, start := start, base := written } : Ask); (do let __k_lv_8 ← (KayoBody.lift (__kayo_fn_over_end a KoreMode.Explicit [(DECLARED, HELD), (AS_WRITTEN, "on")] start)); (let rest := __k_lv_8; (if (plain == rest) then (pure carried) else (do let __k_arg_9 ← (KayoBody.lift (__kayo_fn_traits_of ss start)); KayoBody.lift (__kayo_fn_joined_end a __k_arg_9 carried rest)))))))))))))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
@[expose] section
inductive kayo_some_twiceIn where
  | call_some_twice (ps : (List KorePattern))
inductive kayo_some_twiceOut where
  | ret_some_twice : Bool → kayo_some_twiceOut
abbrev __kayo_req_some_twice {ε : Type} (ps : (List KorePattern)) : KayoBody kayo_some_twiceIn kayo_some_twiceOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_some_twice ps)) fun
    | .ret_some_twice v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_some_twice (ps : (List KorePattern)) : KayoBody kayo_some_twiceIn kayo_some_twiceOut Empty Bool :=
  (match ps with | (p :: more) => (do let __k_sc_2 ← (do let __k_fl_0 ← (pure more); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc q => (if acc then pure true else (pure (p == q)))) __k_fi_1); if __k_sc_2 then pure true else ((__kayo_req_some_twice more))) | [] => (pure false))
def kayo_some_twice_body : kayo_some_twiceIn → KayoBody kayo_some_twiceIn kayo_some_twiceOut Empty kayo_some_twiceOut
  | .call_some_twice ps => do let v ← __kayo_body_some_twice ps; pure (.ret_some_twice v)
def kayo_some_twice_step (r : kayo_some_twiceIn → Outcome kayo_some_twiceOut) (s : kayo_some_twiceIn) := (kayo_some_twice_body s).run r
theorem kayo_some_twice_fuel_mono : FuelMono (runFuel kayo_some_twice_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_some_twice_body)
def __kayo_fn_some_twice_fuel (fuel : Nat) (ps : (List KorePattern)) : Outcome Bool := do
  match ← runFuel kayo_some_twice_step fuel (.call_some_twice ps) with
  | .ret_some_twice v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_some_twice := @__kayo_fn_some_twice_fuel
def __kayo_fn_some_twice (ps : (List KorePattern)) : Outcome Bool := __kayo_fn_some_twice_fuel defaultFuel ps
end
@[expose] section
inductive kayo_uncounted_termsIn where
  | call_uncounted_terms (heads : (List String)) (p : KorePattern)
inductive kayo_uncounted_termsOut where
  | ret_uncounted_terms : (List KorePattern) → kayo_uncounted_termsOut
abbrev __kayo_req_uncounted_terms {ε : Type} (heads : (List String)) (p : KorePattern) : KayoBody kayo_uncounted_termsIn kayo_uncounted_termsOut ε (List KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_uncounted_terms heads p)) fun
    | .ret_uncounted_terms v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_uncounted_terms (heads : (List String)) (p : KorePattern) : KayoBody kayo_uncounted_termsIn kayo_uncounted_termsOut Empty (List KorePattern) :=
  (do let __k_fl_0 ← (pure (__kayo_fn_children p)); let __k_fi_1 ← (match p with | (KorePattern.App (KoreApp.App f _ _)) => (if (__kayo_fn_has heads f) then (pure [p]) else (pure ([] : List KorePattern))) | _ => (pure ([] : List KorePattern))); __k_fl_0.foldlM (fun acc x => (do let __k_b_2 ← ((__kayo_req_uncounted_terms heads x)); pure (acc ++ __k_b_2))) __k_fi_1)
def kayo_uncounted_terms_body : kayo_uncounted_termsIn → KayoBody kayo_uncounted_termsIn kayo_uncounted_termsOut Empty kayo_uncounted_termsOut
  | .call_uncounted_terms heads p => do let v ← __kayo_body_uncounted_terms heads p; pure (.ret_uncounted_terms v)
def kayo_uncounted_terms_step (r : kayo_uncounted_termsIn → Outcome kayo_uncounted_termsOut) (s : kayo_uncounted_termsIn) := (kayo_uncounted_terms_body s).run r
theorem kayo_uncounted_terms_fuel_mono : FuelMono (runFuel kayo_uncounted_terms_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_uncounted_terms_body)
def __kayo_fn_uncounted_terms_fuel (fuel : Nat) (heads : (List String)) (p : KorePattern) : Outcome (List KorePattern) := do
  match ← runFuel kayo_uncounted_terms_step fuel (.call_uncounted_terms heads p) with
  | .ret_uncounted_terms v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_uncounted_terms := @__kayo_fn_uncounted_terms_fuel
def __kayo_fn_uncounted_terms (heads : (List String)) (p : KorePattern) : Outcome (List KorePattern) := __kayo_fn_uncounted_terms_fuel defaultFuel heads p
end
@[expose] section
inductive kayo_held_eachIn where
  | call_held_each (a : Ask) (heads : (List String)) (ps : (List KorePattern)) (vs : (List KorePattern))
  | call_repeats_held (a : Ask) (heads : (List String)) (p : KorePattern) (v : KorePattern)
inductive kayo_held_eachOut where
  | ret_held_each : (List KorePattern) → kayo_held_eachOut
  | ret_repeats_held : KorePattern → kayo_held_eachOut
abbrev __kayo_req_held_each {ε : Type} (a : Ask) (heads : (List String)) (ps : (List KorePattern)) (vs : (List KorePattern)) : KayoBody kayo_held_eachIn kayo_held_eachOut ε (List KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_held_each a heads ps vs)) fun
    | .ret_held_each v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_repeats_held {ε : Type} (a : Ask) (heads : (List String)) (p : KorePattern) (v : KorePattern) : KayoBody kayo_held_eachIn kayo_held_eachOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_repeats_held a heads p v)) fun
    | .ret_repeats_held v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_held_each (a : Ask) (heads : (List String)) (ps : (List KorePattern)) (vs : (List KorePattern)) : KayoBody kayo_held_eachIn kayo_held_eachOut Empty (List KorePattern) :=
  (let __k_scrut_0 := (ps, vs); (match __k_scrut_0 with | ((p :: pr), (v :: vr)) => (do let __k_a_2 ← (do let __k_el_1 ← ((__kayo_req_repeats_held a heads p v)); pure [__k_el_1]); let __k_b_3 ← ((__kayo_req_held_each a heads pr vr)); pure (__k_a_2 ++ __k_b_3)) | _ => (pure ([] : List KorePattern))))
def __kayo_body_repeats_held (a : Ask) (heads : (List String)) (p : KorePattern) (v : KorePattern) : KayoBody kayo_held_eachIn kayo_held_eachOut Empty KorePattern :=
  (let __k_scrut_0 := (p, v); (match __k_scrut_0 with | ((KorePattern.App (KoreApp.App f _ ps)), _) => (do let __k_lv_1 ← (KayoLift.kLift (__kayo_fn_hooked_key a f)); (let key := __k_lv_1; (if (key != "") then (do let __k_if_4 ← (do let __k_sc_2 ← (if (!(__kayo_fn_is_coll_ctor key)) then (if (!(kayoStrStartsWith key "LIST.")) then pure true else (pure (key == "LIST.in"))) else pure false); if __k_sc_2 then (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_uncounted_terms heads p)); KayoBody.lift (__kayo_fn_some_twice __k_arg_3)) else pure false); if __k_if_4 then (KayoBody.lift (__kayo_fn_norm_pat p)) else (pure v)) else (match v with | (KorePattern.App (KoreApp.App g gs vs)) => (do let __k_if_5 ← (if (f == g) then (pure ((UInt64.ofNat (ps).length) == (UInt64.ofNat (vs).length))) else pure false); if __k_if_5 then (do let __k_ca_7 ← (do let __k_ca_6 ← ((__kayo_req_held_each a heads ps vs)); pure (KoreApp.App g gs __k_ca_6)); pure (KorePattern.App __k_ca_7)) else (pure v)) | _ => (pure v))))) | _ => (pure v)))
def kayo_held_each_body : kayo_held_eachIn → KayoBody kayo_held_eachIn kayo_held_eachOut Empty kayo_held_eachOut
  | .call_held_each a heads ps vs => do let v ← __kayo_body_held_each a heads ps vs; pure (.ret_held_each v)
  | .call_repeats_held a heads p v => do let v ← __kayo_body_repeats_held a heads p v; pure (.ret_repeats_held v)
def kayo_held_each_step (r : kayo_held_eachIn → Outcome kayo_held_eachOut) (s : kayo_held_eachIn) := (kayo_held_each_body s).run r
theorem kayo_held_each_fuel_mono : FuelMono (runFuel kayo_held_each_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_held_each_body)
theorem kayo_held_each_step_eq (__r : kayo_held_eachIn → Outcome kayo_held_eachOut) (a : Ask) (heads : (List String)) (ps : (List KorePattern)) (vs : (List KorePattern)) :
    kayo_held_each_step __r (.call_held_each a heads ps vs) =
      KayoProg.run (do let v ← __kayo_body_held_each a heads ps vs; pure (.ret_held_each v)) __r := rfl
abbrev kayo_repeats_heldIn := kayo_held_eachIn
abbrev kayo_repeats_heldOut := kayo_held_eachOut
abbrev kayo_repeats_held_step := kayo_held_each_step
theorem kayo_repeats_held_fuel_mono : FuelMono (runFuel kayo_repeats_held_step) := kayo_held_each_fuel_mono
theorem kayo_repeats_held_step_eq (__r : kayo_held_eachIn → Outcome kayo_held_eachOut) (a : Ask) (heads : (List String)) (p : KorePattern) (v : KorePattern) :
    kayo_repeats_held_step __r (.call_repeats_held a heads p v) =
      KayoProg.run (do let v ← __kayo_body_repeats_held a heads p v; pure (.ret_repeats_held v)) __r := rfl
def __kayo_fn_held_each_fuel (fuel : Nat) (a : Ask) (heads : (List String)) (ps : (List KorePattern)) (vs : (List KorePattern)) : Outcome (List KorePattern) := do
  match ← runFuel kayo_held_each_step fuel (.call_held_each a heads ps vs) with
  | .ret_held_each v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_held_each := @__kayo_fn_held_each_fuel
def __kayo_fn_held_each (a : Ask) (heads : (List String)) (ps : (List KorePattern)) (vs : (List KorePattern)) : Outcome (List KorePattern) := __kayo_fn_held_each_fuel defaultFuel a heads ps vs
def __kayo_fn_repeats_held_fuel (fuel : Nat) (a : Ask) (heads : (List String)) (p : KorePattern) (v : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_held_each_step fuel (.call_repeats_held a heads p v) with
  | .ret_repeats_held v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_repeats_held := @__kayo_fn_repeats_held_fuel
def __kayo_fn_repeats_held (a : Ask) (heads : (List String)) (p : KorePattern) (v : KorePattern) : Outcome KorePattern := __kayo_fn_repeats_held_fuel defaultFuel a heads p v
end
def __kayo_fn_uncounted_heads (ss : (List KoreSentence)) (t : Traits) : (List String) :=
  Id.run ((do let __k_fl_0 ← (pure ss); kayoFilterMapGather (β := String) __k_fl_0 (fun __fold_el_1 => (let s := __fold_el_1; (match s with | (KoreSentence.SymbolDecl (KoreHead.Head f _) _ _ attrs) => (do let __k_if_4 ← (do let __k_sc_3 ← (if (__kayo_fn_has_attr attrs "constructor") then (pure (!(__kayo_fn_has_attr attrs "function"))) else pure false); if __k_sc_3 then (pure (!(KayoSet.contains (t).valued f))) else pure false); if __k_if_4 then (pure (Option.some f)) else (pure Option.none)) | _ => (pure Option.none))))) : Id (List String))
@[expose] def __kayo_fn_probed (nmods : (List KoreModule)) (root : String) (rs : (List KoreReading)) (start : KorePattern) (written : KoreEnd) : Outcome KoreEnd :=
  ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_scope_sentences nmods root)); (let ss := __k_lv_0; (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_traits_of ss start)); (let t := __k_lv_1; (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_joined_m5probe nmods root rs start written)); (match __k_scrut_2 with | (KoreEnd.Finals [v]) => (if ((t).steps == (0 : Int)) then (do let __k_ca_4 ← (do let __k_el_3 ← (KayoBody.lift (__kayo_fn_repeats_held ({ nmods := nmods, root := root, rs := rs, start := start, base := written } : Ask) (__kayo_fn_uncounted_heads ss t) start v)); pure [__k_el_3]); pure (KoreEnd.Finals __k_ca_4)) else (pure (KoreEnd.Finals [v]))) | e => (pure e))))))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)

end KayoSpec
