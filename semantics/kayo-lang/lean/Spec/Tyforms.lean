module
public import Spec.TyformsDecls
public import Spec.TyformsCmp
public import Spec.TyformsCanon
public import Spec.Types
public import Spec.Ast

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
@[expose] def __kayo_fn_state_set_mem (s : String) (xs : (List String)) : KayoRes Bool :=
  (match xs with | [] => (pure false) | (x :: rest) => (if (s == x) then pure true else (KayoLift.kLift (__kayo_fn_state_set_mem s rest))))
def __kayo_fn_states_sub (xs : (List String)) (ys : (List String)) : KayoRes Bool :=
  (match xs with | [] => (pure true) | (x :: rest) => (do let __k_sc_0 ← (KayoLift.kLift (__kayo_fn_state_set_mem x ys)); if __k_sc_0 then (KayoLift.kLift (__kayo_fn_states_sub rest ys)) else pure false))
@[expose] def __kayo_fn_state_set_sub (a : (Option (List String))) (b : (Option (List String))) : KayoRes Bool :=
  (let __k_scrut_0 := (a, b); (match __k_scrut_0 with | (_, Option.none) => (pure true) | (Option.none, (Option.some _)) => (pure false) | ((Option.some xs), (Option.some ys)) => (KayoLift.kLift (__kayo_fn_states_sub xs ys))))
@[expose] def __kayo_fn_plain_machine (t : KType) : KType :=
  (match t with | (KType.MachineStates m _) => m | _ => t)
@[expose] def __kayo_fn_state_set_of (all : (List String)) (xs : (List String)) : KayoRes (Option (List String)) :=
  (do let __k_if_0 ← (KayoLift.kLift (__kayo_fn_states_sub all xs)); if __k_if_0 then (pure Option.none) else (pure (Option.some xs)))
@[expose] def __kayo_fn_ty_name (t : KType) : String :=
  (match t with | (KType.Named n) => n | (KType.Generic n _) => n | (KType.MachineStates m _) => (__kayo_fn_ty_name m) | _ => "")
termination_by structural t
def __kayo_fn_state_keys (es : (List (String × Bool))) : KayoRes (List String) :=
  (match es with | [] => (pure ([] : List String)) | ((n, _) :: rest) => (do let __k_b_0 ← (KayoLift.kLift (__kayo_fn_state_keys rest)); pure (KayoConcat.kConcat [n] __k_b_0)))
def __kayo_fn_state_marks (ns : (List String)) (acc : (KayoMap String Bool)) : KayoRes (KayoMap String Bool) :=
  (match ns with | [] => (pure acc) | (n :: rest) => (KayoLift.kLift (__kayo_fn_state_marks rest (KayoMap.insert acc n true))))
@[expose] def __kayo_fn_state_list (ns : (List String)) : KayoRes (List String) :=
  (do let __k_arg_1 ← (do let __k_m_0 ← (KayoLift.kLift (__kayo_fn_state_marks ns (KayoMap.empty : KayoMap String Bool))); pure (__k_m_0).entries); KayoLift.kLift (__kayo_fn_state_keys __k_arg_1))
def __kayo_fn_state_names (ss : KIdList) : (List String) :=
  Id.run ((match ss with | (KIdList.Nil ) => (pure ([] : List String)) | (KIdList.Single s) => (pure [s]) | (KIdList.Cons s rest) => (pure (KayoConcat.kConcat [s] (__kayo_fn_state_names rest)))) : Id (List String))
termination_by structural ss
@[expose] def __kayo_fn_written_states (ss : KIdList) : KayoRes (List String) :=
  (KayoLift.kLift (__kayo_fn_state_list (__kayo_fn_state_names ss)))
@[expose] def __kayo_fn_type_states (machines : (KayoMap String (List String))) (t : KType) : KayoRes (Option (List String)) :=
  (match t with | (KType.MachineStates m ss) => (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_written_states ss)); KayoLift.kLift (__kayo_fn_state_set_of (KayoMap.getOr machines (__kayo_fn_ty_name m) ([] : List String)) __k_arg_0)) | _ => (pure Option.none))
@[expose] section
mutual
def __kayo_fn_ty_list_subst (ts : KTypeList) (subst : (KayoMap String KType)) : KayoRes KTypeList :=
  match ts with
  | (KTypeList.Nil ) => (pure KTypeList.Nil)
  | (KTypeList.Single t) => (do let __k_ca_0 ← (KayoLift.kLift (__kayo_fn_ty_subst t subst)); pure (KTypeList.Single __k_ca_0))
  | (KTypeList.Cons t rest) => (do let __k_ca_1 ← (KayoLift.kLift (__kayo_fn_ty_subst t subst)); let __k_ca_2 ← (KayoLift.kLift (__kayo_fn_ty_list_subst rest subst)); pure (KTypeList.Cons __k_ca_1 __k_ca_2))
termination_by structural ts
def __kayo_fn_ty_subst (t : KType) (subst : (KayoMap String KType)) : KayoRes KType :=
  match t with
  | (KType.Named n) => (pure (KayoMap.getOr subst n t))
  | (KType.Generic n ts) => (do let __k_ca_0 ← (KayoLift.kLift (__kayo_fn_ty_list_subst ts subst)); pure (KType.Generic n __k_ca_0))
  | (KType.Tuple a ts) => (do let __k_ca_1 ← (KayoLift.kLift (__kayo_fn_ty_subst a subst)); let __k_ca_2 ← (KayoLift.kLift (__kayo_fn_ty_list_subst ts subst)); pure (KType.Tuple __k_ca_1 __k_ca_2))
  | (KType.MachineStep a) => (do let __k_ca_3 ← (KayoLift.kLift (__kayo_fn_ty_subst a subst)); pure (KType.MachineStep __k_ca_3))
  | (KType.MachineTapes a) => (do let __k_ca_4 ← (KayoLift.kLift (__kayo_fn_ty_subst a subst)); pure (KType.MachineTapes __k_ca_4))
  | (KType.MachineStates a ss) => (do let __k_ca_5 ← (KayoLift.kLift (__kayo_fn_ty_subst a subst)); pure (KType.MachineStates __k_ca_5 ss))
  | (KType.NatAdd a b) => (do let __k_ca_6 ← (KayoLift.kLift (__kayo_fn_ty_subst a subst)); let __k_ca_7 ← (KayoLift.kLift (__kayo_fn_ty_subst b subst)); pure (KType.NatAdd __k_ca_6 __k_ca_7))
  | (KType.NatSub a b) => (do let __k_ca_8 ← (KayoLift.kLift (__kayo_fn_ty_subst a subst)); let __k_ca_9 ← (KayoLift.kLift (__kayo_fn_ty_subst b subst)); pure (KType.NatSub __k_ca_8 __k_ca_9))
  | (KType.NatMul a b) => (do let __k_ca_10 ← (KayoLift.kLift (__kayo_fn_ty_subst a subst)); let __k_ca_11 ← (KayoLift.kLift (__kayo_fn_ty_subst b subst)); pure (KType.NatMul __k_ca_10 __k_ca_11))
  | _ => (pure t)
termination_by structural t
end
abbrev kayo_ty_list_subst_mutual_induct := @__kayo_fn_ty_list_subst.mutual_induct
abbrev kayo_ty_subst_mutual_induct := @__kayo_fn_ty_list_subst.mutual_induct
example : True := by have := @__kayo_fn_ty_list_subst.eq_def; trivial
example : True := by have := @__kayo_fn_ty_subst.eq_def; trivial
example : True := by have := @__kayo_fn_ty_list_subst.mutual_induct; trivial
end
@[expose] def __kayo_fn_tys_subst (ts : (List KType)) (subst : (KayoMap String KType)) : KayoRes (List KType) :=
  (match ts with | [] => (pure ([] : List KType)) | (t :: rest) => (do let __k_a_1 ← (do let __k_el_0 ← (KayoLift.kLift (__kayo_fn_ty_subst t subst)); pure [__k_el_0]); let __k_b_2 ← (KayoLift.kLift (__kayo_fn_tys_subst rest subst)); pure (KayoConcat.kConcat __k_a_1 __k_b_2)))
@[expose] def __kayo_fn_is_nat_type (t : KType) : Bool :=
  Id.run ((match t with | (KType.NatLit _) | (KType.NatAdd _ _) | (KType.NatSub _ _) | (KType.NatMul _ _) => (pure true) | _ => (pure false)) : Id Bool)
def __kayo_fn_nat_coefficients (ts : (List (String × Int))) (k : Int) (acc : (KayoMap String Int)) : KayoRes (KayoMap String Int) :=
  (match ts with | [] => (pure acc) | ((x, c) :: rest) => (do let __k_arg_2 ← (do let __k_v_1 ← (do let __k_b_0 ← (KayoLift.kLift (KayoInt.kMul k c)); KayoLift.kLift (KayoInt.kAdd (KayoMap.getOr acc x (0 : Int)) __k_b_0)); pure (KayoMap.insert acc x __k_v_1)); KayoLift.kLift (__kayo_fn_nat_coefficients rest k __k_arg_2)))
def __kayo_fn_nat_nonzero (ts : (List (String × Int))) : KayoRes (List (String × Int)) :=
  (match ts with | [] => (pure ([] : List (String × Int))) | ((x, c) :: rest) => (if (c == (0 : Int)) then (KayoLift.kLift (__kayo_fn_nat_nonzero rest)) else (do let __k_b_0 ← (KayoLift.kLift (__kayo_fn_nat_nonzero rest)); pure (KayoConcat.kConcat [(x, c)] __k_b_0))))
@[expose] def __kayo_fn_nat_add_scaled (a : NatForm_m7tyforms) (k : Int) (b : NatForm_m7tyforms) : KayoRes NatForm_m7tyforms :=
  (do let __k_lv_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_nat_coefficients (a).terms (1 : Int) (KayoMap.empty : KayoMap String Int))); KayoLift.kLift (__kayo_fn_nat_coefficients (b).terms k __k_arg_0)); (let sum := __k_lv_1; (do let __k_sf_3 ← (do let __k_b_2 ← (KayoLift.kLift (KayoInt.kMul k (b).constant)); KayoLift.kLift (KayoInt.kAdd (a).constant __k_b_2)); let __k_sf_4 ← (KayoLift.kLift (__kayo_fn_nat_nonzero (sum).entries)); pure ({ constant := __k_sf_3, terms := __k_sf_4 } : NatForm_m7tyforms))))
@[expose] def __kayo_fn_nat_add (a : NatForm_m7tyforms) (b : NatForm_m7tyforms) : KayoRes NatForm_m7tyforms :=
  (KayoLift.kLift (__kayo_fn_nat_add_scaled a (1 : Int) b))
@[expose] def __kayo_fn_nat_lit (n : Int) : NatForm_m7tyforms :=
  Id.run ((pure ({ constant := n, terms := ([] : List (String × Int)) } : NatForm_m7tyforms)) : Id NatForm_m7tyforms)
@[expose] def __kayo_fn_nat_scale (k : Int) (a : NatForm_m7tyforms) : KayoRes NatForm_m7tyforms :=
  (KayoLift.kLift (__kayo_fn_nat_add_scaled (__kayo_fn_nat_lit (0 : Int)) k a))
@[expose] def __kayo_fn_nat_mul (a : NatForm_m7tyforms) (b : NatForm_m7tyforms) : KayoRes (Option NatForm_m7tyforms) :=
  (let __k_scrut_0 := ((a).terms, (b).terms); (match __k_scrut_0 with | ([], _) => (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_nat_scale (a).constant b)); pure (Option.some __k_arg_1)) | (_, []) => (do let __k_arg_2 ← (KayoLift.kLift (__kayo_fn_nat_scale (b).constant a)); pure (Option.some __k_arg_2)) | _ => (pure Option.none)))
@[expose] def __kayo_fn_nat_sub (a : NatForm_m7tyforms) (b : NatForm_m7tyforms) : KayoRes NatForm_m7tyforms :=
  (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))); KayoLift.kLift (__kayo_fn_nat_add_scaled a __k_arg_0 b))
def __kayo_fn_nat_var (x : String) : NatForm_m7tyforms :=
  Id.run ((pure ({ constant := (0 : Int), terms := [(x, (1 : Int))] } : NatForm_m7tyforms)) : Id NatForm_m7tyforms)
@[expose] def __kayo_fn_nat_form (t : KType) : KayoRes (Option NatForm_m7tyforms) :=
  kayoFinishOpt ((match t with | (KType.NatLit n) => (pure (Option.some (__kayo_fn_nat_lit n))) | (KType.Named x) => (pure (Option.some (__kayo_fn_nat_var x))) | (KType.NatAdd a b) => (do let __k_arg_4 ← (do let __k_arg_1 ← (do let __k_tr_0 ← (KayoLift.kLift (__kayo_fn_nat_form a)); kayoUnwrapOpt __k_tr_0); let __k_arg_3 ← (do let __k_tr_2 ← (KayoLift.kLift (__kayo_fn_nat_form b)); kayoUnwrapOpt __k_tr_2); KayoLift.kLift (__kayo_fn_nat_add __k_arg_1 __k_arg_3)); pure (Option.some __k_arg_4)) | (KType.NatSub a b) => (do let __k_arg_9 ← (do let __k_arg_6 ← (do let __k_tr_5 ← (KayoLift.kLift (__kayo_fn_nat_form a)); kayoUnwrapOpt __k_tr_5); let __k_arg_8 ← (do let __k_tr_7 ← (KayoLift.kLift (__kayo_fn_nat_form b)); kayoUnwrapOpt __k_tr_7); KayoLift.kLift (__kayo_fn_nat_sub __k_arg_6 __k_arg_8)); pure (Option.some __k_arg_9)) | (KType.NatMul a b) => (do let __k_arg_11 ← (do let __k_tr_10 ← (KayoLift.kLift (__kayo_fn_nat_form a)); kayoUnwrapOpt __k_tr_10); let __k_arg_13 ← (do let __k_tr_12 ← (KayoLift.kLift (__kayo_fn_nat_form b)); kayoUnwrapOpt __k_tr_12); KayoLift.kLift (__kayo_fn_nat_mul __k_arg_11 __k_arg_13)) | _ => (pure Option.none)) : KayoOpt (Option NatForm_m7tyforms))
termination_by structural t
def __kayo_fn_nat_eq (a : KType) (b : KType) : KayoRes Bool :=
  (do let __k_scrut_2 ← (do let __k_t1_0 ← (KayoLift.kLift (__kayo_fn_nat_form a)); let __k_t2_1 ← (KayoLift.kLift (__kayo_fn_nat_form b)); pure (__k_t1_0, __k_t2_1)); (match __k_scrut_2 with | ((Option.some x), (Option.some y)) => (pure (x == y)) | _ => (pure false)))
def __kayo_fn_ty_list_empty (ts : KTypeList) : Bool :=
  (match ts with | (KTypeList.Nil ) => true | _ => false)
def __kayo_fn_ty_list_next (ts : KTypeList) : (Option (KType × KTypeList)) :=
  (match ts with | (KTypeList.Nil ) => Option.none | (KTypeList.Single t) => (Option.some (t, (KTypeList.Nil ))) | (KTypeList.Cons t rest) => (Option.some (t, rest)))
@[expose] section
mutual
def __kayo_fn_ty_eq (a : KType) (b : KType) : KayoRes Bool :=
  match a with
  | (KType.Generic n xs) => (match b with | (KType.Generic m ys) => (if (n == m) then (KayoLift.kLift (__kayo_fn_ty_list_eq xs ys)) else pure false) | _ => (pure false))
  | (KType.Tuple x xs) => (match b with | (KType.Tuple y ys) => (do let __k_sc_0 ← (KayoLift.kLift (__kayo_fn_ty_eq x y)); if __k_sc_0 then (KayoLift.kLift (__kayo_fn_ty_list_eq xs ys)) else pure false) | _ => (pure false))
  | (KType.MachineStep x) => (match b with | (KType.MachineStep y) => (KayoLift.kLift (__kayo_fn_ty_eq x y)) | _ => (pure false))
  | (KType.MachineTapes x) => (match b with | (KType.MachineTapes y) => (KayoLift.kLift (__kayo_fn_ty_eq x y)) | _ => (pure false))
  | (KType.MachineStates x ss) => (match b with | (KType.MachineStates y ts) => (do let __k_sc_1 ← (KayoLift.kLift (__kayo_fn_ty_eq x y)); if __k_sc_1 then (do let __k_cmp_2 ← (KayoLift.kLift (__kayo_fn_written_states ss)); let __k_cmp_3 ← (KayoLift.kLift (__kayo_fn_written_states ts)); pure (__k_cmp_2 == __k_cmp_3)) else pure false) | _ => (pure false))
  | (KType.NatLit _) | (KType.NatAdd _ _) | (KType.NatSub _ _) | (KType.NatMul _ _) => (KayoLift.kLift (__kayo_fn_nat_eq a b))
  | (KType.Named _) => (if (a == b) then pure true else (if (__kayo_fn_is_nat_type b) then (KayoLift.kLift (__kayo_fn_nat_eq a b)) else pure false))
  | _ => (pure (a == b))
termination_by structural a
def __kayo_fn_ty_list_eq (xs : KTypeList) (ys : KTypeList) : KayoRes Bool :=
  match xs with
  | (KTypeList.Nil ) => (pure (__kayo_fn_ty_list_empty ys))
  | (KTypeList.Single x) => (let __k_scrut_0 := (__kayo_fn_ty_list_next ys); (match __k_scrut_0 with | (Option.some (y, rest)) => (do let __k_sc_1 ← (KayoLift.kLift (__kayo_fn_ty_eq x y)); if __k_sc_1 then (pure (__kayo_fn_ty_list_empty rest)) else pure false) | Option.none => (pure false)))
  | (KTypeList.Cons x xr) => (let __k_scrut_2 := (__kayo_fn_ty_list_next ys); (match __k_scrut_2 with | (Option.some (y, yr)) => (do let __k_sc_3 ← (KayoLift.kLift (__kayo_fn_ty_eq x y)); if __k_sc_3 then (KayoLift.kLift (__kayo_fn_ty_list_eq xr yr)) else pure false) | Option.none => (pure false)))
termination_by structural xs
end
abbrev kayo_ty_eq_mutual_induct := @__kayo_fn_ty_eq.mutual_induct
abbrev kayo_ty_list_eq_mutual_induct := @__kayo_fn_ty_eq.mutual_induct
example : True := by have := @__kayo_fn_ty_eq.eq_def; trivial
example : True := by have := @__kayo_fn_ty_list_eq.eq_def; trivial
example : True := by have := @__kayo_fn_ty_eq.mutual_induct; trivial
end
@[expose] def __kayo_fn_tys_eq (xs : (List KType)) (ys : (List KType)) : KayoRes Bool :=
  (match xs with | [] => (pure (ys == ([] : List KType))) | (x :: xr) => (match ys with | (y :: yr) => (do let __k_sc_0 ← (KayoLift.kLift (__kayo_fn_ty_eq x y)); if __k_sc_0 then (KayoLift.kLift (__kayo_fn_tys_eq xr yr)) else pure false) | [] => (pure false)))
@[expose] def __kayo_fn_param_name (p : KGenericParam) : KayoRes String :=
  (match p with | (KGenericParam.Type n) | (KGenericParam.Bound n _) | (KGenericParam.RefBound n _ _) | (KGenericParam.ConstNat n) | (KGenericParam.ConstNatGe n _) => (pure n))
@[expose] def __kayo_fn_ty_list (ts : (List KType)) : KayoRes KTypeList :=
  (match ts with | [] => (pure KTypeList.Nil) | [t] => (pure (KTypeList.Single t)) | (t :: rest) => (do let __k_ca_0 ← (KayoLift.kLift (__kayo_fn_ty_list rest)); pure (KTypeList.Cons t __k_ca_0)))
@[expose] def __kayo_fn_ty_generic (n : String) (ts : (List KType)) : KayoRes KType :=
  (do let __k_ca_0 ← (KayoLift.kLift (__kayo_fn_ty_list ts)); pure (KType.Generic n __k_ca_0))
@[expose] def __kayo_fn_ty_applied (n : String) (ts : (List KType)) : KayoRes KType :=
  (match ts with | [] => (pure (KType.Named n)) | _ => (KayoLift.kLift (__kayo_fn_ty_generic n ts)))
@[expose] def __kayo_fn_param_least (p : KGenericParam) : KayoRes (Option Int) :=
  (match p with | (KGenericParam.ConstNat _) => (pure (Option.some (0 : Int))) | (KGenericParam.ConstNatGe _ min) => (pure (Option.some min)) | (KGenericParam.Type _) | (KGenericParam.Bound _ _) | (KGenericParam.RefBound _ _ _) => (pure Option.none))
@[expose] def __kayo_fn_bind_args (ps : (List KGenericParam)) (ts : (List KType)) (acc : (KayoMap String KType)) : KayoRes (KayoMap String KType) :=
  (match ps with | [] => (pure acc) | (p :: pr) => (match ts with | [] => (pure acc) | (t :: tr) => (do let __k_arg_1 ← (do let __k_k_0 ← (KayoLift.kLift (__kayo_fn_param_name p)); pure (KayoMap.insert acc __k_k_0 t)); KayoLift.kLift (__kayo_fn_bind_args pr tr __k_arg_1))))
def __kayo_fn_covariant (n : String) : Bool :=
  Id.run ((match n with | "Option" | "List" | "Result" | "Trace" => (pure true) | _ => (pure false)) : Id Bool)
def __kayo_fn_ty_flat_sub (machines : (KayoMap String (List String))) (a : KType) (b : KType) : KayoRes Bool :=
  (do let __k_sc_0 ← (KayoLift.kLift (__kayo_fn_ty_eq (__kayo_fn_plain_machine a) (__kayo_fn_plain_machine b))); if __k_sc_0 then (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_type_states machines a)); let __k_arg_2 ← (KayoLift.kLift (__kayo_fn_type_states machines b)); KayoLift.kLift (__kayo_fn_state_set_sub __k_arg_1 __k_arg_2)) else pure false)
@[expose] section
mutual
def __kayo_fn_ty_list_sub (machines : (KayoMap String (List String))) (xs : KTypeList) (ys : KTypeList) : KayoRes Bool :=
  match xs with
  | (KTypeList.Nil ) => (pure (__kayo_fn_ty_list_empty ys))
  | (KTypeList.Single x) => (let __k_scrut_0 := (__kayo_fn_ty_list_next ys); (match __k_scrut_0 with | (Option.some (y, rest)) => (do let __k_sc_1 ← (KayoLift.kLift (__kayo_fn_ty_sub machines x y)); if __k_sc_1 then (pure (__kayo_fn_ty_list_empty rest)) else pure false) | Option.none => (pure false)))
  | (KTypeList.Cons x xr) => (let __k_scrut_2 := (__kayo_fn_ty_list_next ys); (match __k_scrut_2 with | (Option.some (y, yr)) => (do let __k_sc_3 ← (KayoLift.kLift (__kayo_fn_ty_sub machines x y)); if __k_sc_3 then (KayoLift.kLift (__kayo_fn_ty_list_sub machines xr yr)) else pure false) | Option.none => (pure false)))
termination_by structural xs
def __kayo_fn_ty_sub (machines : (KayoMap String (List String))) (a : KType) (b : KType) : KayoRes Bool :=
  match a with
  | (KType.Tuple x xs) => (match b with | (KType.Tuple y ys) => (do let __k_sc_0 ← (KayoLift.kLift (__kayo_fn_ty_sub machines x y)); if __k_sc_0 then (KayoLift.kLift (__kayo_fn_ty_list_sub machines xs ys)) else pure false) | _ => (pure false))
  | (KType.Generic "Map" (KTypeList.Cons k (KTypeList.Single v))) => (match b with | (KType.Generic "Map" (KTypeList.Cons j (KTypeList.Single w))) => (do let __k_sc_1 ← (KayoLift.kLift (__kayo_fn_ty_eq k j)); if __k_sc_1 then (KayoLift.kLift (__kayo_fn_ty_sub machines v w)) else pure false) | _ => (pure false))
  | (KType.Generic n xs) => (match b with | (KType.Generic m ys) => (if (n == m) then (if (__kayo_fn_covariant n) then (KayoLift.kLift (__kayo_fn_ty_list_sub machines xs ys)) else (KayoLift.kLift (__kayo_fn_ty_list_eq xs ys))) else pure false) | _ => (KayoLift.kLift (__kayo_fn_ty_flat_sub machines a b)))
  | _ => (KayoLift.kLift (__kayo_fn_ty_flat_sub machines a b))
termination_by structural a
end
abbrev kayo_ty_list_sub_mutual_induct := @__kayo_fn_ty_list_sub.mutual_induct
abbrev kayo_ty_sub_mutual_induct := @__kayo_fn_ty_list_sub.mutual_induct
example : True := by have := @__kayo_fn_ty_list_sub.eq_def; trivial
example : True := by have := @__kayo_fn_ty_sub.eq_def; trivial
example : True := by have := @__kayo_fn_ty_list_sub.mutual_induct; trivial
end
@[expose] def __kayo_fn_state_set_join (all : (List String)) (a : (Option (List String))) (b : (Option (List String))) : KayoRes (Option (List String)) :=
  (let __k_scrut_0 := (a, b); (match __k_scrut_0 with | ((Option.some xs), (Option.some ys)) => (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_state_list (KayoConcat.kConcat xs ys))); KayoLift.kLift (__kayo_fn_state_set_of all __k_arg_1)) | _ => (pure Option.none)))
@[expose] def __kayo_fn_state_ids (ns : (List String)) : KayoRes KIdList :=
  (match ns with | [] => (pure KIdList.Nil) | [s] => (pure (KIdList.Single s)) | (s :: rest) => (do let __k_ca_0 ← (KayoLift.kLift (__kayo_fn_state_ids rest)); pure (KIdList.Cons s __k_ca_0)))
@[expose] def __kayo_fn_with_states (t : KType) (ss : (Option (List String))) : KayoRes KType :=
  (match ss with | (Option.some xs) => (do let __k_ca_0 ← (KayoLift.kLift (__kayo_fn_state_ids xs)); pure (KType.MachineStates (__kayo_fn_plain_machine t) __k_ca_0)) | Option.none => (pure (__kayo_fn_plain_machine t)))
def __kayo_fn_ty_flat_join (machines : (KayoMap String (List String))) (a : KType) (b : KType) : KayoRes (Option KType) :=
  (do let __k_if_0 ← (KayoLift.kLift (__kayo_fn_ty_eq (__kayo_fn_plain_machine a) (__kayo_fn_plain_machine b))); if __k_if_0 then (do let __k_arg_4 ← (do let __k_arg_3 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_type_states machines a)); let __k_arg_2 ← (KayoLift.kLift (__kayo_fn_type_states machines b)); KayoLift.kLift (__kayo_fn_state_set_join (KayoMap.getOr machines (__kayo_fn_ty_name a) ([] : List String)) __k_arg_1 __k_arg_2)); KayoLift.kLift (__kayo_fn_with_states a __k_arg_3)); pure (Option.some __k_arg_4)) else (pure Option.none))
@[expose] section
mutual
def __kayo_fn_ty_join (machines : (KayoMap String (List String))) (a : KType) (b : KType) : KayoRes (Option KType) :=
  match a with
  | (KType.Tuple x xs) => kayoFinishOpt ((match b with | (KType.Tuple y ys) => (do let __k_arg_4 ← (do let __k_ca_1 ← (do let __k_tr_0 ← (KayoLift.kLift (__kayo_fn_ty_join machines x y)); kayoUnwrapOpt __k_tr_0); let __k_ca_3 ← (do let __k_tr_2 ← (KayoLift.kLift (__kayo_fn_ty_list_join machines xs ys)); kayoUnwrapOpt __k_tr_2); pure (KType.Tuple __k_ca_1 __k_ca_3)); pure (Option.some __k_arg_4)) | _ => (pure Option.none)) : KayoOpt (Option KType))
  | (KType.Generic "Map" (KTypeList.Cons k (KTypeList.Single v))) => kayoFinishOpt ((match b with | (KType.Generic "Map" (KTypeList.Cons j (KTypeList.Single w))) => (do let __k_if_5 ← (KayoLift.kLift (__kayo_fn_ty_eq k j)); if __k_if_5 then (do let __k_arg_10 ← (do let __k_ca_9 ← (do let __k_ca_8 ← (do let __k_ca_7 ← (do let __k_tr_6 ← (KayoLift.kLift (__kayo_fn_ty_join machines v w)); kayoUnwrapOpt __k_tr_6); pure (KTypeList.Single __k_ca_7)); pure (KTypeList.Cons k __k_ca_8)); pure (KType.Generic "Map" __k_ca_9)); pure (Option.some __k_arg_10)) else (pure Option.none)) | _ => (pure Option.none)) : KayoOpt (Option KType))
  | (KType.Generic n xs) => kayoFinishOpt ((match b with | (KType.Generic m ys) => (do let __k_if_11 ← (if (n == m) then (pure (__kayo_fn_covariant n)) else pure false); if __k_if_11 then (do let __k_arg_14 ← (do let __k_ca_13 ← (do let __k_tr_12 ← (KayoLift.kLift (__kayo_fn_ty_list_join machines xs ys)); kayoUnwrapOpt __k_tr_12); pure (KType.Generic n __k_ca_13)); pure (Option.some __k_arg_14)) else (do let __k_if_15 ← (if (n == m) then (KayoLift.kLift (__kayo_fn_ty_list_eq xs ys)) else pure false); if __k_if_15 then (pure (Option.some a)) else (pure Option.none))) | _ => (KayoLift.kLift (__kayo_fn_ty_flat_join machines a b))) : KayoOpt (Option KType))
  | _ => kayoFinishOpt ((KayoLift.kLift (__kayo_fn_ty_flat_join machines a b)) : KayoOpt (Option KType))
termination_by structural a
def __kayo_fn_ty_list_join (machines : (KayoMap String (List String))) (xs : KTypeList) (ys : KTypeList) : KayoRes (Option KTypeList) :=
  match xs with
  | (KTypeList.Nil ) => kayoFinishOpt ((if (__kayo_fn_ty_list_empty ys) then (pure (Option.some xs)) else (pure Option.none)) : KayoOpt (Option KTypeList))
  | (KTypeList.Single x) => kayoFinishOpt ((let __k_scrut_0 := (__kayo_fn_ty_list_next ys); (match __k_scrut_0 with | (Option.some (y, (KTypeList.Nil ))) => (do let __k_arg_3 ← (do let __k_ca_2 ← (do let __k_tr_1 ← (KayoLift.kLift (__kayo_fn_ty_join machines x y)); kayoUnwrapOpt __k_tr_1); pure (KTypeList.Single __k_ca_2)); pure (Option.some __k_arg_3)) | _ => (pure Option.none))) : KayoOpt (Option KTypeList))
  | (KTypeList.Cons x xr) => kayoFinishOpt ((let __k_scrut_4 := (__kayo_fn_ty_list_next ys); (match __k_scrut_4 with | (Option.some (y, yr)) => (do let __k_arg_9 ← (do let __k_ca_6 ← (do let __k_tr_5 ← (KayoLift.kLift (__kayo_fn_ty_join machines x y)); kayoUnwrapOpt __k_tr_5); let __k_ca_8 ← (do let __k_tr_7 ← (KayoLift.kLift (__kayo_fn_ty_list_join machines xr yr)); kayoUnwrapOpt __k_tr_7); pure (KTypeList.Cons __k_ca_6 __k_ca_8)); pure (Option.some __k_arg_9)) | Option.none => (pure Option.none))) : KayoOpt (Option KTypeList))
termination_by structural xs
end
abbrev kayo_ty_join_mutual_induct := @__kayo_fn_ty_join.mutual_induct
abbrev kayo_ty_list_join_mutual_induct := @__kayo_fn_ty_join.mutual_induct
example : True := by have := @__kayo_fn_ty_join.eq_def; trivial
example : True := by have := @__kayo_fn_ty_list_join.eq_def; trivial
example : True := by have := @__kayo_fn_ty_join.mutual_induct; trivial
end
def __kayo_fn_states_kept (xs : (List String)) (ys : (List String)) (member : Bool) : KayoRes (List String) :=
  (match xs with | [] => (pure ([] : List String)) | (x :: rest) => (do let __k_if_1 ← (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_fn_state_set_mem x ys)); pure (__k_cmp_0 == member)); if __k_if_1 then (do let __k_b_2 ← (KayoLift.kLift (__kayo_fn_states_kept rest ys member)); pure (KayoConcat.kConcat [x] __k_b_2)) else (KayoLift.kLift (__kayo_fn_states_kept rest ys member))))
@[expose] def __kayo_fn_state_set_inter (a : (Option (List String))) (b : (Option (List String))) : KayoRes (Option (List String)) :=
  (let __k_scrut_0 := (a, b); (match __k_scrut_0 with | (Option.none, _) => (pure b) | (_, Option.none) => (pure a) | ((Option.some xs), (Option.some ys)) => (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_states_kept xs ys true)); pure (Option.some __k_arg_1))))
def __kayo_fn_nat_least (ts : (List (String × Int))) (bounds : (KayoMap String Int)) (acc : Int) : KayoRes Int :=
  (match ts with | [] => (pure acc) | ((x, k) :: rest) => (do let __k_arg_1 ← (do let __k_b_0 ← (KayoLift.kLift (KayoInt.kMul k (KayoMap.getOr bounds x (0 : Int)))); KayoLift.kLift (KayoInt.kAdd acc __k_b_0)); KayoLift.kLift (__kayo_fn_nat_least rest bounds __k_arg_1)))
def __kayo_fn_nat_monotone (ts : (List (String × Int))) : KayoRes Bool :=
  (match ts with | [] => (pure true) | ((_, k) :: rest) => (if (decide (k >= (0 : Int))) then (KayoLift.kLift (__kayo_fn_nat_monotone rest)) else pure false))
@[expose] def __kayo_fn_nat_ge (form : NatForm_m7tyforms) (min : Int) (bounds : (KayoMap String Int)) : KayoRes Bool :=
  (do let __k_sc_0 ← (KayoLift.kLift (__kayo_fn_nat_monotone (form).terms)); if __k_sc_0 then (do let __k_cmp_1 ← (KayoLift.kLift (__kayo_fn_nat_least (form).terms bounds (form).constant)); pure (decide (__k_cmp_1 >= min))) else pure false)
def __kayo_fn_nat_names_bound (ts : (List (String × Int))) (bounds : (KayoMap String Int)) : KayoRes Bool :=
  (match ts with | [] => (pure true) | ((x, _) :: rest) => (if (KayoMap.contains bounds x) then (KayoLift.kLift (__kayo_fn_nat_names_bound rest bounds)) else pure false))
def __kayo_fn_arg_fits (p : KGenericParam) (t : KType) (bounds : (KayoMap String Int)) : KayoRes Bool :=
  (do let __k_scrut_0 ← (KayoLift.kLift (__kayo_fn_param_least p)); (match __k_scrut_0 with | (Option.some min) => (do let __k_scrut_1 ← (KayoLift.kLift (__kayo_fn_nat_form t)); (match __k_scrut_1 with | (Option.some form) => (do let __k_sc_2 ← (KayoLift.kLift (__kayo_fn_nat_names_bound (form).terms bounds)); if __k_sc_2 then (KayoLift.kLift (__kayo_fn_nat_ge form min bounds)) else pure false) | Option.none => (pure false))) | Option.none => (if (!(__kayo_fn_is_nat_type t)) then (match t with | (KType.Named n) => (pure (!(KayoMap.contains bounds n))) | _ => (pure true)) else pure false)))
@[expose] def __kayo_fn_args_fit (ps : (List KGenericParam)) (ts : (List KType)) (bounds : (KayoMap String Int)) : KayoRes Bool :=
  (match ps with | [] => (pure (ts == ([] : List KType))) | (p :: pr) => (match ts with | [] => (pure false) | (t :: tr) => (do let __k_sc_0 ← (KayoLift.kLift (__kayo_fn_arg_fits p t bounds)); if __k_sc_0 then (KayoLift.kLift (__kayo_fn_args_fit pr tr bounds)) else pure false)))
def __kayo_fn_stateless (machines : (KayoMap String (List String))) (t : KType) : KayoRes KType :=
  (if ((KayoMap.getOr machines (__kayo_fn_ty_name t) ([] : List String)) == ([] : List String)) then (pure t) else (KayoLift.kLift (__kayo_fn_with_states t (Option.some ([] : List String)))))
@[expose] section
mutual
def __kayo_fn_ty_list_unreached (machines : (KayoMap String (List String))) (ts : KTypeList) : KayoRes KTypeList :=
  match ts with
  | (KTypeList.Nil ) => (pure KTypeList.Nil)
  | (KTypeList.Single t) => (do let __k_ca_0 ← (KayoLift.kLift (__kayo_fn_ty_unreached machines t)); pure (KTypeList.Single __k_ca_0))
  | (KTypeList.Cons t rest) => (do let __k_ca_1 ← (KayoLift.kLift (__kayo_fn_ty_unreached machines t)); let __k_ca_2 ← (KayoLift.kLift (__kayo_fn_ty_list_unreached machines rest)); pure (KTypeList.Cons __k_ca_1 __k_ca_2))
termination_by structural ts
def __kayo_fn_ty_unreached (machines : (KayoMap String (List String))) (t : KType) : KayoRes KType :=
  match t with
  | (KType.Tuple a ts) => (do let __k_ca_0 ← (KayoLift.kLift (__kayo_fn_ty_unreached machines a)); let __k_ca_1 ← (KayoLift.kLift (__kayo_fn_ty_list_unreached machines ts)); pure (KType.Tuple __k_ca_0 __k_ca_1))
  | (KType.Generic "Map" (KTypeList.Cons k (KTypeList.Single v))) => (do let __k_ca_4 ← (do let __k_ca_3 ← (do let __k_ca_2 ← (KayoLift.kLift (__kayo_fn_ty_unreached machines v)); pure (KTypeList.Single __k_ca_2)); pure (KTypeList.Cons k __k_ca_3)); pure (KType.Generic "Map" __k_ca_4))
  | (KType.Generic n ts) => (if (__kayo_fn_covariant n) then (do let __k_ca_5 ← (KayoLift.kLift (__kayo_fn_ty_list_unreached machines ts)); pure (KType.Generic n __k_ca_5)) else (KayoLift.kLift (__kayo_fn_stateless machines t)))
  | _ => (KayoLift.kLift (__kayo_fn_stateless machines t))
termination_by structural t
end
abbrev kayo_ty_list_unreached_mutual_induct := @__kayo_fn_ty_list_unreached.mutual_induct
abbrev kayo_ty_unreached_mutual_induct := @__kayo_fn_ty_list_unreached.mutual_induct
example : True := by have := @__kayo_fn_ty_list_unreached.eq_def; trivial
example : True := by have := @__kayo_fn_ty_unreached.eq_def; trivial
example : True := by have := @__kayo_fn_ty_list_unreached.mutual_induct; trivial
end
@[expose] def __kayo_fn_state_set_diff (all : (List String)) (a : (Option (List String))) (b : (List String)) : KayoRes (Option (List String)) :=
  (match a with | (Option.some xs) => (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_states_kept xs b false)); pure (Option.some __k_arg_0)) | Option.none => (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_states_kept all b false)); KayoLift.kLift (__kayo_fn_state_set_of all __k_arg_1)))
@[expose] def __kayo_fn_ty_fn (ps : (List KType)) (ret : KType) : KayoRes KType :=
  (KayoLift.kLift (__kayo_fn_ty_generic "->" (KayoConcat.kConcat ps [ret])))
@[expose] def __kayo_fn_tys_sub (machines : (KayoMap String (List String))) (xs : (List KType)) (ys : (List KType)) : KayoRes Bool :=
  (match xs with | [] => (pure (ys == ([] : List KType))) | (x :: xr) => (match ys with | (y :: yr) => (do let __k_sc_0 ← (KayoLift.kLift (__kayo_fn_ty_sub machines x y)); if __k_sc_0 then (KayoLift.kLift (__kayo_fn_tys_sub machines xr yr)) else pure false) | [] => (pure false)))
def __kayo_fn_nat_term_type (x : String) (k : Int) : KType :=
  (if (k == (1 : Int)) then (KType.Named x) else (KType.NatMul (KType.NatLit k) (KType.Named x)))
def __kayo_fn_nat_sum_type (ts : (List (String × Int))) (acc : KType) : KayoRes KType :=
  (match ts with | [] => (pure acc) | ((x, k) :: rest) => (KayoLift.kLift (__kayo_fn_nat_sum_type rest (KType.NatAdd acc (__kayo_fn_nat_term_type x k)))))
@[expose] def __kayo_fn_nat_type (form : NatForm_m7tyforms) : KayoRes KType :=
  (let __k_scrut_0 := (form).terms; (match __k_scrut_0 with | [] => (pure (KType.NatLit (form).constant)) | ((x, k) :: rest) => (do let __k_lv_1 ← (KayoLift.kLift (__kayo_fn_nat_sum_type rest (__kayo_fn_nat_term_type x k))); (let sum := __k_lv_1; (if ((form).constant == (0 : Int)) then (pure sum) else (if (decide ((form).constant < (0 : Int))) then (do let __k_ca_3 ← (do let __k_ca_2 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (form).constant)); pure (KType.NatLit __k_ca_2)); pure (KType.NatSub sum __k_ca_3)) else (pure (KType.NatAdd sum (KType.NatLit (form).constant)))))))))

end KayoSpec
