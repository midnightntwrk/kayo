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
@[expose] def __kayo_fn_param_name (p : KGenericParam) : KayoRes String :=
  (match p with | (KGenericParam.Type n) | (KGenericParam.Bound n _) | (KGenericParam.RefBound n _ _) | (KGenericParam.ConstNat n) | (KGenericParam.ConstNatGe n _) => (pure n))
@[expose] def __kayo_fn_ty_list (ts : (List KType)) : KayoRes KTypeList :=
  (match ts with | [] => (pure KTypeList.Nil) | [t] => (pure (KTypeList.Single t)) | (t :: rest) => (do let __k_ca_0 ← (KayoLift.kLift (__kayo_fn_ty_list rest)); pure (KTypeList.Cons t __k_ca_0)))
@[expose] def __kayo_fn_ty_generic (n : String) (ts : (List KType)) : KayoRes KType :=
  (do let __k_ca_0 ← (KayoLift.kLift (__kayo_fn_ty_list ts)); pure (KType.Generic n __k_ca_0))
@[expose] def __kayo_fn_ty_applied (n : String) (ts : (List KType)) : KayoRes KType :=
  (match ts with | [] => (pure (KType.Named n)) | _ => (KayoLift.kLift (__kayo_fn_ty_generic n ts)))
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
def __kayo_fn_nat_least (ts : (List (String × Int))) (bounds : (KayoMap String Int)) (acc : Int) : KayoRes Int :=
  (match ts with | [] => (pure acc) | ((x, k) :: rest) => (do let __k_arg_1 ← (do let __k_b_0 ← (KayoLift.kLift (KayoInt.kMul k (KayoMap.getOr bounds x (0 : Int)))); KayoLift.kLift (KayoInt.kAdd acc __k_b_0)); KayoLift.kLift (__kayo_fn_nat_least rest bounds __k_arg_1)))
def __kayo_fn_nat_monotone (ts : (List (String × Int))) : KayoRes Bool :=
  (match ts with | [] => (pure true) | ((_, k) :: rest) => (if (decide (k >= (0 : Int))) then (KayoLift.kLift (__kayo_fn_nat_monotone rest)) else pure false))
@[expose] def __kayo_fn_nat_ge (form : NatForm_m7tyforms) (min : Int) (bounds : (KayoMap String Int)) : KayoRes Bool :=
  (do let __k_sc_0 ← (KayoLift.kLift (__kayo_fn_nat_monotone (form).terms)); if __k_sc_0 then (do let __k_cmp_1 ← (KayoLift.kLift (__kayo_fn_nat_least (form).terms bounds (form).constant)); pure (decide (__k_cmp_1 >= min))) else pure false)
def __kayo_fn_nat_names_bound (ts : (List (String × Int))) (bounds : (KayoMap String Int)) : KayoRes Bool :=
  (match ts with | [] => (pure true) | ((x, _) :: rest) => (if (KayoMap.contains bounds x) then (KayoLift.kLift (__kayo_fn_nat_names_bound rest bounds)) else pure false))
@[expose] def __kayo_fn_param_least (p : KGenericParam) : KayoRes (Option Int) :=
  (match p with | (KGenericParam.ConstNat _) => (pure (Option.some (0 : Int))) | (KGenericParam.ConstNatGe _ min) => (pure (Option.some min)) | (KGenericParam.Type _) | (KGenericParam.Bound _ _) | (KGenericParam.RefBound _ _ _) => (pure Option.none))
def __kayo_fn_arg_fits (p : KGenericParam) (t : KType) (bounds : (KayoMap String Int)) : KayoRes Bool :=
  (do let __k_scrut_0 ← (KayoLift.kLift (__kayo_fn_param_least p)); (match __k_scrut_0 with | (Option.some min) => (do let __k_scrut_1 ← (KayoLift.kLift (__kayo_fn_nat_form t)); (match __k_scrut_1 with | (Option.some form) => (do let __k_sc_2 ← (KayoLift.kLift (__kayo_fn_nat_names_bound (form).terms bounds)); if __k_sc_2 then (KayoLift.kLift (__kayo_fn_nat_ge form min bounds)) else pure false) | Option.none => (pure false))) | Option.none => (if (!(__kayo_fn_is_nat_type t)) then (match t with | (KType.Named n) => (pure (!(KayoMap.contains bounds n))) | _ => (pure true)) else pure false)))
@[expose] def __kayo_fn_args_fit (ps : (List KGenericParam)) (ts : (List KType)) (bounds : (KayoMap String Int)) : KayoRes Bool :=
  (match ps with | [] => (pure (ts == ([] : List KType))) | (p :: pr) => (match ts with | [] => (pure false) | (t :: tr) => (do let __k_sc_0 ← (KayoLift.kLift (__kayo_fn_arg_fits p t bounds)); if __k_sc_0 then (KayoLift.kLift (__kayo_fn_args_fit pr tr bounds)) else pure false)))
def __kayo_fn_nat_term_type (x : String) (k : Int) : KType :=
  (if (k == (1 : Int)) then (KType.Named x) else (KType.NatMul (KType.NatLit k) (KType.Named x)))
def __kayo_fn_nat_sum_type (ts : (List (String × Int))) (acc : KType) : KayoRes KType :=
  (match ts with | [] => (pure acc) | ((x, k) :: rest) => (KayoLift.kLift (__kayo_fn_nat_sum_type rest (KType.NatAdd acc (__kayo_fn_nat_term_type x k)))))
@[expose] def __kayo_fn_nat_type (form : NatForm_m7tyforms) : KayoRes KType :=
  (let __k_scrut_0 := (form).terms; (match __k_scrut_0 with | [] => (pure (KType.NatLit (form).constant)) | ((x, k) :: rest) => (do let __k_lv_1 ← (KayoLift.kLift (__kayo_fn_nat_sum_type rest (__kayo_fn_nat_term_type x k))); (let sum := __k_lv_1; (if ((form).constant == (0 : Int)) then (pure sum) else (if (decide ((form).constant < (0 : Int))) then (do let __k_ca_3 ← (do let __k_ca_2 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (form).constant)); pure (KType.NatLit __k_ca_2)); pure (KType.NatSub sum __k_ca_3)) else (pure (KType.NatAdd sum (KType.NatLit (form).constant)))))))))
@[expose] def __kayo_fn_bind_args (ps : (List KGenericParam)) (ts : (List KType)) (acc : (KayoMap String KType)) : KayoRes (KayoMap String KType) :=
  (match ps with | [] => (pure acc) | (p :: pr) => (match ts with | [] => (pure acc) | (t :: tr) => (do let __k_arg_1 ← (do let __k_k_0 ← (KayoLift.kLift (__kayo_fn_param_name p)); pure (KayoMap.insert acc __k_k_0 t)); KayoLift.kLift (__kayo_fn_bind_args pr tr __k_arg_1))))
@[expose] def __kayo_fn_ty_fn (ps : (List KType)) (ret : KType) : KayoRes KType :=
  (KayoLift.kLift (__kayo_fn_ty_generic "->" (KayoConcat.kConcat ps [ret])))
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
  | (KType.NatAdd a b) => (do let __k_ca_5 ← (KayoLift.kLift (__kayo_fn_ty_subst a subst)); let __k_ca_6 ← (KayoLift.kLift (__kayo_fn_ty_subst b subst)); pure (KType.NatAdd __k_ca_5 __k_ca_6))
  | (KType.NatSub a b) => (do let __k_ca_7 ← (KayoLift.kLift (__kayo_fn_ty_subst a subst)); let __k_ca_8 ← (KayoLift.kLift (__kayo_fn_ty_subst b subst)); pure (KType.NatSub __k_ca_7 __k_ca_8))
  | (KType.NatMul a b) => (do let __k_ca_9 ← (KayoLift.kLift (__kayo_fn_ty_subst a subst)); let __k_ca_10 ← (KayoLift.kLift (__kayo_fn_ty_subst b subst)); pure (KType.NatMul __k_ca_9 __k_ca_10))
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
def __kayo_fn_state_keys (es : (List (String × Bool))) : KayoRes (List String) :=
  (match es with | [] => (pure ([] : List String)) | ((n, _) :: rest) => (do let __k_b_0 ← (KayoLift.kLift (__kayo_fn_state_keys rest)); pure (KayoConcat.kConcat [n] __k_b_0)))
def __kayo_fn_state_marks (ns : (List String)) (acc : (KayoMap String Bool)) : KayoRes (KayoMap String Bool) :=
  (match ns with | [] => (pure acc) | (n :: rest) => (KayoLift.kLift (__kayo_fn_state_marks rest (KayoMap.insert acc n true))))
@[expose] def __kayo_fn_state_set (ns : (List String)) : KayoRes StateSet :=
  (do let __k_sf_2 ← (do let __k_arg_1 ← (do let __k_m_0 ← (KayoLift.kLift (__kayo_fn_state_marks ns (KayoMap.empty : KayoMap String Bool))); pure (__k_m_0).entries); KayoLift.kLift (__kayo_fn_state_keys __k_arg_1)); pure ({ names := __k_sf_2 } : StateSet))

end KayoSpec
