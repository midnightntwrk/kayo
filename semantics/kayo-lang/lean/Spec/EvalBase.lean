module
public import Spec.Types
public import Spec.Ast
public import Spec.Helpers

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace KayoSpec
inductive CfgAction where
  | Ctor : String → String → (List UInt64) → CfgAction
  | UnitCtor : String → String → CfgAction
  | Pass : UInt64 → CfgAction
  | OptNone : CfgAction
  | OptSome : CfgAction
  | ListNil : CfgAction
  | ListSingle : CfgAction
  | ListSnoc : CfgAction
  | ListSnocSep : CfgAction
inductive CfgSym where
  | Lit : String → CfgSym
  | Tok : String → CfgSym
  | Nt : String → CfgSym
structure CfgRule where
  lhs : String
  rhs : (List CfgSym)
  action : CfgAction
  prec : Int
  assoc : String
structure ObjTokSpec where
  name : String
  ty : (Option KType)
  pat : String
  scope : String
  is_skip : Bool
structure ObjGrammar where
  start_nt : String
  toks : (List ObjTokSpec)
  rules : (List CfgRule)
  tok_prec : (KayoMap String (Int × String))
  lits : (KayoSet String)
  highlight_lits : (KayoSet String)
  lit_list : (List String)
inductive LrAction where
  | Shift : UInt64 → LrAction
  | Reduce : UInt64 → LrAction
  | Accept : LrAction
  | Conflict : LrAction
structure LrTable where
  rules : (List CfgRule)
  action : (KayoMap (UInt64 × String) LrAction)
  goto : (KayoMap (UInt64 × String) UInt64)

end KayoSpec
end

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace KayoSpec
def __kayo_canon_CfgAction (x : CfgAction) : String :=
  match x with
  | .Ctor a0 a1 a2 => "ctor(CfgAction::Ctor(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .UnitCtor a0 a1 => "ctor(CfgAction::UnitCtor(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Pass a0 => "ctor(CfgAction::Pass(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .OptNone => "ctor(CfgAction::OptNone" ++ String.intercalate ", " [] ++ ")"
  | .OptSome => "ctor(CfgAction::OptSome" ++ String.intercalate ", " [] ++ ")"
  | .ListNil => "ctor(CfgAction::ListNil" ++ String.intercalate ", " [] ++ ")"
  | .ListSingle => "ctor(CfgAction::ListSingle" ++ String.intercalate ", " [] ++ ")"
  | .ListSnoc => "ctor(CfgAction::ListSnoc" ++ String.intercalate ", " [] ++ ")"
  | .ListSnocSep => "ctor(CfgAction::ListSnocSep" ++ String.intercalate ", " [] ++ ")"
instance : KayoCanon CfgAction := ⟨__kayo_canon_CfgAction⟩
instance : Repr CfgAction where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_CfgAction : CfgAction → Nat
  | .Ctor _ _ _ => 0
  | .UnitCtor _ _ => 1
  | .Pass _ => 2
  | .OptNone => 3
  | .OptSome => 4
  | .ListNil => 5
  | .ListSingle => 6
  | .ListSnoc => 7
  | .ListSnocSep => 8
def __kayo_cmp_CfgAction (x y : CfgAction) : Ordering :=
  match x with
  | .Ctor a0 a1 a2 => match y with | .Ctor b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 0 (__kayo_tag_CfgAction y)
  | .UnitCtor a0 a1 => match y with | .UnitCtor b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_CfgAction y)
  | .Pass a0 => match y with | .Pass b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_CfgAction y)
  | .OptNone => match y with | .OptNone => Ordering.eq | _ => compare 3 (__kayo_tag_CfgAction y)
  | .OptSome => match y with | .OptSome => Ordering.eq | _ => compare 4 (__kayo_tag_CfgAction y)
  | .ListNil => match y with | .ListNil => Ordering.eq | _ => compare 5 (__kayo_tag_CfgAction y)
  | .ListSingle => match y with | .ListSingle => Ordering.eq | _ => compare 6 (__kayo_tag_CfgAction y)
  | .ListSnoc => match y with | .ListSnoc => Ordering.eq | _ => compare 7 (__kayo_tag_CfgAction y)
  | .ListSnocSep => match y with | .ListSnocSep => Ordering.eq | _ => compare 8 (__kayo_tag_CfgAction y)
instance : KayoCmp CfgAction := ⟨__kayo_cmp_CfgAction⟩
instance : BEq CfgAction := ⟨fun x y => __kayo_cmp_CfgAction x y == .eq⟩
instance : KayoKeyOrd CfgAction := ⟨fun x y => __kayo_cmp_CfgAction x y == .lt⟩
def __kayo_canon_CfgSym (x : CfgSym) : String :=
  match x with
  | .Lit a0 => "ctor(CfgSym::Lit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Tok a0 => "ctor(CfgSym::Tok(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Nt a0 => "ctor(CfgSym::Nt(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon CfgSym := ⟨__kayo_canon_CfgSym⟩
instance : Repr CfgSym where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_CfgSym : CfgSym → Nat
  | .Lit _ => 0
  | .Tok _ => 1
  | .Nt _ => 2
def __kayo_cmp_CfgSym (x y : CfgSym) : Ordering :=
  match x with
  | .Lit a0 => match y with | .Lit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_CfgSym y)
  | .Tok a0 => match y with | .Tok b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_CfgSym y)
  | .Nt a0 => match y with | .Nt b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_CfgSym y)
instance : KayoCmp CfgSym := ⟨__kayo_cmp_CfgSym⟩
instance : BEq CfgSym := ⟨fun x y => __kayo_cmp_CfgSym x y == .eq⟩
instance : KayoKeyOrd CfgSym := ⟨fun x y => __kayo_cmp_CfgSym x y == .lt⟩
def __kayo_canon_CfgRule (x : CfgRule) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 => "struct(CfgRule{" ++ String.intercalate ", " [("action: " ++ (KayoCanon.kCanon a2)), ("assoc: " ++ (KayoCanon.kCanon a4)), ("lhs: " ++ (KayoCanon.kCanon a0)), ("prec: " ++ (KayoCanon.kCanon a3)), ("rhs: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon CfgRule := ⟨__kayo_canon_CfgRule⟩
instance : Repr CfgRule where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_CfgRule (x y : CfgRule) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 => match y with | .mk b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp CfgRule := ⟨__kayo_cmp_CfgRule⟩
instance : BEq CfgRule := ⟨fun x y => __kayo_cmp_CfgRule x y == .eq⟩
instance : KayoKeyOrd CfgRule := ⟨fun x y => __kayo_cmp_CfgRule x y == .lt⟩
def __kayo_canon_ObjTokSpec (x : ObjTokSpec) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 => "struct(ObjTokSpec{" ++ String.intercalate ", " [("is_skip: " ++ (KayoCanon.kCanon a4)), ("name: " ++ (KayoCanon.kCanon a0)), ("pat: " ++ (KayoCanon.kCanon a2)), ("scope: " ++ (KayoCanon.kCanon a3)), ("ty: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon ObjTokSpec := ⟨__kayo_canon_ObjTokSpec⟩
instance : Repr ObjTokSpec where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_ObjTokSpec (x y : ObjTokSpec) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 => match y with | .mk b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp ObjTokSpec := ⟨__kayo_cmp_ObjTokSpec⟩
instance : BEq ObjTokSpec := ⟨fun x y => __kayo_cmp_ObjTokSpec x y == .eq⟩
instance : KayoKeyOrd ObjTokSpec := ⟨fun x y => __kayo_cmp_ObjTokSpec x y == .lt⟩
def __kayo_canon_ObjGrammar (x : ObjGrammar) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 => "struct(ObjGrammar{" ++ String.intercalate ", " [("highlight_lits: " ++ (KayoCanon.kCanon a5)), ("lit_list: " ++ (KayoCanon.kCanon a6)), ("lits: " ++ (KayoCanon.kCanon a4)), ("rules: " ++ (KayoCanon.kCanon a2)), ("start_nt: " ++ (KayoCanon.kCanon a0)), ("tok_prec: " ++ (KayoCanon.kCanon a3)), ("toks: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon ObjGrammar := ⟨__kayo_canon_ObjGrammar⟩
instance : Repr ObjGrammar where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_ObjGrammar (x y : ObjGrammar) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (KayoCmp.kCmp a6 b6) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp ObjGrammar := ⟨__kayo_cmp_ObjGrammar⟩
instance : BEq ObjGrammar := ⟨fun x y => __kayo_cmp_ObjGrammar x y == .eq⟩
instance : KayoKeyOrd ObjGrammar := ⟨fun x y => __kayo_cmp_ObjGrammar x y == .lt⟩
def __kayo_canon_LrAction (x : LrAction) : String :=
  match x with
  | .Shift a0 => "ctor(LrAction::Shift(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Reduce a0 => "ctor(LrAction::Reduce(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Accept => "ctor(LrAction::Accept" ++ String.intercalate ", " [] ++ ")"
  | .Conflict => "ctor(LrAction::Conflict" ++ String.intercalate ", " [] ++ ")"
instance : KayoCanon LrAction := ⟨__kayo_canon_LrAction⟩
instance : Repr LrAction where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_LrAction : LrAction → Nat
  | .Shift _ => 0
  | .Reduce _ => 1
  | .Accept => 2
  | .Conflict => 3
def __kayo_cmp_LrAction (x y : LrAction) : Ordering :=
  match x with
  | .Shift a0 => match y with | .Shift b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_LrAction y)
  | .Reduce a0 => match y with | .Reduce b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_LrAction y)
  | .Accept => match y with | .Accept => Ordering.eq | _ => compare 2 (__kayo_tag_LrAction y)
  | .Conflict => match y with | .Conflict => Ordering.eq | _ => compare 3 (__kayo_tag_LrAction y)
instance : KayoCmp LrAction := ⟨__kayo_cmp_LrAction⟩
instance : BEq LrAction := ⟨fun x y => __kayo_cmp_LrAction x y == .eq⟩
instance : KayoKeyOrd LrAction := ⟨fun x y => __kayo_cmp_LrAction x y == .lt⟩
def __kayo_canon_LrTable (x : LrTable) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(LrTable{" ++ String.intercalate ", " [("action: " ++ (KayoCanon.kCanon a1)), ("goto: " ++ (KayoCanon.kCanon a2)), ("rules: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon LrTable := ⟨__kayo_canon_LrTable⟩
instance : Repr LrTable where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_LrTable (x y : LrTable) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp LrTable := ⟨__kayo_cmp_LrTable⟩
instance : BEq LrTable := ⟨fun x y => __kayo_cmp_LrTable x y == .eq⟩
instance : KayoKeyOrd LrTable := ⟨fun x y => __kayo_cmp_LrTable x y == .lt⟩

end KayoSpec
end

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace KayoSpec
def __kayo_fn_add_lit (lit : String) (lits : (KayoSet String)) (lit_list : (List String)) : ((KayoSet String) × (List String)) :=
  Id.run ((if (KayoSet.contains lits lit) then (pure (lits, lit_list)) else (pure ((KayoSet.insert lits lit), (lit_list ++ [lit])))) : Id ((KayoSet String) × (List String)))
def __kayo_fn_add_lr0_items_for_nt (rules : (List CfgRule)) (idx : UInt64) (nt : String) (seen : (KayoSet (UInt64 × UInt64))) (queue : (List (UInt64 × UInt64))) : KayoRes ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))) :=
  (match rules with | [] => (pure (seen, queue)) | (r :: rest) => (if ((r).lhs == nt) then (let it := (idx, (0 : UInt64)); (if (KayoSet.contains seen it) then (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kAdd idx (1 : UInt64))); KayoLift.kLift (__kayo_fn_add_lr0_items_for_nt rest __k_arg_1 nt seen queue)) else (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kAdd idx (1 : UInt64))); KayoLift.kLift (__kayo_fn_add_lr0_items_for_nt rest __k_arg_2 nt (KayoSet.insert seen it) (queue ++ [it]))))) else (do let __k_arg_3 ← (KayoLift.kLift (KayoInt.kAdd idx (1 : UInt64))); KayoLift.kLift (__kayo_fn_add_lr0_items_for_nt rest __k_arg_3 nt seen queue))))
def __kayo_fn_all_syms_nullable (syms : (List CfgSym)) (nullable : (KayoSet String)) : Bool :=
  Id.run ((match syms with | [] => (pure true) | ((CfgSym.Nt n) :: rest) => (if (KayoSet.contains nullable n) then (pure (__kayo_fn_all_syms_nullable rest nullable)) else pure false) | _ => (pure false)) : Id Bool)
def __kayo_fn_apply_cfg_action (act : CfgAction) (popped : (List KVal)) : (Option KVal) :=
  Id.run ((match act with | (CfgAction.Ctor en vn idxs) => (do let __k_arg_4 ← (do let __k_ca_3 ← (do let __k_fl_0 ← (pure idxs); let __k_fi_1 ← (pure ([] : List KVal)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let i := __fold_el_1; (pure (__fold_acc_0 ++ [(kayoListGetOr popped i KVal.Unit)])))) __k_fi_1); pure (KVal.Ctor en vn __k_ca_3)); pure (Option.some __k_arg_4)) | (CfgAction.UnitCtor en vn) => (pure (Option.some (KVal.Ctor en vn ([] : List KVal)))) | (CfgAction.Pass i) => (pure (kayoListGet popped i)) | (CfgAction.OptNone ) => (pure (Option.some KVal.NoneVal)) | (CfgAction.OptSome ) => (pure (Option.some (KVal.SomeVal (kayoListGetOr popped (0 : UInt64) KVal.Unit)))) | (CfgAction.ListNil ) => (pure (Option.some (KVal.List ([] : List KVal)))) | (CfgAction.ListSingle ) => (pure (Option.some (KVal.List [(kayoListGetOr popped (0 : UInt64) KVal.Unit)]))) | (CfgAction.ListSnoc ) => (match popped with | ((KVal.List xs) :: [v]) => (pure (Option.some (KVal.List (xs ++ [v])))) | _ => (pure Option.none)) | (CfgAction.ListSnocSep ) => (match popped with | ((KVal.List xs) :: (_ :: [v])) => (pure (Option.some (KVal.List (xs ++ [v])))) | _ => (pure Option.none))) : Id (Option KVal))
@[expose] def __kayo_fn_euclid_mod (n : Int) (m : Int) : Int :=
  (if (m == (0 : Int)) then n else ((n : Int) % m))
@[expose] def __kayo_checked_euclid_mod (n : Int) (m : Int) : KayoRes Int :=
  (if (m == (0 : Int)) then (pure n) else (KayoLift.kLift (KayoInt.kRem n m)))
def __kayo_fn_width_mod (w : KWidth) : Int :=
  (match w with | (KWidth.U8 ) => (256 : Int) | (KWidth.U16 ) => (65536 : Int) | (KWidth.U32 ) => (4294967296 : Int) | (KWidth.U64 ) => (18446744073709551616 : Int) | (KWidth.I64 ) => (18446744073709551616 : Int) | _ => (0 : Int))
@[expose] def __kayo_fn_mask_width (w : KWidth) (n : Int) : Int :=
  (match w with | (KWidth.Int ) => n | (KWidth.I64 ) => (let r := (__kayo_fn_euclid_mod n (18446744073709551616 : Int)); (if (decide (r > (9223372036854775807 : Int))) then ((r : Int) - (18446744073709551616 : Int)) else r)) | _ => (__kayo_fn_euclid_mod n (__kayo_fn_width_mod w)))
@[expose] def __kayo_checked_mask_width (w : KWidth) (n : Int) : KayoRes Int :=
  (match w with | (KWidth.Int ) => (pure n) | (KWidth.I64 ) => (do let __k_lv_0 ← (KayoLift.kLift (__kayo_checked_euclid_mod n (18446744073709551616 : Int))); (let r := __k_lv_0; (if (decide (r > (9223372036854775807 : Int))) then (KayoLift.kLift (KayoInt.kSub r (18446744073709551616 : Int))) else (pure r)))) | _ => (KayoLift.kLift (__kayo_checked_euclid_mod n (__kayo_fn_width_mod w))))
@[expose] def __kayo_fn_narrow_u256 (w : KWidth) (u : KayoU256) : KVal :=
  Id.run ((pure (KVal.Int w (__kayo_fn_mask_width w (Int.ofNat (UInt64.ofNat u.val).toNat)))) : Id KVal)
@[expose] def __kayo_checked_narrow_u256 (w : KWidth) (u : KayoU256) : KayoRes KVal :=
  (do let __k_ca_0 ← (KayoLift.kLift (__kayo_checked_mask_width w (Int.ofNat (UInt64.ofNat u.val).toNat))); pure (KVal.Int w __k_ca_0))
@[expose] def __kayo_fn_u256_to_int_val (u : KayoU256) : KVal :=
  Id.run ((pure (KVal.Int KWidth.Int (Int.ofNat u.val))) : Id KVal)
def __kayo_fn_vec_to_type_list (ts : (List KType)) : KayoRes KTypeList :=
  (match ts with | [] => (pure KTypeList.Nil) | [t] => (pure (KTypeList.Single t)) | (t :: rest) => (do let __k_ca_0 ← (KayoLift.kLift (__kayo_fn_vec_to_type_list rest)); pure (KTypeList.Cons t __k_ca_0)))
inductive kayo_coerce_val_listIn where
  | call_coerce_val_list (ts : (List KType)) (vs : (List KVal))
  | call_coerce_val_type (ty : KType) (v : KVal)
inductive kayo_coerce_val_listOut where
  | ret_coerce_val_list : (List KVal) → kayo_coerce_val_listOut
  | ret_coerce_val_type : KVal → kayo_coerce_val_listOut
abbrev __kayo_req_coerce_val_list {ε : Type} (ts : (List KType)) (vs : (List KVal)) : KayoBody kayo_coerce_val_listIn kayo_coerce_val_listOut ε (List KVal) :=
  KayoBody.bind (KayoBody.request (.call_coerce_val_list ts vs)) fun
    | .ret_coerce_val_list v => pure v
    | _ => KayoLift.kRefuse "invalid-dispatch"
abbrev __kayo_req_coerce_val_type {ε : Type} (ty : KType) (v : KVal) : KayoBody kayo_coerce_val_listIn kayo_coerce_val_listOut ε KVal :=
  KayoBody.bind (KayoBody.request (.call_coerce_val_type ty v)) fun
    | .ret_coerce_val_type v => pure v
    | _ => KayoLift.kRefuse "invalid-dispatch"
def __kayo_body_coerce_val_list (ts : (List KType)) (vs : (List KVal)) : KayoBody kayo_coerce_val_listIn kayo_coerce_val_listOut Empty (List KVal) :=
  (let __k_scrut_0 := (ts, vs); (match __k_scrut_0 with | ((t :: tr), (v :: vr)) => (do let __k_a_2 ← (do let __k_el_1 ← ((__kayo_req_coerce_val_type t v)); pure [__k_el_1]); let __k_b_3 ← ((__kayo_req_coerce_val_list tr vr)); pure (__k_a_2 ++ __k_b_3)) | _ => (pure vs)))
def __kayo_body_coerce_val_type (ty : KType) (v : KVal) : KayoBody kayo_coerce_val_listIn kayo_coerce_val_listOut Empty KVal :=
  (let __k_scrut_0 := (ty, v); (match __k_scrut_0 with | ((KType.U8 ), (KVal.Int _ n)) => (do let __k_ca_1 ← (KayoLift.kLift (__kayo_checked_mask_width KWidth.U8 n)); pure (KVal.Int KWidth.U8 __k_ca_1)) | ((KType.U16 ), (KVal.Int _ n)) => (do let __k_ca_2 ← (KayoLift.kLift (__kayo_checked_mask_width KWidth.U16 n)); pure (KVal.Int KWidth.U16 __k_ca_2)) | ((KType.U32 ), (KVal.Int _ n)) => (do let __k_ca_3 ← (KayoLift.kLift (__kayo_checked_mask_width KWidth.U32 n)); pure (KVal.Int KWidth.U32 __k_ca_3)) | ((KType.U64 ), (KVal.Int _ n)) => (do let __k_ca_4 ← (KayoLift.kLift (__kayo_checked_mask_width KWidth.U64 n)); pure (KVal.Int KWidth.U64 __k_ca_4)) | ((KType.I64 ), (KVal.Int _ n)) => (do let __k_ca_5 ← (KayoLift.kLift (__kayo_checked_mask_width KWidth.I64 n)); pure (KVal.Int KWidth.I64 __k_ca_5)) | ((KType.U256 ), (KVal.Int _ n)) => (pure (KVal.U256Val (kayoIntToU256 n))) | ((KType.Int ), (KVal.Int _ n)) => (pure (KVal.Int KWidth.Int n)) | ((KType.U8 ), (KVal.U256Val u)) => (KayoLift.kLift (__kayo_checked_narrow_u256 KWidth.U8 u)) | ((KType.U16 ), (KVal.U256Val u)) => (KayoLift.kLift (__kayo_checked_narrow_u256 KWidth.U16 u)) | ((KType.U32 ), (KVal.U256Val u)) => (KayoLift.kLift (__kayo_checked_narrow_u256 KWidth.U32 u)) | ((KType.U64 ), (KVal.U256Val u)) => (KayoLift.kLift (__kayo_checked_narrow_u256 KWidth.U64 u)) | ((KType.I64 ), (KVal.U256Val u)) => (KayoLift.kLift (__kayo_checked_narrow_u256 KWidth.I64 u)) | ((KType.Int ), (KVal.U256Val u)) => (pure (__kayo_fn_u256_to_int_val u)) | ((KType.Generic "Option" ts), (KVal.SomeVal inner)) => (let __k_scrut_6 := (__kayo_fn_type_list_vec ts); (match __k_scrut_6 with | [it] => (do let __k_ca_7 ← ((__kayo_req_coerce_val_type it inner)); pure (KVal.SomeVal __k_ca_7)) | _ => (pure (KVal.SomeVal inner)))) | ((KType.Generic "Result" ts), (KVal.OkVal inner)) => (let __k_scrut_8 := (__kayo_fn_type_list_vec ts); (match __k_scrut_8 with | (ok_t :: [_]) => (do let __k_ca_9 ← ((__kayo_req_coerce_val_type ok_t inner)); pure (KVal.OkVal __k_ca_9)) | _ => (pure (KVal.OkVal inner)))) | ((KType.Generic "Map" ts), (KVal.Map m)) => (let __k_scrut_10 := (__kayo_fn_type_list_vec ts); (match __k_scrut_10 with | (kt :: [vt]) => (do let __k_ca_15 ← (do let __k_fl_11 ← (pure (m).entries); let __k_fi_12 ← (pure (KayoMap.empty : KayoMap KVal KVal)); __k_fl_11.foldlM (fun acc pair => (match pair with | (k, x) => (do let __k_k_13 ← ((__kayo_req_coerce_val_type kt k)); let __k_v_14 ← ((__kayo_req_coerce_val_type vt x)); pure (KayoMap.insert acc __k_k_13 __k_v_14)))) __k_fi_12); pure (KVal.Map __k_ca_15)) | _ => (pure v))) | ((KType.Generic "Set" ts), (KVal.Set s)) => (let __k_scrut_16 := (__kayo_fn_type_list_vec ts); (match __k_scrut_16 with | [et] => (do let __k_ca_20 ← (do let __k_fl_17 ← (pure (s).entries); let __k_fi_18 ← (pure (KayoMap.empty : KayoMap KVal Bool)); __k_fl_17.foldlM (fun acc pair => (match pair with | (k, _) => (do let __k_k_19 ← ((__kayo_req_coerce_val_type et k)); pure (KayoMap.insert acc __k_k_19 true)))) __k_fi_18); pure (KVal.Set __k_ca_20)) | _ => (pure v))) | ((KType.Generic "List" ts), (KVal.List xs)) => (let __k_scrut_21 := (__kayo_fn_type_list_vec ts); (match __k_scrut_21 with | [et] => (do let __k_ca_26 ← (do let __k_fl_22 ← (pure xs); let __k_fi_23 ← (pure ([] : List KVal)); __k_fl_22.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_25 ← ((__kayo_req_coerce_val_type et x)); pure (__fold_acc_0 ++ [__k_e_25])))) __k_fi_23); pure (KVal.List __k_ca_26)) | _ => (pure (KVal.List xs)))) | ((KType.Tuple t1 trest), (KVal.Tuple a b)) => (let __k_scrut_27 := (__kayo_fn_type_list_vec trest); (match __k_scrut_27 with | [t2] => (do let __k_ca_28 ← ((__kayo_req_coerce_val_type t1 a)); let __k_ca_29 ← ((__kayo_req_coerce_val_type t2 b)); pure (KVal.Tuple __k_ca_28 __k_ca_29)) | (t2 :: more) => (do let __k_ca_30 ← ((__kayo_req_coerce_val_type t1 a)); let __k_ca_33 ← (do let __k_arg_32 ← (do let __k_ca_31 ← (KayoLift.kLift (__kayo_fn_vec_to_type_list more)); pure (KType.Tuple t2 __k_ca_31)); (__kayo_req_coerce_val_type __k_arg_32 b)); pure (KVal.Tuple __k_ca_30 __k_ca_33)) | _ => (pure (KVal.Tuple a b)))) | ((KType.Tuple t1 trest), (KVal.NTuple vs)) => (do let __k_ca_34 ← ((__kayo_req_coerce_val_list ([t1] ++ (__kayo_fn_type_list_vec trest)) vs)); pure (KVal.NTuple __k_ca_34)) | (_, other) => (pure other)))
def kayo_coerce_val_list_body : kayo_coerce_val_listIn → KayoBody kayo_coerce_val_listIn kayo_coerce_val_listOut Empty kayo_coerce_val_listOut
  | .call_coerce_val_list ts vs => do let v ← __kayo_body_coerce_val_list ts vs; pure (.ret_coerce_val_list v)
  | .call_coerce_val_type ty v => do let v ← __kayo_body_coerce_val_type ty v; pure (.ret_coerce_val_type v)
def kayo_coerce_val_list_step (r : kayo_coerce_val_listIn → Outcome kayo_coerce_val_listOut) (s : kayo_coerce_val_listIn) := (kayo_coerce_val_list_body s).run r
theorem kayo_coerce_val_list_fuel_mono : FuelMono (runFuel kayo_coerce_val_list_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_coerce_val_list_body)
def __kayo_fn_coerce_val_list_fuel (fuel : Nat) (ts : (List KType)) (vs : (List KVal)) : Outcome (List KVal) := do
  match ← runFuel kayo_coerce_val_list_step fuel (.call_coerce_val_list ts vs) with
  | .ret_coerce_val_list v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_coerce_val_list (ts : (List KType)) (vs : (List KVal)) : Outcome (List KVal) := __kayo_fn_coerce_val_list_fuel defaultFuel ts vs
def __kayo_fn_coerce_val_type_fuel (fuel : Nat) (ty : KType) (v : KVal) : Outcome KVal := do
  match ← runFuel kayo_coerce_val_list_step fuel (.call_coerce_val_type ty v) with
  | .ret_coerce_val_type v => pure v
  | _ => .refused "invalid-dispatch"
@[expose] def __kayo_fn_coerce_val_type (ty : KType) (v : KVal) : Outcome KVal := __kayo_fn_coerce_val_type_fuel defaultFuel ty v
def __kayo_fn_width_max (w : KWidth) : Int :=
  (match w with | (KWidth.U8 ) => (255 : Int) | (KWidth.U16 ) => (65535 : Int) | (KWidth.U32 ) => (4294967295 : Int) | (KWidth.U64 ) => (18446744073709551615 : Int) | (KWidth.I64 ) => (9223372036854775807 : Int) | _ => (18446744073709551615 : Int))
def __kayo_fn_width_min (w : KWidth) : Int :=
  (match w with | (KWidth.I64 ) => (((((0 : Int) : Int) - (9223372036854775807 : Int)) : Int) - (1 : Int)) | (KWidth.Int ) => (((((0 : Int) : Int) - (9223372036854775807 : Int)) : Int) - (1 : Int)) | _ => (0 : Int))
def __kayo_checked_width_min (w : KWidth) : KayoRes Int :=
  (match w with | (KWidth.I64 ) => (do let __k_a_0 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (9223372036854775807 : Int))); KayoLift.kLift (KayoInt.kSub __k_a_0 (1 : Int))) | (KWidth.Int ) => (do let __k_a_1 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (9223372036854775807 : Int))); KayoLift.kLift (KayoInt.kSub __k_a_1 (1 : Int))) | _ => (pure (0 : Int)))
@[expose] def __kayo_fn_checked_int (w : KWidth) (n : Int) : (Except String KVal) :=
  Id.run ((match w with | (KWidth.Int ) => (pure (Except.ok (KVal.Int KWidth.Int n))) | (KWidth.U256 ) => (if (decide (n >= (0 : Int))) then (if (decide (n <= ((115792089237316195423570985008687907853269984665640564039457584007913129639935 : Int)))) then (pure (Except.ok (KVal.U256Val (kayoIntToU256 n)))) else (pure (Except.error "int-overflow"))) else (pure (Except.error "int-underflow"))) | (KWidth.I64 ) => (let mn := (__kayo_fn_width_min KWidth.I64); (let mx := (__kayo_fn_width_max KWidth.I64); (if (decide (n < mn)) then (pure (Except.error "int-underflow")) else (if (decide (n > mx)) then (pure (Except.error "int-overflow")) else (pure (Except.ok (KVal.Int KWidth.I64 n))))))) | _ => (if (decide (n < (0 : Int))) then (pure (Except.error "int-underflow")) else (if (decide (n > (__kayo_fn_width_max w))) then (pure (Except.error "int-overflow")) else (pure (Except.ok (KVal.Int w n)))))) : Id (Except String KVal))
@[expose] def __kayo_checked_checked_int (w : KWidth) (n : Int) : KayoRes (Except String KVal) :=
  (match w with | (KWidth.Int ) => (pure (Except.ok (KVal.Int KWidth.Int n))) | (KWidth.U256 ) => (if (decide (n >= (0 : Int))) then (if (decide (n <= ((115792089237316195423570985008687907853269984665640564039457584007913129639935 : Int)))) then (pure (Except.ok (KVal.U256Val (kayoIntToU256 n)))) else (pure (Except.error "int-overflow"))) else (pure (Except.error "int-underflow"))) | (KWidth.I64 ) => (do let __k_lv_0 ← (KayoLift.kLift (__kayo_checked_width_min KWidth.I64)); (let mn := __k_lv_0; (let mx := (__kayo_fn_width_max KWidth.I64); (if (decide (n < mn)) then (pure (Except.error "int-underflow")) else (if (decide (n > mx)) then (pure (Except.error "int-overflow")) else (pure (Except.ok (KVal.Int KWidth.I64 n)))))))) | _ => (if (decide (n < (0 : Int))) then (pure (Except.error "int-underflow")) else (if (decide (n > (__kayo_fn_width_max w))) then (pure (Except.error "int-overflow")) else (pure (Except.ok (KVal.Int w n))))))
@[expose] def __kayo_fn_decimal_value (n : Int) (w : KWidth) : KVal :=
  Id.run ((if (w == KWidth.U256) then (pure (KVal.U256Val (kayoIntToU256 n))) else (pure (KVal.Int w n))) : Id KVal)
@[expose] def __kayo_fn_checked_div (w : KWidth) (a : Int) (b : Int) : (Except String KVal) :=
  Id.run ((if (b == (0 : Int)) then (pure (Except.error "div-by-zero")) else (pure (__kayo_fn_checked_int w ((a : Int) / b)))) : Id (Except String KVal))
@[expose] def __kayo_checked_checked_div (w : KWidth) (a : Int) (b : Int) : KayoRes (Except String KVal) :=
  (if (b == (0 : Int)) then (pure (Except.error "div-by-zero")) else (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kDiv a b)); KayoLift.kLift (__kayo_checked_checked_int w __k_arg_0)))
@[expose] def __kayo_fn_checked_mul_int (w : KWidth) (a : Int) (b : Int) : (Except String KVal) :=
  Id.run ((pure (__kayo_fn_checked_int w ((a : Int) * b))) : Id (Except String KVal))
@[expose] def __kayo_checked_checked_mul_int (w : KWidth) (a : Int) (b : Int) : KayoRes (Except String KVal) :=
  (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kMul a b)); KayoLift.kLift (__kayo_checked_checked_int w __k_arg_0))
@[expose] def __kayo_fn_checked_rem (w : KWidth) (a : Int) (b : Int) : (Except String KVal) :=
  Id.run ((if (b == (0 : Int)) then (pure (Except.error "div-by-zero")) else (pure (__kayo_fn_checked_int w ((a : Int) % b)))) : Id (Except String KVal))
@[expose] def __kayo_checked_checked_rem (w : KWidth) (a : Int) (b : Int) : KayoRes (Except String KVal) :=
  (if (b == (0 : Int)) then (pure (Except.error "div-by-zero")) else (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kRem a b)); KayoLift.kLift (__kayo_checked_checked_int w __k_arg_0)))
@[expose] def __kayo_fn_merge_widths (a : KWidth) (b : KWidth) : KWidth :=
  (match (a, b) with | ((KWidth.Int ), x) => x | (x, _) => x)
inductive kayo_pow2_intIn where
  | call_pow2_int (k : Int)
inductive kayo_pow2_intOut where
  | ret_pow2_int : Int → kayo_pow2_intOut
abbrev __kayo_req_pow2_int {ε : Type} (k : Int) : KayoBody kayo_pow2_intIn kayo_pow2_intOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_pow2_int k)) fun
    | .ret_pow2_int v => pure v
    | _ => KayoLift.kRefuse "invalid-dispatch"
def __kayo_body_pow2_int (k : Int) : KayoBody kayo_pow2_intIn kayo_pow2_intOut Empty Int :=
  (if (decide (k <= (0 : Int))) then (pure (1 : Int)) else (do let __k_b_1 ← (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kSub k (1 : Int))); (__kayo_req_pow2_int __k_arg_0)); KayoLift.kLift (KayoInt.kMul (2 : Int) __k_b_1)))
def kayo_pow2_int_body : kayo_pow2_intIn → KayoBody kayo_pow2_intIn kayo_pow2_intOut Empty kayo_pow2_intOut
  | .call_pow2_int k => do let v ← __kayo_body_pow2_int k; pure (.ret_pow2_int v)
def kayo_pow2_int_step (r : kayo_pow2_intIn → Outcome kayo_pow2_intOut) (s : kayo_pow2_intIn) := (kayo_pow2_int_body s).run r
theorem kayo_pow2_int_fuel_mono : FuelMono (runFuel kayo_pow2_int_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_pow2_int_body)
def __kayo_fn_pow2_int_fuel (fuel : Nat) (k : Int) : Outcome Int := do
  match ← runFuel kayo_pow2_int_step fuel (.call_pow2_int k) with
  | .ret_pow2_int v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_pow2_int (k : Int) : Outcome Int := __kayo_fn_pow2_int_fuel defaultFuel k
def __kayo_fn_sum_bit_widths (bs : (List KBitField)) : KayoRes Int :=
  (match bs with | [] => (pure (0 : Int)) | ((KBitField.Lit _ w) :: rest) => (do let __k_b_0 ← (KayoLift.kLift (__kayo_fn_sum_bit_widths rest)); KayoLift.kLift (KayoInt.kAdd w __k_b_0)) | ((KBitField.HexLit _ w) :: rest) => (do let __k_b_1 ← (KayoLift.kLift (__kayo_fn_sum_bit_widths rest)); KayoLift.kLift (KayoInt.kAdd w __k_b_1)) | ((KBitField.Var _ w) :: rest) => (do let __k_b_2 ← (KayoLift.kLift (__kayo_fn_sum_bit_widths rest)); KayoLift.kLift (KayoInt.kAdd w __k_b_2)))
@[expose] def __kayo_fn_val_to_int (v : KVal) : (Option Int) :=
  Id.run ((match v with | (KVal.Int _ n) => (pure (Option.some n)) | (KVal.U256Val u) => (pure (Option.some (Int.ofNat u.val))) | _ => (pure Option.none)) : Id (Option Int))
inductive kayo_val_lists_eqIn where
  | call_val_lists_eq (xs : (List KVal)) (ys : (List KVal))
  | call_val_field_maps_eq (es : (List (String × KVal))) (other : (KayoMap String KVal))
  | call_vals_eq (a : KVal) (b : KVal)
inductive kayo_val_lists_eqOut where
  | ret_val_lists_eq : Bool → kayo_val_lists_eqOut
  | ret_val_field_maps_eq : Bool → kayo_val_lists_eqOut
  | ret_vals_eq : Bool → kayo_val_lists_eqOut
abbrev __kayo_req_val_lists_eq {ε : Type} (xs : (List KVal)) (ys : (List KVal)) : KayoBody kayo_val_lists_eqIn kayo_val_lists_eqOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_val_lists_eq xs ys)) fun
    | .ret_val_lists_eq v => pure v
    | _ => KayoLift.kRefuse "invalid-dispatch"
abbrev __kayo_req_val_field_maps_eq {ε : Type} (es : (List (String × KVal))) (other : (KayoMap String KVal)) : KayoBody kayo_val_lists_eqIn kayo_val_lists_eqOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_val_field_maps_eq es other)) fun
    | .ret_val_field_maps_eq v => pure v
    | _ => KayoLift.kRefuse "invalid-dispatch"
abbrev __kayo_req_vals_eq {ε : Type} (a : KVal) (b : KVal) : KayoBody kayo_val_lists_eqIn kayo_val_lists_eqOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_vals_eq a b)) fun
    | .ret_vals_eq v => pure v
    | _ => KayoLift.kRefuse "invalid-dispatch"
def __kayo_body_val_lists_eq (xs : (List KVal)) (ys : (List KVal)) : KayoBody kayo_val_lists_eqIn kayo_val_lists_eqOut Empty Bool :=
  (let __k_scrut_0 := (xs, ys); (match __k_scrut_0 with | ([], []) => (pure true) | ((a :: ra), (b :: rb)) => (do let __k_sc_1 ← ((__kayo_req_vals_eq a b)); if __k_sc_1 then ((__kayo_req_val_lists_eq ra rb)) else pure false) | _ => (pure false)))
def __kayo_body_val_field_maps_eq (es : (List (String × KVal))) (other : (KayoMap String KVal)) : KayoBody kayo_val_lists_eqIn kayo_val_lists_eqOut Empty Bool :=
  (match es with | [] => (pure true) | ((k, v) :: rest) => (let __k_scrut_0 := (KayoMap.get other k); (match __k_scrut_0 with | (Option.some ov) => (do let __k_sc_1 ← ((__kayo_req_vals_eq v ov)); if __k_sc_1 then ((__kayo_req_val_field_maps_eq rest other)) else pure false) | Option.none => (pure false))))
def __kayo_body_vals_eq (a : KVal) (b : KVal) : KayoBody kayo_val_lists_eqIn kayo_val_lists_eqOut Empty Bool :=
  (let __k_scrut_0 := (a, b); (match __k_scrut_0 with | ((KVal.Unit ), (KVal.Unit )) => (pure true) | ((KVal.Bool x), (KVal.Bool y)) => (pure (x == y)) | ((KVal.Int _ x), (KVal.Int _ y)) => (pure (x == y)) | ((KVal.U256Val x), (KVal.U256Val y)) => (pure (x == y)) | ((KVal.U256Val x), (KVal.Int _ y)) => (if (decide (y >= (0 : Int))) then (pure ((Int.ofNat x.val) == y)) else pure false) | ((KVal.Int _ x), (KVal.U256Val y)) => (if (decide (x >= (0 : Int))) then (pure (x == (Int.ofNat y.val))) else pure false) | ((KVal.F32Val x), (KVal.F32Val y)) => (pure (x == y)) | ((KVal.F64Val x), (KVal.F64Val y)) => (pure (x == y)) | ((KVal.Str x), (KVal.Str y)) => (pure (x == y)) | ((KVal.Bytes x), (KVal.Bytes y)) => (pure (x == y)) | ((KVal.NoneVal ), (KVal.NoneVal )) => (pure true) | ((KVal.SomeVal x), (KVal.SomeVal y)) => ((__kayo_req_vals_eq x y)) | ((KVal.OkVal x), (KVal.OkVal y)) => ((__kayo_req_vals_eq x y)) | ((KVal.ErrVal x), (KVal.ErrVal y)) => ((__kayo_req_vals_eq x y)) | ((KVal.Tuple a1 a2), (KVal.Tuple b1 b2)) => (do let __k_sc_1 ← ((__kayo_req_vals_eq a1 b1)); if __k_sc_1 then ((__kayo_req_vals_eq a2 b2)) else pure false) | ((KVal.NTuple xs), (KVal.NTuple ys)) => ((__kayo_req_val_lists_eq xs ys)) | ((KVal.List xs), (KVal.List ys)) => ((__kayo_req_val_lists_eq xs ys)) | ((KVal.Ctor e1 v1 a1), (KVal.Ctor e2 v2 a2)) => (do let __k_sc_2 ← (if (e1 == e2) then (pure (v1 == v2)) else pure false); if __k_sc_2 then ((__kayo_req_val_lists_eq a1 a2)) else pure false) | ((KVal.CtorStruct e1 v1 f1), (KVal.CtorStruct e2 v2 f2)) => (do let __k_sc_3 ← (if (e1 == e2) then (pure (v1 == v2)) else pure false); if __k_sc_3 then ((__kayo_req_val_field_maps_eq (f1).entries f2)) else pure false) | ((KVal.Struct s1 f1), (KVal.Struct s2 f2)) => (if (s1 == s2) then ((__kayo_req_val_field_maps_eq (f1).entries f2)) else pure false) | (x, y) => (do let __k_cmp_4 ← (KayoBody.lift (__kayo_fn_format_val x)); let __k_cmp_5 ← (KayoBody.lift (__kayo_fn_format_val y)); pure (__k_cmp_4 == __k_cmp_5))))
def kayo_val_lists_eq_body : kayo_val_lists_eqIn → KayoBody kayo_val_lists_eqIn kayo_val_lists_eqOut Empty kayo_val_lists_eqOut
  | .call_val_lists_eq xs ys => do let v ← __kayo_body_val_lists_eq xs ys; pure (.ret_val_lists_eq v)
  | .call_val_field_maps_eq es other => do let v ← __kayo_body_val_field_maps_eq es other; pure (.ret_val_field_maps_eq v)
  | .call_vals_eq a b => do let v ← __kayo_body_vals_eq a b; pure (.ret_vals_eq v)
def kayo_val_lists_eq_step (r : kayo_val_lists_eqIn → Outcome kayo_val_lists_eqOut) (s : kayo_val_lists_eqIn) := (kayo_val_lists_eq_body s).run r
theorem kayo_val_lists_eq_fuel_mono : FuelMono (runFuel kayo_val_lists_eq_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_val_lists_eq_body)
def __kayo_fn_val_lists_eq_fuel (fuel : Nat) (xs : (List KVal)) (ys : (List KVal)) : Outcome Bool := do
  match ← runFuel kayo_val_lists_eq_step fuel (.call_val_lists_eq xs ys) with
  | .ret_val_lists_eq v => pure v
  | _ => .refused "invalid-dispatch"
@[expose] def __kayo_fn_val_lists_eq (xs : (List KVal)) (ys : (List KVal)) : Outcome Bool := __kayo_fn_val_lists_eq_fuel defaultFuel xs ys
def __kayo_fn_val_field_maps_eq_fuel (fuel : Nat) (es : (List (String × KVal))) (other : (KayoMap String KVal)) : Outcome Bool := do
  match ← runFuel kayo_val_lists_eq_step fuel (.call_val_field_maps_eq es other) with
  | .ret_val_field_maps_eq v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_val_field_maps_eq (es : (List (String × KVal))) (other : (KayoMap String KVal)) : Outcome Bool := __kayo_fn_val_field_maps_eq_fuel defaultFuel es other
def __kayo_fn_vals_eq_fuel (fuel : Nat) (a : KVal) (b : KVal) : Outcome Bool := do
  match ← runFuel kayo_val_lists_eq_step fuel (.call_vals_eq a b) with
  | .ret_vals_eq v => pure v
  | _ => .refused "invalid-dispatch"
@[expose] def __kayo_fn_vals_eq (a : KVal) (b : KVal) : Outcome Bool := __kayo_fn_vals_eq_fuel defaultFuel a b
inductive kayo_match_tuple_patIn where
  | call_match_tuple_pat (ps : (List KPat)) (val : KVal) (env : (KayoMap String KVal))
  | call_match_pat_list (ps : (List KPat)) (vs : (List KVal)) (env : (KayoMap String KVal))
  | call_match_list_pat_elems (es : (List KListPatElem)) (vs : (List KVal)) (env : (KayoMap String KVal))
  | call_match_field_pats (fps : (List KFieldPat)) (fs : (KayoMap String KVal)) (env : (KayoMap String KVal))
  | call_match_bit_fields (bs : (List KBitField)) (rem : Int) (raw : Int) (w : KWidth) (env : (KayoMap String KVal))
  | call_match_pat (pat : KPat) (val : KVal) (env : (KayoMap String KVal))
inductive kayo_match_tuple_patOut where
  | ret_match_tuple_pat : (Option (KayoMap String KVal)) → kayo_match_tuple_patOut
  | ret_match_pat_list : (Option (KayoMap String KVal)) → kayo_match_tuple_patOut
  | ret_match_list_pat_elems : (Option (KayoMap String KVal)) → kayo_match_tuple_patOut
  | ret_match_field_pats : (Option (KayoMap String KVal)) → kayo_match_tuple_patOut
  | ret_match_bit_fields : (Option (KayoMap String KVal)) → kayo_match_tuple_patOut
  | ret_match_pat : (Option (KayoMap String KVal)) → kayo_match_tuple_patOut
abbrev __kayo_req_match_tuple_pat {ε : Type} (ps : (List KPat)) (val : KVal) (env : (KayoMap String KVal)) : KayoBody kayo_match_tuple_patIn kayo_match_tuple_patOut ε (Option (KayoMap String KVal)) :=
  KayoBody.bind (KayoBody.request (.call_match_tuple_pat ps val env)) fun
    | .ret_match_tuple_pat v => pure v
    | _ => KayoLift.kRefuse "invalid-dispatch"
abbrev __kayo_req_match_pat_list {ε : Type} (ps : (List KPat)) (vs : (List KVal)) (env : (KayoMap String KVal)) : KayoBody kayo_match_tuple_patIn kayo_match_tuple_patOut ε (Option (KayoMap String KVal)) :=
  KayoBody.bind (KayoBody.request (.call_match_pat_list ps vs env)) fun
    | .ret_match_pat_list v => pure v
    | _ => KayoLift.kRefuse "invalid-dispatch"
abbrev __kayo_req_match_list_pat_elems {ε : Type} (es : (List KListPatElem)) (vs : (List KVal)) (env : (KayoMap String KVal)) : KayoBody kayo_match_tuple_patIn kayo_match_tuple_patOut ε (Option (KayoMap String KVal)) :=
  KayoBody.bind (KayoBody.request (.call_match_list_pat_elems es vs env)) fun
    | .ret_match_list_pat_elems v => pure v
    | _ => KayoLift.kRefuse "invalid-dispatch"
abbrev __kayo_req_match_field_pats {ε : Type} (fps : (List KFieldPat)) (fs : (KayoMap String KVal)) (env : (KayoMap String KVal)) : KayoBody kayo_match_tuple_patIn kayo_match_tuple_patOut ε (Option (KayoMap String KVal)) :=
  KayoBody.bind (KayoBody.request (.call_match_field_pats fps fs env)) fun
    | .ret_match_field_pats v => pure v
    | _ => KayoLift.kRefuse "invalid-dispatch"
abbrev __kayo_req_match_bit_fields {ε : Type} (bs : (List KBitField)) (rem : Int) (raw : Int) (w : KWidth) (env : (KayoMap String KVal)) : KayoBody kayo_match_tuple_patIn kayo_match_tuple_patOut ε (Option (KayoMap String KVal)) :=
  KayoBody.bind (KayoBody.request (.call_match_bit_fields bs rem raw w env)) fun
    | .ret_match_bit_fields v => pure v
    | _ => KayoLift.kRefuse "invalid-dispatch"
abbrev __kayo_req_match_pat {ε : Type} (pat : KPat) (val : KVal) (env : (KayoMap String KVal)) : KayoBody kayo_match_tuple_patIn kayo_match_tuple_patOut ε (Option (KayoMap String KVal)) :=
  KayoBody.bind (KayoBody.request (.call_match_pat pat val env)) fun
    | .ret_match_pat v => pure v
    | _ => KayoLift.kRefuse "invalid-dispatch"
def __kayo_body_match_tuple_pat (ps : (List KPat)) (val : KVal) (env : (KayoMap String KVal)) : KayoBody kayo_match_tuple_patIn kayo_match_tuple_patOut Empty (Option (KayoMap String KVal)) :=
  KayoBody.finish ((match ps with | [p] => ((__kayo_req_match_pat p val env)) | (p :: rest) => (match val with | (KVal.Tuple a b) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_match_pat p a env)); KayoBody.opt __k_tr_0); (let e1 := __k_lv_1; ((__kayo_req_match_tuple_pat rest b e1)))) | (KVal.NTuple vs) => ((__kayo_req_match_pat_list ps vs env)) | _ => (pure Option.none)) | [] => (pure Option.none)) : KayoBody kayo_match_tuple_patIn kayo_match_tuple_patOut Unit (Option (KayoMap String KVal))) (fun _ => none)
def __kayo_body_match_pat_list (ps : (List KPat)) (vs : (List KVal)) (env : (KayoMap String KVal)) : KayoBody kayo_match_tuple_patIn kayo_match_tuple_patOut Empty (Option (KayoMap String KVal)) :=
  KayoBody.finish ((let __k_scrut_0 := (ps, vs); (match __k_scrut_0 with | ([], []) => (pure (Option.some env)) | ((p :: pr), (v :: vr)) => (do let __k_lv_2 ← (do let __k_tr_1 ← ((__kayo_req_match_pat p v env)); KayoBody.opt __k_tr_1); (let e1 := __k_lv_2; ((__kayo_req_match_pat_list pr vr e1)))) | _ => (pure Option.none))) : KayoBody kayo_match_tuple_patIn kayo_match_tuple_patOut Unit (Option (KayoMap String KVal))) (fun _ => none)
def __kayo_body_match_list_pat_elems (es : (List KListPatElem)) (vs : (List KVal)) (env : (KayoMap String KVal)) : KayoBody kayo_match_tuple_patIn kayo_match_tuple_patOut Empty (Option (KayoMap String KVal)) :=
  KayoBody.finish ((match es with | [] => (if ((UInt64.ofNat (vs).length) == (0 : UInt64)) then (pure (Option.some env)) else (pure Option.none)) | [(KListPatElem.RestWild )] => (pure (Option.some env)) | [(KListPatElem.RestBind x)] => ((__kayo_req_match_pat (KPat.Var x) (KVal.List vs) env)) | ((KListPatElem.Elem p) :: rest) => (match vs with | (v :: vrest) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_match_pat p v env)); KayoBody.opt __k_tr_0); (let e1 := __k_lv_1; ((__kayo_req_match_list_pat_elems rest vrest e1)))) | [] => (pure Option.none)) | _ => (pure Option.none)) : KayoBody kayo_match_tuple_patIn kayo_match_tuple_patOut Unit (Option (KayoMap String KVal))) (fun _ => none)
def __kayo_body_match_field_pats (fps : (List KFieldPat)) (fs : (KayoMap String KVal)) (env : (KayoMap String KVal)) : KayoBody kayo_match_tuple_patIn kayo_match_tuple_patOut Empty (Option (KayoMap String KVal)) :=
  KayoBody.finish ((match fps with | [] => (pure (Option.some env)) | (fp :: rest) => (do let __k_lv_6 ← (match fp with | (KFieldPat.Shorthand n) => (do let __k_lv_1 ← (do let __k_tr_0 ← (pure (KayoMap.get fs n)); KayoBody.opt __k_tr_0); (let fv := __k_lv_1; (do let __k_tr_2 ← ((__kayo_req_match_pat (KPat.Var n) fv env)); KayoBody.opt __k_tr_2))) | (KFieldPat.Field n p) => (do let __k_lv_4 ← (do let __k_tr_3 ← (pure (KayoMap.get fs n)); KayoBody.opt __k_tr_3); (let fv := __k_lv_4; (do let __k_tr_5 ← ((__kayo_req_match_pat p fv env)); KayoBody.opt __k_tr_5)))); (let e1 := __k_lv_6; ((__kayo_req_match_field_pats rest fs e1))))) : KayoBody kayo_match_tuple_patIn kayo_match_tuple_patOut Unit (Option (KayoMap String KVal))) (fun _ => none)
def __kayo_body_match_bit_fields (bs : (List KBitField)) (rem : Int) (raw : Int) (w : KWidth) (env : (KayoMap String KVal)) : KayoBody kayo_match_tuple_patIn kayo_match_tuple_patOut Empty (Option (KayoMap String KVal)) :=
  KayoBody.finish ((match bs with | [] => (pure (Option.some env)) | (b :: rest) => (match b with | (KBitField.Lit lit bw) => (do let __k_lv_4 ← (do let __k_a_2 ← (do let __k_b_1 ← (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kSub rem bw)); KayoBody.lift (__kayo_fn_pow2_int __k_arg_0)); KayoLift.kLift (KayoInt.kDiv raw __k_b_1)); let __k_b_3 ← (KayoBody.lift (__kayo_fn_pow2_int bw)); KayoLift.kLift (KayoInt.kRem __k_a_2 __k_b_3)); (let extracted := __k_lv_4; (if (extracted != lit) then (pure Option.none) else (do let __k_arg_5 ← (KayoLift.kLift (KayoInt.kSub rem bw)); (__kayo_req_match_bit_fields rest __k_arg_5 raw w env))))) | (KBitField.HexLit h bw) => (let __k_scrut_6 := (KayoU256.fromHex h); (match __k_scrut_6 with | (Option.some u) => (do let __k_lv_11 ← (do let __k_a_9 ← (do let __k_b_8 ← (do let __k_arg_7 ← (KayoLift.kLift (KayoInt.kSub rem bw)); KayoBody.lift (__kayo_fn_pow2_int __k_arg_7)); KayoLift.kLift (KayoInt.kDiv raw __k_b_8)); let __k_b_10 ← (KayoBody.lift (__kayo_fn_pow2_int bw)); KayoLift.kLift (KayoInt.kRem __k_a_9 __k_b_10)); (let extracted := __k_lv_11; (if (extracted != (Int.ofNat u.val)) then (pure Option.none) else (do let __k_arg_12 ← (KayoLift.kLift (KayoInt.kSub rem bw)); (__kayo_req_match_bit_fields rest __k_arg_12 raw w env))))) | Option.none => (pure Option.none))) | (KBitField.Var x bw) => (do let __k_lv_17 ← (do let __k_a_15 ← (do let __k_b_14 ← (do let __k_arg_13 ← (KayoLift.kLift (KayoInt.kSub rem bw)); KayoBody.lift (__kayo_fn_pow2_int __k_arg_13)); KayoLift.kLift (KayoInt.kDiv raw __k_b_14)); let __k_b_16 ← (KayoBody.lift (__kayo_fn_pow2_int bw)); KayoLift.kLift (KayoInt.kRem __k_a_15 __k_b_16)); (let extracted := __k_lv_17; (do let __k_lv_19 ← (do let __k_tr_18 ← ((__kayo_req_match_pat (KPat.Var x) (KVal.Int w extracted) env)); KayoBody.opt __k_tr_18); (let e1 := __k_lv_19; (do let __k_arg_20 ← (KayoLift.kLift (KayoInt.kSub rem bw)); (__kayo_req_match_bit_fields rest __k_arg_20 raw w e1)))))))) : KayoBody kayo_match_tuple_patIn kayo_match_tuple_patOut Unit (Option (KayoMap String KVal))) (fun _ => none)
def __kayo_body_match_pat (pat : KPat) (val : KVal) (env : (KayoMap String KVal)) : KayoBody kayo_match_tuple_patIn kayo_match_tuple_patOut Empty (Option (KayoMap String KVal)) :=
  KayoBody.finish ((match pat with | (KPat.Wild ) => (pure (Option.some env)) | (KPat.Var x) => (let __k_scrut_0 := (KayoMap.get env x); (match __k_scrut_0 with | (Option.some existing) => (do let __k_if_1 ← (KayoBody.lift (__kayo_fn_vals_eq existing val)); if __k_if_1 then (pure (Option.some env)) else (pure Option.none)) | Option.none => (pure (Option.some (KayoMap.insert env x val))))) | (KPat.At x inner) => (do let __k_lv_5 ← (do let __k_tr_2 ← (let __k_scrut_3 := (KayoMap.get env x); (match __k_scrut_3 with | (Option.some existing) => (do let __k_if_4 ← (KayoBody.lift (__kayo_fn_vals_eq existing val)); if __k_if_4 then (pure (Option.some env)) else (pure Option.none)) | Option.none => (pure (Option.some (KayoMap.insert env x val))))); KayoBody.opt __k_tr_2); (let e1 := __k_lv_5; ((__kayo_req_match_pat inner val e1)))) | (KPat.Or l r) => (do let __k_scrut_6 ← ((__kayo_req_match_pat l val env)); (match __k_scrut_6 with | (Option.some e1) => (pure (Option.some e1)) | Option.none => ((__kayo_req_match_pat r val env)))) | (KPat.Unit ) => (match val with | (KVal.Unit ) => (pure (Option.some env)) | _ => (pure Option.none)) | (KPat.BoolTrue ) => (match val with | (KVal.Bool true) => (pure (Option.some env)) | _ => (pure Option.none)) | (KPat.BoolFalse ) => (match val with | (KVal.Bool false) => (pure (Option.some env)) | _ => (pure Option.none)) | (KPat.IntLit n) => (let __k_scrut_7 := (__kayo_fn_val_to_int val); (match __k_scrut_7 with | (Option.some v) => (if (v == n) then (pure (Option.some env)) else (pure Option.none)) | Option.none => (pure Option.none))) | (KPat.DecLit n) => (do let __k_if_8 ← (KayoBody.lift (__kayo_fn_vals_eq (KVal.Int KWidth.Int n) val)); if __k_if_8 then (pure (Option.some env)) else (pure Option.none)) | (KPat.HexLit h) => (do let __k_if_11 ← (do let __k_cmp_10 ← (do let __k_arg_9 ← (KayoBody.lift (__kayo_fn_hex_integer h)); pure (Option.some __k_arg_9)); pure ((__kayo_fn_val_to_int val) == __k_cmp_10)); if __k_if_11 then (pure (Option.some env)) else (pure Option.none)) | (KPat.FloatLit s) => (match val with | (KVal.F32Val x) => (do let __k_if_16 ← (do let __k_cmp_15 ← (do let __k_f0_14 ← (do let __k_w0_13 ← (do let __k_iv_12 ← (KayoBody.lift (__kayo_fn_parse_float_lit_bits s true)); pure (UInt64.ofInt __k_iv_12)); pure (UInt32.ofNat __k_w0_13.toNat)); pure (KayoF32.fromBits __k_f0_14)); pure (x == __k_cmp_15)); if __k_if_16 then (pure (Option.some env)) else (pure Option.none)) | (KVal.F64Val x) => (do let __k_if_20 ← (do let __k_cmp_19 ← (do let __k_f0_18 ← (do let __k_iv_17 ← (KayoBody.lift (__kayo_fn_parse_float_lit_bits s false)); pure (UInt64.ofInt __k_iv_17)); pure (KayoF64.fromBits __k_f0_18)); pure (x == __k_cmp_19)); if __k_if_20 then (pure (Option.some env)) else (pure Option.none)) | _ => (pure Option.none)) | (KPat.StrLit s) => (match val with | (KVal.Str vs) => (if (vs == (kayoStrUnescapeLit s)) then (pure (Option.some env)) else (pure Option.none)) | _ => (pure Option.none)) | (KPat.Tuple p1 rest) => ((__kayo_req_match_tuple_pat ([p1] ++ (__kayo_fn_pat_list_vec rest)) val env)) | (KPat.List es) => (match val with | (KVal.List vs) => ((__kayo_req_match_list_pat_elems (__kayo_fn_list_pat_elem_list_vec es) vs env)) | _ => (pure Option.none)) | (KPat.CtorUnit en vn) => (let __k_scrut_21 := (en, (vn, val)); (match __k_scrut_21 with | ("Option", ("None", (KVal.NoneVal ))) => (pure (Option.some env)) | (e1, (v1, (KVal.Ctor e2 v2 args))) => (do let __k_if_23 ← (do let __k_sc_22 ← (if (e1 == e2) then (pure (v1 == v2)) else pure false); if __k_sc_22 then (pure ((UInt64.ofNat (args).length) == (0 : UInt64))) else pure false); if __k_if_23 then (pure (Option.some env)) else (pure Option.none)) | _ => (pure Option.none))) | (KPat.CtorTuple en vn ps_l) => (let ps := (__kayo_fn_pat_list_vec ps_l); (let __k_scrut_25 := (en, (vn, (ps, val))); (match __k_scrut_25 with | ("Option", ("Some", ([p0], (KVal.SomeVal inner)))) => ((__kayo_req_match_pat p0 inner env)) | ("Result", ("Ok", ([p0], (KVal.OkVal inner)))) => ((__kayo_req_match_pat p0 inner env)) | ("Result", ("Err", ([p0], (KVal.ErrVal inner)))) => ((__kayo_req_match_pat p0 inner env)) | (e1, (v1, (_, (KVal.Ctor e2 v2 args)))) => (do let __k_if_26 ← (if (e1 == e2) then (pure (v1 == v2)) else pure false); if __k_if_26 then ((__kayo_req_match_pat_list ps args env)) else (pure Option.none)) | _ => (pure Option.none)))) | (KPat.CtorStruct en vn fps) => (match val with | (KVal.CtorStruct e2 v2 fs) => (do let __k_if_27 ← (if (en == e2) then (pure (vn == v2)) else pure false); if __k_if_27 then (do let __k_lv_28 ← (pure (__kayo_fn_field_pat_list_unpack fps)); (let __k_p1_29 := (__k_lv_28).1; let __k_p2_30 := (__k_lv_28).2; (let fp_vec := __k_p1_29; ((__kayo_req_match_field_pats fp_vec fs env))))) else (pure Option.none)) | _ => (pure Option.none)) | (KPat.Struct sn fps) => (match val with | (KVal.Struct s2 fs) => (if (sn == s2) then (do let __k_lv_31 ← (pure (__kayo_fn_field_pat_list_unpack fps)); (let __k_p1_32 := (__k_lv_31).1; let __k_p2_33 := (__k_lv_31).2; (let fp_vec := __k_p1_32; ((__kayo_req_match_field_pats fp_vec fs env))))) else (pure Option.none)) | _ => (pure Option.none)) | (KPat.AnonStruct fps) => (match val with | (KVal.Struct _ fs) => (do let __k_lv_34 ← (pure (__kayo_fn_field_pat_list_unpack fps)); (let __k_p1_35 := (__k_lv_34).1; let __k_p2_36 := (__k_lv_34).2; (let fp_vec := __k_p1_35; ((__kayo_req_match_field_pats fp_vec fs env))))) | _ => (pure Option.none)) | (KPat.Bits bs_l) => (match val with | (KVal.Int w raw) => (let bs := (__kayo_fn_bit_field_list_vec bs_l); (do let __k_lv_38 ← (KayoLift.kLift (__kayo_fn_sum_bit_widths bs)); (let total_w := __k_lv_38; (do let __k_arg_39 ← (KayoLift.kLift (__kayo_checked_mask_width w raw)); (__kayo_req_match_bit_fields bs total_w __k_arg_39 w env))))) | _ => (pure Option.none))) : KayoBody kayo_match_tuple_patIn kayo_match_tuple_patOut Unit (Option (KayoMap String KVal))) (fun _ => none)
def kayo_match_tuple_pat_body : kayo_match_tuple_patIn → KayoBody kayo_match_tuple_patIn kayo_match_tuple_patOut Empty kayo_match_tuple_patOut
  | .call_match_tuple_pat ps val env => do let v ← __kayo_body_match_tuple_pat ps val env; pure (.ret_match_tuple_pat v)
  | .call_match_pat_list ps vs env => do let v ← __kayo_body_match_pat_list ps vs env; pure (.ret_match_pat_list v)
  | .call_match_list_pat_elems es vs env => do let v ← __kayo_body_match_list_pat_elems es vs env; pure (.ret_match_list_pat_elems v)
  | .call_match_field_pats fps fs env => do let v ← __kayo_body_match_field_pats fps fs env; pure (.ret_match_field_pats v)
  | .call_match_bit_fields bs rem raw w env => do let v ← __kayo_body_match_bit_fields bs rem raw w env; pure (.ret_match_bit_fields v)
  | .call_match_pat pat val env => do let v ← __kayo_body_match_pat pat val env; pure (.ret_match_pat v)
def kayo_match_tuple_pat_step (r : kayo_match_tuple_patIn → Outcome kayo_match_tuple_patOut) (s : kayo_match_tuple_patIn) := (kayo_match_tuple_pat_body s).run r
theorem kayo_match_tuple_pat_fuel_mono : FuelMono (runFuel kayo_match_tuple_pat_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_match_tuple_pat_body)
def __kayo_fn_match_tuple_pat_fuel (fuel : Nat) (ps : (List KPat)) (val : KVal) (env : (KayoMap String KVal)) : Outcome (Option (KayoMap String KVal)) := do
  match ← runFuel kayo_match_tuple_pat_step fuel (.call_match_tuple_pat ps val env) with
  | .ret_match_tuple_pat v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_match_tuple_pat (ps : (List KPat)) (val : KVal) (env : (KayoMap String KVal)) : Outcome (Option (KayoMap String KVal)) := __kayo_fn_match_tuple_pat_fuel defaultFuel ps val env
def __kayo_fn_match_pat_list_fuel (fuel : Nat) (ps : (List KPat)) (vs : (List KVal)) (env : (KayoMap String KVal)) : Outcome (Option (KayoMap String KVal)) := do
  match ← runFuel kayo_match_tuple_pat_step fuel (.call_match_pat_list ps vs env) with
  | .ret_match_pat_list v => pure v
  | _ => .refused "invalid-dispatch"
@[expose] def __kayo_fn_match_pat_list (ps : (List KPat)) (vs : (List KVal)) (env : (KayoMap String KVal)) : Outcome (Option (KayoMap String KVal)) := __kayo_fn_match_pat_list_fuel defaultFuel ps vs env
def __kayo_fn_match_list_pat_elems_fuel (fuel : Nat) (es : (List KListPatElem)) (vs : (List KVal)) (env : (KayoMap String KVal)) : Outcome (Option (KayoMap String KVal)) := do
  match ← runFuel kayo_match_tuple_pat_step fuel (.call_match_list_pat_elems es vs env) with
  | .ret_match_list_pat_elems v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_match_list_pat_elems (es : (List KListPatElem)) (vs : (List KVal)) (env : (KayoMap String KVal)) : Outcome (Option (KayoMap String KVal)) := __kayo_fn_match_list_pat_elems_fuel defaultFuel es vs env
def __kayo_fn_match_field_pats_fuel (fuel : Nat) (fps : (List KFieldPat)) (fs : (KayoMap String KVal)) (env : (KayoMap String KVal)) : Outcome (Option (KayoMap String KVal)) := do
  match ← runFuel kayo_match_tuple_pat_step fuel (.call_match_field_pats fps fs env) with
  | .ret_match_field_pats v => pure v
  | _ => .refused "invalid-dispatch"
@[expose] def __kayo_fn_match_field_pats (fps : (List KFieldPat)) (fs : (KayoMap String KVal)) (env : (KayoMap String KVal)) : Outcome (Option (KayoMap String KVal)) := __kayo_fn_match_field_pats_fuel defaultFuel fps fs env
def __kayo_fn_match_bit_fields_fuel (fuel : Nat) (bs : (List KBitField)) (rem : Int) (raw : Int) (w : KWidth) (env : (KayoMap String KVal)) : Outcome (Option (KayoMap String KVal)) := do
  match ← runFuel kayo_match_tuple_pat_step fuel (.call_match_bit_fields bs rem raw w env) with
  | .ret_match_bit_fields v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_match_bit_fields (bs : (List KBitField)) (rem : Int) (raw : Int) (w : KWidth) (env : (KayoMap String KVal)) : Outcome (Option (KayoMap String KVal)) := __kayo_fn_match_bit_fields_fuel defaultFuel bs rem raw w env
def __kayo_fn_match_pat_fuel (fuel : Nat) (pat : KPat) (val : KVal) (env : (KayoMap String KVal)) : Outcome (Option (KayoMap String KVal)) := do
  match ← runFuel kayo_match_tuple_pat_step fuel (.call_match_pat pat val env) with
  | .ret_match_pat v => pure v
  | _ => .refused "invalid-dispatch"
@[expose] def __kayo_fn_match_pat (pat : KPat) (val : KVal) (env : (KayoMap String KVal)) : Outcome (Option (KayoMap String KVal)) := __kayo_fn_match_pat_fuel defaultFuel pat val env
def __kayo_fn_pack_bit_fields (bs : (List KBitField)) (env : (KayoMap String KVal)) (acc : Int) : Outcome (Option Int) :=
  (KayoBody.finish ((match bs with | [] => (pure (Option.some acc)) | (b :: rest) => (match b with | (KBitField.Lit v bw) => (do let __k_arg_4 ← (do let __k_a_1 ← (do let __k_b_0 ← (KayoBody.lift (__kayo_fn_pow2_int bw)); KayoLift.kLift (KayoInt.kMul acc __k_b_0)); let __k_b_3 ← (do let __k_b_2 ← (KayoBody.lift (__kayo_fn_pow2_int bw)); KayoLift.kLift (KayoInt.kRem v __k_b_2)); KayoLift.kLift (KayoInt.kAdd __k_a_1 __k_b_3)); KayoBody.lift (__kayo_fn_pack_bit_fields rest env __k_arg_4)) | (KBitField.HexLit h bw) => (let __k_scrut_5 := (KayoU256.fromHex h); (match __k_scrut_5 with | (Option.some u) => (do let __k_arg_10 ← (do let __k_a_7 ← (do let __k_b_6 ← (KayoBody.lift (__kayo_fn_pow2_int bw)); KayoLift.kLift (KayoInt.kMul acc __k_b_6)); let __k_b_9 ← (do let __k_b_8 ← (KayoBody.lift (__kayo_fn_pow2_int bw)); KayoLift.kLift (KayoInt.kRem (Int.ofNat u.val) __k_b_8)); KayoLift.kLift (KayoInt.kAdd __k_a_7 __k_b_9)); KayoBody.lift (__kayo_fn_pack_bit_fields rest env __k_arg_10)) | Option.none => (pure Option.none))) | (KBitField.Var x bw) => (do let __k_lv_12 ← (do let __k_tr_11 ← (pure (KayoMap.get env x)); KayoBody.opt __k_tr_11); (let v := __k_lv_12; (do let __k_lv_14 ← (do let __k_tr_13 ← (pure (__kayo_fn_val_to_int v)); KayoBody.opt __k_tr_13); (let n := __k_lv_14; (do let __k_arg_19 ← (do let __k_a_16 ← (do let __k_b_15 ← (KayoBody.lift (__kayo_fn_pow2_int bw)); KayoLift.kLift (KayoInt.kMul acc __k_b_15)); let __k_b_18 ← (do let __k_b_17 ← (KayoBody.lift (__kayo_fn_pow2_int bw)); KayoLift.kLift (KayoInt.kRem n __k_b_17)); KayoLift.kLift (KayoInt.kAdd __k_a_16 __k_b_18)); KayoBody.lift (__kayo_fn_pack_bit_fields rest env __k_arg_19)))))))) : KayoBody Unit Unit Unit (Option Int)) (fun _ => none) : KayoBody Unit Unit Empty (Option Int)).run (fun _ => .timeout)
inductive kayo_instantiate_pat_listIn where
  | call_instantiate_pat_list (ps : (List KPat)) (env : (KayoMap String KVal)) (w : KWidth)
  | call_instantiate_field_pats (fps : (List KFieldPat)) (env : (KayoMap String KVal)) (w : KWidth) (acc : (KayoMap String KVal))
  | call_instantiate_pat (pat : KPat) (env : (KayoMap String KVal)) (w : KWidth)
inductive kayo_instantiate_pat_listOut where
  | ret_instantiate_pat_list : (Option (List KVal)) → kayo_instantiate_pat_listOut
  | ret_instantiate_field_pats : (Option (KayoMap String KVal)) → kayo_instantiate_pat_listOut
  | ret_instantiate_pat : (Option KVal) → kayo_instantiate_pat_listOut
abbrev __kayo_req_instantiate_pat_list {ε : Type} (ps : (List KPat)) (env : (KayoMap String KVal)) (w : KWidth) : KayoBody kayo_instantiate_pat_listIn kayo_instantiate_pat_listOut ε (Option (List KVal)) :=
  KayoBody.bind (KayoBody.request (.call_instantiate_pat_list ps env w)) fun
    | .ret_instantiate_pat_list v => pure v
    | _ => KayoLift.kRefuse "invalid-dispatch"
abbrev __kayo_req_instantiate_field_pats {ε : Type} (fps : (List KFieldPat)) (env : (KayoMap String KVal)) (w : KWidth) (acc : (KayoMap String KVal)) : KayoBody kayo_instantiate_pat_listIn kayo_instantiate_pat_listOut ε (Option (KayoMap String KVal)) :=
  KayoBody.bind (KayoBody.request (.call_instantiate_field_pats fps env w acc)) fun
    | .ret_instantiate_field_pats v => pure v
    | _ => KayoLift.kRefuse "invalid-dispatch"
abbrev __kayo_req_instantiate_pat {ε : Type} (pat : KPat) (env : (KayoMap String KVal)) (w : KWidth) : KayoBody kayo_instantiate_pat_listIn kayo_instantiate_pat_listOut ε (Option KVal) :=
  KayoBody.bind (KayoBody.request (.call_instantiate_pat pat env w)) fun
    | .ret_instantiate_pat v => pure v
    | _ => KayoLift.kRefuse "invalid-dispatch"
def __kayo_body_instantiate_pat_list (ps : (List KPat)) (env : (KayoMap String KVal)) (w : KWidth) : KayoBody kayo_instantiate_pat_listIn kayo_instantiate_pat_listOut Empty (Option (List KVal)) :=
  KayoBody.finish ((match ps with | [] => (pure (Option.some ([] : List KVal))) | (p :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_instantiate_pat p env w)); KayoBody.opt __k_tr_0); (let v := __k_lv_1; (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_instantiate_pat_list rest env w)); KayoBody.opt __k_tr_2); (let vr := __k_lv_3; (pure (Option.some ([v] ++ vr)))))))) : KayoBody kayo_instantiate_pat_listIn kayo_instantiate_pat_listOut Unit (Option (List KVal))) (fun _ => none)
def __kayo_body_instantiate_field_pats (fps : (List KFieldPat)) (env : (KayoMap String KVal)) (w : KWidth) (acc : (KayoMap String KVal)) : KayoBody kayo_instantiate_pat_listIn kayo_instantiate_pat_listOut Empty (Option (KayoMap String KVal)) :=
  KayoBody.finish ((match fps with | [] => (pure (Option.some acc)) | (fp :: rest) => (match fp with | (KFieldPat.Shorthand n) => (do let __k_lv_1 ← (do let __k_tr_0 ← (pure (KayoMap.get env n)); KayoBody.opt __k_tr_0); (let v := __k_lv_1; ((__kayo_req_instantiate_field_pats rest env w (KayoMap.insert acc n v))))) | (KFieldPat.Field n p) => (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_instantiate_pat p env w)); KayoBody.opt __k_tr_2); (let v := __k_lv_3; ((__kayo_req_instantiate_field_pats rest env w (KayoMap.insert acc n v))))))) : KayoBody kayo_instantiate_pat_listIn kayo_instantiate_pat_listOut Unit (Option (KayoMap String KVal))) (fun _ => none)
def __kayo_body_instantiate_pat (pat : KPat) (env : (KayoMap String KVal)) (w : KWidth) : KayoBody kayo_instantiate_pat_listIn kayo_instantiate_pat_listOut Empty (Option KVal) :=
  KayoBody.finish ((match pat with | (KPat.Var x) => (pure (KayoMap.get env x)) | (KPat.IntLit n) => (pure (Option.some (KVal.Int w n))) | (KPat.DecLit n) => (pure (Option.some (__kayo_fn_decimal_value n w))) | (KPat.BoolTrue ) => (pure (Option.some (KVal.Bool true))) | (KPat.BoolFalse ) => (pure (Option.some (KVal.Bool false))) | (KPat.StrLit s) => (pure (Option.some (KVal.Str (kayoStrUnescapeLit s)))) | (KPat.Unit ) => (pure (Option.some KVal.Unit)) | (KPat.CtorUnit en vn) => (pure (Option.some (KVal.Ctor en vn ([] : List KVal)))) | (KPat.CtorTuple en vn ps_l) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_instantiate_pat_list (__kayo_fn_pat_list_vec ps_l) env w)); KayoBody.opt __k_tr_0); (let args := __k_lv_1; (pure (Option.some (KVal.Ctor en vn args))))) | (KPat.CtorStruct en vn fps) => (do let __k_lv_2 ← (pure (__kayo_fn_field_pat_list_unpack fps)); (let __k_p1_5 := (__k_lv_2).1; let __k_p2_6 := (__k_lv_2).2; (let fp_vec := __k_p1_5; (do let __k_lv_4 ← (do let __k_tr_3 ← ((__kayo_req_instantiate_field_pats fp_vec env w (KayoMap.empty : KayoMap String KVal))); KayoBody.opt __k_tr_3); (let fm := __k_lv_4; (pure (Option.some (KVal.CtorStruct en vn fm)))))))) | (KPat.Bits bs_l) => (let bs := (__kayo_fn_bit_field_list_vec bs_l); (do let __k_lv_9 ← (do let __k_tr_8 ← (KayoBody.lift (__kayo_fn_pack_bit_fields bs env (0 : Int))); KayoBody.opt __k_tr_8); (let packed := __k_lv_9; (pure (Option.some (KVal.Int w packed)))))) | _ => (pure Option.none)) : KayoBody kayo_instantiate_pat_listIn kayo_instantiate_pat_listOut Unit (Option KVal)) (fun _ => none)
def kayo_instantiate_pat_list_body : kayo_instantiate_pat_listIn → KayoBody kayo_instantiate_pat_listIn kayo_instantiate_pat_listOut Empty kayo_instantiate_pat_listOut
  | .call_instantiate_pat_list ps env w => do let v ← __kayo_body_instantiate_pat_list ps env w; pure (.ret_instantiate_pat_list v)
  | .call_instantiate_field_pats fps env w acc => do let v ← __kayo_body_instantiate_field_pats fps env w acc; pure (.ret_instantiate_field_pats v)
  | .call_instantiate_pat pat env w => do let v ← __kayo_body_instantiate_pat pat env w; pure (.ret_instantiate_pat v)
def kayo_instantiate_pat_list_step (r : kayo_instantiate_pat_listIn → Outcome kayo_instantiate_pat_listOut) (s : kayo_instantiate_pat_listIn) := (kayo_instantiate_pat_list_body s).run r
theorem kayo_instantiate_pat_list_fuel_mono : FuelMono (runFuel kayo_instantiate_pat_list_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_instantiate_pat_list_body)
def __kayo_fn_instantiate_pat_list_fuel (fuel : Nat) (ps : (List KPat)) (env : (KayoMap String KVal)) (w : KWidth) : Outcome (Option (List KVal)) := do
  match ← runFuel kayo_instantiate_pat_list_step fuel (.call_instantiate_pat_list ps env w) with
  | .ret_instantiate_pat_list v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_instantiate_pat_list (ps : (List KPat)) (env : (KayoMap String KVal)) (w : KWidth) : Outcome (Option (List KVal)) := __kayo_fn_instantiate_pat_list_fuel defaultFuel ps env w
def __kayo_fn_instantiate_field_pats_fuel (fuel : Nat) (fps : (List KFieldPat)) (env : (KayoMap String KVal)) (w : KWidth) (acc : (KayoMap String KVal)) : Outcome (Option (KayoMap String KVal)) := do
  match ← runFuel kayo_instantiate_pat_list_step fuel (.call_instantiate_field_pats fps env w acc) with
  | .ret_instantiate_field_pats v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_instantiate_field_pats (fps : (List KFieldPat)) (env : (KayoMap String KVal)) (w : KWidth) (acc : (KayoMap String KVal)) : Outcome (Option (KayoMap String KVal)) := __kayo_fn_instantiate_field_pats_fuel defaultFuel fps env w acc
def __kayo_fn_instantiate_pat_fuel (fuel : Nat) (pat : KPat) (env : (KayoMap String KVal)) (w : KWidth) : Outcome (Option KVal) := do
  match ← runFuel kayo_instantiate_pat_list_step fuel (.call_instantiate_pat pat env w) with
  | .ret_instantiate_pat v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_instantiate_pat (pat : KPat) (env : (KayoMap String KVal)) (w : KWidth) : Outcome (Option KVal) := __kayo_fn_instantiate_pat_fuel defaultFuel pat env w
@[expose] def __kayo_fn_eval_mapping_decode (arms : (List KMappingArm)) (input : KVal) (w : KWidth) : Outcome KVal :=
  ((match arms with | [] => (pure KVal.NoneVal) | ((KMappingArm.Arm lhs rhs) :: rest) => (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_match_pat lhs input (KayoMap.empty : KayoMap String KVal))); (match __k_scrut_0 with | (Option.some b) => (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_instantiate_pat rhs b w)); (match __k_scrut_1 with | (Option.some v) => (pure (KVal.SomeVal v)) | Option.none => (KayoBody.lift (__kayo_fn_eval_mapping_decode rest input w)))) | Option.none => (KayoBody.lift (__kayo_fn_eval_mapping_decode rest input w))))) : KayoBody Unit Unit Empty KVal).run (fun _ => .timeout)
@[expose] def __kayo_fn_eval_mapping_encode (arms : (List KMappingArm)) (input : KVal) (w : KWidth) : Outcome KVal :=
  ((match arms with | [] => (pure KVal.NoneVal) | ((KMappingArm.Arm lhs rhs) :: rest) => (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_match_pat rhs input (KayoMap.empty : KayoMap String KVal))); (match __k_scrut_0 with | (Option.some b) => (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_instantiate_pat lhs b w)); (match __k_scrut_1 with | (Option.some v) => (pure v) | Option.none => (KayoBody.lift (__kayo_fn_eval_mapping_encode rest input w)))) | Option.none => (KayoBody.lift (__kayo_fn_eval_mapping_encode rest input w))))) : KayoBody Unit Unit Empty KVal).run (fun _ => .timeout)
def __kayo_fn_is_ascii_alpha_b (b : UInt8) : Bool :=
  Id.run ((do let __k_sc_1 ← (do let __k_sc_0 ← (if (decide (b >= (65 : UInt8))) then (pure (decide (b <= (90 : UInt8)))) else pure false); if __k_sc_0 then pure true else (if (decide (b >= (97 : UInt8))) then (pure (decide (b <= (122 : UInt8)))) else pure false)); if __k_sc_1 then pure true else (pure (b == (95 : UInt8)))) : Id Bool)
def __kayo_fn_is_ascii_digit_b (b : UInt8) : Bool :=
  Id.run ((if (decide (b >= (48 : UInt8))) then (pure (decide (b <= (57 : UInt8)))) else pure false) : Id Bool)
def __kayo_fn_is_ascii_alnum_b (b : UInt8) : Bool :=
  Id.run ((if (__kayo_fn_is_ascii_alpha_b b) then pure true else (pure (__kayo_fn_is_ascii_digit_b b))) : Id Bool)
inductive kayo_check_all_ident_charsIn where
  | call_check_all_ident_chars (s : String) (idx : UInt64) (len : UInt64)
inductive kayo_check_all_ident_charsOut where
  | ret_check_all_ident_chars : Bool → kayo_check_all_ident_charsOut
abbrev __kayo_req_check_all_ident_chars {ε : Type} (s : String) (idx : UInt64) (len : UInt64) : KayoBody kayo_check_all_ident_charsIn kayo_check_all_ident_charsOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_check_all_ident_chars s idx len)) fun
    | .ret_check_all_ident_chars v => pure v
    | _ => KayoLift.kRefuse "invalid-dispatch"
def __kayo_body_check_all_ident_chars (s : String) (idx : UInt64) (len : UInt64) : KayoBody kayo_check_all_ident_charsIn kayo_check_all_ident_charsOut Empty Bool :=
  (if (decide (idx >= len)) then (pure true) else (let __k_scrut_0 := (kayoStrByteAt s idx); (match __k_scrut_0 with | (Option.some b) => (if (__kayo_fn_is_ascii_alnum_b b) then (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kAdd idx (1 : UInt64))); (__kayo_req_check_all_ident_chars s __k_arg_1 len)) else (pure false)) | Option.none => (pure false))))
def kayo_check_all_ident_chars_body : kayo_check_all_ident_charsIn → KayoBody kayo_check_all_ident_charsIn kayo_check_all_ident_charsOut Empty kayo_check_all_ident_charsOut
  | .call_check_all_ident_chars s idx len => do let v ← __kayo_body_check_all_ident_chars s idx len; pure (.ret_check_all_ident_chars v)
def kayo_check_all_ident_chars_step (r : kayo_check_all_ident_charsIn → Outcome kayo_check_all_ident_charsOut) (s : kayo_check_all_ident_charsIn) := (kayo_check_all_ident_chars_body s).run r
theorem kayo_check_all_ident_chars_fuel_mono : FuelMono (runFuel kayo_check_all_ident_chars_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_check_all_ident_chars_body)
def __kayo_fn_check_all_ident_chars_fuel (fuel : Nat) (s : String) (idx : UInt64) (len : UInt64) : Outcome Bool := do
  match ← runFuel kayo_check_all_ident_chars_step fuel (.call_check_all_ident_chars s idx len) with
  | .ret_check_all_ident_chars v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_check_all_ident_chars (s : String) (idx : UInt64) (len : UInt64) : Outcome Bool := __kayo_fn_check_all_ident_chars_fuel defaultFuel s idx len
def __kayo_fn_is_ident_str (s : String) : Outcome Bool :=
  ((let n := (UInt64.ofNat (s).utf8ByteSize); (if (n == (0 : UInt64)) then (pure false) else (let __k_scrut_1 := (kayoStrByteAt s (0 : UInt64)); (match __k_scrut_1 with | (Option.some b) => (if (__kayo_fn_is_ascii_alpha_b b) then (KayoBody.lift (__kayo_fn_check_all_ident_chars s (1 : UInt64) n)) else pure false) | Option.none => (pure false))))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
inductive kayo_parse_dec_str_loopIn where
  | call_parse_dec_str_loop (s : String) (idx : UInt64) (len : UInt64) (acc : Int)
inductive kayo_parse_dec_str_loopOut where
  | ret_parse_dec_str_loop : (Option Int) → kayo_parse_dec_str_loopOut
abbrev __kayo_req_parse_dec_str_loop {ε : Type} (s : String) (idx : UInt64) (len : UInt64) (acc : Int) : KayoBody kayo_parse_dec_str_loopIn kayo_parse_dec_str_loopOut ε (Option Int) :=
  KayoBody.bind (KayoBody.request (.call_parse_dec_str_loop s idx len acc)) fun
    | .ret_parse_dec_str_loop v => pure v
    | _ => KayoLift.kRefuse "invalid-dispatch"
def __kayo_body_parse_dec_str_loop (s : String) (idx : UInt64) (len : UInt64) (acc : Int) : KayoBody kayo_parse_dec_str_loopIn kayo_parse_dec_str_loopOut Empty (Option Int) :=
  KayoBody.finish ((if (decide (idx >= len)) then (pure (Option.some acc)) else (do let __k_lv_1 ← (do let __k_tr_0 ← (pure (kayoStrByteAt s idx)); KayoBody.opt __k_tr_0); (let b := __k_lv_1; (if (b == (95 : UInt8)) then (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kAdd idx (1 : UInt64))); (__kayo_req_parse_dec_str_loop s __k_arg_2 len acc)) else (if (__kayo_fn_is_ascii_digit_b b) then (do let __k_arg_3 ← (KayoLift.kLift (KayoInt.kAdd idx (1 : UInt64))); let __k_arg_7 ← (do let __k_a_4 ← (KayoLift.kLift (KayoInt.kMul acc (10 : Int))); let __k_b_6 ← (do let __k_w0_5 ← (KayoLift.kLift (KayoInt.kSub b (48 : UInt8))); pure (Int.ofNat __k_w0_5.toNat)); KayoLift.kLift (KayoInt.kAdd __k_a_4 __k_b_6)); (__kayo_req_parse_dec_str_loop s __k_arg_3 len __k_arg_7)) else (pure Option.none)))))) : KayoBody kayo_parse_dec_str_loopIn kayo_parse_dec_str_loopOut Unit (Option Int)) (fun _ => none)
def kayo_parse_dec_str_loop_body : kayo_parse_dec_str_loopIn → KayoBody kayo_parse_dec_str_loopIn kayo_parse_dec_str_loopOut Empty kayo_parse_dec_str_loopOut
  | .call_parse_dec_str_loop s idx len acc => do let v ← __kayo_body_parse_dec_str_loop s idx len acc; pure (.ret_parse_dec_str_loop v)
def kayo_parse_dec_str_loop_step (r : kayo_parse_dec_str_loopIn → Outcome kayo_parse_dec_str_loopOut) (s : kayo_parse_dec_str_loopIn) := (kayo_parse_dec_str_loop_body s).run r
theorem kayo_parse_dec_str_loop_fuel_mono : FuelMono (runFuel kayo_parse_dec_str_loop_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_parse_dec_str_loop_body)
def __kayo_fn_parse_dec_str_loop_fuel (fuel : Nat) (s : String) (idx : UInt64) (len : UInt64) (acc : Int) : Outcome (Option Int) := do
  match ← runFuel kayo_parse_dec_str_loop_step fuel (.call_parse_dec_str_loop s idx len acc) with
  | .ret_parse_dec_str_loop v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_parse_dec_str_loop (s : String) (idx : UInt64) (len : UInt64) (acc : Int) : Outcome (Option Int) := __kayo_fn_parse_dec_str_loop_fuel defaultFuel s idx len acc
def __kayo_fn_parse_dec_str (s : String) : Outcome (Option Int) :=
  ((let n := (UInt64.ofNat (s).utf8ByteSize); (if (n == (0 : UInt64)) then (pure Option.none) else (KayoBody.lift (__kayo_fn_parse_dec_str_loop s (0 : UInt64) n (0 : Int))))) : KayoBody Unit Unit Empty (Option Int)).run (fun _ => .timeout)
def __kayo_fn_match_obj_tok_spec (spec : ObjTokSpec) (g : ObjGrammar) (tok : String) : Outcome (Option KVal) :=
  (KayoBody.finish ((if (kayoStrStartsWith (spec).pat "0x") then (if (kayoStrStartsWith tok "0x") then (do let __k_lv_1 ← (do let __k_tr_0 ← (pure (KayoU256.fromHex tok)); KayoBody.opt __k_tr_0); (let u := __k_lv_1; (pure (Option.some (KVal.Int KWidth.Int (Int.ofNat u.val)))))) else (pure Option.none)) else (let __k_scrut_2 := (spec).ty; (match __k_scrut_2 with | (Option.some (KType.Int )) | (Option.some (KType.U8 )) | (Option.some (KType.U16 )) | (Option.some (KType.U32 )) | (Option.some (KType.U64 )) | (Option.some (KType.I64 )) => (do let __k_lv_4 ← (do let __k_tr_3 ← (KayoBody.lift (__kayo_fn_parse_dec_str tok)); KayoBody.opt __k_tr_3); (let n := __k_lv_4; (pure (Option.some (KVal.Int KWidth.Int n))))) | _ => (do let __k_if_6 ← (do let __k_sc_5 ← (KayoBody.lift (__kayo_fn_is_ident_str tok)); if __k_sc_5 then (pure (!(KayoSet.contains (g).lits tok))) else pure false); if __k_if_6 then (pure (Option.some (KVal.Str tok))) else (pure Option.none))))) : KayoBody Unit Unit Unit (Option KVal)) (fun _ => none) : KayoBody Unit Unit Empty (Option KVal)).run (fun _ => .timeout)
def __kayo_fn_obj_classify_by_specs (specs : (List ObjTokSpec)) (g : ObjGrammar) (tok : String) : Outcome String :=
  ((match specs with | [] => (pure "unknown") | (s :: rest) => (if (s).is_skip then (KayoBody.lift (__kayo_fn_obj_classify_by_specs rest g tok)) else (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_match_obj_tok_spec s g tok)); (match __k_scrut_0 with | (Option.some _) => (pure (s).scope) | Option.none => (KayoBody.lift (__kayo_fn_obj_classify_by_specs rest g tok)))))) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
def __kayo_fn_obj_classify_tok (g : ObjGrammar) (tok : String) : Outcome String :=
  ((if (KayoSet.contains (g).highlight_lits tok) then (do let __k_if_6 ← (do let __k_sc_5 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (tok == "(") then pure true else (pure (tok == ")"))); if __k_sc_0 then pure true else (pure (tok == "{"))); if __k_sc_1 then pure true else (pure (tok == "}"))); if __k_sc_2 then pure true else (pure (tok == "["))); if __k_sc_3 then pure true else (pure (tok == "]"))); if __k_sc_4 then pure true else (pure (tok == ","))); if __k_sc_5 then pure true else (pure (tok == ";"))); if __k_if_6 then (pure "punctuation") else (do let __k_if_7 ← (KayoBody.lift (__kayo_fn_is_ident_str tok)); if __k_if_7 then (pure "keyword") else (pure "operator"))) else (KayoBody.lift (__kayo_fn_obj_classify_by_specs (g).toks g tok))) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
@[expose] def __kayo_fn_obj_highlight_tokens (g : ObjGrammar) (toks : (List String)) : Outcome KVal :=
  ((do let __k_ca_6 ← (do let __k_fl_0 ← (pure toks); let __k_fi_1 ← (pure ([] : List KVal)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let t := __fold_el_1; (do let __k_e_5 ← (do let __k_ca_4 ← (do let __k_ca_3 ← (KayoBody.lift (__kayo_fn_obj_classify_tok g t)); pure (KVal.Str __k_ca_3)); pure (KVal.Tuple (KVal.Str t) __k_ca_4)); pure (__fold_acc_0 ++ [__k_e_5])))) __k_fi_1); pure (KVal.List __k_ca_6)) : KayoBody Unit Unit Empty KVal).run (fun _ => .timeout)
def __kayo_fn_is_ws_byte (b : UInt8) : Bool :=
  Id.run ((do let __k_sc_1 ← (do let __k_sc_0 ← (if (b == (32 : UInt8)) then pure true else (pure (b == (9 : UInt8)))); if __k_sc_0 then pure true else (pure (b == (10 : UInt8)))); if __k_sc_1 then pure true else (pure (b == (13 : UInt8)))) : Id Bool)
def __kayo_fn_longest_lit_match (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (best : UInt64) : KayoRes UInt64 :=
  (match lits with | [] => (pure best) | (lit :: rest) => (let ll := (UInt64.ofNat (lit).utf8ByteSize); (do let __k_lv_6 ← (do let __k_if_5 ← (do let __k_sc_2 ← (if (decide (ll > best)) then (do let __k_cmp_1 ← (KayoLift.kLift (KayoInt.kAdd idx ll)); pure (decide (__k_cmp_1 <= len))) else pure false); if __k_sc_2 then (do let __k_cmp_4 ← (do let __k_b_3 ← (KayoLift.kLift (KayoInt.kAdd idx ll)); pure (kayoStrSlice s idx __k_b_3)); pure (__k_cmp_4 == lit)) else pure false); if __k_if_5 then (pure ll) else (pure best)); (let best2 := __k_lv_6; (KayoLift.kLift (__kayo_fn_longest_lit_match s idx len rest best2))))))
inductive kayo_scan_digits_endIn where
  | call_scan_digits_end (s : String) (idx : UInt64) (len : UInt64)
inductive kayo_scan_digits_endOut where
  | ret_scan_digits_end : UInt64 → kayo_scan_digits_endOut
abbrev __kayo_req_scan_digits_end {ε : Type} (s : String) (idx : UInt64) (len : UInt64) : KayoBody kayo_scan_digits_endIn kayo_scan_digits_endOut ε UInt64 :=
  KayoBody.bind (KayoBody.request (.call_scan_digits_end s idx len)) fun
    | .ret_scan_digits_end v => pure v
    | _ => KayoLift.kRefuse "invalid-dispatch"
def __kayo_body_scan_digits_end (s : String) (idx : UInt64) (len : UInt64) : KayoBody kayo_scan_digits_endIn kayo_scan_digits_endOut Empty UInt64 :=
  (if (decide (idx >= len)) then (pure idx) else (let __k_scrut_0 := (kayoStrByteAt s idx); (match __k_scrut_0 with | (Option.some b) => (do let __k_if_1 ← (if (__kayo_fn_is_ascii_digit_b b) then pure true else (pure (b == (95 : UInt8)))); if __k_if_1 then (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kAdd idx (1 : UInt64))); (__kayo_req_scan_digits_end s __k_arg_2 len)) else (pure idx)) | Option.none => (pure idx))))
def kayo_scan_digits_end_body : kayo_scan_digits_endIn → KayoBody kayo_scan_digits_endIn kayo_scan_digits_endOut Empty kayo_scan_digits_endOut
  | .call_scan_digits_end s idx len => do let v ← __kayo_body_scan_digits_end s idx len; pure (.ret_scan_digits_end v)
def kayo_scan_digits_end_step (r : kayo_scan_digits_endIn → Outcome kayo_scan_digits_endOut) (s : kayo_scan_digits_endIn) := (kayo_scan_digits_end_body s).run r
theorem kayo_scan_digits_end_fuel_mono : FuelMono (runFuel kayo_scan_digits_end_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_scan_digits_end_body)
def __kayo_fn_scan_digits_end_fuel (fuel : Nat) (s : String) (idx : UInt64) (len : UInt64) : Outcome UInt64 := do
  match ← runFuel kayo_scan_digits_end_step fuel (.call_scan_digits_end s idx len) with
  | .ret_scan_digits_end v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_scan_digits_end (s : String) (idx : UInt64) (len : UInt64) : Outcome UInt64 := __kayo_fn_scan_digits_end_fuel defaultFuel s idx len
def __kayo_fn_is_hex_byte (b : UInt8) : Bool :=
  Id.run ((do let __k_sc_0 ← (if (__kayo_fn_is_ascii_digit_b b) then pure true else (if (decide (b >= (65 : UInt8))) then (pure (decide (b <= (70 : UInt8)))) else pure false)); if __k_sc_0 then pure true else (if (decide (b >= (97 : UInt8))) then (pure (decide (b <= (102 : UInt8)))) else pure false)) : Id Bool)
inductive kayo_scan_hex_endIn where
  | call_scan_hex_end (s : String) (idx : UInt64) (len : UInt64)
inductive kayo_scan_hex_endOut where
  | ret_scan_hex_end : UInt64 → kayo_scan_hex_endOut
abbrev __kayo_req_scan_hex_end {ε : Type} (s : String) (idx : UInt64) (len : UInt64) : KayoBody kayo_scan_hex_endIn kayo_scan_hex_endOut ε UInt64 :=
  KayoBody.bind (KayoBody.request (.call_scan_hex_end s idx len)) fun
    | .ret_scan_hex_end v => pure v
    | _ => KayoLift.kRefuse "invalid-dispatch"
def __kayo_body_scan_hex_end (s : String) (idx : UInt64) (len : UInt64) : KayoBody kayo_scan_hex_endIn kayo_scan_hex_endOut Empty UInt64 :=
  (if (decide (idx >= len)) then (pure idx) else (let __k_scrut_0 := (kayoStrByteAt s idx); (match __k_scrut_0 with | (Option.some b) => (do let __k_if_1 ← (if (__kayo_fn_is_hex_byte b) then pure true else (pure (b == (95 : UInt8)))); if __k_if_1 then (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kAdd idx (1 : UInt64))); (__kayo_req_scan_hex_end s __k_arg_2 len)) else (pure idx)) | Option.none => (pure idx))))
def kayo_scan_hex_end_body : kayo_scan_hex_endIn → KayoBody kayo_scan_hex_endIn kayo_scan_hex_endOut Empty kayo_scan_hex_endOut
  | .call_scan_hex_end s idx len => do let v ← __kayo_body_scan_hex_end s idx len; pure (.ret_scan_hex_end v)
def kayo_scan_hex_end_step (r : kayo_scan_hex_endIn → Outcome kayo_scan_hex_endOut) (s : kayo_scan_hex_endIn) := (kayo_scan_hex_end_body s).run r
theorem kayo_scan_hex_end_fuel_mono : FuelMono (runFuel kayo_scan_hex_end_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_scan_hex_end_body)
def __kayo_fn_scan_hex_end_fuel (fuel : Nat) (s : String) (idx : UInt64) (len : UInt64) : Outcome UInt64 := do
  match ← runFuel kayo_scan_hex_end_step fuel (.call_scan_hex_end s idx len) with
  | .ret_scan_hex_end v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_scan_hex_end (s : String) (idx : UInt64) (len : UInt64) : Outcome UInt64 := __kayo_fn_scan_hex_end_fuel defaultFuel s idx len
inductive kayo_scan_ident_endIn where
  | call_scan_ident_end (s : String) (idx : UInt64) (len : UInt64)
inductive kayo_scan_ident_endOut where
  | ret_scan_ident_end : UInt64 → kayo_scan_ident_endOut
abbrev __kayo_req_scan_ident_end {ε : Type} (s : String) (idx : UInt64) (len : UInt64) : KayoBody kayo_scan_ident_endIn kayo_scan_ident_endOut ε UInt64 :=
  KayoBody.bind (KayoBody.request (.call_scan_ident_end s idx len)) fun
    | .ret_scan_ident_end v => pure v
    | _ => KayoLift.kRefuse "invalid-dispatch"
def __kayo_body_scan_ident_end (s : String) (idx : UInt64) (len : UInt64) : KayoBody kayo_scan_ident_endIn kayo_scan_ident_endOut Empty UInt64 :=
  (if (decide (idx >= len)) then (pure idx) else (let __k_scrut_0 := (kayoStrByteAt s idx); (match __k_scrut_0 with | (Option.some b) => (if (__kayo_fn_is_ascii_alnum_b b) then (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kAdd idx (1 : UInt64))); (__kayo_req_scan_ident_end s __k_arg_1 len)) else (pure idx)) | Option.none => (pure idx))))
def kayo_scan_ident_end_body : kayo_scan_ident_endIn → KayoBody kayo_scan_ident_endIn kayo_scan_ident_endOut Empty kayo_scan_ident_endOut
  | .call_scan_ident_end s idx len => do let v ← __kayo_body_scan_ident_end s idx len; pure (.ret_scan_ident_end v)
def kayo_scan_ident_end_step (r : kayo_scan_ident_endIn → Outcome kayo_scan_ident_endOut) (s : kayo_scan_ident_endIn) := (kayo_scan_ident_end_body s).run r
theorem kayo_scan_ident_end_fuel_mono : FuelMono (runFuel kayo_scan_ident_end_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_scan_ident_end_body)
def __kayo_fn_scan_ident_end_fuel (fuel : Nat) (s : String) (idx : UInt64) (len : UInt64) : Outcome UInt64 := do
  match ← runFuel kayo_scan_ident_end_step fuel (.call_scan_ident_end s idx len) with
  | .ret_scan_ident_end v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_scan_ident_end (s : String) (idx : UInt64) (len : UInt64) : Outcome UInt64 := __kayo_fn_scan_ident_end_fuel defaultFuel s idx len
inductive kayo_obj_lex_loopIn where
  | call_obj_lex_loop (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (acc : (List String)) (fuel : UInt64)
inductive kayo_obj_lex_loopOut where
  | ret_obj_lex_loop : (Option (List String)) → kayo_obj_lex_loopOut
abbrev __kayo_req_obj_lex_loop {ε : Type} (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (acc : (List String)) (fuel : UInt64) : KayoBody kayo_obj_lex_loopIn kayo_obj_lex_loopOut ε (Option (List String)) :=
  KayoBody.bind (KayoBody.request (.call_obj_lex_loop s idx len lits acc fuel)) fun
    | .ret_obj_lex_loop v => pure v
    | _ => KayoLift.kRefuse "invalid-dispatch"
def __kayo_body_obj_lex_loop (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (acc : (List String)) (fuel : UInt64) : KayoBody kayo_obj_lex_loopIn kayo_obj_lex_loopOut Empty (Option (List String)) :=
  KayoBody.finish ((if (decide (idx >= len)) then (pure (Option.some acc)) else (if (fuel == (0 : UInt64)) then (pure Option.none) else (do let __k_lv_1 ← (do let __k_tr_0 ← (pure (kayoStrByteAt s idx)); KayoBody.opt __k_tr_0); (let b := __k_lv_1; (if (__kayo_fn_is_ws_byte b) then (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kAdd idx (1 : UInt64))); let __k_arg_3 ← (KayoLift.kLift (KayoInt.kSub fuel (1 : UInt64))); (__kayo_req_obj_lex_loop s __k_arg_2 len lits acc __k_arg_3)) else (do let __k_if_11 ← (do let __k_sc_5 ← (if (b == (48 : UInt8)) then (do let __k_cmp_4 ← (KayoLift.kLift (KayoInt.kAdd idx (1 : UInt64))); pure (decide (__k_cmp_4 < len))) else pure false); if __k_sc_5 then (do let __k_sc_8 ← (do let __k_cmp_7 ← (do let __k_i_6 ← (KayoLift.kLift (KayoInt.kAdd idx (1 : UInt64))); pure (kayoStrByteAt s __k_i_6)); pure (__k_cmp_7 == (Option.some (120 : UInt8)))); if __k_sc_8 then pure true else (do let __k_cmp_10 ← (do let __k_i_9 ← (KayoLift.kLift (KayoInt.kAdd idx (1 : UInt64))); pure (kayoStrByteAt s __k_i_9)); pure (__k_cmp_10 == (Option.some (88 : UInt8))))) else pure false); if __k_if_11 then (do let __k_lv_13 ← (do let __k_arg_12 ← (KayoLift.kLift (KayoInt.kAdd idx (2 : UInt64))); KayoBody.lift (__kayo_fn_scan_hex_end s __k_arg_12 len)); (let «end» := __k_lv_13; (do let __k_arg_14 ← (KayoLift.kLift (KayoInt.kSub fuel (1 : UInt64))); (__kayo_req_obj_lex_loop s «end» len lits (acc ++ [(kayoStrSlice s idx «end»)]) __k_arg_14)))) else (if (__kayo_fn_is_ascii_digit_b b) then (do let __k_lv_16 ← (do let __k_arg_15 ← (KayoLift.kLift (KayoInt.kAdd idx (1 : UInt64))); KayoBody.lift (__kayo_fn_scan_digits_end s __k_arg_15 len)); (let «end» := __k_lv_16; (do let __k_arg_17 ← (KayoLift.kLift (KayoInt.kSub fuel (1 : UInt64))); (__kayo_req_obj_lex_loop s «end» len lits (acc ++ [(kayoStrSlice s idx «end»)]) __k_arg_17)))) else (if (__kayo_fn_is_ascii_alpha_b b) then (do let __k_lv_19 ← (do let __k_arg_18 ← (KayoLift.kLift (KayoInt.kAdd idx (1 : UInt64))); KayoBody.lift (__kayo_fn_scan_ident_end s __k_arg_18 len)); (let «end» := __k_lv_19; (do let __k_arg_20 ← (KayoLift.kLift (KayoInt.kSub fuel (1 : UInt64))); (__kayo_req_obj_lex_loop s «end» len lits (acc ++ [(kayoStrSlice s idx «end»)]) __k_arg_20)))) else (do let __k_lv_21 ← (KayoLift.kLift (__kayo_fn_longest_lit_match s idx len lits (0 : UInt64))); (let ml := __k_lv_21; (if (decide (ml > (0 : UInt64))) then (do let __k_arg_22 ← (KayoLift.kLift (KayoInt.kAdd idx ml)); let __k_arg_25 ← (do let __k_e_24 ← (do let __k_b_23 ← (KayoLift.kLift (KayoInt.kAdd idx ml)); pure (kayoStrSlice s idx __k_b_23)); pure (acc ++ [__k_e_24])); let __k_arg_26 ← (KayoLift.kLift (KayoInt.kSub fuel (1 : UInt64))); (__kayo_req_obj_lex_loop s __k_arg_22 len lits __k_arg_25 __k_arg_26)) else (pure Option.none)))))))))))) : KayoBody kayo_obj_lex_loopIn kayo_obj_lex_loopOut Unit (Option (List String))) (fun _ => none)
def kayo_obj_lex_loop_body : kayo_obj_lex_loopIn → KayoBody kayo_obj_lex_loopIn kayo_obj_lex_loopOut Empty kayo_obj_lex_loopOut
  | .call_obj_lex_loop s idx len lits acc fuel => do let v ← __kayo_body_obj_lex_loop s idx len lits acc fuel; pure (.ret_obj_lex_loop v)
def kayo_obj_lex_loop_step (r : kayo_obj_lex_loopIn → Outcome kayo_obj_lex_loopOut) (s : kayo_obj_lex_loopIn) := (kayo_obj_lex_loop_body s).run r
theorem kayo_obj_lex_loop_fuel_mono : FuelMono (runFuel kayo_obj_lex_loop_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_obj_lex_loop_body)
def __kayo_fn_obj_lex_loop_fuel (fuel' : Nat) (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (acc : (List String)) (fuel : UInt64) : Outcome (Option (List String)) := do
  match ← runFuel kayo_obj_lex_loop_step fuel' (.call_obj_lex_loop s idx len lits acc fuel) with
  | .ret_obj_lex_loop v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_obj_lex_loop (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (acc : (List String)) (fuel : UInt64) : Outcome (Option (List String)) := __kayo_fn_obj_lex_loop_fuel defaultFuel s idx len lits acc fuel
@[expose] def __kayo_fn_obj_lex_str (g : ObjGrammar) (s : String) : Outcome (Option (List String)) :=
  ((let len := (UInt64.ofNat (s).utf8ByteSize); (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kAdd len (1 : UInt64))); KayoBody.lift (__kayo_fn_obj_lex_loop s (0 : UInt64) len (g).lit_list ([] : List String) __k_arg_1))) : KayoBody Unit Unit Empty (Option (List String))).run (fun _ => .timeout)
def __kayo_fn_cfg_sym_key (sym : CfgSym) : String :=
  Id.run ((match sym with | (CfgSym.Lit l) => (pure (KayoConcat.kConcat "L:" l)) | (CfgSym.Tok t) => (pure (KayoConcat.kConcat "T:" t)) | (CfgSym.Nt n) => (pure (KayoConcat.kConcat "N:" n))) : Id String)
def __kayo_fn_find_state_index (sts : (List ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))))) (target : (KayoSet (UInt64 × UInt64))) (idx : UInt64) : KayoRes (Option UInt64) :=
  (match sts with | [] => (pure Option.none) | ((st_set, _) :: rest) => (if (st_set == target) then (pure (Option.some idx)) else (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kAdd idx (1 : UInt64))); KayoLift.kLift (__kayo_fn_find_state_index rest target __k_arg_0))))
def __kayo_fn_resolve_sr_action (shift_st : UInt64) (red_rule : UInt64) (tok_key : String) (rules : (List CfgRule)) (tok_prec : (KayoMap String (Int × String))) : LrAction :=
  Id.run ((do let __k_lv_1 ← (let __k_scrut_0 := (kayoListGet rules red_rule); (match __k_scrut_0 with | (Option.some r) => (pure ((r).prec, (r).assoc)) | Option.none => (pure ((0 : Int), "")))); (let r_prec := __k_lv_1; (let t_prec := (KayoMap.getOr tok_prec tok_key ((0 : Int), "")); (do let __k_lv_3 ← (pure r_prec); (let __k_p1_8 := (__k_lv_3).1; let __k_p2_9 := (__k_lv_3).2; (let r_lvl := __k_p1_8; (let r_assoc := __k_p2_9; (do let __k_lv_4 ← (pure t_prec); (let __k_p1_6 := (__k_lv_4).1; let __k_p2_7 := (__k_lv_4).2; (let t_lvl := __k_p1_6; (do let __k_if_5 ← (if (decide (r_lvl > (0 : Int))) then (pure (decide (t_lvl > (0 : Int)))) else pure false); if __k_if_5 then (if (decide (r_lvl < t_lvl)) then (pure (LrAction.Reduce red_rule)) else (if (decide (t_lvl < r_lvl)) then (pure (LrAction.Shift shift_st)) else (if (r_assoc == "left") then (pure (LrAction.Reduce red_rule)) else (if (r_assoc == "right") then (pure (LrAction.Shift shift_st)) else (pure LrAction.Conflict))))) else (pure (LrAction.Shift shift_st))))))))))))) : Id LrAction)
def __kayo_fn_merge_lr_action (existing : (Option LrAction)) (incoming : LrAction) (tok_key : String) (rules : (List CfgRule)) (tok_prec : (KayoMap String (Int × String))) : LrAction :=
  Id.run ((match existing with | Option.none => (pure incoming) | (Option.some prev) => (if (prev == incoming) then (pure prev) else (let __k_scrut_0 := (prev, incoming); (match __k_scrut_0 with | ((LrAction.Shift s), (LrAction.Reduce r)) | ((LrAction.Reduce r), (LrAction.Shift s)) => (pure (__kayo_fn_resolve_sr_action s r tok_key rules tok_prec)) | _ => (pure LrAction.Conflict))))) : Id LrAction)
def __kayo_fn_insert_lr_action (act : (KayoMap (UInt64 × String) LrAction)) (st : UInt64) (tok_key : String) (incoming : LrAction) (rules : (List CfgRule)) (tok_prec : (KayoMap String (Int × String))) : (KayoMap (UInt64 × String) LrAction) :=
  Id.run ((let merged := (__kayo_fn_merge_lr_action (KayoMap.get act (st, tok_key)) incoming tok_key rules tok_prec); (pure (KayoMap.insert act (st, tok_key) merged))) : Id (KayoMap (UInt64 × String) LrAction))
inductive kayo_lr0_closure_loopIn where
  | call_lr0_closure_loop (queue : (List (UInt64 × UInt64))) (seen : (KayoSet (UInt64 × UInt64))) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (fuel : UInt64)
inductive kayo_lr0_closure_loopOut where
  | ret_lr0_closure_loop : ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))) → kayo_lr0_closure_loopOut
abbrev __kayo_req_lr0_closure_loop {ε : Type} (queue : (List (UInt64 × UInt64))) (seen : (KayoSet (UInt64 × UInt64))) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (fuel : UInt64) : KayoBody kayo_lr0_closure_loopIn kayo_lr0_closure_loopOut ε ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))) :=
  KayoBody.bind (KayoBody.request (.call_lr0_closure_loop queue seen items rules fuel)) fun
    | .ret_lr0_closure_loop v => pure v
    | _ => KayoLift.kRefuse "invalid-dispatch"
def __kayo_body_lr0_closure_loop (queue : (List (UInt64 × UInt64))) (seen : (KayoSet (UInt64 × UInt64))) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (fuel : UInt64) : KayoBody kayo_lr0_closure_loopIn kayo_lr0_closure_loopOut Empty ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))) :=
  (if (fuel == (0 : UInt64)) then (pure (seen, items)) else (match queue with | [] => (pure (seen, items)) | ((ri, dot) :: rest) => (let items2 := (items ++ [(ri, dot)]); (do let __k_lv_2 ← (let __k_scrut_1 := (kayoListGet rules ri); (match __k_scrut_1 with | (Option.some r) => (pure (kayoListGet (r).rhs dot)) | Option.none => (pure Option.none))); (let next_sym := __k_lv_2; (match next_sym with | (Option.some (CfgSym.Nt b)) => (do let __k_lv_3 ← (KayoLift.kLift (__kayo_fn_add_lr0_items_for_nt rules (0 : UInt64) b seen rest)); (let __k_p1_5 := (__k_lv_3).1; let __k_p2_6 := (__k_lv_3).2; (let seen2 := __k_p1_5; (let queue2 := __k_p2_6; (do let __k_arg_4 ← (KayoLift.kLift (KayoInt.kSub fuel (1 : UInt64))); (__kayo_req_lr0_closure_loop queue2 seen2 items2 rules __k_arg_4)))))) | _ => (do let __k_arg_7 ← (KayoLift.kLift (KayoInt.kSub fuel (1 : UInt64))); (__kayo_req_lr0_closure_loop rest seen items2 rules __k_arg_7))))))))
def kayo_lr0_closure_loop_body : kayo_lr0_closure_loopIn → KayoBody kayo_lr0_closure_loopIn kayo_lr0_closure_loopOut Empty kayo_lr0_closure_loopOut
  | .call_lr0_closure_loop queue seen items rules fuel => do let v ← __kayo_body_lr0_closure_loop queue seen items rules fuel; pure (.ret_lr0_closure_loop v)
def kayo_lr0_closure_loop_step (r : kayo_lr0_closure_loopIn → Outcome kayo_lr0_closure_loopOut) (s : kayo_lr0_closure_loopIn) := (kayo_lr0_closure_loop_body s).run r
theorem kayo_lr0_closure_loop_fuel_mono : FuelMono (runFuel kayo_lr0_closure_loop_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_lr0_closure_loop_body)
def __kayo_fn_lr0_closure_loop_fuel (fuel' : Nat) (queue : (List (UInt64 × UInt64))) (seen : (KayoSet (UInt64 × UInt64))) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (fuel : UInt64) : Outcome ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))) := do
  match ← runFuel kayo_lr0_closure_loop_step fuel' (.call_lr0_closure_loop queue seen items rules fuel) with
  | .ret_lr0_closure_loop v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_lr0_closure_loop (queue : (List (UInt64 × UInt64))) (seen : (KayoSet (UInt64 × UInt64))) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (fuel : UInt64) : Outcome ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))) := __kayo_fn_lr0_closure_loop_fuel defaultFuel queue seen items rules fuel
def __kayo_fn_lr0_closure (seed : (List (UInt64 × UInt64))) (rules : (List CfgRule)) : Outcome ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))) :=
  ((do let __k_lv_2 ← (do let __k_fl_0 ← (pure seed); let __k_fi_1 ← (pure (KayoSet.empty : KayoSet (UInt64 × UInt64))); __k_fl_0.foldlM (fun s it => (pure (KayoSet.insert s it))) __k_fi_1); (let seen0 := __k_lv_2; (do let __k_lv_4 ← (do let __k_a_3 ← (KayoLift.kLift (KayoInt.kMul (UInt64.ofNat (rules).length) (16 : UInt64))); KayoLift.kLift (KayoInt.kAdd __k_a_3 (128 : UInt64))); (let fuel := __k_lv_4; (KayoBody.lift (__kayo_fn_lr0_closure_loop seed seen0 ([] : List (UInt64 × UInt64)) rules fuel)))))) : KayoBody Unit Unit Empty ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64)))).run (fun _ => .timeout)
def __kayo_fn_lr0_goto_seed (items : (List (UInt64 × UInt64))) (sym_key : String) (rules : (List CfgRule)) : KayoRes (List (UInt64 × UInt64)) :=
  (do let __k_fl_0 ← (pure items); let __k_fi_1 ← (pure ([] : List (UInt64 × UInt64))); __k_fl_0.foldlM (fun acc it => (do let __k_lv_2 ← (pure it); (let __k_p1_7 := (__k_lv_2).1; let __k_p2_8 := (__k_lv_2).2; (let ri := __k_p1_7; (let dot := __k_p2_8; (let __k_scrut_3 := (kayoListGet rules ri); (match __k_scrut_3 with | (Option.some r) => (let __k_scrut_4 := (kayoListGet (r).rhs dot); (match __k_scrut_4 with | (Option.some sym) => (if ((__kayo_fn_cfg_sym_key sym) == sym_key) then (do let __k_e_6 ← (do let __k_t2_5 ← (KayoLift.kLift (KayoInt.kAdd dot (1 : UInt64))); pure (ri, __k_t2_5)); pure (acc ++ [__k_e_6])) else (pure acc)) | Option.none => (pure acc))) | Option.none => (pure acc)))))))) __k_fi_1)
def __kayo_fn_populate_reductions (st : UInt64) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (follows : (KayoMap String (List String))) (tok_prec : (KayoMap String (Int × String))) (act : (KayoMap (UInt64 × String) LrAction)) : (KayoMap (UInt64 × String) LrAction) :=
  Id.run ((do let __k_fl_0 ← (pure items); let __k_fi_1 ← (pure act); __k_fl_0.foldlM (fun acc it => (do let __k_lv_2 ← (pure it); (let __k_p1_7 := (__k_lv_2).1; let __k_p2_8 := (__k_lv_2).2; (let ri := __k_p1_7; (let dot := __k_p2_8; (let __k_scrut_3 := (kayoListGet rules ri); (match __k_scrut_3 with | (Option.some r) => (if (dot == (UInt64.ofNat ((r).rhs).length)) then (if (ri == (0 : UInt64)) then (pure (__kayo_fn_insert_lr_action acc st "$" LrAction.Accept rules tok_prec)) else (let las := (KayoMap.getOr follows (r).lhs ([] : List String)); (do let __k_fl_5 ← (pure las); let __k_fi_6 ← (pure acc); __k_fl_5.foldlM (fun a2 la => (pure (__kayo_fn_insert_lr_action a2 st la (LrAction.Reduce ri) rules tok_prec))) __k_fi_6))) else (pure acc)) | Option.none => (pure acc)))))))) __k_fi_1) : Id (KayoMap (UInt64 × String) LrAction))
def __kayo_fn_state_outgoing_syms (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) : (List CfgSym) :=
  Id.run ((do let __k_lv_11 ← (do let __k_fl_0 ← (pure items); let __k_fi_1 ← (pure ((KayoSet.empty : KayoSet String), ([] : List CfgSym))); __k_fl_0.foldlM (fun acc it => (do let __k_lv_2 ← (pure acc); (let __k_p1_9 := (__k_lv_2).1; let __k_p2_10 := (__k_lv_2).2; (let seen := __k_p1_9; (let out := __k_p2_10; (do let __k_lv_3 ← (pure it); (let __k_p1_7 := (__k_lv_3).1; let __k_p2_8 := (__k_lv_3).2; (let ri := __k_p1_7; (let dot := __k_p2_8; (let __k_scrut_4 := (kayoListGet rules ri); (match __k_scrut_4 with | (Option.some r) => (let __k_scrut_5 := (kayoListGet (r).rhs dot); (match __k_scrut_5 with | (Option.some sym) => (let k := (__kayo_fn_cfg_sym_key sym); (if (KayoSet.contains seen k) then (pure (seen, out)) else (pure ((KayoSet.insert seen k), (out ++ [sym]))))) | Option.none => (pure (seen, out)))) | Option.none => (pure (seen, out))))))))))))) __k_fi_1); (let __k_p1_12 := (__k_lv_11).1; let __k_p2_13 := (__k_lv_11).2; (let syms := __k_p2_13; (pure syms)))) : Id (List CfgSym))
inductive kayo_build_lr1_states_loopIn where
  | call_build_lr1_states_loop (cursor : UInt64) (sts_in : (List ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))))) (act : (KayoMap (UInt64 × String) LrAction)) (goto_tbl : (KayoMap (UInt64 × String) UInt64)) (rules : (List CfgRule)) (follows : (KayoMap String (List String))) (tok_prec : (KayoMap String (Int × String))) (fuel : UInt64)
inductive kayo_build_lr1_states_loopOut where
  | ret_build_lr1_states_loop : LrTable → kayo_build_lr1_states_loopOut
abbrev __kayo_req_build_lr1_states_loop {ε : Type} (cursor : UInt64) (sts_in : (List ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))))) (act : (KayoMap (UInt64 × String) LrAction)) (goto_tbl : (KayoMap (UInt64 × String) UInt64)) (rules : (List CfgRule)) (follows : (KayoMap String (List String))) (tok_prec : (KayoMap String (Int × String))) (fuel : UInt64) : KayoBody kayo_build_lr1_states_loopIn kayo_build_lr1_states_loopOut ε LrTable :=
  KayoBody.bind (KayoBody.request (.call_build_lr1_states_loop cursor sts_in act goto_tbl rules follows tok_prec fuel)) fun
    | .ret_build_lr1_states_loop v => pure v
    | _ => KayoLift.kRefuse "invalid-dispatch"
def __kayo_body_build_lr1_states_loop (cursor : UInt64) (sts_in : (List ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))))) (act : (KayoMap (UInt64 × String) LrAction)) (goto_tbl : (KayoMap (UInt64 × String) UInt64)) (rules : (List CfgRule)) (follows : (KayoMap String (List String))) (tok_prec : (KayoMap String (Int × String))) (fuel : UInt64) : KayoBody kayo_build_lr1_states_loopIn kayo_build_lr1_states_loopOut Empty LrTable :=
  (do let __k_if_0 ← (if (fuel == (0 : UInt64)) then pure true else (pure (decide (cursor >= (UInt64.ofNat (sts_in).length))))); if __k_if_0 then (pure ({ rules := rules, action := act, goto := goto_tbl } : LrTable)) else (do let __k_lv_2 ← (let __k_scrut_1 := (kayoListGet sts_in cursor); (match __k_scrut_1 with | (Option.some (_, its)) => (pure its) | Option.none => (pure ([] : List (UInt64 × UInt64))))); (let cur_items := __k_lv_2; (let act1 := (__kayo_fn_populate_reductions cursor cur_items rules follows tok_prec act); (let syms := (__kayo_fn_state_outgoing_syms cur_items rules); (do let __k_lv_21 ← (do let __k_fl_5 ← (pure syms); let __k_fi_6 ← (pure (sts_in, (act1, goto_tbl))); __k_fl_5.foldlM (fun acc sym => (do let __k_lv_7 ← (pure acc); (let __k_p1_17 := (__k_lv_7).1; let __k_p2_18 := (__k_lv_7).2; (let sts := __k_p1_17; (let __k_p1_19 := (__k_p2_18).1; let __k_p2_20 := (__k_p2_18).2; (let a_map := __k_p1_19; (let g_map := __k_p2_20; (let sk := (__kayo_fn_cfg_sym_key sym); (do let __k_lv_9 ← (KayoLift.kLift (__kayo_fn_lr0_goto_seed cur_items sk rules)); (let seed := __k_lv_9; (do let __k_lv_10 ← (KayoBody.lift (__kayo_fn_lr0_closure seed rules)); (let __k_p1_15 := (__k_lv_10).1; let __k_p2_16 := (__k_lv_10).2; (let next_set := __k_p1_15; (let next_items := __k_p2_16; (do let __k_lv_12 ← (do let __k_scrut_11 ← (KayoLift.kLift (__kayo_fn_find_state_index sts next_set (0 : UInt64))); (match __k_scrut_11 with | (Option.some idx) => (pure (sts, idx)) | Option.none => (pure ((sts ++ [(next_set, next_items)]), (UInt64.ofNat (sts).length))))); (let __k_p1_13 := (__k_lv_12).1; let __k_p2_14 := (__k_lv_12).2; (let sts2 := __k_p1_13; (let next_idx := __k_p2_14; (match sym with | (CfgSym.Nt nt) => (pure (sts2, (a_map, (KayoMap.insert g_map (cursor, nt) next_idx)))) | _ => (pure (sts2, ((__kayo_fn_insert_lr_action a_map cursor sk (LrAction.Shift next_idx) rules tok_prec), g_map)))))))))))))))))))))) __k_fi_6); (let __k_p1_24 := (__k_lv_21).1; let __k_p2_25 := (__k_lv_21).2; (let states2 := __k_p1_24; (let __k_p1_26 := (__k_p2_25).1; let __k_p2_27 := (__k_p2_25).2; (let act2 := __k_p1_26; (let goto2 := __k_p2_27; (do let __k_arg_22 ← (KayoLift.kLift (KayoInt.kAdd cursor (1 : UInt64))); let __k_arg_23 ← (KayoLift.kLift (KayoInt.kSub fuel (1 : UInt64))); (__kayo_req_build_lr1_states_loop __k_arg_22 states2 act2 goto2 rules follows tok_prec __k_arg_23)))))))))))))
def kayo_build_lr1_states_loop_body : kayo_build_lr1_states_loopIn → KayoBody kayo_build_lr1_states_loopIn kayo_build_lr1_states_loopOut Empty kayo_build_lr1_states_loopOut
  | .call_build_lr1_states_loop cursor sts_in act goto_tbl rules follows tok_prec fuel => do let v ← __kayo_body_build_lr1_states_loop cursor sts_in act goto_tbl rules follows tok_prec fuel; pure (.ret_build_lr1_states_loop v)
def kayo_build_lr1_states_loop_step (r : kayo_build_lr1_states_loopIn → Outcome kayo_build_lr1_states_loopOut) (s : kayo_build_lr1_states_loopIn) := (kayo_build_lr1_states_loop_body s).run r
theorem kayo_build_lr1_states_loop_fuel_mono : FuelMono (runFuel kayo_build_lr1_states_loop_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_build_lr1_states_loop_body)
def __kayo_fn_build_lr1_states_loop_fuel (fuel' : Nat) (cursor : UInt64) (sts_in : (List ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))))) (act : (KayoMap (UInt64 × String) LrAction)) (goto_tbl : (KayoMap (UInt64 × String) UInt64)) (rules : (List CfgRule)) (follows : (KayoMap String (List String))) (tok_prec : (KayoMap String (Int × String))) (fuel : UInt64) : Outcome LrTable := do
  match ← runFuel kayo_build_lr1_states_loop_step fuel' (.call_build_lr1_states_loop cursor sts_in act goto_tbl rules follows tok_prec fuel) with
  | .ret_build_lr1_states_loop v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_build_lr1_states_loop (cursor : UInt64) (sts_in : (List ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))))) (act : (KayoMap (UInt64 × String) LrAction)) (goto_tbl : (KayoMap (UInt64 × String) UInt64)) (rules : (List CfgRule)) (follows : (KayoMap String (List String))) (tok_prec : (KayoMap String (Int × String))) (fuel : UInt64) : Outcome LrTable := __kayo_fn_build_lr1_states_loop_fuel defaultFuel cursor sts_in act goto_tbl rules follows tok_prec fuel
def __kayo_fn_dedup_str_list (xs : (List String)) (seen : (KayoSet String)) (acc : (List String)) : KayoRes (List String) :=
  (match xs with | [] => (pure acc) | (x :: rest) => (if (KayoSet.contains seen x) then (KayoLift.kLift (__kayo_fn_dedup_str_list rest seen acc)) else (KayoLift.kLift (__kayo_fn_dedup_str_list rest (KayoSet.insert seen x) (acc ++ [x])))))
def __kayo_fn_first_of_prefix_terms (syms : (List CfgSym)) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) (acc : (List String)) : KayoRes (List String) :=
  (match syms with | [] => (pure acc) | ((CfgSym.Lit l) :: _) => (pure (acc ++ [(KayoConcat.kConcat "L:" l)])) | ((CfgSym.Tok t) :: _) => (pure (acc ++ [(KayoConcat.kConcat "T:" t)])) | ((CfgSym.Nt n) :: rest) => (let acc2 := (acc ++ (KayoMap.getOr firsts n ([] : List String))); (if (KayoSet.contains nullable n) then (KayoLift.kLift (__kayo_fn_first_of_prefix_terms rest nullable firsts acc2)) else (pure acc2))))
def __kayo_fn_compute_follow_rule (lhs : String) (rhs : (List CfgSym)) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) (follows : (KayoMap String (List String))) : KayoRes (KayoMap String (List String)) :=
  (match rhs with | [] => (pure follows) | ((CfgSym.Nt b) :: rest) => (do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_first_of_prefix_terms rest nullable firsts ([] : List String))); (let first_rest := __k_lv_0; (do let __k_lv_1 ← (if (__kayo_fn_all_syms_nullable rest nullable) then (pure (KayoMap.getOr follows lhs ([] : List String))) else (pure ([] : List String))); (let inherited := __k_lv_1; (let cur := (KayoMap.getOr follows b ([] : List String)); (do let __k_lv_3 ← (KayoLift.kLift (__kayo_fn_dedup_str_list ((cur ++ first_rest) ++ inherited) (KayoSet.empty : KayoSet String) ([] : List String))); (let merged := __k_lv_3; (KayoLift.kLift (__kayo_fn_compute_follow_rule lhs rest nullable firsts (KayoMap.insert follows b merged)))))))))) | (_ :: rest) => (KayoLift.kLift (__kayo_fn_compute_follow_rule lhs rest nullable firsts follows)))
def __kayo_fn_compute_follow_pass (rules : (List CfgRule)) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) (follows : (KayoMap String (List String))) : KayoRes (KayoMap String (List String)) :=
  (do let __k_fl_0 ← (pure rules); let __k_fi_1 ← (pure follows); __k_fl_0.foldlM (fun acc r => (KayoLift.kLift (__kayo_fn_compute_follow_rule (r).lhs (r).rhs nullable firsts acc))) __k_fi_1)
inductive kayo_compute_follow_setsIn where
  | call_compute_follow_sets (rules : (List CfgRule)) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) (rounds : UInt64) (follows : (KayoMap String (List String)))
inductive kayo_compute_follow_setsOut where
  | ret_compute_follow_sets : (KayoMap String (List String)) → kayo_compute_follow_setsOut
abbrev __kayo_req_compute_follow_sets {ε : Type} (rules : (List CfgRule)) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) (rounds : UInt64) (follows : (KayoMap String (List String))) : KayoBody kayo_compute_follow_setsIn kayo_compute_follow_setsOut ε (KayoMap String (List String)) :=
  KayoBody.bind (KayoBody.request (.call_compute_follow_sets rules nullable firsts rounds follows)) fun
    | .ret_compute_follow_sets v => pure v
    | _ => KayoLift.kRefuse "invalid-dispatch"
def __kayo_body_compute_follow_sets (rules : (List CfgRule)) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) (rounds : UInt64) (follows : (KayoMap String (List String))) : KayoBody kayo_compute_follow_setsIn kayo_compute_follow_setsOut Empty (KayoMap String (List String)) :=
  (if (rounds == (0 : UInt64)) then (pure follows) else (do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_compute_follow_pass rules nullable firsts follows)); (let f2 := __k_lv_0; (if (f2 == follows) then (pure f2) else (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kSub rounds (1 : UInt64))); (__kayo_req_compute_follow_sets rules nullable firsts __k_arg_1 f2))))))
def kayo_compute_follow_sets_body : kayo_compute_follow_setsIn → KayoBody kayo_compute_follow_setsIn kayo_compute_follow_setsOut Empty kayo_compute_follow_setsOut
  | .call_compute_follow_sets rules nullable firsts rounds follows => do let v ← __kayo_body_compute_follow_sets rules nullable firsts rounds follows; pure (.ret_compute_follow_sets v)
def kayo_compute_follow_sets_step (r : kayo_compute_follow_setsIn → Outcome kayo_compute_follow_setsOut) (s : kayo_compute_follow_setsIn) := (kayo_compute_follow_sets_body s).run r
theorem kayo_compute_follow_sets_fuel_mono : FuelMono (runFuel kayo_compute_follow_sets_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_compute_follow_sets_body)
def __kayo_fn_compute_follow_sets_fuel (fuel : Nat) (rules : (List CfgRule)) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) (rounds : UInt64) (follows : (KayoMap String (List String))) : Outcome (KayoMap String (List String)) := do
  match ← runFuel kayo_compute_follow_sets_step fuel (.call_compute_follow_sets rules nullable firsts rounds follows) with
  | .ret_compute_follow_sets v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_compute_follow_sets (rules : (List CfgRule)) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) (rounds : UInt64) (follows : (KayoMap String (List String))) : Outcome (KayoMap String (List String)) := __kayo_fn_compute_follow_sets_fuel defaultFuel rules nullable firsts rounds follows
def __kayo_fn_compute_first_pass (rules : (List CfgRule)) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) : KayoRes ((KayoSet String) × (KayoMap String (List String))) :=
  (do let __k_fl_0 ← (pure rules); let __k_fi_1 ← (pure (nullable, firsts)); __k_fl_0.foldlM (fun acc r => (do let __k_lv_2 ← (pure acc); (let __k_p1_7 := (__k_lv_2).1; let __k_p2_8 := (__k_lv_2).2; (let nul := __k_p1_7; (let fm := __k_p2_8; (do let __k_lv_3 ← (if (__kayo_fn_all_syms_nullable (r).rhs nul) then (pure (KayoSet.insert nul (r).lhs)) else (pure nul)); (let nul2 := __k_lv_3; (do let __k_lv_4 ← (KayoLift.kLift (__kayo_fn_first_of_prefix_terms (r).rhs nul2 fm ([] : List String))); (let add_terms := __k_lv_4; (let cur := (KayoMap.getOr fm (r).lhs ([] : List String)); (do let __k_lv_6 ← (KayoLift.kLift (__kayo_fn_dedup_str_list (cur ++ add_terms) (KayoSet.empty : KayoSet String) ([] : List String))); (let merged := __k_lv_6; (pure (nul2, (KayoMap.insert fm (r).lhs merged))))))))))))))) __k_fi_1)
inductive kayo_compute_nullable_and_firstIn where
  | call_compute_nullable_and_first (rules : (List CfgRule)) (rounds : UInt64) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String)))
inductive kayo_compute_nullable_and_firstOut where
  | ret_compute_nullable_and_first : ((KayoSet String) × (KayoMap String (List String))) → kayo_compute_nullable_and_firstOut
abbrev __kayo_req_compute_nullable_and_first {ε : Type} (rules : (List CfgRule)) (rounds : UInt64) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) : KayoBody kayo_compute_nullable_and_firstIn kayo_compute_nullable_and_firstOut ε ((KayoSet String) × (KayoMap String (List String))) :=
  KayoBody.bind (KayoBody.request (.call_compute_nullable_and_first rules rounds nullable firsts)) fun
    | .ret_compute_nullable_and_first v => pure v
    | _ => KayoLift.kRefuse "invalid-dispatch"
def __kayo_body_compute_nullable_and_first (rules : (List CfgRule)) (rounds : UInt64) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) : KayoBody kayo_compute_nullable_and_firstIn kayo_compute_nullable_and_firstOut Empty ((KayoSet String) × (KayoMap String (List String))) :=
  (if (rounds == (0 : UInt64)) then (pure (nullable, firsts)) else (do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_compute_first_pass rules nullable firsts)); (let __k_p1_3 := (__k_lv_0).1; let __k_p2_4 := (__k_lv_0).2; (let n2 := __k_p1_3; (let f2 := __k_p2_4; (do let __k_if_1 ← (if (n2 == nullable) then (pure (f2 == firsts)) else pure false); if __k_if_1 then (pure (n2, f2)) else (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kSub rounds (1 : UInt64))); (__kayo_req_compute_nullable_and_first rules __k_arg_2 n2 f2))))))))
def kayo_compute_nullable_and_first_body : kayo_compute_nullable_and_firstIn → KayoBody kayo_compute_nullable_and_firstIn kayo_compute_nullable_and_firstOut Empty kayo_compute_nullable_and_firstOut
  | .call_compute_nullable_and_first rules rounds nullable firsts => do let v ← __kayo_body_compute_nullable_and_first rules rounds nullable firsts; pure (.ret_compute_nullable_and_first v)
def kayo_compute_nullable_and_first_step (r : kayo_compute_nullable_and_firstIn → Outcome kayo_compute_nullable_and_firstOut) (s : kayo_compute_nullable_and_firstIn) := (kayo_compute_nullable_and_first_body s).run r
theorem kayo_compute_nullable_and_first_fuel_mono : FuelMono (runFuel kayo_compute_nullable_and_first_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_compute_nullable_and_first_body)
def __kayo_fn_compute_nullable_and_first_fuel (fuel : Nat) (rules : (List CfgRule)) (rounds : UInt64) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) : Outcome ((KayoSet String) × (KayoMap String (List String))) := do
  match ← runFuel kayo_compute_nullable_and_first_step fuel (.call_compute_nullable_and_first rules rounds nullable firsts) with
  | .ret_compute_nullable_and_first v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_compute_nullable_and_first (rules : (List CfgRule)) (rounds : UInt64) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) : Outcome ((KayoSet String) × (KayoMap String (List String))) := __kayo_fn_compute_nullable_and_first_fuel defaultFuel rules rounds nullable firsts
def __kayo_fn_build_lr1_table (g : ObjGrammar) : Outcome LrTable :=
  ((do let __k_lv_0 ← (KayoLift.kLift (KayoInt.kAdd (UInt64.ofNat ((g).rules).length) (4 : UInt64))); (let rounds := __k_lv_0; (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_compute_nullable_and_first (g).rules rounds (KayoSet.empty : KayoSet String) (KayoMap.empty : KayoMap String (List String)))); (let __k_p1_5 := (__k_lv_1).1; let __k_p2_6 := (__k_lv_1).2; (let nullable := __k_p1_5; (let firsts := __k_p2_6; (let init_follows := (KayoMap.insert (KayoMap.empty : KayoMap String (List String)) "#START" ["$"]); (do let __k_lv_3 ← (KayoBody.lift (__kayo_fn_compute_follow_sets (g).rules nullable firsts rounds init_follows)); (let follows := __k_lv_3; (do let __k_lv_4 ← (KayoBody.lift (__kayo_fn_lr0_closure [((0 : UInt64), (0 : UInt64))] (g).rules)); (let init_st := __k_lv_4; (KayoBody.lift (__kayo_fn_build_lr1_states_loop (0 : UInt64) [init_st] (KayoMap.empty : KayoMap (UInt64 × String) LrAction) (KayoMap.empty : KayoMap (UInt64 × String) UInt64) (g).rules follows (g).tok_prec (256 : UInt64)))))))))))))) : KayoBody Unit Unit Empty LrTable).run (fun _ => .timeout)
def __kayo_fn_find_matching_tok_action (specs : (List ObjTokSpec)) (g : ObjGrammar) (tok : String) (st : UInt64) (act : (KayoMap (UInt64 × String) LrAction)) : Outcome (Option (String × KVal)) :=
  ((match specs with | [] => (pure Option.none) | (spec :: rest) => (if (spec).is_skip then (KayoBody.lift (__kayo_fn_find_matching_tok_action rest g tok st act)) else (let key := (KayoConcat.kConcat "T:" (spec).name); (if (KayoMap.contains act (st, key)) then (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_match_obj_tok_spec spec g tok)); (match __k_scrut_1 with | (Option.some v) => (pure (Option.some (key, v))) | Option.none => (KayoBody.lift (__kayo_fn_find_matching_tok_action rest g tok st act)))) else (KayoBody.lift (__kayo_fn_find_matching_tok_action rest g tok st act)))))) : KayoBody Unit Unit Empty (Option (String × KVal))).run (fun _ => .timeout)
def __kayo_fn_classify_lr_lookahead (g : ObjGrammar) (st : UInt64) (act : (KayoMap (UInt64 × String) LrAction)) (tok : String) : Outcome (Option (String × KVal)) :=
  ((let lit_key := (KayoConcat.kConcat "L:" tok); (if (KayoMap.contains act (st, lit_key)) then (pure (Option.some (lit_key, (KVal.Str tok)))) else (KayoBody.lift (__kayo_fn_find_matching_tok_action (g).toks g tok st act)))) : KayoBody Unit Unit Empty (Option (String × KVal))).run (fun _ => .timeout)
inductive kayo_lr1_parse_loopIn where
  | call_lr1_parse_loop (tbl : LrTable) (g : ObjGrammar) (toks : (List String)) (pos : UInt64) (st_stack : (List UInt64)) (val_stack : (List KVal)) (fuel : UInt64)
inductive kayo_lr1_parse_loopOut where
  | ret_lr1_parse_loop : (Option KVal) → kayo_lr1_parse_loopOut
abbrev __kayo_req_lr1_parse_loop {ε : Type} (tbl : LrTable) (g : ObjGrammar) (toks : (List String)) (pos : UInt64) (st_stack : (List UInt64)) (val_stack : (List KVal)) (fuel : UInt64) : KayoBody kayo_lr1_parse_loopIn kayo_lr1_parse_loopOut ε (Option KVal) :=
  KayoBody.bind (KayoBody.request (.call_lr1_parse_loop tbl g toks pos st_stack val_stack fuel)) fun
    | .ret_lr1_parse_loop v => pure v
    | _ => KayoLift.kRefuse "invalid-dispatch"
def __kayo_body_lr1_parse_loop (tbl : LrTable) (g : ObjGrammar) (toks : (List String)) (pos : UInt64) (st_stack : (List UInt64)) (val_stack : (List KVal)) (fuel : UInt64) : KayoBody kayo_lr1_parse_loopIn kayo_lr1_parse_loopOut Empty (Option KVal) :=
  KayoBody.finish ((if (fuel == (0 : UInt64)) then (pure Option.none) else (let st_len := (UInt64.ofNat (st_stack).length); (do let __k_lv_3 ← (do let __k_tr_1 ← (do let __k_i_2 ← (KayoLift.kLift (KayoInt.kSub st_len (1 : UInt64))); pure (kayoListGet st_stack __k_i_2)); KayoBody.opt __k_tr_1); (let st := __k_lv_3; (do let __k_lv_7 ← (if (decide (pos >= (UInt64.ofNat (toks).length))) then (pure ("$", KVal.Unit)) else (do let __k_lv_5 ← (do let __k_tr_4 ← (pure (kayoListGet toks pos)); KayoBody.opt __k_tr_4); (let tok := __k_lv_5; (do let __k_tr_6 ← (KayoBody.lift (__kayo_fn_classify_lr_lookahead g st (tbl).action tok)); KayoBody.opt __k_tr_6)))); (let __k_p1_31 := (__k_lv_7).1; let __k_p2_32 := (__k_lv_7).2; (let la_key := __k_p1_31; (let la_val := __k_p2_32; (do let __k_lv_9 ← (do let __k_tr_8 ← (pure (KayoMap.get (tbl).action (st, la_key))); KayoBody.opt __k_tr_8); (let step := __k_lv_9; (match step with | (LrAction.Accept ) => (pure (kayoListGet val_stack (0 : UInt64))) | (LrAction.Conflict ) => (pure Option.none) | (LrAction.Shift ns) => (do let __k_arg_10 ← (KayoLift.kLift (KayoInt.kAdd pos (1 : UInt64))); let __k_arg_11 ← (KayoLift.kLift (KayoInt.kSub fuel (1 : UInt64))); (__kayo_req_lr1_parse_loop tbl g toks __k_arg_10 (st_stack ++ [ns]) (val_stack ++ [la_val]) __k_arg_11)) | (LrAction.Reduce ri) => (do let __k_lv_13 ← (do let __k_tr_12 ← (pure (kayoListGet (tbl).rules ri)); KayoBody.opt __k_tr_12); (let r := __k_lv_13; (let k := (UInt64.ofNat ((r).rhs).length); (let vlen := (UInt64.ofNat (val_stack).length); (do let __k_if_16 ← (if (decide (st_len <= k)) then pure true else (pure (decide (vlen < k)))); if __k_if_16 then (pure Option.none) else (do let __k_lv_18 ← (do let __k_n_17 ← (KayoLift.kLift (KayoInt.kSub st_len k)); pure (kayoListTake st_stack __k_n_17)); (let st_stack2 := __k_lv_18; (do let __k_lv_20 ← (do let __k_n_19 ← (KayoLift.kLift (KayoInt.kSub vlen k)); pure (kayoListTake val_stack __k_n_19)); (let val_prefix := __k_lv_20; (do let __k_lv_22 ← (do let __k_n_21 ← (KayoLift.kLift (KayoInt.kSub vlen k)); pure (kayoListDrop val_stack __k_n_21)); (let popped := __k_lv_22; (do let __k_lv_24 ← (do let __k_tr_23 ← (pure (__kayo_fn_apply_cfg_action (r).action popped)); KayoBody.opt __k_tr_23); (let reduced := __k_lv_24; (do let __k_lv_27 ← (do let __k_tr_25 ← (do let __k_i_26 ← (KayoLift.kLift (KayoInt.kSub (UInt64.ofNat (st_stack2).length) (1 : UInt64))); pure (kayoListGet st_stack2 __k_i_26)); KayoBody.opt __k_tr_25); (let top_st := __k_lv_27; (do let __k_lv_29 ← (do let __k_tr_28 ← (pure (KayoMap.get (tbl).goto (top_st, (r).lhs))); KayoBody.opt __k_tr_28); (let next_st := __k_lv_29; (do let __k_arg_30 ← (KayoLift.kLift (KayoInt.kSub fuel (1 : UInt64))); (__kayo_req_lr1_parse_loop tbl g toks pos (st_stack2 ++ [next_st]) (val_prefix ++ [reduced]) __k_arg_30)))))))))))))))))))))))))))))) : KayoBody kayo_lr1_parse_loopIn kayo_lr1_parse_loopOut Unit (Option KVal)) (fun _ => none)
def kayo_lr1_parse_loop_body : kayo_lr1_parse_loopIn → KayoBody kayo_lr1_parse_loopIn kayo_lr1_parse_loopOut Empty kayo_lr1_parse_loopOut
  | .call_lr1_parse_loop tbl g toks pos st_stack val_stack fuel => do let v ← __kayo_body_lr1_parse_loop tbl g toks pos st_stack val_stack fuel; pure (.ret_lr1_parse_loop v)
def kayo_lr1_parse_loop_step (r : kayo_lr1_parse_loopIn → Outcome kayo_lr1_parse_loopOut) (s : kayo_lr1_parse_loopIn) := (kayo_lr1_parse_loop_body s).run r
theorem kayo_lr1_parse_loop_fuel_mono : FuelMono (runFuel kayo_lr1_parse_loop_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_lr1_parse_loop_body)
def __kayo_fn_lr1_parse_loop_fuel (fuel' : Nat) (tbl : LrTable) (g : ObjGrammar) (toks : (List String)) (pos : UInt64) (st_stack : (List UInt64)) (val_stack : (List KVal)) (fuel : UInt64) : Outcome (Option KVal) := do
  match ← runFuel kayo_lr1_parse_loop_step fuel' (.call_lr1_parse_loop tbl g toks pos st_stack val_stack fuel) with
  | .ret_lr1_parse_loop v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_lr1_parse_loop (tbl : LrTable) (g : ObjGrammar) (toks : (List String)) (pos : UInt64) (st_stack : (List UInt64)) (val_stack : (List KVal)) (fuel : UInt64) : Outcome (Option KVal) := __kayo_fn_lr1_parse_loop_fuel defaultFuel tbl g toks pos st_stack val_stack fuel
@[expose] def __kayo_fn_obj_parse_tokens (g : ObjGrammar) (toks : (List String)) : Outcome (Option KVal) :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_build_lr1_table g)); (let tbl := __k_lv_0; (do let __k_lv_4 ← (do let __k_a_3 ← (do let __k_a_1 ← (KayoLift.kLift (KayoInt.kAdd (UInt64.ofNat (toks).length) (1 : UInt64))); let __k_b_2 ← (KayoLift.kLift (KayoInt.kAdd (UInt64.ofNat ((g).rules).length) (8 : UInt64))); KayoLift.kLift (KayoInt.kMul __k_a_1 __k_b_2)); KayoLift.kLift (KayoInt.kAdd __k_a_3 (64 : UInt64))); (let fuel := __k_lv_4; (KayoBody.lift (__kayo_fn_lr1_parse_loop tbl g toks (0 : UInt64) [(0 : UInt64)] ([] : List KVal) fuel)))))) : KayoBody Unit Unit Empty (Option KVal)).run (fun _ => .timeout)
@[expose] def __kayo_fn_obj_parse_str (g : ObjGrammar) (s : String) : Outcome (Option KVal) :=
  (KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_obj_lex_str g s)); KayoBody.opt __k_tr_0); (let toks := __k_lv_1; (KayoBody.lift (__kayo_fn_obj_parse_tokens g toks)))) : KayoBody Unit Unit Unit (Option KVal)) (fun _ => none) : KayoBody Unit Unit Empty (Option KVal)).run (fun _ => .timeout)
@[expose] def __kayo_fn_val_to_u256 (v : KVal) : (Option KayoU256) :=
  Id.run ((match v with | (KVal.U256Val u) => (pure (Option.some u)) | (KVal.Int _ n) => (pure (Option.some (kayoIntToU256 n))) | _ => (pure Option.none)) : Id (Option KayoU256))
@[expose] def __kayo_fn_cast_source (w : KWidth) (v : KVal) : KayoRes (Option Int) :=
  kayoFinishOpt ((do let __k_lv_1 ← (do let __k_tr_0 ← (pure (__kayo_fn_val_to_int v)); kayoUnwrapOpt __k_tr_0); (let n := __k_lv_1; (do let __k_arg_2 ← (KayoLift.kLift (__kayo_checked_mask_width w n)); pure (Option.some __k_arg_2)))) : KayoOpt (Option Int))
@[expose] def __kayo_fn_checked_trunc_div (w : KWidth) (a : Int) (b : Int) : (Except String KVal) :=
  Id.run ((if (b == (0 : Int)) then (pure (Except.error "div-by-zero")) else (pure (__kayo_fn_checked_int w (Int.tdiv (a : Int) b)))) : Id (Except String KVal))
@[expose] def __kayo_checked_checked_trunc_div (w : KWidth) (a : Int) (b : Int) : KayoRes (Except String KVal) :=
  (if (b == (0 : Int)) then (pure (Except.error "div-by-zero")) else (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kTruncDiv a b)); KayoLift.kLift (__kayo_checked_checked_int w __k_arg_0)))
@[expose] def __kayo_fn_checked_trunc_rem (w : KWidth) (a : Int) (b : Int) : (Except String KVal) :=
  Id.run ((if (b == (0 : Int)) then (pure (Except.error "div-by-zero")) else (pure (__kayo_fn_checked_int w (Int.tmod (a : Int) b)))) : Id (Except String KVal))
@[expose] def __kayo_checked_checked_trunc_rem (w : KWidth) (a : Int) (b : Int) : KayoRes (Except String KVal) :=
  (if (b == (0 : Int)) then (pure (Except.error "div-by-zero")) else (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kTruncRem a b)); KayoLift.kLift (__kayo_checked_checked_int w __k_arg_0)))
@[expose] def __kayo_fn_clamp_int (n : Int) (lo : Int) (hi : Int) : Int :=
  (if (decide (n < lo)) then lo else (if (decide (n > hi)) then hi else n))
@[expose] def __kayo_fn_saturating_int (w : KWidth) (n : Int) : KVal :=
  Id.run ((match w with | (KWidth.Int ) => (pure (KVal.Int KWidth.Int n)) | (KWidth.U256 ) => (pure (KVal.U256Val (kayoIntToU256 (__kayo_fn_clamp_int n (0 : Int) ((115792089237316195423570985008687907853269984665640564039457584007913129639935 : Int)))))) | _ => (pure (KVal.Int w (__kayo_fn_clamp_int n (__kayo_fn_width_min w) (__kayo_fn_width_max w))))) : Id KVal)
@[expose] def __kayo_checked_saturating_int (w : KWidth) (n : Int) : KayoRes KVal :=
  (match w with | (KWidth.Int ) => (pure (KVal.Int KWidth.Int n)) | (KWidth.U256 ) => (pure (KVal.U256Val (kayoIntToU256 (__kayo_fn_clamp_int n (0 : Int) ((115792089237316195423570985008687907853269984665640564039457584007913129639935 : Int)))))) | _ => (do let __k_ca_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_checked_width_min w)); pure (__kayo_fn_clamp_int n __k_arg_0 (__kayo_fn_width_max w))); pure (KVal.Int w __k_ca_1)))
@[expose] def __kayo_fn_saturating_mul_int (w : KWidth) (a : Int) (b : Int) : KVal :=
  Id.run ((pure (__kayo_fn_saturating_int w ((a : Int) * b))) : Id KVal)
@[expose] def __kayo_checked_saturating_mul_int (w : KWidth) (a : Int) (b : Int) : KayoRes KVal :=
  (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kMul a b)); KayoLift.kLift (__kayo_checked_saturating_int w __k_arg_0))
@[expose] def __kayo_fn_wrapping_mul_int (w : KWidth) (a : Int) (b : Int) : Int :=
  (__kayo_fn_mask_width w ((a : Int) * b))
@[expose] def __kayo_checked_wrapping_mul_int (w : KWidth) (a : Int) (b : Int) : KayoRes Int :=
  (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kMul a b)); KayoLift.kLift (__kayo_checked_mask_width w __k_arg_0))
@[expose] def __kayo_fn_width_from_type (ty : KType) : KWidth :=
  (match ty with | (KType.U8 ) => (KWidth.U8 ) | (KType.U16 ) => (KWidth.U16 ) | (KType.U32 ) => (KWidth.U32 ) | (KType.U64 ) => (KWidth.U64 ) | (KType.I64 ) => (KWidth.I64 ) | (KType.U256 ) => (KWidth.U256 ) | _ => (KWidth.Int ))
def __kayo_fn_attr_highlight_scope (attrs : (List KAttr)) («def» : String) : KayoRes String :=
  (match attrs with | [] => (pure «def») | ((KAttr.Arg "highlight" sc) :: _) => (pure sc) | (_ :: rest) => (KayoLift.kLift (__kayo_fn_attr_highlight_scope rest «def»)))
def __kayo_fn_attr_is_skip (attrs : (List KAttr)) : KayoRes Bool :=
  (match attrs with | [] => (pure false) | ((KAttr.Flag "skip") :: _) => (pure true) | (_ :: rest) => (KayoLift.kLift (__kayo_fn_attr_is_skip rest)))
def __kayo_fn_default_tok_scope (ty : (Option KType)) (pat : String) (is_skip : Bool) : String :=
  Id.run ((if is_skip then (pure "whitespace") else (if (kayoStrStartsWith pat "0x") then (pure "number") else (match ty with | (Option.some (KType.Int )) | (Option.some (KType.U8 )) | (Option.some (KType.U16 )) | (Option.some (KType.U32 )) | (Option.some (KType.U64 )) | (Option.some (KType.I64 )) => (pure "number") | (Option.some (KType.Str )) => (pure "ident") | _ => (pure "token")))) : Id String)
@[expose] def __kayo_fn_token_decl_to_obj (td : KTokenDecl) : KayoRes ObjTokSpec :=
  (match td with | (KTokenDecl.Spread g) => (pure ({ name := g, pat := "", scope := "token", is_skip := false, ty := Option.none } : ObjTokSpec)) | (KTokenDecl.Token attrs name ty raw_pat) => (let pat := (kayoStrUnescapeLit raw_pat); (do let __k_lv_1 ← (KayoLift.kLift (__kayo_fn_attr_is_skip attrs)); (let skip := __k_lv_1; (let «def» := (__kayo_fn_default_tok_scope ty pat skip); (do let __k_lv_3 ← (KayoLift.kLift (__kayo_fn_attr_highlight_scope attrs «def»)); (let sc := __k_lv_3; (pure ({ name := name, ty := ty, pat := pat, scope := sc, is_skip := skip } : ObjTokSpec)))))))))
@[expose] def __kayo_fn_expand_token_decls (ts : (List KTokenDecl)) (groups : (KayoMap String (List ObjTokSpec))) : KayoRes (List ObjTokSpec) :=
  (match ts with | [] => (pure ([] : List ObjTokSpec)) | ((KTokenDecl.Spread g) :: rest) => (do let __k_b_0 ← (KayoLift.kLift (__kayo_fn_expand_token_decls rest groups)); pure ((KayoMap.getOr groups g ([] : List ObjTokSpec)) ++ __k_b_0)) | (td :: rest) => (do let __k_a_2 ← (do let __k_el_1 ← (KayoLift.kLift (__kayo_fn_token_decl_to_obj td)); pure [__k_el_1]); let __k_b_3 ← (KayoLift.kLift (__kayo_fn_expand_token_decls rest groups)); pure (__k_a_2 ++ __k_b_3)))
def __kayo_fn_collect_tok_name_set (toks : (List ObjTokSpec)) (acc : (KayoSet String)) : KayoRes (KayoSet String) :=
  (match toks with | [] => (pure acc) | (t :: rest) => (KayoLift.kLift (__kayo_fn_collect_tok_name_set rest (KayoSet.insert acc (t).name))))
def __kayo_fn_insert_prec_ctors (cs : (List KQualCtor)) (lvl : Int) (assoc : String) (acc : (KayoMap String (Int × String))) : KayoRes (KayoMap String (Int × String)) :=
  (match cs with | [] => (pure acc) | ((KQualCtor.Ctor en vn) :: rest) => (KayoLift.kLift (__kayo_fn_insert_prec_ctors rest lvl assoc (KayoMap.insert acc (KayoConcat.kConcat (KayoConcat.kConcat en "::") vn) (lvl, assoc)))))
def __kayo_fn_build_prec_map (lvls : (List KPrecLevel)) (next_lvl : Int) (acc : (KayoMap String (Int × String))) : KayoRes (KayoMap String (Int × String)) :=
  (match lvls with | [] => (pure acc) | (lvl :: rest) => (do let __k_lv_0 ← (match lvl with | (KPrecLevel.Left l) => (pure ("left", (__kayo_fn_qual_ctor_list_vec l))) | (KPrecLevel.Right l) => (pure ("right", (__kayo_fn_qual_ctor_list_vec l))) | (KPrecLevel.NonAssoc l) => (pure ("non_assoc", (__kayo_fn_qual_ctor_list_vec l))) | (KPrecLevel.Default l) => (pure ("right", (__kayo_fn_qual_ctor_list_vec l)))); (let __k_p1_3 := (__k_lv_0).1; let __k_p2_4 := (__k_lv_0).2; (let assoc := __k_p1_3; (let cs := __k_p2_4; (do let __k_lv_1 ← (KayoLift.kLift (__kayo_fn_insert_prec_ctors cs next_lvl assoc acc)); (let acc2 := __k_lv_1; (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kAdd next_lvl (1 : Int))); KayoLift.kLift (__kayo_fn_build_prec_map rest __k_arg_2 acc2)))))))))
inductive kayo_extract_obj_grammar_blockIn where
  | call_extract_obj_grammar_block (cur_nt : String) (ds : (List KGrammarItemDecl)) (toks : (List ObjTokSpec)) (raw_rls : (List (String × ((List KGrammarSym) × KGrammarRhs)))) (pmap : (KayoMap String (Int × String)))
inductive kayo_extract_obj_grammar_blockOut where
  | ret_extract_obj_grammar_block : ((List ObjTokSpec) × ((List (String × ((List KGrammarSym) × KGrammarRhs))) × (KayoMap String (Int × String)))) → kayo_extract_obj_grammar_blockOut
abbrev __kayo_req_extract_obj_grammar_block {ε : Type} (cur_nt : String) (ds : (List KGrammarItemDecl)) (toks : (List ObjTokSpec)) (raw_rls : (List (String × ((List KGrammarSym) × KGrammarRhs)))) (pmap : (KayoMap String (Int × String))) : KayoBody kayo_extract_obj_grammar_blockIn kayo_extract_obj_grammar_blockOut ε ((List ObjTokSpec) × ((List (String × ((List KGrammarSym) × KGrammarRhs))) × (KayoMap String (Int × String)))) :=
  KayoBody.bind (KayoBody.request (.call_extract_obj_grammar_block cur_nt ds toks raw_rls pmap)) fun
    | .ret_extract_obj_grammar_block v => pure v
    | _ => KayoLift.kRefuse "invalid-dispatch"
def __kayo_body_extract_obj_grammar_block (cur_nt : String) (ds : (List KGrammarItemDecl)) (toks : (List ObjTokSpec)) (raw_rls : (List (String × ((List KGrammarSym) × KGrammarRhs)))) (pmap : (KayoMap String (Int × String))) : KayoBody kayo_extract_obj_grammar_blockIn kayo_extract_obj_grammar_blockOut Empty ((List ObjTokSpec) × ((List (String × ((List KGrammarSym) × KGrammarRhs))) × (KayoMap String (Int × String)))) :=
  (match ds with | [] => (pure (toks, (raw_rls, pmap))) | (d :: rest) => (match d with | (KGrammarItemDecl.InlineToken attrs n ty pat) => (do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_token_decl_to_obj (KTokenDecl.Token attrs n ty pat))); (let ts := __k_lv_0; ((__kayo_req_extract_obj_grammar_block cur_nt rest (toks ++ [ts]) raw_rls pmap)))) | (KGrammarItemDecl.Precedence lvls) => (do let __k_lv_1 ← (KayoLift.kLift (__kayo_fn_build_prec_map lvls (1 : Int) pmap)); (let pm2 := __k_lv_1; ((__kayo_req_extract_obj_grammar_block cur_nt rest toks raw_rls pm2)))) | (KGrammarItemDecl.Format _) => ((__kayo_req_extract_obj_grammar_block cur_nt rest toks raw_rls pmap)) | (KGrammarItemDecl.RuleEmpty rhs) => ((__kayo_req_extract_obj_grammar_block cur_nt rest toks (raw_rls ++ [(cur_nt, (([] : List KGrammarSym), rhs))]) pmap)) | (KGrammarItemDecl.RuleLead s more rhs) => ((__kayo_req_extract_obj_grammar_block cur_nt rest toks (raw_rls ++ [(cur_nt, (([s] ++ more), rhs))]) pmap)) | (KGrammarItemDecl.IdentRule id tail) => (match tail with | (KGrammarIdentTail.TokCapRule v more rhs) => ((__kayo_req_extract_obj_grammar_block cur_nt rest toks (raw_rls ++ [(cur_nt, (([(KGrammarSym.TokCap id v)] ++ more), rhs))]) pmap)) | (KGrammarIdentTail.TokVariantRule v vs more rhs) => ((__kayo_req_extract_obj_grammar_block cur_nt rest toks (raw_rls ++ [(cur_nt, (([(KGrammarSym.TokVariant id v vs)] ++ more), rhs))]) pmap)) | (KGrammarIdentTail.NonTermRule more rhs) => ((__kayo_req_extract_obj_grammar_block cur_nt rest toks (raw_rls ++ [(cur_nt, (([(KGrammarSym.NonTerm id)] ++ more), rhs))]) pmap)) | (KGrammarIdentTail.TypedOneRule nt more rhs) => ((__kayo_req_extract_obj_grammar_block cur_nt rest toks (raw_rls ++ [(cur_nt, (([(KGrammarSym.TypedOne id nt)] ++ more), rhs))]) pmap)) | (KGrammarIdentTail.TypedOptRule nt more rhs) => ((__kayo_req_extract_obj_grammar_block cur_nt rest toks (raw_rls ++ [(cur_nt, (([(KGrammarSym.TypedOpt id nt)] ++ more), rhs))]) pmap)) | (KGrammarIdentTail.TypedMany0Rule nt more rhs) => ((__kayo_req_extract_obj_grammar_block cur_nt rest toks (raw_rls ++ [(cur_nt, (([(KGrammarSym.TypedMany0 id nt)] ++ more), rhs))]) pmap)) | (KGrammarIdentTail.TypedMany1Rule nt more rhs) => ((__kayo_req_extract_obj_grammar_block cur_nt rest toks (raw_rls ++ [(cur_nt, (([(KGrammarSym.TypedMany1 id nt)] ++ more), rhs))]) pmap)) | (KGrammarIdentTail.TypedSep0Rule nt sep more rhs) => ((__kayo_req_extract_obj_grammar_block cur_nt rest toks (raw_rls ++ [(cur_nt, (([(KGrammarSym.TypedSep0 id nt sep)] ++ more), rhs))]) pmap)) | (KGrammarIdentTail.TypedSep1Rule nt sep more rhs) => ((__kayo_req_extract_obj_grammar_block cur_nt rest toks (raw_rls ++ [(cur_nt, (([(KGrammarSym.TypedSep1 id nt sep)] ++ more), rhs))]) pmap)) | (KGrammarIdentTail.TypedCallRule nt args more rhs) => ((__kayo_req_extract_obj_grammar_block cur_nt rest toks (raw_rls ++ [(cur_nt, (([(KGrammarSym.TypedCall id nt args)] ++ more), rhs))]) pmap)) | (KGrammarIdentTail.ByteReadRule b prim args more rhs) => ((__kayo_req_extract_obj_grammar_block cur_nt rest toks (raw_rls ++ [(cur_nt, (([(KGrammarSym.ByteRead id b prim args)] ++ more), rhs))]) pmap)) | (KGrammarIdentTail.NonTermBlock _ sub) | (KGrammarIdentTail.NonTermBlockSelf sub) | (KGrammarIdentTail.ParamNonTermBlock _ _ sub) => (do let __k_lv_2 ← ((__kayo_req_extract_obj_grammar_block id sub toks raw_rls pmap)); (let __k_p1_3 := (__k_lv_2).1; let __k_p2_4 := (__k_lv_2).2; (let t2 := __k_p1_3; (let __k_p1_5 := (__k_p2_4).1; let __k_p2_6 := (__k_p2_4).2; (let r2 := __k_p1_5; (let p2 := __k_p2_6; ((__kayo_req_extract_obj_grammar_block cur_nt rest t2 r2 p2)))))))))))
def kayo_extract_obj_grammar_block_body : kayo_extract_obj_grammar_blockIn → KayoBody kayo_extract_obj_grammar_blockIn kayo_extract_obj_grammar_blockOut Empty kayo_extract_obj_grammar_blockOut
  | .call_extract_obj_grammar_block cur_nt ds toks raw_rls pmap => do let v ← __kayo_body_extract_obj_grammar_block cur_nt ds toks raw_rls pmap; pure (.ret_extract_obj_grammar_block v)
def kayo_extract_obj_grammar_block_step (r : kayo_extract_obj_grammar_blockIn → Outcome kayo_extract_obj_grammar_blockOut) (s : kayo_extract_obj_grammar_blockIn) := (kayo_extract_obj_grammar_block_body s).run r
theorem kayo_extract_obj_grammar_block_fuel_mono : FuelMono (runFuel kayo_extract_obj_grammar_block_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_extract_obj_grammar_block_body)
def __kayo_fn_extract_obj_grammar_block_fuel (fuel : Nat) (cur_nt : String) (ds : (List KGrammarItemDecl)) (toks : (List ObjTokSpec)) (raw_rls : (List (String × ((List KGrammarSym) × KGrammarRhs)))) (pmap : (KayoMap String (Int × String))) : Outcome ((List ObjTokSpec) × ((List (String × ((List KGrammarSym) × KGrammarRhs))) × (KayoMap String (Int × String)))) := do
  match ← runFuel kayo_extract_obj_grammar_block_step fuel (.call_extract_obj_grammar_block cur_nt ds toks raw_rls pmap) with
  | .ret_extract_obj_grammar_block v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_extract_obj_grammar_block (cur_nt : String) (ds : (List KGrammarItemDecl)) (toks : (List ObjTokSpec)) (raw_rls : (List (String × ((List KGrammarSym) × KGrammarRhs)))) (pmap : (KayoMap String (Int × String))) : Outcome ((List ObjTokSpec) × ((List (String × ((List KGrammarSym) × KGrammarRhs))) × (KayoMap String (Int × String)))) := __kayo_fn_extract_obj_grammar_block_fuel defaultFuel cur_nt ds toks raw_rls pmap
def __kayo_fn_first_nonterm_block_name (ds : (List KGrammarItemDecl)) (fallback : String) : KayoRes String :=
  (match ds with | [] => (pure fallback) | ((KGrammarItemDecl.IdentRule nt (KGrammarIdentTail.NonTermBlock _ _)) :: _) | ((KGrammarItemDecl.IdentRule nt (KGrammarIdentTail.NonTermBlockSelf _)) :: _) | ((KGrammarItemDecl.IdentRule nt (KGrammarIdentTail.ParamNonTermBlock _ _ _)) :: _) => (pure nt) | (_ :: rest) => (KayoLift.kLift (__kayo_fn_first_nonterm_block_name rest fallback)))
def __kayo_fn_ensure_helper_rules (hname : String) (hrules : (List CfgRule)) (seen : (KayoSet String)) (acc : (List CfgRule)) : ((KayoSet String) × (List CfgRule)) :=
  Id.run ((if (KayoSet.contains seen hname) then (pure (seen, acc)) else (pure ((KayoSet.insert seen hname), (acc ++ hrules)))) : Id ((KayoSet String) × (List CfgRule)))
def __kayo_fn_ref_cfg_sym (ref_name : String) (tok_names : (KayoSet String)) : CfgSym :=
  Id.run ((if (KayoSet.contains tok_names ref_name) then (pure (CfgSym.Tok ref_name)) else (pure (CfgSym.Nt ref_name))) : Id CfgSym)
def __kayo_fn_lower_rule_syms (cur_nt : String) (syms : (List KGrammarSym)) (pos : UInt64) (tok_names : (KayoSet String)) (out_syms : (List CfgSym)) (binds : (List (String × UInt64))) (seen_helpers : (KayoSet String)) (helpers : (List CfgRule)) (lits : (KayoSet String)) (hl_lits : (KayoSet String)) (lit_list : (List String)) : KayoRes ((List CfgSym) × ((List (String × UInt64)) × ((KayoSet String) × ((List CfgRule) × ((KayoSet String) × ((KayoSet String) × (List String))))))) :=
  (match syms with | [] => (pure (out_syms, (binds, (seen_helpers, (helpers, (lits, (hl_lits, lit_list))))))) | (s :: rest) => (match s with | (KGrammarSym.Lit raw) => (let lit := (kayoStrUnescapeLit raw); (do let __k_lv_1 ← (pure (__kayo_fn_add_lit lit lits lit_list)); (let __k_p1_3 := (__k_lv_1).1; let __k_p2_4 := (__k_lv_1).2; (let lits2 := __k_p1_3; (let ll2 := __k_p2_4; (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kAdd pos (1 : UInt64))); KayoLift.kLift (__kayo_fn_lower_rule_syms cur_nt rest __k_arg_2 tok_names (out_syms ++ [(CfgSym.Lit lit)]) binds seen_helpers helpers lits2 (KayoSet.insert hl_lits lit) ll2))))))) | (KGrammarSym.TokCap tname v) => (do let __k_arg_5 ← (KayoLift.kLift (KayoInt.kAdd pos (1 : UInt64))); KayoLift.kLift (__kayo_fn_lower_rule_syms cur_nt rest __k_arg_5 tok_names (out_syms ++ [(CfgSym.Tok tname)]) (binds ++ [(v, pos)]) seen_helpers helpers lits hl_lits lit_list)) | (KGrammarSym.NonTerm v) => (do let __k_arg_6 ← (KayoLift.kLift (KayoInt.kAdd pos (1 : UInt64))); KayoLift.kLift (__kayo_fn_lower_rule_syms cur_nt rest __k_arg_6 tok_names (out_syms ++ [(CfgSym.Nt cur_nt)]) (binds ++ [(v, pos)]) seen_helpers helpers lits hl_lits lit_list)) | (KGrammarSym.TypedOne v nt) => (do let __k_arg_7 ← (KayoLift.kLift (KayoInt.kAdd pos (1 : UInt64))); KayoLift.kLift (__kayo_fn_lower_rule_syms cur_nt rest __k_arg_7 tok_names (out_syms ++ [(__kayo_fn_ref_cfg_sym nt tok_names)]) (binds ++ [(v, pos)]) seen_helpers helpers lits hl_lits lit_list)) | (KGrammarSym.TypedOpt v nt) => (let hname := (KayoConcat.kConcat nt "#opt"); (let item_sym := (__kayo_fn_ref_cfg_sym nt tok_names); (let hrules := [({ lhs := hname, rhs := ([] : List CfgSym), action := CfgAction.OptNone, prec := (0 : Int), assoc := "" } : CfgRule), ({ lhs := hname, rhs := [item_sym], action := CfgAction.OptSome, prec := (0 : Int), assoc := "" } : CfgRule)]; (do let __k_lv_11 ← (pure (__kayo_fn_ensure_helper_rules hname hrules seen_helpers helpers)); (let __k_p1_13 := (__k_lv_11).1; let __k_p2_14 := (__k_lv_11).2; (let sh2 := __k_p1_13; (let h2 := __k_p2_14; (do let __k_arg_12 ← (KayoLift.kLift (KayoInt.kAdd pos (1 : UInt64))); KayoLift.kLift (__kayo_fn_lower_rule_syms cur_nt rest __k_arg_12 tok_names (out_syms ++ [(CfgSym.Nt hname)]) (binds ++ [(v, pos)]) sh2 h2 lits hl_lits lit_list))))))))) | (KGrammarSym.TypedMany0 v nt) => (let hname := (KayoConcat.kConcat nt "#many0"); (let item_sym := (__kayo_fn_ref_cfg_sym nt tok_names); (let hrules := [({ lhs := hname, rhs := ([] : List CfgSym), action := CfgAction.ListNil, prec := (0 : Int), assoc := "" } : CfgRule), ({ lhs := hname, rhs := [(CfgSym.Nt hname), item_sym], action := CfgAction.ListSnoc, prec := (0 : Int), assoc := "" } : CfgRule)]; (do let __k_lv_18 ← (pure (__kayo_fn_ensure_helper_rules hname hrules seen_helpers helpers)); (let __k_p1_20 := (__k_lv_18).1; let __k_p2_21 := (__k_lv_18).2; (let sh2 := __k_p1_20; (let h2 := __k_p2_21; (do let __k_arg_19 ← (KayoLift.kLift (KayoInt.kAdd pos (1 : UInt64))); KayoLift.kLift (__kayo_fn_lower_rule_syms cur_nt rest __k_arg_19 tok_names (out_syms ++ [(CfgSym.Nt hname)]) (binds ++ [(v, pos)]) sh2 h2 lits hl_lits lit_list))))))))) | (KGrammarSym.TypedMany1 v nt) => (let hname := (KayoConcat.kConcat nt "#many1"); (let item_sym := (__kayo_fn_ref_cfg_sym nt tok_names); (let hrules := [({ lhs := hname, rhs := [item_sym], action := CfgAction.ListSingle, prec := (0 : Int), assoc := "" } : CfgRule), ({ lhs := hname, rhs := [(CfgSym.Nt hname), item_sym], action := CfgAction.ListSnoc, prec := (0 : Int), assoc := "" } : CfgRule)]; (do let __k_lv_25 ← (pure (__kayo_fn_ensure_helper_rules hname hrules seen_helpers helpers)); (let __k_p1_27 := (__k_lv_25).1; let __k_p2_28 := (__k_lv_25).2; (let sh2 := __k_p1_27; (let h2 := __k_p2_28; (do let __k_arg_26 ← (KayoLift.kLift (KayoInt.kAdd pos (1 : UInt64))); KayoLift.kLift (__kayo_fn_lower_rule_syms cur_nt rest __k_arg_26 tok_names (out_syms ++ [(CfgSym.Nt hname)]) (binds ++ [(v, pos)]) sh2 h2 lits hl_lits lit_list))))))))) | (KGrammarSym.TypedSep0 v nt raw_sep) => (let sep := (kayoStrUnescapeLit raw_sep); (let h1 := (KayoConcat.kConcat (KayoConcat.kConcat nt "#sep1#") sep); (let h0 := (KayoConcat.kConcat (KayoConcat.kConcat nt "#sep0#") sep); (let item_sym := (__kayo_fn_ref_cfg_sym nt tok_names); (let r1 := [({ lhs := h1, rhs := [item_sym], action := CfgAction.ListSingle, prec := (0 : Int), assoc := "" } : CfgRule), ({ lhs := h1, rhs := [(CfgSym.Nt h1), (CfgSym.Lit sep), item_sym], action := CfgAction.ListSnocSep, prec := (0 : Int), assoc := "" } : CfgRule)]; (let r0 := [({ lhs := h0, rhs := ([] : List CfgSym), action := CfgAction.ListNil, prec := (0 : Int), assoc := "" } : CfgRule), ({ lhs := h0, rhs := [(CfgSym.Nt h1)], action := (CfgAction.Pass (0 : UInt64)), prec := (0 : Int), assoc := "" } : CfgRule)]; (do let __k_lv_35 ← (pure (__kayo_fn_ensure_helper_rules h1 r1 seen_helpers helpers)); (let __k_p1_43 := (__k_lv_35).1; let __k_p2_44 := (__k_lv_35).2; (let sh1 := __k_p1_43; (let hm1 := __k_p2_44; (do let __k_lv_36 ← (pure (__kayo_fn_ensure_helper_rules h0 r0 sh1 hm1)); (let __k_p1_41 := (__k_lv_36).1; let __k_p2_42 := (__k_lv_36).2; (let sh2 := __k_p1_41; (let hm2 := __k_p2_42; (do let __k_lv_37 ← (pure (__kayo_fn_add_lit sep lits lit_list)); (let __k_p1_39 := (__k_lv_37).1; let __k_p2_40 := (__k_lv_37).2; (let lits2 := __k_p1_39; (let ll2 := __k_p2_40; (do let __k_arg_38 ← (KayoLift.kLift (KayoInt.kAdd pos (1 : UInt64))); KayoLift.kLift (__kayo_fn_lower_rule_syms cur_nt rest __k_arg_38 tok_names (out_syms ++ [(CfgSym.Nt h0)]) (binds ++ [(v, pos)]) sh2 hm2 lits2 hl_lits ll2)))))))))))))))))))) | (KGrammarSym.TypedSep1 v nt raw_sep) => (let sep := (kayoStrUnescapeLit raw_sep); (let h1 := (KayoConcat.kConcat (KayoConcat.kConcat nt "#sep1#") sep); (let item_sym := (__kayo_fn_ref_cfg_sym nt tok_names); (let r1 := [({ lhs := h1, rhs := [item_sym], action := CfgAction.ListSingle, prec := (0 : Int), assoc := "" } : CfgRule), ({ lhs := h1, rhs := [(CfgSym.Nt h1), (CfgSym.Lit sep), item_sym], action := CfgAction.ListSnocSep, prec := (0 : Int), assoc := "" } : CfgRule)]; (do let __k_lv_49 ← (pure (__kayo_fn_ensure_helper_rules h1 r1 seen_helpers helpers)); (let __k_p1_54 := (__k_lv_49).1; let __k_p2_55 := (__k_lv_49).2; (let sh2 := __k_p1_54; (let hm2 := __k_p2_55; (do let __k_lv_50 ← (pure (__kayo_fn_add_lit sep lits lit_list)); (let __k_p1_52 := (__k_lv_50).1; let __k_p2_53 := (__k_lv_50).2; (let lits2 := __k_p1_52; (let ll2 := __k_p2_53; (do let __k_arg_51 ← (KayoLift.kLift (KayoInt.kAdd pos (1 : UInt64))); KayoLift.kLift (__kayo_fn_lower_rule_syms cur_nt rest __k_arg_51 tok_names (out_syms ++ [(CfgSym.Nt h1)]) (binds ++ [(v, pos)]) sh2 hm2 lits2 hl_lits ll2)))))))))))))) | (KGrammarSym.TypedCall v nt _) => (do let __k_arg_56 ← (KayoLift.kLift (KayoInt.kAdd pos (1 : UInt64))); KayoLift.kLift (__kayo_fn_lower_rule_syms cur_nt rest __k_arg_56 tok_names (out_syms ++ [(__kayo_fn_ref_cfg_sym nt tok_names)]) (binds ++ [(v, pos)]) seen_helpers helpers lits hl_lits lit_list)) | (KGrammarSym.TokVariant _ _ _) | (KGrammarSym.ByteRead _ _ _ _) => (do let __k_arg_57 ← (KayoLift.kLift (KayoInt.kAdd pos (1 : UInt64))); KayoLift.kLift (__kayo_fn_lower_rule_syms cur_nt rest __k_arg_57 tok_names out_syms binds seen_helpers helpers lits hl_lits lit_list))))
def __kayo_fn_record_infix_tok_prec (rhs : (List CfgSym)) (idx : UInt64) (lvl : Int) (assoc : String) (acc : (KayoMap String (Int × String))) : KayoRes (KayoMap String (Int × String)) :=
  (match rhs with | [] => (pure acc) | ((CfgSym.Lit lit) :: rest) => (do let __k_lv_1 ← (do let __k_if_0 ← (if (decide (idx > (0 : UInt64))) then (pure (decide (lvl > (0 : Int)))) else pure false); if __k_if_0 then (pure (KayoMap.insert acc (KayoConcat.kConcat "L:" lit) (lvl, assoc))) else (pure acc)); (let acc2 := __k_lv_1; (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kAdd idx (1 : UInt64))); KayoLift.kLift (__kayo_fn_record_infix_tok_prec rest __k_arg_2 lvl assoc acc2)))) | (_ :: rest) => (do let __k_arg_3 ← (KayoLift.kLift (KayoInt.kAdd idx (1 : UInt64))); KayoLift.kLift (__kayo_fn_record_infix_tok_prec rest __k_arg_3 lvl assoc acc)))
def __kayo_fn_find_bound_pos (binds : (List (String × UInt64))) (name : String) : KayoRes UInt64 :=
  (match binds with | [] => (pure (0 : UInt64)) | ((n, pos) :: rest) => (if (n == name) then (pure pos) else (KayoLift.kLift (__kayo_fn_find_bound_pos rest name))))
def __kayo_fn_resolve_rhs_action (rhs : KGrammarRhs) (binds : (List (String × UInt64))) : KayoRes CfgAction :=
  (match rhs with | (KGrammarRhs.Ctor en vn ids) => (do let __k_ca_4 ← (do let __k_fl_0 ← (pure (__kayo_fn_id_list_vec ids)); let __k_fi_1 ← (pure ([] : List UInt64)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let id := __fold_el_1; (do let __k_e_3 ← (KayoLift.kLift (__kayo_fn_find_bound_pos binds id)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1); pure (CfgAction.Ctor en vn __k_ca_4)) | (KGrammarRhs.UnitCtor en vn) => (pure (CfgAction.UnitCtor en vn)) | (KGrammarRhs.BracketVar v) => (do let __k_ca_5 ← (KayoLift.kLift (__kayo_fn_find_bound_pos binds v)); pure (CfgAction.Pass __k_ca_5)))
def __kayo_fn_lower_all_obj_rules (raw : (List (String × ((List KGrammarSym) × KGrammarRhs)))) (pmap : (KayoMap String (Int × String))) (tok_names : (KayoSet String)) (rules : (List CfgRule)) (seen_helpers : (KayoSet String)) (helpers : (List CfgRule)) (tok_prec : (KayoMap String (Int × String))) (lits : (KayoSet String)) (hl_lits : (KayoSet String)) (lit_list : (List String)) : KayoRes ((List CfgRule) × ((KayoMap String (Int × String)) × ((KayoSet String) × ((KayoSet String) × (List String))))) :=
  (match raw with | [] => (pure ((rules ++ helpers), (tok_prec, (lits, (hl_lits, lit_list))))) | ((lhs, (syms, rhs)) :: rest) => (do let __k_lv_0 ← (match rhs with | (KGrammarRhs.Ctor en vn _) | (KGrammarRhs.UnitCtor en vn) => (pure (KayoMap.getOr pmap (KayoConcat.kConcat (KayoConcat.kConcat en "::") vn) ((0 : Int), ""))) | (KGrammarRhs.BracketVar _) => (pure ((0 : Int), ""))); (let __k_p1_17 := (__k_lv_0).1; let __k_p2_18 := (__k_lv_0).2; (let lvl := __k_p1_17; (let assoc := __k_p2_18; (do let __k_lv_1 ← (KayoLift.kLift (__kayo_fn_lower_rule_syms lhs syms (0 : UInt64) tok_names ([] : List CfgSym) ([] : List (String × UInt64)) seen_helpers helpers lits hl_lits lit_list)); (let __k_p1_5 := (__k_lv_1).1; let __k_p2_6 := (__k_lv_1).2; (let cfg_rhs := __k_p1_5; (let __k_p1_7 := (__k_p2_6).1; let __k_p2_8 := (__k_p2_6).2; (let binds := __k_p1_7; (let __k_p1_9 := (__k_p2_8).1; let __k_p2_10 := (__k_p2_8).2; (let sh2 := __k_p1_9; (let __k_p1_11 := (__k_p2_10).1; let __k_p2_12 := (__k_p2_10).2; (let h2 := __k_p1_11; (let __k_p1_13 := (__k_p2_12).1; let __k_p2_14 := (__k_p2_12).2; (let lits2 := __k_p1_13; (let __k_p1_15 := (__k_p2_14).1; let __k_p2_16 := (__k_p2_14).2; (let hl2 := __k_p1_15; (let ll2 := __k_p2_16; (do let __k_lv_2 ← (KayoLift.kLift (__kayo_fn_resolve_rhs_action rhs binds)); (let act := __k_lv_2; (do let __k_lv_3 ← (KayoLift.kLift (__kayo_fn_record_infix_tok_prec cfg_rhs (0 : UInt64) lvl assoc tok_prec)); (let tp2 := __k_lv_3; (let cfg_rule := ({ lhs := lhs, rhs := cfg_rhs, action := act, prec := lvl, assoc := assoc } : CfgRule); (KayoLift.kLift (__kayo_fn_lower_all_obj_rules rest pmap tok_names (rules ++ [cfg_rule]) sh2 h2 tp2 lits2 hl2 ll2))))))))))))))))))))))))))
@[expose] def __kayo_fn_seal_obj_grammar (g_src : String) (g_ast : String) (ds : (List KGrammarItemDecl)) (tok_groups : (KayoMap String (List ObjTokSpec))) : Outcome ObjGrammar :=
  ((let init_toks := (KayoMap.getOr tok_groups g_src ([] : List ObjTokSpec)); (do let __k_lv_1 ← (KayoLift.kLift (__kayo_fn_first_nonterm_block_name ds g_ast)); (let start_nt := __k_lv_1; (do let __k_lv_2 ← (KayoBody.lift (__kayo_fn_extract_obj_grammar_block start_nt ds init_toks ([] : List (String × ((List KGrammarSym) × KGrammarRhs))) (KayoMap.empty : KayoMap String (Int × String)))); (let __k_p1_14 := (__k_lv_2).1; let __k_p2_15 := (__k_lv_2).2; (let toks := __k_p1_14; (let __k_p1_16 := (__k_p2_15).1; let __k_p2_17 := (__k_p2_15).2; (let raw_rls := __k_p1_16; (let pmap := __k_p2_17; (do let __k_lv_3 ← (KayoLift.kLift (__kayo_fn_collect_tok_name_set toks (KayoSet.empty : KayoSet String))); (let tok_names := __k_lv_3; (let aug := ({ lhs := "#START", rhs := [(CfgSym.Nt start_nt)], action := (CfgAction.Pass (0 : UInt64)), prec := (0 : Int), assoc := "" } : CfgRule); (do let __k_lv_5 ← (KayoLift.kLift (__kayo_fn_lower_all_obj_rules raw_rls pmap tok_names [aug] (KayoSet.empty : KayoSet String) ([] : List CfgRule) (KayoMap.empty : KayoMap String (Int × String)) (KayoSet.empty : KayoSet String) (KayoSet.empty : KayoSet String) ([] : List String))); (let __k_p1_6 := (__k_lv_5).1; let __k_p2_7 := (__k_lv_5).2; (let rules := __k_p1_6; (let __k_p1_8 := (__k_p2_7).1; let __k_p2_9 := (__k_p2_7).2; (let tok_prec := __k_p1_8; (let __k_p1_10 := (__k_p2_9).1; let __k_p2_11 := (__k_p2_9).2; (let lits := __k_p1_10; (let __k_p1_12 := (__k_p2_11).1; let __k_p2_13 := (__k_p2_11).2; (let hl_lits := __k_p1_12; (let lit_list := __k_p2_13; (pure ({ start_nt := start_nt, toks := toks, rules := rules, tok_prec := tok_prec, lits := lits, highlight_lits := hl_lits, lit_list := lit_list } : ObjGrammar)))))))))))))))))))))))) : KayoBody Unit Unit Empty ObjGrammar).run (fun _ => .timeout)

end KayoSpec
