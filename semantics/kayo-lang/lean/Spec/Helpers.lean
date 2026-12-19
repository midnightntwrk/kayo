module
public import Spec.Types
public import Spec.Ast
meta import Lean.Elab.Command

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace KayoSpec
inductive KWidth where
  | U8 : KWidth
  | U16 : KWidth
  | U32 : KWidth
  | U64 : KWidth
  | I64 : KWidth
  | U256 : KWidth
  | Int : KWidth
def __kayo_canon_KWidth (x : KWidth) : String :=
  match x with
  | .U8 => "ctor(KWidth::U8" ++ String.intercalate ", " [] ++ ")"
  | .U16 => "ctor(KWidth::U16" ++ String.intercalate ", " [] ++ ")"
  | .U32 => "ctor(KWidth::U32" ++ String.intercalate ", " [] ++ ")"
  | .U64 => "ctor(KWidth::U64" ++ String.intercalate ", " [] ++ ")"
  | .I64 => "ctor(KWidth::I64" ++ String.intercalate ", " [] ++ ")"
  | .U256 => "ctor(KWidth::U256" ++ String.intercalate ", " [] ++ ")"
  | .Int => "ctor(KWidth::Int" ++ String.intercalate ", " [] ++ ")"
instance : KayoCanon KWidth := ⟨__kayo_canon_KWidth⟩
instance : Repr KWidth where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KWidth (x y : KWidth) : Bool :=
  match x, y with
  | .U8, .U8 => true
  | .U16, .U16 => true
  | .U32, .U32 => true
  | .U64, .U64 => true
  | .I64, .I64 => true
  | .U256, .U256 => true
  | .Int, .Int => true
  | _, _ => false
instance : BEq KWidth := ⟨__kayo_eq_KWidth⟩
inductive KVal where
  | Unit : KVal
  | Bool : Bool → KVal
  | Int : KWidth → Int → KVal
  | U256Val : KayoU256 → KVal
  | Str : String → KVal
  | Bytes : KayoBytes → KVal
  | NoneVal : KVal
  | SomeVal : KVal → KVal
  | OkVal : KVal → KVal
  | ErrVal : KVal → KVal
  | Tuple : KVal → KVal → KVal
  | NTuple : (List KVal) → KVal
  | List : (List KVal) → KVal
  | Map : (KayoMap KVal KVal) → KVal
  | Set : (KayoMap KVal Bool) → KVal
  | Struct : String → (KayoMap String KVal) → KVal
  | Ctor : String → String → (List KVal) → KVal
  | CtorStruct : String → String → (KayoMap String KVal) → KVal
  | Step : String → (KayoMap String KVal) → KVal → KVal → KVal
  | Pool : String → Int → (KayoMap Int KVal) → KVal
  | Closure : (List KPat) → KExpr → (KayoMap String KVal) → KVal
mutual
def __kayo_canon_KVal (x : KVal) : String :=
  match x with
  | .Unit => "ctor(KVal::Unit" ++ String.intercalate ", " [] ++ ")"
  | .Bool a0 => "ctor(KVal::Bool(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Int a0 a1 => "ctor(KVal::Int(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .U256Val a0 => "ctor(KVal::U256Val(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Str a0 => "ctor(KVal::Str(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Bytes a0 => "ctor(KVal::Bytes(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .NoneVal => "ctor(KVal::NoneVal" ++ String.intercalate ", " [] ++ ")"
  | .SomeVal a0 => "ctor(KVal::SomeVal(" ++ String.intercalate ", " [(__kayo_canon_KVal a0)] ++ "))"
  | .OkVal a0 => "ctor(KVal::OkVal(" ++ String.intercalate ", " [(__kayo_canon_KVal a0)] ++ "))"
  | .ErrVal a0 => "ctor(KVal::ErrVal(" ++ String.intercalate ", " [(__kayo_canon_KVal a0)] ++ "))"
  | .Tuple a0 a1 => "ctor(KVal::Tuple(" ++ String.intercalate ", " [(__kayo_canon_KVal a0), (__kayo_canon_KVal a1)] ++ "))"
  | .NTuple a0 => "ctor(KVal::NTuple(" ++ String.intercalate ", " [("list([" ++ String.intercalate ", " (__kayo_canon_KVal_nested0 a0) ++ "])" )] ++ "))"
  | .List a0 => "ctor(KVal::List(" ++ String.intercalate ", " [("list([" ++ String.intercalate ", " (__kayo_canon_KVal_nested0 a0) ++ "])" )] ++ "))"
  | .Map a0 => "ctor(KVal::Map(" ++ String.intercalate ", " [(__kayo_canon_KVal_nested1 a0)] ++ "))"
  | .Set a0 => "ctor(KVal::Set(" ++ String.intercalate ", " [(__kayo_canon_KVal_nested2 a0)] ++ "))"
  | .Struct a0 a1 => "ctor(KVal::Struct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KVal_nested3 a1)] ++ "))"
  | .Ctor a0 a1 a2 => "ctor(KVal::Ctor(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), ("list([" ++ String.intercalate ", " (__kayo_canon_KVal_nested0 a2) ++ "])" )] ++ "))"
  | .CtorStruct a0 a1 a2 => "ctor(KVal::CtorStruct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KVal_nested3 a2)] ++ "))"
  | .Step a0 a1 a2 a3 => "ctor(KVal::Step(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KVal_nested3 a1), (__kayo_canon_KVal a2), (__kayo_canon_KVal a3)] ++ "))"
  | .Pool a0 a1 a2 => "ctor(KVal::Pool(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KVal_nested4 a2)] ++ "))"
  | .Closure a0 a1 a2 => "ctor(KVal::Closure(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KVal_nested3 a2)] ++ "))"
termination_by structural x
def __kayo_canon_KVal_nested0 (x : (List KVal)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_KVal a) :: __kayo_canon_KVal_nested0 xs
termination_by structural x
def __kayo_canon_KVal_nested1 (x : (KayoMap KVal KVal)) : String :=
  match x with
  | ⟨a⟩ => "map({" ++ String.intercalate ", " (__kayo_canon_KVal_nested1_entries a) ++ "})"
termination_by structural x
def __kayo_canon_KVal_nested1_entries (x : List (KVal × KVal)) : List String :=
  match x with
  | [] => []
  | (a,b) :: xs => ((__kayo_canon_KVal a) ++ " => " ++ (__kayo_canon_KVal b)) :: __kayo_canon_KVal_nested1_entries xs
termination_by structural x
def __kayo_canon_KVal_nested2 (x : (KayoMap KVal Bool)) : String :=
  match x with
  | ⟨a⟩ => "map({" ++ String.intercalate ", " (__kayo_canon_KVal_nested2_entries a) ++ "})"
termination_by structural x
def __kayo_canon_KVal_nested2_entries (x : List (KVal × Bool)) : List String :=
  match x with
  | [] => []
  | (a,b) :: xs => ((__kayo_canon_KVal a) ++ " => " ++ (KayoCanon.kCanon b)) :: __kayo_canon_KVal_nested2_entries xs
termination_by structural x
def __kayo_canon_KVal_nested3 (x : (KayoMap String KVal)) : String :=
  match x with
  | ⟨a⟩ => "map({" ++ String.intercalate ", " (__kayo_canon_KVal_nested3_entries a) ++ "})"
termination_by structural x
def __kayo_canon_KVal_nested3_entries (x : List (String × KVal)) : List String :=
  match x with
  | [] => []
  | (a,b) :: xs => ((KayoCanon.kCanon a) ++ " => " ++ (__kayo_canon_KVal b)) :: __kayo_canon_KVal_nested3_entries xs
termination_by structural x
def __kayo_canon_KVal_nested4 (x : (KayoMap Int KVal)) : String :=
  match x with
  | ⟨a⟩ => "map({" ++ String.intercalate ", " (__kayo_canon_KVal_nested4_entries a) ++ "})"
termination_by structural x
def __kayo_canon_KVal_nested4_entries (x : List (Int × KVal)) : List String :=
  match x with
  | [] => []
  | (a,b) :: xs => ((KayoCanon.kCanon a) ++ " => " ++ (__kayo_canon_KVal b)) :: __kayo_canon_KVal_nested4_entries xs
termination_by structural x
end
instance : KayoCanon KVal := ⟨__kayo_canon_KVal⟩
instance : Repr KVal where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KVal (x y : KVal) : Bool :=
  match x, y with
  | .Unit, .Unit => true
  | .Bool a0, .Bool b0 => (a0 == b0)
  | .Int a0 a1, .Int b0 b1 => (a0 == b0) && (a1 == b1)
  | .U256Val a0, .U256Val b0 => (a0 == b0)
  | .Str a0, .Str b0 => (a0 == b0)
  | .Bytes a0, .Bytes b0 => (a0 == b0)
  | .NoneVal, .NoneVal => true
  | .SomeVal a0, .SomeVal b0 => (__kayo_eq_KVal a0 b0)
  | .OkVal a0, .OkVal b0 => (__kayo_eq_KVal a0 b0)
  | .ErrVal a0, .ErrVal b0 => (__kayo_eq_KVal a0 b0)
  | .Tuple a0 a1, .Tuple b0 b1 => (__kayo_eq_KVal a0 b0) && (__kayo_eq_KVal a1 b1)
  | .NTuple a0, .NTuple b0 => (__kayo_eq_KVal_nested0 a0 b0)
  | .List a0, .List b0 => (__kayo_eq_KVal_nested0 a0 b0)
  | .Map a0, .Map b0 => (__kayo_eq_KVal_nested1 a0 b0)
  | .Set a0, .Set b0 => (__kayo_eq_KVal_nested2 a0 b0)
  | .Struct a0 a1, .Struct b0 b1 => (a0 == b0) && (__kayo_eq_KVal_nested3 a1 b1)
  | .Ctor a0 a1 a2, .Ctor b0 b1 b2 => (a0 == b0) && (a1 == b1) && (__kayo_eq_KVal_nested0 a2 b2)
  | .CtorStruct a0 a1 a2, .CtorStruct b0 b1 b2 => (a0 == b0) && (a1 == b1) && (__kayo_eq_KVal_nested3 a2 b2)
  | .Step a0 a1 a2 a3, .Step b0 b1 b2 b3 => (a0 == b0) && (__kayo_eq_KVal_nested3 a1 b1) && (__kayo_eq_KVal a2 b2) && (__kayo_eq_KVal a3 b3)
  | .Pool a0 a1 a2, .Pool b0 b1 b2 => (a0 == b0) && (a1 == b1) && (__kayo_eq_KVal_nested4 a2 b2)
  | .Closure a0 a1 a2, .Closure b0 b1 b2 => (a0 == b0) && (a1 == b1) && (__kayo_eq_KVal_nested3 a2 b2)
  | _, _ => false
termination_by structural x
def __kayo_eq_KVal_nested0 (x y : (List KVal)) : Bool :=
  match x, y with
  | [], [] => true
  | a :: xs, b :: ys => (__kayo_eq_KVal a b) && __kayo_eq_KVal_nested0 xs ys
  | _, _ => false
termination_by structural x
def __kayo_eq_KVal_nested1 (x y : (KayoMap KVal KVal)) : Bool :=
  match x, y with
  | ⟨a⟩, ⟨b⟩ => (__kayo_eq_KVal_nested5 a b)
termination_by structural x
def __kayo_eq_KVal_nested2 (x y : (KayoMap KVal Bool)) : Bool :=
  match x, y with
  | ⟨a⟩, ⟨b⟩ => (__kayo_eq_KVal_nested6 a b)
termination_by structural x
def __kayo_eq_KVal_nested3 (x y : (KayoMap String KVal)) : Bool :=
  match x, y with
  | ⟨a⟩, ⟨b⟩ => (__kayo_eq_KVal_nested7 a b)
termination_by structural x
def __kayo_eq_KVal_nested4 (x y : (KayoMap Int KVal)) : Bool :=
  match x, y with
  | ⟨a⟩, ⟨b⟩ => (__kayo_eq_KVal_nested8 a b)
termination_by structural x
def __kayo_eq_KVal_nested5 (x y : (List (KVal × KVal))) : Bool :=
  match x, y with
  | [], [] => true
  | a :: xs, b :: ys => (__kayo_eq_KVal_nested9 a b) && __kayo_eq_KVal_nested5 xs ys
  | _, _ => false
termination_by structural x
def __kayo_eq_KVal_nested6 (x y : (List (KVal × Bool))) : Bool :=
  match x, y with
  | [], [] => true
  | a :: xs, b :: ys => (__kayo_eq_KVal_nested10 a b) && __kayo_eq_KVal_nested6 xs ys
  | _, _ => false
termination_by structural x
def __kayo_eq_KVal_nested7 (x y : (List (String × KVal))) : Bool :=
  match x, y with
  | [], [] => true
  | a :: xs, b :: ys => (__kayo_eq_KVal_nested11 a b) && __kayo_eq_KVal_nested7 xs ys
  | _, _ => false
termination_by structural x
def __kayo_eq_KVal_nested8 (x y : (List (Int × KVal))) : Bool :=
  match x, y with
  | [], [] => true
  | a :: xs, b :: ys => (__kayo_eq_KVal_nested12 a b) && __kayo_eq_KVal_nested8 xs ys
  | _, _ => false
termination_by structural x
def __kayo_eq_KVal_nested9 (x y : (KVal × KVal)) : Bool :=
  match x, y with
  | (a,c), (b,d) => (__kayo_eq_KVal a b) && (__kayo_eq_KVal c d)
termination_by structural x
def __kayo_eq_KVal_nested10 (x y : (KVal × Bool)) : Bool :=
  match x, y with
  | (a,c), (b,d) => (__kayo_eq_KVal a b) && (c == d)
termination_by structural x
def __kayo_eq_KVal_nested11 (x y : (String × KVal)) : Bool :=
  match x, y with
  | (a,c), (b,d) => (a == b) && (__kayo_eq_KVal c d)
termination_by structural x
def __kayo_eq_KVal_nested12 (x y : (Int × KVal)) : Bool :=
  match x, y with
  | (a,c), (b,d) => (a == b) && (__kayo_eq_KVal c d)
termination_by structural x
end
instance : BEq KVal := ⟨__kayo_eq_KVal⟩
inductive WidthHint where
  | Unknown : WidthHint
  | Binding : WidthHint
  | Fixed : KType → WidthHint
  | Required : KType → WidthHint
def __kayo_canon_WidthHint (x : WidthHint) : String :=
  match x with
  | .Unknown => "ctor(WidthHint::Unknown" ++ String.intercalate ", " [] ++ ")"
  | .Binding => "ctor(WidthHint::Binding" ++ String.intercalate ", " [] ++ ")"
  | .Fixed a0 => "ctor(WidthHint::Fixed(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Required a0 => "ctor(WidthHint::Required(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon WidthHint := ⟨__kayo_canon_WidthHint⟩
instance : Repr WidthHint where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_WidthHint (x y : WidthHint) : Bool :=
  match x, y with
  | .Unknown, .Unknown => true
  | .Binding, .Binding => true
  | .Fixed a0, .Fixed b0 => (a0 == b0)
  | .Required a0, .Required b0 => (a0 == b0)
  | _, _ => false
instance : BEq WidthHint := ⟨__kayo_eq_WidthHint⟩
def __kayo_fn_list_contains_str (xs : (List String)) (target : String) : KayoRes Bool :=
  (match xs with | [] => (pure false) | (h :: t) => (do let __k_if_0 ← (do let __k_l_1 ← (pure h); let __k_r_2 ← (pure target); pure (__k_l_1 == __k_r_2)); if __k_if_0 then (pure true) else (KayoLift.kLift (__kayo_fn_list_contains_str t target))))
def __kayo_fn_type_list_vec (xs : KTypeList) : (List KType) :=
  (match xs with | (KTypeList.Nil ) => [] | (KTypeList.Single x) => [x] | (KTypeList.Cons x rest) => (x :: (__kayo_fn_type_list_vec rest)))
termination_by structural xs
def __kayo_fn_effect_bind_list_vec (xs : KEffectBindList) : KayoRes (List (String × String)) :=
  (match xs with | (KEffectBindList.Nil ) => (pure ([] : List (String × String))) | (KEffectBindList.One e h) => (do let __k_el_0 ← (do let __k_t1_1 ← (pure e); let __k_t2_2 ← (pure h); pure (__k_t1_1, __k_t2_2)); pure [__k_el_0]) | (KEffectBindList.Single (KEffectBind.Bind e h)) => (do let __k_el_3 ← (do let __k_t1_4 ← (pure e); let __k_t2_5 ← (pure h); pure (__k_t1_4, __k_t2_5)); pure [__k_el_3]) | (KEffectBindList.Cons (KEffectBind.Bind e h) rest) => (do let __k_a_6 ← (do let __k_el_8 ← (do let __k_t1_9 ← (pure e); let __k_t2_10 ← (pure h); pure (__k_t1_9, __k_t2_10)); pure [__k_el_8]); let __k_b_7 ← (KayoLift.kLift (__kayo_fn_effect_bind_list_vec rest)); pure (__k_a_6 ++ __k_b_7)))
termination_by structural xs
def __kayo_fn_bit_field_list_vec (xs : KBitFieldList) : (List KBitField) :=
  (match xs with | (KBitFieldList.Nil ) => [] | (KBitFieldList.Single x) => [x] | (KBitFieldList.Cons x rest) => (x :: (__kayo_fn_bit_field_list_vec rest)))
termination_by structural xs
def __kayo_fn_field_pat_list_unpack (xs : KFieldPatList) : ((List KFieldPat) × Bool) :=
  (match xs with | (KFieldPatList.Nil ) => ([], false) | (KFieldPatList.Rest ) => ([], true) | (KFieldPatList.Single x) => ([x], false) | (KFieldPatList.Cons x rest) => (match (__kayo_fn_field_pat_list_unpack rest) with | (ys, has_rest) => ((x :: ys), has_rest)))
termination_by structural xs
inductive kayo_hex_integer_loopIn where
  | call_hex_integer_loop (text : String) (pos : UInt64) (acc : Int)
inductive kayo_hex_integer_loopOut where
  | ret_hex_integer_loop : Int → kayo_hex_integer_loopOut
def __kayo_body_hex_integer_loop (text : String) (pos : UInt64) (acc : Int) : KayoBody kayo_hex_integer_loopIn kayo_hex_integer_loopOut Empty Int :=
  (do let __k_scrut_2 ← (do let __k_s_0 ← (pure text); let __k_i_1 ← (pure pos); pure (kayoStrByteAt __k_s_0 __k_i_1)); (match __k_scrut_2 with | Option.none => (pure acc) | (Option.some 95) => (do let __k_arg_4 ← (do let __k_a_5 ← (pure pos); let __k_b_6 ← (pure (1 : UInt64)); KayoLift.kLift (KayoInt.kAdd __k_a_5 __k_b_6)); (do let __ans ← KayoBody.request (.call_hex_integer_loop text __k_arg_4 acc); match __ans with | .ret_hex_integer_loop v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) | (Option.some byte) => (do let __k_lv_9 ← (do let __k_w0_8 ← (pure byte); pure (Int.ofNat __k_w0_8.toNat)); (let c := __k_lv_9; (do let __k_lv_22 ← (do let __k_if_10 ← (do let __k_l_11 ← (pure c); let __k_r_12 ← (pure 97); pure (decide (__k_l_11 >= __k_r_12))); if __k_if_10 then (do let __k_a_13 ← (pure c); let __k_b_14 ← (pure (87 : Int)); KayoLift.kLift (KayoInt.kSub __k_a_13 __k_b_14)) else (do let __k_if_15 ← (do let __k_l_16 ← (pure c); let __k_r_17 ← (pure 65); pure (decide (__k_l_16 >= __k_r_17))); if __k_if_15 then (do let __k_a_18 ← (pure c); let __k_b_19 ← (pure (55 : Int)); KayoLift.kLift (KayoInt.kSub __k_a_18 __k_b_19)) else (do let __k_a_20 ← (pure c); let __k_b_21 ← (pure (48 : Int)); KayoLift.kLift (KayoInt.kSub __k_a_20 __k_b_21)))); (let digit := __k_lv_22; (do let __k_arg_24 ← (do let __k_a_25 ← (pure pos); let __k_b_26 ← (pure (1 : UInt64)); KayoLift.kLift (KayoInt.kAdd __k_a_25 __k_b_26)); let __k_arg_27 ← (do let __k_a_28 ← (do let __k_a_30 ← (pure acc); let __k_b_31 ← (pure (16 : Int)); KayoLift.kLift (KayoInt.kMul __k_a_30 __k_b_31)); let __k_b_29 ← (pure digit); KayoLift.kLift (KayoInt.kAdd __k_a_28 __k_b_29)); (do let __ans ← KayoBody.request (.call_hex_integer_loop text __k_arg_24 __k_arg_27); match __ans with | .ret_hex_integer_loop v => pure v | _ => KayoLift.kRefuse "invalid-dispatch"))))))))
def kayo_hex_integer_loop_body : kayo_hex_integer_loopIn → KayoBody kayo_hex_integer_loopIn kayo_hex_integer_loopOut Empty kayo_hex_integer_loopOut
  | .call_hex_integer_loop text pos acc => do let v ← __kayo_body_hex_integer_loop text pos acc; pure (.ret_hex_integer_loop v)
def kayo_hex_integer_loop_step (r : kayo_hex_integer_loopIn → Outcome kayo_hex_integer_loopOut) (s : kayo_hex_integer_loopIn) := (kayo_hex_integer_loop_body s).run r
theorem kayo_hex_integer_loop_fuel_mono : FuelMono (runFuel kayo_hex_integer_loop_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_hex_integer_loop_body)
def __kayo_fn_hex_integer_loop_fuel (fuel : Nat) (text : String) (pos : UInt64) (acc : Int) : Outcome Int := do
  match ← runFuel kayo_hex_integer_loop_step fuel (.call_hex_integer_loop text pos acc) with
  | .ret_hex_integer_loop v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_hex_integer_loop (text : String) (pos : UInt64) (acc : Int) : Outcome Int := __kayo_fn_hex_integer_loop_fuel defaultFuel text pos acc
def __kayo_fn_hex_integer (text : String) : Outcome Int :=
  ((do let __k_arg_1 ← (pure (2 : UInt64)); let __k_arg_2 ← (pure (0 : Int)); KayoBody.lift (__kayo_fn_hex_integer_loop text __k_arg_1 __k_arg_2)) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
def __kayo_fn_list_pat_elem_list_vec (xs : KListPatElemList) : (List KListPatElem) :=
  (match xs with | (KListPatElemList.Nil ) => [] | (KListPatElemList.Single x) => [x] | (KListPatElemList.Cons x rest) => (x :: (__kayo_fn_list_pat_elem_list_vec rest)))
termination_by structural xs
def __kayo_fn_pat_list_vec (xs : KPatList) : (List KPat) :=
  (match xs with | (KPatList.Nil ) => [] | (KPatList.Single x) => [x] | (KPatList.Cons x rest) => (x :: (__kayo_fn_pat_list_vec rest)))
termination_by structural xs
inductive kayo_escape_canon_str_loopIn where
  | call_escape_canon_str_loop (s : String) (start : UInt64) (idx : UInt64)
inductive kayo_escape_canon_str_loopOut where
  | ret_escape_canon_str_loop : String → kayo_escape_canon_str_loopOut
def __kayo_body_escape_canon_str_loop (s : String) (start : UInt64) (idx : UInt64) : KayoBody kayo_escape_canon_str_loopIn kayo_escape_canon_str_loopOut Empty String :=
  (do let __k_if_0 ← (do let __k_l_1 ← (pure idx); let __k_r_2 ← (do let __k_s_3 ← (pure s); pure (UInt64.ofNat __k_s_3.utf8ByteSize)); pure (decide (__k_l_1 >= __k_r_2))); if __k_if_0 then (do let __k_s_4 ← (pure s); let __k_a_5 ← (pure start); let __k_b_6 ← (pure idx); pure (kayoStrSlice __k_s_4 __k_a_5 __k_b_6)) else (do let __k_lv_10 ← (do let __k_scrut_9 ← (do let __k_s_7 ← (pure s); let __k_i_8 ← (pure idx); pure (kayoStrByteAt __k_s_7 __k_i_8)); (match __k_scrut_9 with | (Option.some 92) => (pure "\\\\") | (Option.some 34) => (pure "\\\"") | (Option.some 10) => (pure "\\n") | (Option.some 13) => (pure "\\r") | (Option.some 9) => (pure "\\t") | (Option.some 0) => (pure "\\0") | _ => (pure ""))); (let piece := __k_lv_10; (do let __k_if_11 ← (do let __k_l_12 ← (pure piece); let __k_r_13 ← (pure ""); pure (__k_l_12 == __k_r_13)); if __k_if_11 then (do let __k_arg_16 ← (do let __k_a_17 ← (pure idx); let __k_b_18 ← (pure (1 : UInt64)); KayoLift.kLift (KayoInt.kAdd __k_a_17 __k_b_18)); (do let __ans ← KayoBody.request (.call_escape_canon_str_loop s start __k_arg_16); match __ans with | .ret_escape_canon_str_loop v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) else (do let __k_c1_19 ← (do let __k_c1_21 ← (do let __k_s_23 ← (pure s); let __k_a_24 ← (pure start); let __k_b_25 ← (pure idx); pure (kayoStrSlice __k_s_23 __k_a_24 __k_b_25)); let __k_c2_22 ← (pure piece); pure (KayoConcat.kConcat __k_c1_21 __k_c2_22)); let __k_c2_20 ← (do let __k_arg_27 ← (do let __k_a_28 ← (pure idx); let __k_b_29 ← (pure (1 : UInt64)); KayoLift.kLift (KayoInt.kAdd __k_a_28 __k_b_29)); let __k_arg_30 ← (do let __k_a_31 ← (pure idx); let __k_b_32 ← (pure (1 : UInt64)); KayoLift.kLift (KayoInt.kAdd __k_a_31 __k_b_32)); (do let __ans ← KayoBody.request (.call_escape_canon_str_loop s __k_arg_27 __k_arg_30); match __ans with | .ret_escape_canon_str_loop v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_19 __k_c2_20))))))
def kayo_escape_canon_str_loop_body : kayo_escape_canon_str_loopIn → KayoBody kayo_escape_canon_str_loopIn kayo_escape_canon_str_loopOut Empty kayo_escape_canon_str_loopOut
  | .call_escape_canon_str_loop s start idx => do let v ← __kayo_body_escape_canon_str_loop s start idx; pure (.ret_escape_canon_str_loop v)
def kayo_escape_canon_str_loop_step (r : kayo_escape_canon_str_loopIn → Outcome kayo_escape_canon_str_loopOut) (s : kayo_escape_canon_str_loopIn) := (kayo_escape_canon_str_loop_body s).run r
theorem kayo_escape_canon_str_loop_fuel_mono : FuelMono (runFuel kayo_escape_canon_str_loop_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_escape_canon_str_loop_body)
def __kayo_fn_escape_canon_str_loop_fuel (fuel : Nat) (s : String) (start : UInt64) (idx : UInt64) : Outcome String := do
  match ← runFuel kayo_escape_canon_str_loop_step fuel (.call_escape_canon_str_loop s start idx) with
  | .ret_escape_canon_str_loop v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_escape_canon_str_loop (s : String) (start : UInt64) (idx : UInt64) : Outcome String := __kayo_fn_escape_canon_str_loop_fuel defaultFuel s start idx
def __kayo_fn_join_strs (xs : (List String)) (sep : String) : KayoRes String :=
  (match xs with | [] => (pure "") | [x] => (pure x) | (x :: rest) => (do let __k_c1_0 ← (do let __k_c1_2 ← (pure x); let __k_c2_3 ← (pure sep); pure (KayoConcat.kConcat __k_c1_2 __k_c2_3)); let __k_c2_1 ← (KayoLift.kLift (__kayo_fn_join_strs rest sep)); pure (KayoConcat.kConcat __k_c1_0 __k_c2_1)))
inductive kayo_format_bytes_decIn where
  | call_format_bytes_dec (bs : KayoBytes) (idx : UInt64) (len : UInt64) (acc : (List String))
inductive kayo_format_bytes_decOut where
  | ret_format_bytes_dec : String → kayo_format_bytes_decOut
def __kayo_body_format_bytes_dec (bs : KayoBytes) (idx : UInt64) (len : UInt64) (acc : (List String)) : KayoBody kayo_format_bytes_decIn kayo_format_bytes_decOut Empty String :=
  (do let __k_if_0 ← (do let __k_l_1 ← (pure idx); let __k_r_2 ← (pure len); pure (decide (__k_l_1 >= __k_r_2))); if __k_if_0 then (do let __k_arg_4 ← (pure ", "); KayoLift.kLift (__kayo_fn_join_strs acc __k_arg_4)) else (do let __k_lv_8 ← (do let __k_b_5 ← (pure bs); let __k_i_6 ← (pure idx); let __k_d_7 ← (pure (0 : UInt8)); pure (KayoBytes.getOr __k_b_5 __k_i_6 __k_d_7)); (let b := __k_lv_8; (do let __k_arg_10 ← (do let __k_a_11 ← (pure idx); let __k_b_12 ← (pure (1 : UInt64)); KayoLift.kLift (KayoInt.kAdd __k_a_11 __k_b_12)); let __k_arg_14 ← (do let __k_l_15 ← (pure acc); let __k_e_16 ← (do let __k_w0_17 ← (pure b); pure (toString (__k_w0_17 : UInt8))); pure (__k_l_15 ++ [__k_e_16])); (do let __ans ← KayoBody.request (.call_format_bytes_dec bs __k_arg_10 len __k_arg_14); match __ans with | .ret_format_bytes_dec v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")))))
def kayo_format_bytes_dec_body : kayo_format_bytes_decIn → KayoBody kayo_format_bytes_decIn kayo_format_bytes_decOut Empty kayo_format_bytes_decOut
  | .call_format_bytes_dec bs idx len acc => do let v ← __kayo_body_format_bytes_dec bs idx len acc; pure (.ret_format_bytes_dec v)
def kayo_format_bytes_dec_step (r : kayo_format_bytes_decIn → Outcome kayo_format_bytes_decOut) (s : kayo_format_bytes_decIn) := (kayo_format_bytes_dec_body s).run r
theorem kayo_format_bytes_dec_fuel_mono : FuelMono (runFuel kayo_format_bytes_dec_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_format_bytes_dec_body)
def __kayo_fn_format_bytes_dec_fuel (fuel : Nat) (bs : KayoBytes) (idx : UInt64) (len : UInt64) (acc : (List String)) : Outcome String := do
  match ← runFuel kayo_format_bytes_dec_step fuel (.call_format_bytes_dec bs idx len acc) with
  | .ret_format_bytes_dec v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_format_bytes_dec (bs : KayoBytes) (idx : UInt64) (len : UInt64) (acc : (List String)) : Outcome String := __kayo_fn_format_bytes_dec_fuel defaultFuel bs idx len acc
inductive kayo_byte_key_beforeIn where
  | call_byte_key_before (a : KayoBytes) (b : KayoBytes) (i : UInt64)
inductive kayo_byte_key_beforeOut where
  | ret_byte_key_before : Bool → kayo_byte_key_beforeOut
def __kayo_body_byte_key_before (a : KayoBytes) (b : KayoBytes) (i : UInt64) : KayoBody kayo_byte_key_beforeIn kayo_byte_key_beforeOut Empty Bool :=
  (do let __k_scrut_6 ← (do let __k_t1_0 ← (do let __k_b_2 ← (pure a); let __k_i_3 ← (pure i); pure (KayoBytes.get __k_b_2 __k_i_3)); let __k_t2_1 ← (do let __k_b_4 ← (pure b); let __k_i_5 ← (pure i); pure (KayoBytes.get __k_b_4 __k_i_5)); pure (__k_t1_0, __k_t2_1)); (match __k_scrut_6 with | ((Option.some x), (Option.some y)) => (do let __k_if_7 ← (do let __k_l_8 ← (pure x); let __k_r_9 ← (pure y); pure (__k_l_8 == __k_r_9)); if __k_if_7 then (do let __k_arg_12 ← (do let __k_a_13 ← (pure i); let __k_b_14 ← (pure (1 : UInt64)); KayoLift.kLift (KayoInt.kAdd __k_a_13 __k_b_14)); (do let __ans ← KayoBody.request (.call_byte_key_before a b __k_arg_12); match __ans with | .ret_byte_key_before v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) else (do let __k_l_15 ← (pure x); let __k_r_16 ← (pure y); pure (decide (__k_l_15 < __k_r_16)))) | _ => (do let __k_l_17 ← (do let __k_b_19 ← (pure a); pure (KayoBytes.len __k_b_19)); let __k_r_18 ← (do let __k_b_20 ← (pure b); pure (KayoBytes.len __k_b_20)); pure (decide (__k_l_17 < __k_r_18)))))
def kayo_byte_key_before_body : kayo_byte_key_beforeIn → KayoBody kayo_byte_key_beforeIn kayo_byte_key_beforeOut Empty kayo_byte_key_beforeOut
  | .call_byte_key_before a b i => do let v ← __kayo_body_byte_key_before a b i; pure (.ret_byte_key_before v)
def kayo_byte_key_before_step (r : kayo_byte_key_beforeIn → Outcome kayo_byte_key_beforeOut) (s : kayo_byte_key_beforeIn) := (kayo_byte_key_before_body s).run r
theorem kayo_byte_key_before_fuel_mono : FuelMono (runFuel kayo_byte_key_before_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_byte_key_before_body)
def __kayo_fn_byte_key_before_fuel (fuel : Nat) (a : KayoBytes) (b : KayoBytes) (i : UInt64) : Outcome Bool := do
  match ← runFuel kayo_byte_key_before_step fuel (.call_byte_key_before a b i) with
  | .ret_byte_key_before v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_byte_key_before (a : KayoBytes) (b : KayoBytes) (i : UInt64) : Outcome Bool := __kayo_fn_byte_key_before_fuel defaultFuel a b i
inductive kayo_keys_beforeIn where
  | call_keys_before (xs : (List KVal)) (ys : (List KVal))
  | call_key_before (a : KVal) (b : KVal)
inductive kayo_keys_beforeOut where
  | ret_keys_before : Bool → kayo_keys_beforeOut
  | ret_key_before : Bool → kayo_keys_beforeOut
def __kayo_body_keys_before (xs : (List KVal)) (ys : (List KVal)) : KayoBody kayo_keys_beforeIn kayo_keys_beforeOut Empty Bool :=
  (do let __k_scrut_2 ← (do let __k_t1_0 ← (pure xs); let __k_t2_1 ← (pure ys); pure (__k_t1_0, __k_t2_1)); (match __k_scrut_2 with | ((x :: rest), (y :: tail)) => (do let __k_if_3 ← (do let __k_l_4 ← (pure x); let __k_r_5 ← (pure y); pure (__k_l_4 == __k_r_5)); if __k_if_3 then ((do let __ans ← KayoBody.request (.call_keys_before rest tail); match __ans with | .ret_keys_before v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) else ((do let __ans ← KayoBody.request (.call_key_before x y); match __ans with | .ret_key_before v => pure v | _ => KayoLift.kRefuse "invalid-dispatch"))) | _ => (do let __k_l_10 ← (do let __k_l_12 ← (pure xs); pure (UInt64.ofNat __k_l_12.length)); let __k_r_11 ← (do let __k_l_13 ← (pure ys); pure (UInt64.ofNat __k_l_13.length)); pure (decide (__k_l_10 < __k_r_11)))))
def __kayo_body_key_before (a : KVal) (b : KVal) : KayoBody kayo_keys_beforeIn kayo_keys_beforeOut Empty Bool :=
  (do let __k_scrut_2 ← (do let __k_t1_0 ← (pure a); let __k_t2_1 ← (pure b); pure (__k_t1_0, __k_t2_1)); (match __k_scrut_2 with | ((KVal.Int _ x), (KVal.Int _ y)) => (do let __k_l_3 ← (pure x); let __k_r_4 ← (pure y); pure (decide (__k_l_3 < __k_r_4))) | ((KVal.U256Val x), (KVal.U256Val y)) => (do let __k_l_5 ← (pure x); let __k_r_6 ← (pure y); pure (decide (__k_l_5 < __k_r_6))) | ((KVal.Bytes x), (KVal.Bytes y)) => (do let __k_arg_9 ← (pure (0 : UInt64)); KayoBody.lift (__kayo_fn_byte_key_before x y __k_arg_9)) | ((KVal.SomeVal _), (KVal.NoneVal )) | ((KVal.OkVal _), (KVal.ErrVal _)) => (pure true) | ((KVal.SomeVal x), (KVal.SomeVal y)) | ((KVal.OkVal x), (KVal.OkVal y)) | ((KVal.ErrVal x), (KVal.ErrVal y)) => ((do let __ans ← KayoBody.request (.call_key_before x y); match __ans with | .ret_key_before v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) | ((KVal.Tuple x u), (KVal.Tuple y v)) => (do let __k_if_12 ← (do let __k_l_13 ← (pure x); let __k_r_14 ← (pure y); pure (__k_l_13 == __k_r_14)); if __k_if_12 then ((do let __ans ← KayoBody.request (.call_key_before u v); match __ans with | .ret_key_before v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) else ((do let __ans ← KayoBody.request (.call_key_before x y); match __ans with | .ret_key_before v => pure v | _ => KayoLift.kRefuse "invalid-dispatch"))) | ((KVal.List xs), (KVal.List ys)) | ((KVal.NTuple xs), (KVal.NTuple ys)) => ((do let __ans ← KayoBody.request (.call_keys_before xs ys); match __ans with | .ret_keys_before v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) | ((KVal.Struct _ xs), (KVal.Struct _ ys)) => (do let __k_arg_21 ← (do let __k_fl_22 ← (do let __k_m_24 ← (pure xs); pure __k_m_24.entries); let __k_fi_23 ← (pure ([] : List KVal)); __k_fl_22.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_25 ← (pure __fold_el_1); (let p := __k_lv_25; (do let __k_l_26 ← (pure __fold_acc_0); let __k_e_27 ← (do let __k_fb_28 ← (pure p); pure (__k_fb_28).snd); pure (__k_l_26 ++ [__k_e_27]))))) __k_fi_23); let __k_arg_29 ← (do let __k_fl_30 ← (do let __k_m_32 ← (pure ys); pure __k_m_32.entries); let __k_fi_31 ← (pure ([] : List KVal)); __k_fl_30.foldlM (fun __fold_acc_2 __fold_el_3 => (do let __k_lv_33 ← (pure __fold_el_3); (let p := __k_lv_33; (do let __k_l_34 ← (pure __fold_acc_2); let __k_e_35 ← (do let __k_fb_36 ← (pure p); pure (__k_fb_36).snd); pure (__k_l_34 ++ [__k_e_35]))))) __k_fi_31); (do let __ans ← KayoBody.request (.call_keys_before __k_arg_21 __k_arg_29); match __ans with | .ret_keys_before v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) | _ => (pure false)))
def kayo_keys_before_body : kayo_keys_beforeIn → KayoBody kayo_keys_beforeIn kayo_keys_beforeOut Empty kayo_keys_beforeOut
  | .call_keys_before xs ys => do let v ← __kayo_body_keys_before xs ys; pure (.ret_keys_before v)
  | .call_key_before a b => do let v ← __kayo_body_key_before a b; pure (.ret_key_before v)
def kayo_keys_before_step (r : kayo_keys_beforeIn → Outcome kayo_keys_beforeOut) (s : kayo_keys_beforeIn) := (kayo_keys_before_body s).run r
theorem kayo_keys_before_fuel_mono : FuelMono (runFuel kayo_keys_before_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_keys_before_body)
def __kayo_fn_keys_before_fuel (fuel : Nat) (xs : (List KVal)) (ys : (List KVal)) : Outcome Bool := do
  match ← runFuel kayo_keys_before_step fuel (.call_keys_before xs ys) with
  | .ret_keys_before v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_keys_before (xs : (List KVal)) (ys : (List KVal)) : Outcome Bool := __kayo_fn_keys_before_fuel defaultFuel xs ys
def __kayo_fn_key_before_fuel (fuel : Nat) (a : KVal) (b : KVal) : Outcome Bool := do
  match ← runFuel kayo_keys_before_step fuel (.call_key_before a b) with
  | .ret_key_before v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_key_before (a : KVal) (b : KVal) : Outcome Bool := __kayo_fn_key_before_fuel defaultFuel a b
def __kayo_fn_insert_entry {V : Type} [BEq V] [KayoCanon V] (pair : (KVal × V)) (entries : (List (KVal × V))) : Outcome (List (KVal × V)) :=
  ((match entries with | [] => (do let __k_el_0 ← (pure pair); pure [__k_el_0]) | (head :: rest) => (do let __k_if_1 ← (do let __k_arg_2 ← (do let __k_fb_3 ← (pure pair); pure (__k_fb_3).fst); let __k_arg_4 ← (do let __k_fb_5 ← (pure head); pure (__k_fb_5).fst); KayoBody.lift (__kayo_fn_key_before __k_arg_2 __k_arg_4)); if __k_if_1 then (do let __k_a_6 ← (do let __k_el_8 ← (pure pair); pure [__k_el_8]); let __k_b_7 ← (pure entries); pure (__k_a_6 ++ __k_b_7)) else (do let __k_a_9 ← (do let __k_el_11 ← (pure head); pure [__k_el_11]); let __k_b_10 ← (KayoBody.lift (__kayo_fn_insert_entry pair rest)); pure (__k_a_9 ++ __k_b_10)))) : KayoBody Unit Unit Empty (List (KVal × V))).run (fun _ => .timeout)
def __kayo_fn_ordered_entries {V : Type} [BEq V] [KayoCanon V] (m : (KayoMap KVal V)) : Outcome (List (KVal × V)) :=
  ((do let __k_fl_0 ← (do let __k_m_2 ← (pure m); pure __k_m_2.entries); let __k_fi_1 ← (pure ([] : List (KVal × V))); __k_fl_0.foldlM (fun acc pair => (KayoBody.lift (__kayo_fn_insert_entry pair acc))) __k_fi_1) : KayoBody Unit Unit Empty (List (KVal × V))).run (fun _ => .timeout)
inductive kayo_format_val_listIn where
  | call_format_val_list (xs : (List KVal))
  | call_format_set_entries (entries : (List (KVal × Bool)))
  | call_format_struct_fields (entries : (List (String × KVal)))
  | call_format_pool_item (v : KVal)
  | call_format_pool_entries (entries : (List (Int × KVal)))
  | call_format_ntuple (xs : (List KVal))
  | call_format_map_entries (entries : (List (KVal × KVal)))
  | call_format_val (v : KVal)
inductive kayo_format_val_listOut where
  | ret_format_val_list : String → kayo_format_val_listOut
  | ret_format_set_entries : String → kayo_format_val_listOut
  | ret_format_struct_fields : String → kayo_format_val_listOut
  | ret_format_pool_item : String → kayo_format_val_listOut
  | ret_format_pool_entries : String → kayo_format_val_listOut
  | ret_format_ntuple : String → kayo_format_val_listOut
  | ret_format_map_entries : String → kayo_format_val_listOut
  | ret_format_val : String → kayo_format_val_listOut
def __kayo_body_format_val_list (xs : (List KVal)) : KayoBody kayo_format_val_listIn kayo_format_val_listOut Empty String :=
  (do let __k_arg_0 ← (do let __k_fl_1 ← (pure xs); let __k_fi_2 ← (pure ([] : List String)); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_3 ← (pure __fold_el_1); (let v := __k_lv_3; (do let __k_l_4 ← (pure __fold_acc_0); let __k_e_5 ← ((do let __ans ← KayoBody.request (.call_format_val v); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (__k_l_4 ++ [__k_e_5]))))) __k_fi_2); let __k_arg_7 ← (pure ", "); KayoLift.kLift (__kayo_fn_join_strs __k_arg_0 __k_arg_7))
def __kayo_body_format_set_entries (entries : (List (KVal × Bool))) : KayoBody kayo_format_val_listIn kayo_format_val_listOut Empty String :=
  (do let __k_arg_0 ← (do let __k_fl_1 ← (pure entries); let __k_fi_2 ← (pure ([] : List String)); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_3 ← (pure __fold_el_1); (let p := __k_lv_3; (do let __k_l_4 ← (pure __fold_acc_0); let __k_e_5 ← (match p with | (k, _) => ((do let __ans ← KayoBody.request (.call_format_val k); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch"))); pure (__k_l_4 ++ [__k_e_5]))))) __k_fi_2); let __k_arg_7 ← (pure ", "); KayoLift.kLift (__kayo_fn_join_strs __k_arg_0 __k_arg_7))
def __kayo_body_format_struct_fields (entries : (List (String × KVal))) : KayoBody kayo_format_val_listIn kayo_format_val_listOut Empty String :=
  (do let __k_arg_0 ← (do let __k_fl_1 ← (pure entries); let __k_fi_2 ← (pure ([] : List String)); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_3 ← (pure __fold_el_1); (let p := __k_lv_3; (do let __k_l_4 ← (pure __fold_acc_0); let __k_e_5 ← (match p with | (k, v) => (do let __k_c1_6 ← (do let __k_c1_8 ← (pure k); let __k_c2_9 ← (pure ": "); pure (KayoConcat.kConcat __k_c1_8 __k_c2_9)); let __k_c2_7 ← ((do let __ans ← KayoBody.request (.call_format_val v); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_6 __k_c2_7))); pure (__k_l_4 ++ [__k_e_5]))))) __k_fi_2); let __k_arg_11 ← (pure ", "); KayoLift.kLift (__kayo_fn_join_strs __k_arg_0 __k_arg_11))
def __kayo_body_format_pool_item (v : KVal) : KayoBody kayo_format_val_listIn kayo_format_val_listOut Empty String :=
  (match v with | (KVal.List steps) => (do let __k_scrut_1 ← (do let __k_l_0 ← (pure steps); pure __k_l_0.reverse); (match __k_scrut_1 with | ((KVal.Step mname tps st _) :: _) => (match st with | (KVal.Unit ) => (do let __k_c1_2 ← (do let __k_c1_4 ← (do let __k_c1_6 ← (do let __k_c1_8 ← (pure "struct("); let __k_c2_9 ← (pure mname); pure (KayoConcat.kConcat __k_c1_8 __k_c2_9)); let __k_c2_7 ← (pure "__Inst{"); pure (KayoConcat.kConcat __k_c1_6 __k_c2_7)); let __k_c2_5 ← (do let __k_arg_10 ← (do let __k_m_11 ← (pure tps); pure __k_m_11.entries); (do let __ans ← KayoBody.request (.call_format_struct_fields __k_arg_10); match __ans with | .ret_format_struct_fields v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_4 __k_c2_5)); let __k_c2_3 ← (pure "})"); pure (KayoConcat.kConcat __k_c1_2 __k_c2_3)) | (KVal.Ctor en vn _) => (do let __k_lv_20 ← (do let __k_m_12 ← (pure tps); let __k_k_13 ← (pure "__state"); let __k_v_14 ← (do let __k_ca_15 ← (do let __k_c1_16 ← (pure en); let __k_c2_17 ← (pure "__State"); pure (KayoConcat.kConcat __k_c1_16 __k_c2_17)); let __k_ca_18 ← (pure vn); let __k_ca_19 ← (pure ([] : List KVal)); pure (KVal.Ctor __k_ca_15 __k_ca_18 __k_ca_19)); pure (KayoMap.insert __k_m_12 __k_k_13 __k_v_14)); (let with_st := __k_lv_20; (do let __k_c1_21 ← (do let __k_c1_23 ← (do let __k_c1_25 ← (do let __k_c1_27 ← (pure "struct("); let __k_c2_28 ← (pure mname); pure (KayoConcat.kConcat __k_c1_27 __k_c2_28)); let __k_c2_26 ← (pure "__Inst{"); pure (KayoConcat.kConcat __k_c1_25 __k_c2_26)); let __k_c2_24 ← (do let __k_arg_29 ← (do let __k_m_30 ← (pure with_st); pure __k_m_30.entries); (do let __ans ← KayoBody.request (.call_format_struct_fields __k_arg_29); match __ans with | .ret_format_struct_fields v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_23 __k_c2_24)); let __k_c2_22 ← (pure "})"); pure (KayoConcat.kConcat __k_c1_21 __k_c2_22)))) | _ => ((do let __ans ← KayoBody.request (.call_format_val v); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch"))) | _ => ((do let __ans ← KayoBody.request (.call_format_val v); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")))) | _ => ((do let __ans ← KayoBody.request (.call_format_val v); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")))
def __kayo_body_format_pool_entries (entries : (List (Int × KVal))) : KayoBody kayo_format_val_listIn kayo_format_val_listOut Empty String :=
  (do let __k_arg_0 ← (do let __k_fl_1 ← (pure entries); let __k_fi_2 ← (pure ([] : List String)); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_3 ← (pure __fold_el_1); (let p := __k_lv_3; (do let __k_l_4 ← (pure __fold_acc_0); let __k_e_5 ← (match p with | (k, v) => (do let __k_c1_6 ← (do let __k_c1_8 ← (do let __k_c1_10 ← (pure "int("); let __k_c2_11 ← (do let __k_iv_12 ← (pure k); pure (toString (__k_iv_12 : Int))); pure (KayoConcat.kConcat __k_c1_10 __k_c2_11)); let __k_c2_9 ← (pure ") => "); pure (KayoConcat.kConcat __k_c1_8 __k_c2_9)); let __k_c2_7 ← ((do let __ans ← KayoBody.request (.call_format_pool_item v); match __ans with | .ret_format_pool_item v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_6 __k_c2_7))); pure (__k_l_4 ++ [__k_e_5]))))) __k_fi_2); let __k_arg_14 ← (pure ", "); KayoLift.kLift (__kayo_fn_join_strs __k_arg_0 __k_arg_14))
def __kayo_body_format_ntuple (xs : (List KVal)) : KayoBody kayo_format_val_listIn kayo_format_val_listOut Empty String :=
  (match xs with | [] => (pure "unit") | [x] => ((do let __ans ← KayoBody.request (.call_format_val x); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) | (x :: rest) => (do let __k_c1_1 ← (do let __k_c1_3 ← (do let __k_c1_5 ← (do let __k_c1_7 ← (pure "tuple("); let __k_c2_8 ← ((do let __ans ← KayoBody.request (.call_format_val x); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_7 __k_c2_8)); let __k_c2_6 ← (pure ", "); pure (KayoConcat.kConcat __k_c1_5 __k_c2_6)); let __k_c2_4 ← ((do let __ans ← KayoBody.request (.call_format_ntuple rest); match __ans with | .ret_format_ntuple v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_3 __k_c2_4)); let __k_c2_2 ← (pure ")"); pure (KayoConcat.kConcat __k_c1_1 __k_c2_2)))
def __kayo_body_format_map_entries (entries : (List (KVal × KVal))) : KayoBody kayo_format_val_listIn kayo_format_val_listOut Empty String :=
  (do let __k_arg_0 ← (do let __k_fl_1 ← (pure entries); let __k_fi_2 ← (pure ([] : List String)); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_3 ← (pure __fold_el_1); (let p := __k_lv_3; (do let __k_l_4 ← (pure __fold_acc_0); let __k_e_5 ← (match p with | (k, v) => (do let __k_c1_6 ← (do let __k_c1_8 ← ((do let __ans ← KayoBody.request (.call_format_val k); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_c2_9 ← (pure " => "); pure (KayoConcat.kConcat __k_c1_8 __k_c2_9)); let __k_c2_7 ← ((do let __ans ← KayoBody.request (.call_format_val v); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_6 __k_c2_7))); pure (__k_l_4 ++ [__k_e_5]))))) __k_fi_2); let __k_arg_12 ← (pure ", "); KayoLift.kLift (__kayo_fn_join_strs __k_arg_0 __k_arg_12))
def __kayo_body_format_val (v : KVal) : KayoBody kayo_format_val_listIn kayo_format_val_listOut Empty String :=
  (match v with | (KVal.Unit ) => (pure "unit") | (KVal.Bool b) => (do let __k_if_0 ← (pure b); if __k_if_0 then (pure "bool(true)") else (pure "bool(false)")) | (KVal.Int _ n) => (do let __k_c1_1 ← (do let __k_c1_3 ← (pure "int("); let __k_c2_4 ← (do let __k_iv_5 ← (pure n); pure (toString (__k_iv_5 : Int))); pure (KayoConcat.kConcat __k_c1_3 __k_c2_4)); let __k_c2_2 ← (pure ")"); pure (KayoConcat.kConcat __k_c1_1 __k_c2_2)) | (KVal.U256Val u) => (do let __k_c1_6 ← (do let __k_c1_8 ← (pure "int("); let __k_c2_9 ← (do let __k_w0_10 ← (pure u); pure (KayoU256.toStr __k_w0_10)); pure (KayoConcat.kConcat __k_c1_8 __k_c2_9)); let __k_c2_7 ← (pure ")"); pure (KayoConcat.kConcat __k_c1_6 __k_c2_7)) | (KVal.Str s) => (do let __k_c1_11 ← (do let __k_c1_13 ← (pure "str(\""); let __k_c2_14 ← (do let __k_arg_16 ← (pure (0 : UInt64)); let __k_arg_17 ← (pure (0 : UInt64)); KayoBody.lift (__kayo_fn_escape_canon_str_loop s __k_arg_16 __k_arg_17)); pure (KayoConcat.kConcat __k_c1_13 __k_c2_14)); let __k_c2_12 ← (pure "\")"); pure (KayoConcat.kConcat __k_c1_11 __k_c2_12)) | (KVal.Bytes bs) => (do let __k_c1_18 ← (do let __k_c1_20 ← (pure "bytes(["); let __k_c2_21 ← (do let __k_arg_23 ← (pure (0 : UInt64)); let __k_arg_24 ← (do let __k_b_25 ← (pure bs); pure (KayoBytes.len __k_b_25)); let __k_arg_26 ← (pure ([] : List String)); KayoBody.lift (__kayo_fn_format_bytes_dec bs __k_arg_23 __k_arg_24 __k_arg_26)); pure (KayoConcat.kConcat __k_c1_20 __k_c2_21)); let __k_c2_19 ← (pure "])"); pure (KayoConcat.kConcat __k_c1_18 __k_c2_19)) | (KVal.NoneVal ) => (pure "none") | (KVal.SomeVal inner) => (do let __k_c1_27 ← (do let __k_c1_29 ← (pure "some("); let __k_c2_30 ← ((do let __ans ← KayoBody.request (.call_format_val inner); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_29 __k_c2_30)); let __k_c2_28 ← (pure ")"); pure (KayoConcat.kConcat __k_c1_27 __k_c2_28)) | (KVal.OkVal inner) => (do let __k_c1_32 ← (do let __k_c1_34 ← (pure "ok("); let __k_c2_35 ← ((do let __ans ← KayoBody.request (.call_format_val inner); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_34 __k_c2_35)); let __k_c2_33 ← (pure ")"); pure (KayoConcat.kConcat __k_c1_32 __k_c2_33)) | (KVal.ErrVal inner) => (do let __k_c1_37 ← (do let __k_c1_39 ← (pure "err("); let __k_c2_40 ← ((do let __ans ← KayoBody.request (.call_format_val inner); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_39 __k_c2_40)); let __k_c2_38 ← (pure ")"); pure (KayoConcat.kConcat __k_c1_37 __k_c2_38)) | (KVal.Tuple a b) => (do let __k_c1_42 ← (do let __k_c1_44 ← (do let __k_c1_46 ← (do let __k_c1_48 ← (pure "tuple("); let __k_c2_49 ← ((do let __ans ← KayoBody.request (.call_format_val a); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_48 __k_c2_49)); let __k_c2_47 ← (pure ", "); pure (KayoConcat.kConcat __k_c1_46 __k_c2_47)); let __k_c2_45 ← ((do let __ans ← KayoBody.request (.call_format_val b); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_44 __k_c2_45)); let __k_c2_43 ← (pure ")"); pure (KayoConcat.kConcat __k_c1_42 __k_c2_43)) | (KVal.NTuple xs) => ((do let __ans ← KayoBody.request (.call_format_ntuple xs); match __ans with | .ret_format_ntuple v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) | (KVal.List xs) => (do let __k_c1_53 ← (do let __k_c1_55 ← (pure "list(["); let __k_c2_56 ← ((do let __ans ← KayoBody.request (.call_format_val_list xs); match __ans with | .ret_format_val_list v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_55 __k_c2_56)); let __k_c2_54 ← (pure "])"); pure (KayoConcat.kConcat __k_c1_53 __k_c2_54)) | (KVal.Map m) => (do let __k_c1_58 ← (do let __k_c1_60 ← (pure "map({"); let __k_c2_61 ← (do let __k_arg_62 ← (KayoBody.lift (__kayo_fn_ordered_entries m)); (do let __ans ← KayoBody.request (.call_format_map_entries __k_arg_62); match __ans with | .ret_format_map_entries v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_60 __k_c2_61)); let __k_c2_59 ← (pure "})"); pure (KayoConcat.kConcat __k_c1_58 __k_c2_59)) | (KVal.Set s) => (do let __k_c1_64 ← (do let __k_c1_66 ← (pure "set({"); let __k_c2_67 ← (do let __k_arg_68 ← (KayoBody.lift (__kayo_fn_ordered_entries s)); (do let __ans ← KayoBody.request (.call_format_set_entries __k_arg_68); match __ans with | .ret_format_set_entries v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_66 __k_c2_67)); let __k_c2_65 ← (pure "})"); pure (KayoConcat.kConcat __k_c1_64 __k_c2_65)) | (KVal.Struct name fs) => (do let __k_c1_70 ← (do let __k_c1_72 ← (do let __k_c1_74 ← (do let __k_c1_76 ← (pure "struct("); let __k_c2_77 ← (pure name); pure (KayoConcat.kConcat __k_c1_76 __k_c2_77)); let __k_c2_75 ← (pure "{"); pure (KayoConcat.kConcat __k_c1_74 __k_c2_75)); let __k_c2_73 ← (do let __k_arg_78 ← (do let __k_m_79 ← (pure fs); pure __k_m_79.entries); (do let __ans ← KayoBody.request (.call_format_struct_fields __k_arg_78); match __ans with | .ret_format_struct_fields v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_72 __k_c2_73)); let __k_c2_71 ← (pure "})"); pure (KayoConcat.kConcat __k_c1_70 __k_c2_71)) | (KVal.Ctor en vn args) => (do let __k_if_80 ← (do let __k_l_81 ← (do let __k_l_83 ← (pure args); pure (UInt64.ofNat __k_l_83.length)); let __k_r_82 ← (pure (0 : UInt64)); pure (__k_l_81 == __k_r_82)); if __k_if_80 then (do let __k_c1_84 ← (do let __k_c1_86 ← (do let __k_c1_88 ← (do let __k_c1_90 ← (pure "ctor("); let __k_c2_91 ← (pure en); pure (KayoConcat.kConcat __k_c1_90 __k_c2_91)); let __k_c2_89 ← (pure "::"); pure (KayoConcat.kConcat __k_c1_88 __k_c2_89)); let __k_c2_87 ← (pure vn); pure (KayoConcat.kConcat __k_c1_86 __k_c2_87)); let __k_c2_85 ← (pure ")"); pure (KayoConcat.kConcat __k_c1_84 __k_c2_85)) else (do let __k_c1_92 ← (do let __k_c1_94 ← (do let __k_c1_96 ← (do let __k_c1_98 ← (do let __k_c1_100 ← (do let __k_c1_102 ← (pure "ctor("); let __k_c2_103 ← (pure en); pure (KayoConcat.kConcat __k_c1_102 __k_c2_103)); let __k_c2_101 ← (pure "::"); pure (KayoConcat.kConcat __k_c1_100 __k_c2_101)); let __k_c2_99 ← (pure vn); pure (KayoConcat.kConcat __k_c1_98 __k_c2_99)); let __k_c2_97 ← (pure "("); pure (KayoConcat.kConcat __k_c1_96 __k_c2_97)); let __k_c2_95 ← ((do let __ans ← KayoBody.request (.call_format_val_list args); match __ans with | .ret_format_val_list v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_94 __k_c2_95)); let __k_c2_93 ← (pure "))"); pure (KayoConcat.kConcat __k_c1_92 __k_c2_93))) | (KVal.CtorStruct en vn fs) => (do let __k_c1_105 ← (do let __k_c1_107 ← (do let __k_c1_109 ← (do let __k_c1_111 ← (do let __k_c1_113 ← (do let __k_c1_115 ← (pure "ctor_struct("); let __k_c2_116 ← (pure en); pure (KayoConcat.kConcat __k_c1_115 __k_c2_116)); let __k_c2_114 ← (pure "::"); pure (KayoConcat.kConcat __k_c1_113 __k_c2_114)); let __k_c2_112 ← (pure vn); pure (KayoConcat.kConcat __k_c1_111 __k_c2_112)); let __k_c2_110 ← (pure "{"); pure (KayoConcat.kConcat __k_c1_109 __k_c2_110)); let __k_c2_108 ← (do let __k_arg_117 ← (do let __k_m_118 ← (pure fs); pure __k_m_118.entries); (do let __ans ← KayoBody.request (.call_format_struct_fields __k_arg_117); match __ans with | .ret_format_struct_fields v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_107 __k_c2_108)); let __k_c2_106 ← (pure "})"); pure (KayoConcat.kConcat __k_c1_105 __k_c2_106)) | (KVal.Step m tps st ev) => (do let __k_c1_119 ← (do let __k_c1_121 ← (do let __k_c1_123 ← (do let __k_c1_125 ← (do let __k_c1_127 ← (do let __k_c1_129 ← (do let __k_c1_131 ← (do let __k_c1_133 ← (pure "step("); let __k_c2_134 ← (pure m); pure (KayoConcat.kConcat __k_c1_133 __k_c2_134)); let __k_c2_132 ← (pure ", state="); pure (KayoConcat.kConcat __k_c1_131 __k_c2_132)); let __k_c2_130 ← ((do let __ans ← KayoBody.request (.call_format_val st); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_129 __k_c2_130)); let __k_c2_128 ← (pure ", tapes={"); pure (KayoConcat.kConcat __k_c1_127 __k_c2_128)); let __k_c2_126 ← (do let __k_arg_136 ← (do let __k_m_137 ← (pure tps); pure __k_m_137.entries); (do let __ans ← KayoBody.request (.call_format_struct_fields __k_arg_136); match __ans with | .ret_format_struct_fields v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_125 __k_c2_126)); let __k_c2_124 ← (pure "}, event="); pure (KayoConcat.kConcat __k_c1_123 __k_c2_124)); let __k_c2_122 ← ((do let __ans ← KayoBody.request (.call_format_val ev); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_121 __k_c2_122)); let __k_c2_120 ← (pure ")"); pure (KayoConcat.kConcat __k_c1_119 __k_c2_120)) | (KVal.Pool m next_id items) => (do let __k_c1_139 ← (do let __k_c1_141 ← (do let __k_c1_143 ← (do let __k_c1_145 ← (do let __k_c1_147 ← (do let __k_c1_149 ← (pure "struct(Pool__"); let __k_c2_150 ← (pure m); pure (KayoConcat.kConcat __k_c1_149 __k_c2_150)); let __k_c2_148 ← (pure "{items: map({"); pure (KayoConcat.kConcat __k_c1_147 __k_c2_148)); let __k_c2_146 ← (do let __k_arg_151 ← (do let __k_m_152 ← (pure items); pure __k_m_152.entries); (do let __ans ← KayoBody.request (.call_format_pool_entries __k_arg_151); match __ans with | .ret_format_pool_entries v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_145 __k_c2_146)); let __k_c2_144 ← (pure "}), next_id: int("); pure (KayoConcat.kConcat __k_c1_143 __k_c2_144)); let __k_c2_142 ← (do let __k_iv_153 ← (pure next_id); pure (toString (__k_iv_153 : Int))); pure (KayoConcat.kConcat __k_c1_141 __k_c2_142)); let __k_c2_140 ← (pure ")})"); pure (KayoConcat.kConcat __k_c1_139 __k_c2_140)) | (KVal.Closure _ _ _) => (pure "closure"))
def kayo_format_val_list_body : kayo_format_val_listIn → KayoBody kayo_format_val_listIn kayo_format_val_listOut Empty kayo_format_val_listOut
  | .call_format_val_list xs => do let v ← __kayo_body_format_val_list xs; pure (.ret_format_val_list v)
  | .call_format_set_entries entries => do let v ← __kayo_body_format_set_entries entries; pure (.ret_format_set_entries v)
  | .call_format_struct_fields entries => do let v ← __kayo_body_format_struct_fields entries; pure (.ret_format_struct_fields v)
  | .call_format_pool_item v => do let v ← __kayo_body_format_pool_item v; pure (.ret_format_pool_item v)
  | .call_format_pool_entries entries => do let v ← __kayo_body_format_pool_entries entries; pure (.ret_format_pool_entries v)
  | .call_format_ntuple xs => do let v ← __kayo_body_format_ntuple xs; pure (.ret_format_ntuple v)
  | .call_format_map_entries entries => do let v ← __kayo_body_format_map_entries entries; pure (.ret_format_map_entries v)
  | .call_format_val v => do let v ← __kayo_body_format_val v; pure (.ret_format_val v)
def kayo_format_val_list_step (r : kayo_format_val_listIn → Outcome kayo_format_val_listOut) (s : kayo_format_val_listIn) := (kayo_format_val_list_body s).run r
theorem kayo_format_val_list_fuel_mono : FuelMono (runFuel kayo_format_val_list_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_format_val_list_body)
def __kayo_fn_format_val_list_fuel (fuel : Nat) (xs : (List KVal)) : Outcome String := do
  match ← runFuel kayo_format_val_list_step fuel (.call_format_val_list xs) with
  | .ret_format_val_list v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_format_val_list (xs : (List KVal)) : Outcome String := __kayo_fn_format_val_list_fuel defaultFuel xs
def __kayo_fn_format_set_entries_fuel (fuel : Nat) (entries : (List (KVal × Bool))) : Outcome String := do
  match ← runFuel kayo_format_val_list_step fuel (.call_format_set_entries entries) with
  | .ret_format_set_entries v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_format_set_entries (entries : (List (KVal × Bool))) : Outcome String := __kayo_fn_format_set_entries_fuel defaultFuel entries
def __kayo_fn_format_struct_fields_fuel (fuel : Nat) (entries : (List (String × KVal))) : Outcome String := do
  match ← runFuel kayo_format_val_list_step fuel (.call_format_struct_fields entries) with
  | .ret_format_struct_fields v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_format_struct_fields (entries : (List (String × KVal))) : Outcome String := __kayo_fn_format_struct_fields_fuel defaultFuel entries
def __kayo_fn_format_pool_item_fuel (fuel : Nat) (v : KVal) : Outcome String := do
  match ← runFuel kayo_format_val_list_step fuel (.call_format_pool_item v) with
  | .ret_format_pool_item v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_format_pool_item (v : KVal) : Outcome String := __kayo_fn_format_pool_item_fuel defaultFuel v
def __kayo_fn_format_pool_entries_fuel (fuel : Nat) (entries : (List (Int × KVal))) : Outcome String := do
  match ← runFuel kayo_format_val_list_step fuel (.call_format_pool_entries entries) with
  | .ret_format_pool_entries v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_format_pool_entries (entries : (List (Int × KVal))) : Outcome String := __kayo_fn_format_pool_entries_fuel defaultFuel entries
def __kayo_fn_format_ntuple_fuel (fuel : Nat) (xs : (List KVal)) : Outcome String := do
  match ← runFuel kayo_format_val_list_step fuel (.call_format_ntuple xs) with
  | .ret_format_ntuple v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_format_ntuple (xs : (List KVal)) : Outcome String := __kayo_fn_format_ntuple_fuel defaultFuel xs
def __kayo_fn_format_map_entries_fuel (fuel : Nat) (entries : (List (KVal × KVal))) : Outcome String := do
  match ← runFuel kayo_format_val_list_step fuel (.call_format_map_entries entries) with
  | .ret_format_map_entries v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_format_map_entries (entries : (List (KVal × KVal))) : Outcome String := __kayo_fn_format_map_entries_fuel defaultFuel entries
def __kayo_fn_format_val_fuel (fuel : Nat) (v : KVal) : Outcome String := do
  match ← runFuel kayo_format_val_list_step fuel (.call_format_val v) with
  | .ret_format_val v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_format_val (v : KVal) : Outcome String := __kayo_fn_format_val_fuel defaultFuel v
def __kayo_fn_join_hint (a : WidthHint) (b : WidthHint) : WidthHint :=
  Id.run ((do let __k_scrut_2 ← (do let __k_t1_0 ← (pure a); let __k_t2_1 ← (pure b); pure (__k_t1_0, __k_t2_1)); (match __k_scrut_2 with | ((WidthHint.Required _), _) => (pure a) | (_, (WidthHint.Required _)) => (pure b) | ((WidthHint.Binding ), (WidthHint.Fixed t)) | ((WidthHint.Fixed t), (WidthHint.Binding )) => (do let __k_ca_3 ← (pure t); pure (WidthHint.Required __k_ca_3)) | ((WidthHint.Unknown ), _) => (pure b) | _ => (pure a))) : Id WidthHint)
def __kayo_fn_only_constraint (h : WidthHint) : WidthHint :=
  (match h with | (WidthHint.Required _) => h | _ => (WidthHint.Unknown ))
inductive kayo_resolve_returnIn where
  | call_resolve_return (b : KBlock) (ty : KType)
  | call_resolve_list_literals (xs : KListElemList) (t : KType)
  | call_fixed_literals (e : KExpr) (t : KType)
  | call_resolve_literals (e : KExpr) (expected : (Option KType))
inductive kayo_resolve_returnOut where
  | ret_resolve_return : KBlock → kayo_resolve_returnOut
  | ret_resolve_list_literals : KListElemList → kayo_resolve_returnOut
  | ret_fixed_literals : KExpr → kayo_resolve_returnOut
  | ret_resolve_literals : KExpr → kayo_resolve_returnOut
def __kayo_body_resolve_return (b : KBlock) (ty : KType) : KayoBody kayo_resolve_returnIn kayo_resolve_returnOut Empty KBlock :=
  (match b with | (KBlock.Tail e) => (do let __k_ca_0 ← (do let __k_arg_2 ← (do let __k_s_3 ← (pure ty); pure (Option.some __k_s_3)); (do let __ans ← KayoBody.request (.call_resolve_literals e __k_arg_2); match __ans with | .ret_resolve_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KBlock.Tail __k_ca_0)) | (KBlock.StmtSeq (KStmt.Let (KPat.Var n) Option.none value) (KBlock.Tail (KExpr.Var result))) => (do let __k_if_4 ← (do let __k_l_5 ← (pure n); let __k_r_6 ← (pure result); pure (__k_l_5 == __k_r_6)); if __k_if_4 then (do let __k_ca_7 ← (do let __k_ca_8 ← (do let __k_ca_9 ← (pure n); pure (KPat.Var __k_ca_9)); let __k_ca_10 ← (do let __k_s_11 ← (pure ty); pure (Option.some __k_s_11)); let __k_ca_12 ← (pure value); pure (KStmt.Let __k_ca_8 __k_ca_10 __k_ca_12)); let __k_ca_13 ← (do let __k_ca_14 ← (do let __k_ca_15 ← (pure result); pure (KExpr.Var __k_ca_15)); pure (KBlock.Tail __k_ca_14)); pure (KBlock.StmtSeq __k_ca_7 __k_ca_13)) else (pure b)) | (KBlock.StmtSeq stmt rest) => (do let __k_ca_16 ← (pure stmt); let __k_ca_17 ← ((do let __ans ← KayoBody.request (.call_resolve_return rest ty); match __ans with | .ret_resolve_return v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KBlock.StmtSeq __k_ca_16 __k_ca_17)) | (KBlock.ExprSeq e rest) => (do let __k_ca_20 ← (pure e); let __k_ca_21 ← ((do let __ans ← KayoBody.request (.call_resolve_return rest ty); match __ans with | .ret_resolve_return v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KBlock.ExprSeq __k_ca_20 __k_ca_21)) | (KBlock.Empty ) => (pure b))
def __kayo_body_resolve_list_literals (xs : KListElemList) (t : KType) : KayoBody kayo_resolve_returnIn kayo_resolve_returnOut Empty KListElemList :=
  (match xs with | (KListElemList.Single (KListElem.Expr x)) => (do let __k_ca_0 ← (do let __k_ca_1 ← (do let __k_arg_3 ← (do let __k_s_4 ← (pure t); pure (Option.some __k_s_4)); (do let __ans ← KayoBody.request (.call_resolve_literals x __k_arg_3); match __ans with | .ret_resolve_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KListElem.Expr __k_ca_1)); pure (KListElemList.Single __k_ca_0)) | (KListElemList.Cons x rest) => (do let __k_lv_9 ← (match x with | (KListElem.Expr e) => (do let __k_ca_5 ← (do let __k_arg_7 ← (do let __k_s_8 ← (pure t); pure (Option.some __k_s_8)); (do let __ans ← KayoBody.request (.call_resolve_literals e __k_arg_7); match __ans with | .ret_resolve_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KListElem.Expr __k_ca_5)) | (KListElem.Spread _) => (pure x)); (let head := __k_lv_9; (do let __k_ca_10 ← (pure head); let __k_ca_11 ← ((do let __ans ← KayoBody.request (.call_resolve_list_literals rest t); match __ans with | .ret_resolve_list_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KListElemList.Cons __k_ca_10 __k_ca_11)))) | _ => (pure xs))
def __kayo_body_fixed_literals (e : KExpr) (t : KType) : KayoBody kayo_resolve_returnIn kayo_resolve_returnOut Empty KExpr :=
  (match e with | (KExpr.If _ _ _) | (KExpr.Block _) => (do let __k_arg_1 ← (do let __k_s_2 ← (pure t); pure (Option.some __k_s_2)); (do let __ans ← KayoBody.request (.call_resolve_literals e __k_arg_1); match __ans with | .ret_resolve_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) | (KExpr.IntLit n) => (do let __k_ca_3 ← (pure t); let __k_ca_4 ← (pure n); pure (KExpr.FixedLit __k_ca_3 __k_ca_4)) | (KExpr.HexLit h) => (do let __k_ca_5 ← (pure t); let __k_ca_6 ← (KayoBody.lift (__kayo_fn_hex_integer h)); pure (KExpr.FixedLit __k_ca_5 __k_ca_6)) | (KExpr.Neg (KExpr.IntLit n)) => (do let __k_ca_8 ← (pure t); let __k_ca_9 ← (do let __k_ng_10 ← (pure n); KayoLift.kLift (KayoInt.kNeg __k_ng_10)); pure (KExpr.FixedLit __k_ca_8 __k_ca_9)) | (KExpr.Neg (KExpr.HexLit h)) => (do let __k_ca_11 ← (pure t); let __k_ca_12 ← (do let __k_ng_13 ← (KayoBody.lift (__kayo_fn_hex_integer h)); KayoLift.kLift (KayoInt.kNeg __k_ng_13)); pure (KExpr.FixedLit __k_ca_11 __k_ca_12)) | (KExpr.Add a b) => (do let __k_ca_15 ← ((do let __ans ← KayoBody.request (.call_fixed_literals a t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_18 ← ((do let __ans ← KayoBody.request (.call_fixed_literals b t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KExpr.Add __k_ca_15 __k_ca_18)) | (KExpr.Sub a b) => (do let __k_ca_21 ← ((do let __ans ← KayoBody.request (.call_fixed_literals a t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_24 ← ((do let __ans ← KayoBody.request (.call_fixed_literals b t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KExpr.Sub __k_ca_21 __k_ca_24)) | (KExpr.Mul a b) => (do let __k_ca_27 ← ((do let __ans ← KayoBody.request (.call_fixed_literals a t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_30 ← ((do let __ans ← KayoBody.request (.call_fixed_literals b t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KExpr.Mul __k_ca_27 __k_ca_30)) | (KExpr.Div a b) => (do let __k_ca_33 ← ((do let __ans ← KayoBody.request (.call_fixed_literals a t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_36 ← ((do let __ans ← KayoBody.request (.call_fixed_literals b t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KExpr.Div __k_ca_33 __k_ca_36)) | (KExpr.Rem a b) => (do let __k_ca_39 ← ((do let __ans ← KayoBody.request (.call_fixed_literals a t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_42 ← ((do let __ans ← KayoBody.request (.call_fixed_literals b t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KExpr.Rem __k_ca_39 __k_ca_42)) | (KExpr.BitAnd a b) => (do let __k_ca_45 ← ((do let __ans ← KayoBody.request (.call_fixed_literals a t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_48 ← ((do let __ans ← KayoBody.request (.call_fixed_literals b t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KExpr.BitAnd __k_ca_45 __k_ca_48)) | (KExpr.BitOr a b) => (do let __k_ca_51 ← ((do let __ans ← KayoBody.request (.call_fixed_literals a t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_54 ← ((do let __ans ← KayoBody.request (.call_fixed_literals b t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KExpr.BitOr __k_ca_51 __k_ca_54)) | (KExpr.BitXor a b) => (do let __k_ca_57 ← ((do let __ans ← KayoBody.request (.call_fixed_literals a t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_60 ← ((do let __ans ← KayoBody.request (.call_fixed_literals b t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KExpr.BitXor __k_ca_57 __k_ca_60)) | (KExpr.Shl a b) => (do let __k_ca_63 ← ((do let __ans ← KayoBody.request (.call_fixed_literals a t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_66 ← ((do let __ans ← KayoBody.request (.call_fixed_literals b t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KExpr.Shl __k_ca_63 __k_ca_66)) | (KExpr.Shr a b) => (do let __k_ca_69 ← ((do let __ans ← KayoBody.request (.call_fixed_literals a t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_72 ← ((do let __ans ← KayoBody.request (.call_fixed_literals b t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KExpr.Shr __k_ca_69 __k_ca_72)) | _ => (pure e))
def __kayo_body_resolve_literals (e : KExpr) (expected : (Option KType)) : KayoBody kayo_resolve_returnIn kayo_resolve_returnOut Empty KExpr :=
  (match expected with | Option.none => (pure e) | (Option.some t) => (match e with | (KExpr.Block b) => (do let __k_ca_0 ← ((do let __ans ← KayoBody.request (.call_resolve_return b t); match __ans with | .ret_resolve_return v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KExpr.Block __k_ca_0)) | (KExpr.If c yes no) => (do let __k_ca_3 ← (pure c); let __k_ca_4 ← ((do let __ans ← KayoBody.request (.call_resolve_return yes t); match __ans with | .ret_resolve_return v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_7 ← (match no with | (Option.some other) => (do let __k_s_8 ← ((do let __ans ← KayoBody.request (.call_resolve_literals other expected); match __ans with | .ret_resolve_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (Option.some __k_s_8)) | Option.none => (pure Option.none)); pure (KExpr.If __k_ca_3 __k_ca_4 __k_ca_7)) | _ => (do let __k_scrut_13 ← (do let __k_t1_11 ← (pure t); let __k_t2_12 ← (pure e); pure (__k_t1_11, __k_t2_12)); (match __k_scrut_13 with | ((KType.Generic "Map" (KTypeList.Cons kt (KTypeList.Single vt))), (KExpr.QualCall "Map" "insert" (KExprList.Cons m (KExprList.Cons k (KExprList.Single v))))) => (do let __k_ca_14 ← (pure "Map"); let __k_ca_15 ← (pure "insert"); let __k_ca_16 ← (do let __k_ca_17 ← ((do let __ans ← KayoBody.request (.call_resolve_literals m expected); match __ans with | .ret_resolve_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_20 ← (do let __k_ca_21 ← (do let __k_arg_23 ← (do let __k_s_24 ← (pure kt); pure (Option.some __k_s_24)); (do let __ans ← KayoBody.request (.call_resolve_literals k __k_arg_23); match __ans with | .ret_resolve_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_25 ← (do let __k_ca_26 ← (do let __k_arg_28 ← (do let __k_s_29 ← (pure vt); pure (Option.some __k_s_29)); (do let __ans ← KayoBody.request (.call_resolve_literals v __k_arg_28); match __ans with | .ret_resolve_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KExprList.Single __k_ca_26)); pure (KExprList.Cons __k_ca_21 __k_ca_25)); pure (KExprList.Cons __k_ca_17 __k_ca_20)); pure (KExpr.QualCall __k_ca_14 __k_ca_15 __k_ca_16)) | ((KType.Generic "Set" (KTypeList.Single et)), (KExpr.QualCall "Set" "insert" (KExprList.Cons s (KExprList.Single x)))) => (do let __k_ca_30 ← (pure "Set"); let __k_ca_31 ← (pure "insert"); let __k_ca_32 ← (do let __k_ca_33 ← ((do let __ans ← KayoBody.request (.call_resolve_literals s expected); match __ans with | .ret_resolve_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_36 ← (do let __k_ca_37 ← (do let __k_arg_39 ← (do let __k_s_40 ← (pure et); pure (Option.some __k_s_40)); (do let __ans ← KayoBody.request (.call_resolve_literals x __k_arg_39); match __ans with | .ret_resolve_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KExprList.Single __k_ca_37)); pure (KExprList.Cons __k_ca_33 __k_ca_36)); pure (KExpr.QualCall __k_ca_30 __k_ca_31 __k_ca_32)) | ((KType.Generic "List" (KTypeList.Single et)), (KExpr.List xs)) => (do let __k_ca_41 ← ((do let __ans ← KayoBody.request (.call_resolve_list_literals xs et); match __ans with | .ret_resolve_list_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KExpr.List __k_ca_41)) | _ => (match t with | (KType.U8 ) | (KType.U16 ) | (KType.U32 ) | (KType.U64 ) | (KType.I64 ) | (KType.U256 ) => ((do let __ans ← KayoBody.request (.call_fixed_literals e t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) | _ => (pure e))))))
def kayo_resolve_return_body : kayo_resolve_returnIn → KayoBody kayo_resolve_returnIn kayo_resolve_returnOut Empty kayo_resolve_returnOut
  | .call_resolve_return b ty => do let v ← __kayo_body_resolve_return b ty; pure (.ret_resolve_return v)
  | .call_resolve_list_literals xs t => do let v ← __kayo_body_resolve_list_literals xs t; pure (.ret_resolve_list_literals v)
  | .call_fixed_literals e t => do let v ← __kayo_body_fixed_literals e t; pure (.ret_fixed_literals v)
  | .call_resolve_literals e expected => do let v ← __kayo_body_resolve_literals e expected; pure (.ret_resolve_literals v)
def kayo_resolve_return_step (r : kayo_resolve_returnIn → Outcome kayo_resolve_returnOut) (s : kayo_resolve_returnIn) := (kayo_resolve_return_body s).run r
theorem kayo_resolve_return_fuel_mono : FuelMono (runFuel kayo_resolve_return_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_resolve_return_body)
def __kayo_fn_resolve_return_fuel (fuel : Nat) (b : KBlock) (ty : KType) : Outcome KBlock := do
  match ← runFuel kayo_resolve_return_step fuel (.call_resolve_return b ty) with
  | .ret_resolve_return v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_resolve_return (b : KBlock) (ty : KType) : Outcome KBlock := __kayo_fn_resolve_return_fuel defaultFuel b ty
def __kayo_fn_resolve_list_literals_fuel (fuel : Nat) (xs : KListElemList) (t : KType) : Outcome KListElemList := do
  match ← runFuel kayo_resolve_return_step fuel (.call_resolve_list_literals xs t) with
  | .ret_resolve_list_literals v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_resolve_list_literals (xs : KListElemList) (t : KType) : Outcome KListElemList := __kayo_fn_resolve_list_literals_fuel defaultFuel xs t
def __kayo_fn_fixed_literals_fuel (fuel : Nat) (e : KExpr) (t : KType) : Outcome KExpr := do
  match ← runFuel kayo_resolve_return_step fuel (.call_fixed_literals e t) with
  | .ret_fixed_literals v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_fixed_literals (e : KExpr) (t : KType) : Outcome KExpr := __kayo_fn_fixed_literals_fuel defaultFuel e t
def __kayo_fn_resolve_literals_fuel (fuel : Nat) (e : KExpr) (expected : (Option KType)) : Outcome KExpr := do
  match ← runFuel kayo_resolve_return_step fuel (.call_resolve_literals e expected) with
  | .ret_resolve_literals v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_resolve_literals (e : KExpr) (expected : (Option KType)) : Outcome KExpr := __kayo_fn_resolve_literals_fuel defaultFuel e expected
def __kayo_fn_value_hint (v : KVal) : WidthHint :=
  (match v with | (KVal.Int (KWidth.U8 ) _) => (WidthHint.Fixed (KType.U8 )) | (KVal.Int (KWidth.U16 ) _) => (WidthHint.Fixed (KType.U16 )) | (KVal.Int (KWidth.U32 ) _) => (WidthHint.Fixed (KType.U32 )) | (KVal.Int (KWidth.U64 ) _) => (WidthHint.Fixed (KType.U64 )) | (KVal.Int (KWidth.I64 ) _) => (WidthHint.Fixed (KType.I64 )) | (KVal.U256Val _) => (WidthHint.Fixed (KType.U256 )) | _ => (WidthHint.Unknown ))
def __kayo_fn_fixed_hint (t : KType) : WidthHint :=
  Id.run ((match t with | (KType.U8 ) | (KType.U16 ) | (KType.U32 ) | (KType.U64 ) | (KType.I64 ) | (KType.U256 ) => (do let __k_ca_0 ← (pure t); pure (WidthHint.Fixed __k_ca_0)) | _ => (pure WidthHint.Unknown)) : Id WidthHint)
inductive kayo_width_hintIn where
  | call_width_hint (e : KExpr) (scope : (KayoMap String WidthHint))
inductive kayo_width_hintOut where
  | ret_width_hint : WidthHint → kayo_width_hintOut
def __kayo_body_width_hint (e : KExpr) (scope : (KayoMap String WidthHint)) : KayoBody kayo_width_hintIn kayo_width_hintOut Empty WidthHint :=
  (match e with | (KExpr.Var x) => (do let __k_m_0 ← (pure scope); let __k_k_1 ← (pure x); let __k_d_2 ← (pure WidthHint.Unknown); pure (KayoMap.getOr __k_m_0 __k_k_1 __k_d_2)) | (KExpr.FixedLit t _) => (pure (__kayo_fn_fixed_hint t)) | (KExpr.Neg x) => ((do let __ans ← KayoBody.request (.call_width_hint x scope); match __ans with | .ret_width_hint v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) | (KExpr.Not x) => (do let __k_arg_6 ← ((do let __ans ← KayoBody.request (.call_width_hint x scope); match __ans with | .ret_width_hint v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (__kayo_fn_only_constraint __k_arg_6)) | (KExpr.Add a b) | (KExpr.Sub a b) | (KExpr.Mul a b) | (KExpr.Div a b) | (KExpr.Rem a b) | (KExpr.BitAnd a b) | (KExpr.BitOr a b) | (KExpr.BitXor a b) | (KExpr.Shl a b) | (KExpr.Shr a b) => (do let __k_arg_9 ← ((do let __ans ← KayoBody.request (.call_width_hint a scope); match __ans with | .ret_width_hint v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_arg_12 ← ((do let __ans ← KayoBody.request (.call_width_hint b scope); match __ans with | .ret_width_hint v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (__kayo_fn_join_hint __k_arg_9 __k_arg_12)) | (KExpr.Eq a b) | (KExpr.Ne a b) | (KExpr.Lt a b) | (KExpr.Le a b) | (KExpr.Gt a b) | (KExpr.Ge a b) | (KExpr.And a b) | (KExpr.Or a b) | (KExpr.Implies a b) => (do let __k_arg_15 ← (do let __k_arg_16 ← ((do let __ans ← KayoBody.request (.call_width_hint a scope); match __ans with | .ret_width_hint v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_arg_19 ← ((do let __ans ← KayoBody.request (.call_width_hint b scope); match __ans with | .ret_width_hint v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (__kayo_fn_join_hint __k_arg_16 __k_arg_19)); pure (__kayo_fn_only_constraint __k_arg_15)) | (KExpr.If (KCondExpr.Wrap c) yes no) => (do let __k_lv_24 ← (match no with | (Option.some x) => ((do let __ans ← KayoBody.request (.call_width_hint x scope); match __ans with | .ret_width_hint v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) | _ => (pure WidthHint.Unknown)); (let alt := __k_lv_24; (do let __k_arg_25 ← (do let __k_arg_26 ← ((do let __ans ← KayoBody.request (.call_width_hint c scope); match __ans with | .ret_width_hint v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (__kayo_fn_only_constraint __k_arg_26)); let __k_arg_29 ← (do let __k_arg_30 ← (do let __k_arg_31 ← (do let __k_ca_32 ← (pure yes); pure (KExpr.Block __k_ca_32)); (do let __ans ← KayoBody.request (.call_width_hint __k_arg_31 scope); match __ans with | .ret_width_hint v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (__kayo_fn_join_hint __k_arg_30 alt)); pure (__kayo_fn_join_hint __k_arg_25 __k_arg_29)))) | (KExpr.Block (KBlock.Tail x)) => ((do let __ans ← KayoBody.request (.call_width_hint x scope); match __ans with | .ret_width_hint v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) | (KExpr.Block (KBlock.StmtSeq (KStmt.Let p ty x) rest)) => (do let __k_arg_37 ← (do let __k_ca_38 ← (pure p); let __k_ca_39 ← (pure ty); let __k_ca_40 ← (pure x); let __k_ca_41 ← (do let __k_ca_42 ← (pure rest); pure (KExpr.Block __k_ca_42)); pure (KExpr.Let __k_ca_38 __k_ca_39 __k_ca_40 __k_ca_41)); (do let __ans ← KayoBody.request (.call_width_hint __k_arg_37 scope); match __ans with | .ret_width_hint v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) | (KExpr.Block (KBlock.ExprSeq x rest)) | (KExpr.Block (KBlock.StmtSeq (KStmt.Requires x) rest)) | (KExpr.Block (KBlock.StmtSeq (KStmt.Expr x) rest)) | (KExpr.Block (KBlock.StmtSeq (KStmt.Emit x) rest)) | (KExpr.Block (KBlock.StmtSeq (KStmt.Discard x) rest)) => (do let __k_arg_44 ← (do let __k_arg_45 ← ((do let __ans ← KayoBody.request (.call_width_hint x scope); match __ans with | .ret_width_hint v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (__kayo_fn_only_constraint __k_arg_45)); let __k_arg_48 ← (do let __k_arg_49 ← (do let __k_ca_50 ← (pure rest); pure (KExpr.Block __k_ca_50)); (do let __ans ← KayoBody.request (.call_width_hint __k_arg_49 scope); match __ans with | .ret_width_hint v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (__kayo_fn_join_hint __k_arg_44 __k_arg_48)) | (KExpr.Let p ty x body) => (do let __k_lv_54 ← ((do let __ans ← KayoBody.request (.call_width_hint x scope); match __ans with | .ret_width_hint v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); (let h := __k_lv_54; (do let __k_lv_58 ← (match ty with | (Option.some t) => (do let __k_arg_56 ← (pure (__kayo_fn_fixed_hint t)); pure (__kayo_fn_join_hint h __k_arg_56)) | _ => (pure h)); (let bound := __k_lv_58; (do let __k_lv_62 ← (match p with | (KPat.Var n) => (do let __k_m_59 ← (pure scope); let __k_k_60 ← (pure n); let __k_v_61 ← (pure bound); pure (KayoMap.insert __k_m_59 __k_k_60 __k_v_61)) | _ => (pure scope)); (let inner := __k_lv_62; (do let __k_arg_63 ← (pure (__kayo_fn_only_constraint bound)); let __k_arg_65 ← ((do let __ans ← KayoBody.request (.call_width_hint body inner); match __ans with | .ret_width_hint v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (__kayo_fn_join_hint __k_arg_63 __k_arg_65)))))))) | _ => (pure WidthHint.Unknown))
def kayo_width_hint_body : kayo_width_hintIn → KayoBody kayo_width_hintIn kayo_width_hintOut Empty kayo_width_hintOut
  | .call_width_hint e scope => do let v ← __kayo_body_width_hint e scope; pure (.ret_width_hint v)
def kayo_width_hint_step (r : kayo_width_hintIn → Outcome kayo_width_hintOut) (s : kayo_width_hintIn) := (kayo_width_hint_body s).run r
theorem kayo_width_hint_fuel_mono : FuelMono (runFuel kayo_width_hint_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_width_hint_body)
def __kayo_fn_width_hint_fuel (fuel : Nat) (e : KExpr) (scope : (KayoMap String WidthHint)) : Outcome WidthHint := do
  match ← runFuel kayo_width_hint_step fuel (.call_width_hint e scope) with
  | .ret_width_hint v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_width_hint (e : KExpr) (scope : (KayoMap String WidthHint)) : Outcome WidthHint := __kayo_fn_width_hint_fuel defaultFuel e scope
def __kayo_fn_resolve_binding (p : KPat) (ty : (Option KType)) (value : KExpr) (body : KExpr) (env : (KayoMap String KVal)) : Outcome KExpr :=
  ((do let __k_scrut_2 ← (do let __k_t1_0 ← (pure p); let __k_t2_1 ← (pure ty); pure (__k_t1_0, __k_t2_1)); (match __k_scrut_2 with | ((KPat.Var n), Option.none) => (do let __k_lv_12 ← (do let __k_fl_3 ← (do let __k_m_5 ← (pure env); pure __k_m_5.entries); let __k_fi_4 ← (pure (KayoMap.empty : KayoMap String WidthHint)); __k_fl_3.foldlM (fun acc pair => (do let __k_m_6 ← (pure acc); let __k_k_7 ← (do let __k_fb_9 ← (pure pair); pure (__k_fb_9).fst); let __k_v_8 ← (do let __k_arg_10 ← (do let __k_fb_11 ← (pure pair); pure (__k_fb_11).snd); pure (__kayo_fn_value_hint __k_arg_10)); pure (KayoMap.insert __k_m_6 __k_k_7 __k_v_8))) __k_fi_4); (let scope := __k_lv_12; (do let __k_lv_19 ← (do let __k_arg_13 ← (do let __k_arg_15 ← (do let __k_m_16 ← (pure scope); let __k_k_17 ← (pure n); let __k_v_18 ← (pure WidthHint.Binding); pure (KayoMap.insert __k_m_16 __k_k_17 __k_v_18)); KayoBody.lift (__kayo_fn_width_hint body __k_arg_15)); pure (__kayo_fn_only_constraint __k_arg_13)); (let constraint := __k_lv_19; (do let __k_lv_26 ← (do let __k_scrut_24 ← (do let __k_arg_21 ← (KayoBody.lift (__kayo_fn_width_hint value scope)); pure (__kayo_fn_join_hint constraint __k_arg_21)); (match __k_scrut_24 with | (WidthHint.Required t) | (WidthHint.Fixed t) => (do let __k_s_25 ← (pure t); pure (Option.some __k_s_25)) | _ => (pure Option.none))); (let expected := __k_lv_26; (KayoBody.lift (__kayo_fn_resolve_literals value expected)))))))) | _ => (KayoBody.lift (__kayo_fn_resolve_literals value ty)))) : KayoBody Unit Unit Empty KExpr).run (fun _ => .timeout)
def __kayo_fn_param_list_vec (xs : KParamList) : (List KParam) :=
  (match xs with | (KParamList.Nil ) => [] | (KParamList.Single x) => [x] | (KParamList.Cons x rest) => (x :: (__kayo_fn_param_list_vec rest)))
termination_by structural xs
def __kayo_fn_expr_list_vec (xs : KExprList) : (List KExpr) :=
  (match xs with | (KExprList.Nil ) => [] | (KExprList.Single x) => [x] | (KExprList.Cons x rest) => (x :: (__kayo_fn_expr_list_vec rest)))
termination_by structural xs
def __kayo_fn_field_decl_list_vec (xs : KFieldDeclList) : (List KFieldDecl) :=
  (match xs with | (KFieldDeclList.Nil ) => [] | (KFieldDeclList.Single x) => [x] | (KFieldDeclList.Cons x rest) => (x :: (__kayo_fn_field_decl_list_vec rest)))
termination_by structural xs
def __kayo_fn_field_init_list_vec (xs : KFieldInitList) : (List KFieldInit) :=
  (match xs with | (KFieldInitList.Nil ) => [] | (KFieldInitList.Single x) => [x] | (KFieldInitList.Cons x rest) => (x :: (__kayo_fn_field_init_list_vec rest)))
termination_by structural xs
def __kayo_fn_match_arm_list_vec (xs : KMatchArmList) : (List KMatchArm) :=
  (match xs with | (KMatchArmList.Nil ) => [] | (KMatchArmList.Single x) => [x] | (KMatchArmList.Cons x rest) => (x :: (__kayo_fn_match_arm_list_vec rest)))
termination_by structural xs
def __kayo_fn_handle_arm_list_vec (xs : KHandleArmList) : (List KHandleArm) :=
  (match xs with | (KHandleArmList.Nil ) => [] | (KHandleArmList.Single x) => [x] | (KHandleArmList.Cons x rest) => (x :: (__kayo_fn_handle_arm_list_vec rest)))
termination_by structural xs
def __kayo_fn_list_elem_list_vec (xs : KListElemList) : (List KListElem) :=
  (match xs with | (KListElemList.Nil ) => [] | (KListElemList.Single x) => [x] | (KListElemList.Cons x rest) => (x :: (__kayo_fn_list_elem_list_vec rest)))
termination_by structural xs
def __kayo_fn_mapping_arm_list_vec (xs : KMappingArmList) : (List KMappingArm) :=
  (match xs with | (KMappingArmList.Nil ) => [] | (KMappingArmList.Single x) => [x] | (KMappingArmList.Cons x rest) => (x :: (__kayo_fn_mapping_arm_list_vec rest)))
termination_by structural xs
def __kayo_fn_tape_diff_list_vec (xs : KTapeDiffList) : (List KTapeDiff) :=
  (match xs with | (KTapeDiffList.Nil ) => [] | (KTapeDiffList.Single x) => [x] | (KTapeDiffList.Cons x rest) => (x :: (__kayo_fn_tape_diff_list_vec rest)))
termination_by structural xs
def __kayo_fn_tape_or_init_list_vec (xs : KTapeOrInitList) : (List KTapeOrInit) :=
  (match xs with | (KTapeOrInitList.Nil ) => [] | (KTapeOrInitList.Single x) => [x] | (KTapeOrInitList.Cons x rest) => (x :: (__kayo_fn_tape_or_init_list_vec rest)))
termination_by structural xs
inductive kayo_list_elem_to_patIn where
  | call_list_elem_to_pat (el : KListElem)
  | call_list_elems_to_pat_list (xs : KListElemList)
  | call_inits_to_field_pat_list (xs : KFieldInitList)
  | call_exprs_to_pat_list (xs : KExprList)
  | call_expr_to_pat (e : KExpr)
inductive kayo_list_elem_to_patOut where
  | ret_list_elem_to_pat : KListPatElem → kayo_list_elem_to_patOut
  | ret_list_elems_to_pat_list : KListPatElemList → kayo_list_elem_to_patOut
  | ret_inits_to_field_pat_list : KFieldPatList → kayo_list_elem_to_patOut
  | ret_exprs_to_pat_list : KPatList → kayo_list_elem_to_patOut
  | ret_expr_to_pat : KPat → kayo_list_elem_to_patOut
def __kayo_body_list_elem_to_pat (el : KListElem) : KayoBody kayo_list_elem_to_patIn kayo_list_elem_to_patOut Empty KListPatElem :=
  (match el with | (KListElem.Expr e) => (do let __k_ca_0 ← ((do let __ans ← KayoBody.request (.call_expr_to_pat e); match __ans with | .ret_expr_to_pat v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KListPatElem.Elem __k_ca_0)) | (KListElem.Spread r) => (do let __k_ca_2 ← (pure r); pure (KListPatElem.RestBind __k_ca_2)))
def __kayo_body_list_elems_to_pat_list (xs : KListElemList) : KayoBody kayo_list_elem_to_patIn kayo_list_elem_to_patOut Empty KListPatElemList :=
  (match xs with | (KListElemList.Nil ) => (pure KListPatElemList.Nil) | (KListElemList.Single el) => (do let __k_ca_0 ← ((do let __ans ← KayoBody.request (.call_list_elem_to_pat el); match __ans with | .ret_list_elem_to_pat v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KListPatElemList.Single __k_ca_0)) | (KListElemList.Cons el rest) => (do let __k_ca_2 ← ((do let __ans ← KayoBody.request (.call_list_elem_to_pat el); match __ans with | .ret_list_elem_to_pat v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_4 ← ((do let __ans ← KayoBody.request (.call_list_elems_to_pat_list rest); match __ans with | .ret_list_elems_to_pat_list v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KListPatElemList.Cons __k_ca_2 __k_ca_4)))
def __kayo_body_inits_to_field_pat_list (xs : KFieldInitList) : KayoBody kayo_list_elem_to_patIn kayo_list_elem_to_patOut Empty KFieldPatList :=
  (match xs with | (KFieldInitList.Nil ) => (pure KFieldPatList.Nil) | (KFieldInitList.Single fi) => (match fi with | (KFieldInit.Shorthand n) => (do let __k_ca_0 ← (do let __k_ca_1 ← (pure n); pure (KFieldPat.Shorthand __k_ca_1)); pure (KFieldPatList.Single __k_ca_0)) | (KFieldInit.Init n e) => (do let __k_ca_2 ← (do let __k_ca_3 ← (pure n); let __k_ca_4 ← ((do let __ans ← KayoBody.request (.call_expr_to_pat e); match __ans with | .ret_expr_to_pat v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KFieldPat.Field __k_ca_3 __k_ca_4)); pure (KFieldPatList.Single __k_ca_2)) | (KFieldInit.Spread _) => (pure KFieldPatList.Rest)) | (KFieldInitList.Cons fi rest) => (match fi with | (KFieldInit.Shorthand n) => (do let __k_ca_6 ← (do let __k_ca_7 ← (pure n); pure (KFieldPat.Shorthand __k_ca_7)); let __k_ca_8 ← ((do let __ans ← KayoBody.request (.call_inits_to_field_pat_list rest); match __ans with | .ret_inits_to_field_pat_list v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KFieldPatList.Cons __k_ca_6 __k_ca_8)) | (KFieldInit.Init n e) => (do let __k_ca_10 ← (do let __k_ca_11 ← (pure n); let __k_ca_12 ← ((do let __ans ← KayoBody.request (.call_expr_to_pat e); match __ans with | .ret_expr_to_pat v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KFieldPat.Field __k_ca_11 __k_ca_12)); let __k_ca_14 ← ((do let __ans ← KayoBody.request (.call_inits_to_field_pat_list rest); match __ans with | .ret_inits_to_field_pat_list v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KFieldPatList.Cons __k_ca_10 __k_ca_14)) | (KFieldInit.Spread _) => (pure KFieldPatList.Rest)))
def __kayo_body_exprs_to_pat_list (xs : KExprList) : KayoBody kayo_list_elem_to_patIn kayo_list_elem_to_patOut Empty KPatList :=
  (match xs with | (KExprList.Nil ) => (pure KPatList.Nil) | (KExprList.Single e) => (do let __k_ca_0 ← ((do let __ans ← KayoBody.request (.call_expr_to_pat e); match __ans with | .ret_expr_to_pat v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KPatList.Single __k_ca_0)) | (KExprList.Cons e rest) => (do let __k_ca_2 ← ((do let __ans ← KayoBody.request (.call_expr_to_pat e); match __ans with | .ret_expr_to_pat v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_4 ← ((do let __ans ← KayoBody.request (.call_exprs_to_pat_list rest); match __ans with | .ret_exprs_to_pat_list v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KPatList.Cons __k_ca_2 __k_ca_4)))
def __kayo_body_expr_to_pat (e : KExpr) : KayoBody kayo_list_elem_to_patIn kayo_list_elem_to_patOut Empty KPat :=
  (match e with | (KExpr.Var x) => (do let __k_ca_0 ← (pure x); pure (KPat.Var __k_ca_0)) | (KExpr.IntLit n) => (do let __k_ca_1 ← (pure n); pure (KPat.IntLit __k_ca_1)) | (KExpr.HexLit s) => (do let __k_ca_2 ← (pure s); pure (KPat.HexLit __k_ca_2)) | (KExpr.BoolTrue ) => (pure KPat.BoolTrue) | (KExpr.BoolFalse ) => (pure KPat.BoolFalse) | (KExpr.StrLit s) => (do let __k_ca_3 ← (pure s); pure (KPat.StrLit __k_ca_3)) | (KExpr.Unit ) => (pure KPat.Unit) | (KExpr.QualPath en vn) => (do let __k_ca_4 ← (pure en); let __k_ca_5 ← (pure vn); pure (KPat.CtorUnit __k_ca_4 __k_ca_5)) | (KExpr.QualCall en vn args) => (do let __k_ca_6 ← (pure en); let __k_ca_7 ← (pure vn); let __k_ca_8 ← ((do let __ans ← KayoBody.request (.call_exprs_to_pat_list args); match __ans with | .ret_exprs_to_pat_list v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KPat.CtorTuple __k_ca_6 __k_ca_7 __k_ca_8)) | (KExpr.QualStruct en vn fs) => (do let __k_ca_10 ← (pure en); let __k_ca_11 ← (pure vn); let __k_ca_12 ← ((do let __ans ← KayoBody.request (.call_inits_to_field_pat_list fs); match __ans with | .ret_inits_to_field_pat_list v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KPat.CtorStruct __k_ca_10 __k_ca_11 __k_ca_12)) | (KExpr.Tuple a rest) => (do let __k_ca_14 ← ((do let __ans ← KayoBody.request (.call_expr_to_pat a); match __ans with | .ret_expr_to_pat v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_16 ← ((do let __ans ← KayoBody.request (.call_exprs_to_pat_list rest); match __ans with | .ret_exprs_to_pat_list v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KPat.Tuple __k_ca_14 __k_ca_16)) | (KExpr.List es) => (do let __k_ca_18 ← ((do let __ans ← KayoBody.request (.call_list_elems_to_pat_list es); match __ans with | .ret_list_elems_to_pat_list v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KPat.List __k_ca_18)) | _ => (pure KPat.Wild))
def kayo_list_elem_to_pat_body : kayo_list_elem_to_patIn → KayoBody kayo_list_elem_to_patIn kayo_list_elem_to_patOut Empty kayo_list_elem_to_patOut
  | .call_list_elem_to_pat el => do let v ← __kayo_body_list_elem_to_pat el; pure (.ret_list_elem_to_pat v)
  | .call_list_elems_to_pat_list xs => do let v ← __kayo_body_list_elems_to_pat_list xs; pure (.ret_list_elems_to_pat_list v)
  | .call_inits_to_field_pat_list xs => do let v ← __kayo_body_inits_to_field_pat_list xs; pure (.ret_inits_to_field_pat_list v)
  | .call_exprs_to_pat_list xs => do let v ← __kayo_body_exprs_to_pat_list xs; pure (.ret_exprs_to_pat_list v)
  | .call_expr_to_pat e => do let v ← __kayo_body_expr_to_pat e; pure (.ret_expr_to_pat v)
def kayo_list_elem_to_pat_step (r : kayo_list_elem_to_patIn → Outcome kayo_list_elem_to_patOut) (s : kayo_list_elem_to_patIn) := (kayo_list_elem_to_pat_body s).run r
theorem kayo_list_elem_to_pat_fuel_mono : FuelMono (runFuel kayo_list_elem_to_pat_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_list_elem_to_pat_body)
def __kayo_fn_list_elem_to_pat_fuel (fuel : Nat) (el : KListElem) : Outcome KListPatElem := do
  match ← runFuel kayo_list_elem_to_pat_step fuel (.call_list_elem_to_pat el) with
  | .ret_list_elem_to_pat v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_list_elem_to_pat (el : KListElem) : Outcome KListPatElem := __kayo_fn_list_elem_to_pat_fuel defaultFuel el
def __kayo_fn_list_elems_to_pat_list_fuel (fuel : Nat) (xs : KListElemList) : Outcome KListPatElemList := do
  match ← runFuel kayo_list_elem_to_pat_step fuel (.call_list_elems_to_pat_list xs) with
  | .ret_list_elems_to_pat_list v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_list_elems_to_pat_list (xs : KListElemList) : Outcome KListPatElemList := __kayo_fn_list_elems_to_pat_list_fuel defaultFuel xs
def __kayo_fn_inits_to_field_pat_list_fuel (fuel : Nat) (xs : KFieldInitList) : Outcome KFieldPatList := do
  match ← runFuel kayo_list_elem_to_pat_step fuel (.call_inits_to_field_pat_list xs) with
  | .ret_inits_to_field_pat_list v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_inits_to_field_pat_list (xs : KFieldInitList) : Outcome KFieldPatList := __kayo_fn_inits_to_field_pat_list_fuel defaultFuel xs
def __kayo_fn_exprs_to_pat_list_fuel (fuel : Nat) (xs : KExprList) : Outcome KPatList := do
  match ← runFuel kayo_list_elem_to_pat_step fuel (.call_exprs_to_pat_list xs) with
  | .ret_exprs_to_pat_list v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_exprs_to_pat_list (xs : KExprList) : Outcome KPatList := __kayo_fn_exprs_to_pat_list_fuel defaultFuel xs
def __kayo_fn_expr_to_pat_fuel (fuel : Nat) (e : KExpr) : Outcome KPat := do
  match ← runFuel kayo_list_elem_to_pat_step fuel (.call_expr_to_pat e) with
  | .ret_expr_to_pat v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_expr_to_pat (e : KExpr) : Outcome KPat := __kayo_fn_expr_to_pat_fuel defaultFuel e
def __kayo_fn_tape_or_inits_to_diffs (xs : (List KTapeOrInit)) : Outcome (List KTapeDiff) :=
  ((match xs with | [] => (pure ([] : List KTapeDiff)) | (h :: t) => (do let __k_lv_12 ← (match h with | (KTapeOrInit.ReadOrInit n e) => (do let __k_ca_0 ← (pure n); let __k_ca_1 ← (KayoBody.lift (__kayo_fn_expr_to_pat e)); pure (KTapeDiff.Read __k_ca_0 __k_ca_1)) | (KTapeOrInit.ReadWild n) => (do let __k_ca_3 ← (pure n); let __k_ca_4 ← (pure KPat.Wild); pure (KTapeDiff.Read __k_ca_3 __k_ca_4)) | (KTapeOrInit.WriteExpr n lhs rhs) => (do let __k_ca_5 ← (pure n); let __k_ca_6 ← (KayoBody.lift (__kayo_fn_expr_to_pat lhs)); let __k_ca_8 ← (pure rhs); pure (KTapeDiff.Write __k_ca_5 __k_ca_6 __k_ca_8)) | (KTapeOrInit.WriteWild n rhs) => (do let __k_ca_9 ← (pure n); let __k_ca_10 ← (pure KPat.Wild); let __k_ca_11 ← (pure rhs); pure (KTapeDiff.Write __k_ca_9 __k_ca_10 __k_ca_11))); (let d := __k_lv_12; (do let __k_a_13 ← (do let __k_el_15 ← (pure d); pure [__k_el_15]); let __k_b_14 ← (KayoBody.lift (__kayo_fn_tape_or_inits_to_diffs t)); pure (__k_a_13 ++ __k_b_14))))) : KayoBody Unit Unit Empty (List KTapeDiff)).run (fun _ => .timeout)
def __kayo_fn_rule_body_diffs (rb : KRuleBody) : Outcome (List KTapeDiff) :=
  ((match rb with | (KRuleBody.Plain ds) => (pure (__kayo_fn_tape_diff_list_vec ds)) | (KRuleBody.TransTuple _ _ _ ds) => (pure (__kayo_fn_tape_diff_list_vec ds)) | (KRuleBody.TransIf _ _ _ _ ds) => (pure (__kayo_fn_tape_diff_list_vec ds)) | (KRuleBody.TransMatch _ _ _ ds) => (pure (__kayo_fn_tape_diff_list_vec ds)) | (KRuleBody.TransBrace _ _ first tail) => (match tail with | (KRuleSecondBrace.None ) => (do let __k_arg_4 ← (pure (__kayo_fn_tape_or_init_list_vec first)); KayoBody.lift (__kayo_fn_tape_or_inits_to_diffs __k_arg_4)) | (KRuleSecondBrace.Diffs ds) => (pure (__kayo_fn_tape_diff_list_vec ds)))) : KayoBody Unit Unit Empty (List KTapeDiff)).run (fun _ => .timeout)
def __kayo_fn_tape_or_inits_to_field_inits (xs : (List KTapeOrInit)) : KayoRes (List KFieldInit) :=
  (match xs with | [] => (pure ([] : List KFieldInit)) | (h :: t) => (do let __k_lv_3 ← (match h with | (KTapeOrInit.ReadOrInit n e) => (do let __k_ca_0 ← (pure n); let __k_ca_1 ← (pure e); pure (KFieldInit.Init __k_ca_0 __k_ca_1)) | _ => (do let __k_ca_2 ← (pure "_"); pure (KFieldInit.Shorthand __k_ca_2))); (let fi := __k_lv_3; (do let __k_a_4 ← (do let __k_el_6 ← (pure fi); pure [__k_el_6]); let __k_b_5 ← (KayoLift.kLift (__kayo_fn_tape_or_inits_to_field_inits t)); pure (__k_a_4 ++ __k_b_5)))))
def __kayo_fn_vec_to_field_init_list (xs : (List KFieldInit)) : KayoRes KFieldInitList :=
  (match xs with | [] => (pure KFieldInitList.Nil) | [x] => (do let __k_ca_0 ← (pure x); pure (KFieldInitList.Single __k_ca_0)) | (x :: rest) => (do let __k_ca_1 ← (pure x); let __k_ca_2 ← (KayoLift.kLift (__kayo_fn_vec_to_field_init_list rest)); pure (KFieldInitList.Cons __k_ca_1 __k_ca_2)))
def __kayo_fn_rule_body_trans (rb : KRuleBody) : KayoRes (Option (KStatePat × KStateExpr)) :=
  (match rb with | (KRuleBody.Plain _) => (pure Option.none) | (KRuleBody.TransTuple «from» «to» args _) => (do let __k_s_0 ← (do let __k_t1_1 ← (pure «from»); let __k_t2_2 ← (do let __k_ca_3 ← (pure «to»); let __k_ca_4 ← (pure args); pure (KStateExpr.Tuple __k_ca_3 __k_ca_4)); pure (__k_t1_1, __k_t2_2)); pure (Option.some __k_s_0)) | (KRuleBody.TransIf «from» c t f _) => (do let __k_s_5 ← (do let __k_t1_6 ← (pure «from»); let __k_t2_7 ← (do let __k_ca_8 ← (pure c); let __k_ca_9 ← (pure t); let __k_ca_10 ← (pure f); pure (KStateExpr.If __k_ca_8 __k_ca_9 __k_ca_10)); pure (__k_t1_6, __k_t2_7)); pure (Option.some __k_s_5)) | (KRuleBody.TransMatch «from» scr arms _) => (do let __k_s_11 ← (do let __k_t1_12 ← (pure «from»); let __k_t2_13 ← (do let __k_ca_14 ← (pure scr); let __k_ca_15 ← (pure arms); pure (KStateExpr.Match __k_ca_14 __k_ca_15)); pure (__k_t1_12, __k_t2_13)); pure (Option.some __k_s_11)) | (KRuleBody.TransBrace «from» «to» first tail) => (match tail with | (KRuleSecondBrace.None ) => (do let __k_s_16 ← (do let __k_t1_17 ← (pure «from»); let __k_t2_18 ← (do let __k_ca_19 ← (pure «to»); pure (KStateExpr.Unit __k_ca_19)); pure (__k_t1_17, __k_t2_18)); pure (Option.some __k_s_16)) | (KRuleSecondBrace.Diffs _) => (do let __k_s_20 ← (do let __k_t1_21 ← (pure «from»); let __k_t2_22 ← (do let __k_ca_23 ← (pure «to»); let __k_ca_24 ← (do let __k_arg_25 ← (do let __k_arg_26 ← (pure (__kayo_fn_tape_or_init_list_vec first)); KayoLift.kLift (__kayo_fn_tape_or_inits_to_field_inits __k_arg_26)); KayoLift.kLift (__kayo_fn_vec_to_field_init_list __k_arg_25)); pure (KStateExpr.Struct __k_ca_23 __k_ca_24)); pure (__k_t1_21, __k_t2_22)); pure (Option.some __k_s_20))))
def __kayo_fn_tape_decl_list_vec (xs : KTapeDeclList) : (List KTapeDecl) :=
  (match xs with | (KTapeDeclList.Nil ) => [] | (KTapeDeclList.Single x) => [x] | (KTapeDeclList.Cons x rest) => (x :: (__kayo_fn_tape_decl_list_vec rest)))
termination_by structural xs
def __kayo_fn_variant_list_vec (xs : KVariantList) : (List KVariantDecl) :=
  (match xs with | (KVariantList.Nil ) => [] | (KVariantList.Single x) => [x] | (KVariantList.Cons x rest) => (x :: (__kayo_fn_variant_list_vec rest)))
termination_by structural xs
def __kayo_fn_qual_ctor_list_vec (xs : KQualCtorList) : (List KQualCtor) :=
  (match xs with | (KQualCtorList.Single x) => [x] | (KQualCtorList.Cons x rest) => (x :: (__kayo_fn_qual_ctor_list_vec rest)))
termination_by structural xs
def __kayo_fn_token_decl_list_vec (xs : KTokenDeclList) : (List KTokenDecl) :=
  (match xs with | (KTokenDeclList.Nil ) => [] | (KTokenDeclList.Single x) => [x] | (KTokenDeclList.Cons x rest) => (x :: (__kayo_fn_token_decl_list_vec rest)))
termination_by structural xs
def __kayo_fn_id_list_vec (xs : KIdList) : (List String) :=
  (match xs with | (KIdList.Nil ) => [] | (KIdList.Single x) => [x] | (KIdList.Cons x rest) => (x :: (__kayo_fn_id_list_vec rest)))
termination_by structural xs
def __kayo_fn_hook_bind_list_vec (xs : KHookBindList) : (List KHookBind) :=
  (match xs with | (KHookBindList.Nil ) => [] | (KHookBindList.Single x) => [x] | (KHookBindList.Cons x rest) => (x :: (__kayo_fn_hook_bind_list_vec rest)))
termination_by structural xs

end KayoSpec
run_cmd if (← IO.getEnv "KAYO_HEARTBEATS").isSome then IO.println s!"heartbeats {(← IO.getNumHeartbeats) / 1000}"
