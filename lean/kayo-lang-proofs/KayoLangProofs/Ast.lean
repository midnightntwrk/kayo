import Spec.EvalBase

open KayoSpec
namespace KayoLangProofs

def ids : List String → KIdList
  | [] => .Nil
  | x :: xs => if xs.isEmpty then .Single x else .Cons x (ids xs)

def types : List KType → KTypeList
  | [] => .Nil
  | x :: xs => if xs.isEmpty then .Single x else .Cons x (types xs)

theorem ids_roundtrip (xs : List String) : __kayo_fn_id_list_vec (ids xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons => exact congrArg (x :: ·) ih

theorem types_roundtrip (xs : List KType) : __kayo_fn_type_list_vec (types xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons => exact congrArg (x :: ·) ih

theorem vec_to_types (xs : List KType) : __kayo_fn_vec_to_type_list xs = .ok (types xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => rw [__kayo_fn_vec_to_type_list, ih] <;> first | rfl | simp

def idCount : KIdList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ rest => idCount rest + 1

def typeCount : KTypeList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ rest => typeCount rest + 1

theorem ids_length (xs : KIdList) : (__kayo_fn_id_list_vec xs).length = idCount xs := by
  cases xs with
  | Cons _ rest => exact congrArg Nat.succ (ids_length rest)
  | _ => rfl

theorem types_length (xs : KTypeList) : (__kayo_fn_type_list_vec xs).length = typeCount xs := by
  cases xs with
  | Cons _ rest => exact congrArg Nat.succ (types_length rest)
  | _ => rfl

theorem ids_injective (a b : KIdList) (ha : ids (__kayo_fn_id_list_vec a) = a)
    (hb : ids (__kayo_fn_id_list_vec b) = b)
    (h : __kayo_fn_id_list_vec a = __kayo_fn_id_list_vec b) : a = b := by
  rw [← ha, ← hb, h]

theorem types_injective (a b : KTypeList) (ha : types (__kayo_fn_type_list_vec a) = a)
    (hb : types (__kayo_fn_type_list_vec b) = b)
    (h : __kayo_fn_type_list_vec a = __kayo_fn_type_list_vec b) : a = b := by
  rw [← ha, ← hb, h]

end KayoLangProofs
