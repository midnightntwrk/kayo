module
public import KayoPrelude
meta import Lean.Elab.Command

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace KayoSpec
def defaultFuel : Nat := 4096

structure KayoBody (σ τ ε α : Type) where
  eval : (σ → Outcome τ) → Outcome (Except ε α)
  stable : ∀ f g, Refines f g → eval f ≠ .timeout → eval g = eval f

namespace KayoBody
variable {σ τ ε α β : Type}

def constVal (v : Outcome (Except ε α)) : KayoBody σ τ ε α :=
  ⟨fun _ => v, fun _ _ _ _ => rfl⟩

def bind (x : KayoBody σ τ ε α) (k : α → KayoBody σ τ ε β) : KayoBody σ τ ε β where
  eval f := match x.eval f with
    | .ok (.ok a) => (k a).eval f
    | .ok (.error e) => .ok (.error e)
    | .refused c => .refused c
    | .timeout => .timeout
  stable := by
    intro f g h ne
    have e := x.stable f g h (by intro ht; rw [ht] at ne; exact ne rfl)
    rw [e]
    cases hx : x.eval f with
    | ok v =>
      cases v with
      | ok a => rw [hx] at ne; exact (k a).stable f g h ne
      | error => rfl
    | _ => rfl

instance : Monad (KayoBody σ τ ε) where
  pure a := constVal (.ok (.ok a))
  bind := bind

instance : KayoLift (KayoBody σ τ ε) where
  kLift
    | .ok v => pure v
    | .refused c => constVal (.refused c)
  kRefuse c := constVal (.refused c)

def lift
    (v : Outcome α) : KayoBody σ τ ε α :=
  match v with
  | .ok a => pure a
  | .refused c => constVal (.refused c)
  | .timeout => constVal .timeout

def request (s : σ) : KayoBody σ τ ε τ where
  eval f := (lift (f s) : KayoBody σ τ ε τ).eval f
  stable := by
    intro f g h ne
    have he := h s (by intro ht; rw [ht] at ne; exact ne rfl)
    rw [he]
    cases f s <;> rfl

def opt : Option α → KayoBody σ τ Unit α
  | some v => pure v
  | none => constVal (.ok (.error ()))

def err : Except ε α → KayoBody σ τ ε α
  | .ok v => pure v
  | .error e => constVal (.ok (.error e))

def finish (x : KayoBody σ τ ε α) (prop : ε → α) : KayoBody σ τ Empty α where
  eval f := match x.eval f with
    | .ok (.ok a) => .ok (.ok a)
    | .ok (.error e) => .ok (.ok (prop e))
    | .refused c => .refused c
    | .timeout => .timeout
  stable := by
    intro f g h ne
    rw [x.stable f g h (by intro ht; rw [ht] at ne; exact ne rfl)]

def run (x : KayoBody σ τ Empty α) (f : σ → Outcome τ) : Outcome α :=
  match x.eval f with
  | .ok (.ok a) => .ok a
  | .ok (.error e) => nomatch e
  | .refused c => .refused c
  | .timeout => .timeout

theorem mono (body : σ → KayoBody σ τ Empty τ) (f g : σ → Outcome τ)
    (h : Refines f g) : Refines (fun s => (body s).run f) (fun s => (body s).run g) := by
  intro s ne
  simp only [run] at *
  rw [(body s).stable f g h (by intro ht; rw [ht] at ne; exact ne rfl)]

end KayoBody
mutual
inductive KType where
  | Unit : KType
  | Bool : KType
  | U8 : KType
  | U16 : KType
  | U32 : KType
  | U64 : KType
  | I64 : KType
  | U256 : KType
  | Int : KType
  | Str : KType
  | Bytes : KType
  | Named : String → KType
  | LiteralRange : Int → Int → KType
  | Generic : String → KTypeList → KType
  | Tuple : KType → KTypeList → KType
inductive KTypeList where
  | Nil : KTypeList
  | Single : KType → KTypeList
  | Cons : KType → KTypeList → KTypeList
end
mutual
def __kayo_canon_KType (x : KType) : String :=
  match x with
  | .Unit => "ctor(KType::Unit" ++ String.intercalate ", " [] ++ ")"
  | .Bool => "ctor(KType::Bool" ++ String.intercalate ", " [] ++ ")"
  | .U8 => "ctor(KType::U8" ++ String.intercalate ", " [] ++ ")"
  | .U16 => "ctor(KType::U16" ++ String.intercalate ", " [] ++ ")"
  | .U32 => "ctor(KType::U32" ++ String.intercalate ", " [] ++ ")"
  | .U64 => "ctor(KType::U64" ++ String.intercalate ", " [] ++ ")"
  | .I64 => "ctor(KType::I64" ++ String.intercalate ", " [] ++ ")"
  | .U256 => "ctor(KType::U256" ++ String.intercalate ", " [] ++ ")"
  | .Int => "ctor(KType::Int" ++ String.intercalate ", " [] ++ ")"
  | .Str => "ctor(KType::Str" ++ String.intercalate ", " [] ++ ")"
  | .Bytes => "ctor(KType::Bytes" ++ String.intercalate ", " [] ++ ")"
  | .Named a0 => "ctor(KType::Named(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .LiteralRange a0 a1 => "ctor(KType::LiteralRange(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Generic a0 a1 => "ctor(KType::Generic(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KTypeList a1)] ++ "))"
  | .Tuple a0 a1 => "ctor(KType::Tuple(" ++ String.intercalate ", " [(__kayo_canon_KType a0), (__kayo_canon_KTypeList a1)] ++ "))"
termination_by structural x
def __kayo_canon_KTypeList (x : KTypeList) : String :=
  match x with
  | .Nil => "ctor(KTypeList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KTypeList::Single(" ++ String.intercalate ", " [(__kayo_canon_KType a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KTypeList::Cons(" ++ String.intercalate ", " [(__kayo_canon_KType a0), (__kayo_canon_KTypeList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KType := ⟨__kayo_canon_KType⟩
instance : Repr KType where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KTypeList := ⟨__kayo_canon_KTypeList⟩
instance : Repr KTypeList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KType (x y : KType) : Bool :=
  match x, y with
  | .Unit, .Unit => true
  | .Bool, .Bool => true
  | .U8, .U8 => true
  | .U16, .U16 => true
  | .U32, .U32 => true
  | .U64, .U64 => true
  | .I64, .I64 => true
  | .U256, .U256 => true
  | .Int, .Int => true
  | .Str, .Str => true
  | .Bytes, .Bytes => true
  | .Named a0, .Named b0 => (a0 == b0)
  | .LiteralRange a0 a1, .LiteralRange b0 b1 => (a0 == b0) && (a1 == b1)
  | .Generic a0 a1, .Generic b0 b1 => (a0 == b0) && (__kayo_eq_KTypeList a1 b1)
  | .Tuple a0 a1, .Tuple b0 b1 => (__kayo_eq_KType a0 b0) && (__kayo_eq_KTypeList a1 b1)
  | _, _ => false
termination_by structural x
def __kayo_eq_KTypeList (x y : KTypeList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (__kayo_eq_KType a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (__kayo_eq_KType a0 b0) && (__kayo_eq_KTypeList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KType := ⟨__kayo_eq_KType⟩
instance : BEq KTypeList := ⟨__kayo_eq_KTypeList⟩
structure CheckedRule where
  has_params : Bool
  from_state : (Option String)
  to_states : (List String)
  is_guarded : Bool
  ret_ty : (Option KType)
  param_tys : (List KType)
def __kayo_canon_CheckedRule (x : CheckedRule) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 => "struct(CheckedRule{" ++ String.intercalate ", " [("from_state: " ++ (KayoCanon.kCanon a1)), ("has_params: " ++ (KayoCanon.kCanon a0)), ("is_guarded: " ++ (KayoCanon.kCanon a3)), ("param_tys: " ++ (KayoCanon.kCanon a5)), ("ret_ty: " ++ (KayoCanon.kCanon a4)), ("to_states: " ++ (KayoCanon.kCanon a2))] ++ "})"
instance : KayoCanon CheckedRule := ⟨__kayo_canon_CheckedRule⟩
instance : Repr CheckedRule where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_CheckedRule (x y : CheckedRule) : Bool :=
  match x, y with
  | .mk a0 a1 a2 a3 a4 a5, .mk b0 b1 b2 b3 b4 b5 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3) && (a4 == b4) && (a5 == b5)
instance : BEq CheckedRule := ⟨__kayo_eq_CheckedRule⟩
inductive KEffectBind where
  | Bind : String → String → KEffectBind
def __kayo_canon_KEffectBind (x : KEffectBind) : String :=
  match x with
  | .Bind a0 a1 => "ctor(KEffectBind::Bind(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KEffectBind := ⟨__kayo_canon_KEffectBind⟩
instance : Repr KEffectBind where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KEffectBind (x y : KEffectBind) : Bool :=
  match x, y with
  | .Bind a0 a1, .Bind b0 b1 => (a0 == b0) && (a1 == b1)
instance : BEq KEffectBind := ⟨__kayo_eq_KEffectBind⟩
inductive KEffectBindList where
  | Nil : KEffectBindList
  | One : String → String → KEffectBindList
  | Single : KEffectBind → KEffectBindList
  | Cons : KEffectBind → KEffectBindList → KEffectBindList
mutual
def __kayo_canon_KEffectBindList (x : KEffectBindList) : String :=
  match x with
  | .Nil => "ctor(KEffectBindList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .One a0 a1 => "ctor(KEffectBindList::One(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Single a0 => "ctor(KEffectBindList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KEffectBindList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KEffectBindList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KEffectBindList := ⟨__kayo_canon_KEffectBindList⟩
instance : Repr KEffectBindList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KEffectBindList (x y : KEffectBindList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .One a0 a1, .One b0 b1 => (a0 == b0) && (a1 == b1)
  | .Single a0, .Single b0 => (a0 == b0)
  | .Cons a0 a1, .Cons b0 b1 => (a0 == b0) && (__kayo_eq_KEffectBindList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KEffectBindList := ⟨__kayo_eq_KEffectBindList⟩
inductive KBitField where
  | Lit : Int → Int → KBitField
  | HexLit : String → Int → KBitField
  | Var : String → Int → KBitField
def __kayo_canon_KBitField (x : KBitField) : String :=
  match x with
  | .Lit a0 a1 => "ctor(KBitField::Lit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .HexLit a0 a1 => "ctor(KBitField::HexLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Var a0 a1 => "ctor(KBitField::Var(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KBitField := ⟨__kayo_canon_KBitField⟩
instance : Repr KBitField where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KBitField (x y : KBitField) : Bool :=
  match x, y with
  | .Lit a0 a1, .Lit b0 b1 => (a0 == b0) && (a1 == b1)
  | .HexLit a0 a1, .HexLit b0 b1 => (a0 == b0) && (a1 == b1)
  | .Var a0 a1, .Var b0 b1 => (a0 == b0) && (a1 == b1)
  | _, _ => false
instance : BEq KBitField := ⟨__kayo_eq_KBitField⟩
inductive KBitFieldList where
  | Nil : KBitFieldList
  | Single : KBitField → KBitFieldList
  | Cons : KBitField → KBitFieldList → KBitFieldList
mutual
def __kayo_canon_KBitFieldList (x : KBitFieldList) : String :=
  match x with
  | .Nil => "ctor(KBitFieldList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KBitFieldList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KBitFieldList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KBitFieldList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KBitFieldList := ⟨__kayo_canon_KBitFieldList⟩
instance : Repr KBitFieldList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KBitFieldList (x y : KBitFieldList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (a0 == b0)
  | .Cons a0 a1, .Cons b0 b1 => (a0 == b0) && (__kayo_eq_KBitFieldList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KBitFieldList := ⟨__kayo_eq_KBitFieldList⟩
mutual
inductive KFieldPat where
  | Shorthand : String → KFieldPat
  | Field : String → KPat → KFieldPat
inductive KFieldPatList where
  | Nil : KFieldPatList
  | Rest : KFieldPatList
  | Single : KFieldPat → KFieldPatList
  | Cons : KFieldPat → KFieldPatList → KFieldPatList
inductive KListPatElem where
  | Elem : KPat → KListPatElem
  | RestWild : KListPatElem
  | RestBind : String → KListPatElem
inductive KListPatElemList where
  | Nil : KListPatElemList
  | Single : KListPatElem → KListPatElemList
  | Cons : KListPatElem → KListPatElemList → KListPatElemList
inductive KPat where
  | Wild : KPat
  | Var : String → KPat
  | IntLit : Int → KPat
  | DecLit : Int → KPat
  | HexLit : String → KPat
  | BoolTrue : KPat
  | BoolFalse : KPat
  | StrLit : String → KPat
  | Unit : KPat
  | Tuple : KPat → KPatList → KPat
  | List : KListPatElemList → KPat
  | CtorTuple : String → String → KPatList → KPat
  | CtorStruct : String → String → KFieldPatList → KPat
  | CtorUnit : String → String → KPat
  | Struct : String → KFieldPatList → KPat
  | AnonStruct : KFieldPatList → KPat
  | Bits : KBitFieldList → KPat
  | At : String → KPat → KPat
  | Or : KPat → KPat → KPat
inductive KPatList where
  | Nil : KPatList
  | Single : KPat → KPatList
  | Cons : KPat → KPatList → KPatList
end
mutual
def __kayo_canon_KFieldPat (x : KFieldPat) : String :=
  match x with
  | .Shorthand a0 => "ctor(KFieldPat::Shorthand(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Field a0 a1 => "ctor(KFieldPat::Field(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KPat a1)] ++ "))"
termination_by structural x
def __kayo_canon_KFieldPatList (x : KFieldPatList) : String :=
  match x with
  | .Nil => "ctor(KFieldPatList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Rest => "ctor(KFieldPatList::Rest" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KFieldPatList::Single(" ++ String.intercalate ", " [(__kayo_canon_KFieldPat a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KFieldPatList::Cons(" ++ String.intercalate ", " [(__kayo_canon_KFieldPat a0), (__kayo_canon_KFieldPatList a1)] ++ "))"
termination_by structural x
def __kayo_canon_KListPatElem (x : KListPatElem) : String :=
  match x with
  | .Elem a0 => "ctor(KListPatElem::Elem(" ++ String.intercalate ", " [(__kayo_canon_KPat a0)] ++ "))"
  | .RestWild => "ctor(KListPatElem::RestWild" ++ String.intercalate ", " [] ++ ")"
  | .RestBind a0 => "ctor(KListPatElem::RestBind(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
termination_by structural x
def __kayo_canon_KListPatElemList (x : KListPatElemList) : String :=
  match x with
  | .Nil => "ctor(KListPatElemList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KListPatElemList::Single(" ++ String.intercalate ", " [(__kayo_canon_KListPatElem a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KListPatElemList::Cons(" ++ String.intercalate ", " [(__kayo_canon_KListPatElem a0), (__kayo_canon_KListPatElemList a1)] ++ "))"
termination_by structural x
def __kayo_canon_KPat (x : KPat) : String :=
  match x with
  | .Wild => "ctor(KPat::Wild" ++ String.intercalate ", " [] ++ ")"
  | .Var a0 => "ctor(KPat::Var(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntLit a0 => "ctor(KPat::IntLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .DecLit a0 => "ctor(KPat::DecLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .HexLit a0 => "ctor(KPat::HexLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .BoolTrue => "ctor(KPat::BoolTrue" ++ String.intercalate ", " [] ++ ")"
  | .BoolFalse => "ctor(KPat::BoolFalse" ++ String.intercalate ", " [] ++ ")"
  | .StrLit a0 => "ctor(KPat::StrLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Unit => "ctor(KPat::Unit" ++ String.intercalate ", " [] ++ ")"
  | .Tuple a0 a1 => "ctor(KPat::Tuple(" ++ String.intercalate ", " [(__kayo_canon_KPat a0), (__kayo_canon_KPatList a1)] ++ "))"
  | .List a0 => "ctor(KPat::List(" ++ String.intercalate ", " [(__kayo_canon_KListPatElemList a0)] ++ "))"
  | .CtorTuple a0 a1 a2 => "ctor(KPat::CtorTuple(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KPatList a2)] ++ "))"
  | .CtorStruct a0 a1 a2 => "ctor(KPat::CtorStruct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KFieldPatList a2)] ++ "))"
  | .CtorUnit a0 a1 => "ctor(KPat::CtorUnit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Struct a0 a1 => "ctor(KPat::Struct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KFieldPatList a1)] ++ "))"
  | .AnonStruct a0 => "ctor(KPat::AnonStruct(" ++ String.intercalate ", " [(__kayo_canon_KFieldPatList a0)] ++ "))"
  | .Bits a0 => "ctor(KPat::Bits(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .At a0 a1 => "ctor(KPat::At(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KPat a1)] ++ "))"
  | .Or a0 a1 => "ctor(KPat::Or(" ++ String.intercalate ", " [(__kayo_canon_KPat a0), (__kayo_canon_KPat a1)] ++ "))"
termination_by structural x
def __kayo_canon_KPatList (x : KPatList) : String :=
  match x with
  | .Nil => "ctor(KPatList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KPatList::Single(" ++ String.intercalate ", " [(__kayo_canon_KPat a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KPatList::Cons(" ++ String.intercalate ", " [(__kayo_canon_KPat a0), (__kayo_canon_KPatList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KFieldPat := ⟨__kayo_canon_KFieldPat⟩
instance : Repr KFieldPat where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KFieldPatList := ⟨__kayo_canon_KFieldPatList⟩
instance : Repr KFieldPatList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KListPatElem := ⟨__kayo_canon_KListPatElem⟩
instance : Repr KListPatElem where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KListPatElemList := ⟨__kayo_canon_KListPatElemList⟩
instance : Repr KListPatElemList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KPat := ⟨__kayo_canon_KPat⟩
instance : Repr KPat where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KPatList := ⟨__kayo_canon_KPatList⟩
instance : Repr KPatList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KFieldPat (x y : KFieldPat) : Bool :=
  match x, y with
  | .Shorthand a0, .Shorthand b0 => (a0 == b0)
  | .Field a0 a1, .Field b0 b1 => (a0 == b0) && (__kayo_eq_KPat a1 b1)
  | _, _ => false
termination_by structural x
def __kayo_eq_KFieldPatList (x y : KFieldPatList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Rest, .Rest => true
  | .Single a0, .Single b0 => (__kayo_eq_KFieldPat a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (__kayo_eq_KFieldPat a0 b0) && (__kayo_eq_KFieldPatList a1 b1)
  | _, _ => false
termination_by structural x
def __kayo_eq_KListPatElem (x y : KListPatElem) : Bool :=
  match x, y with
  | .Elem a0, .Elem b0 => (__kayo_eq_KPat a0 b0)
  | .RestWild, .RestWild => true
  | .RestBind a0, .RestBind b0 => (a0 == b0)
  | _, _ => false
termination_by structural x
def __kayo_eq_KListPatElemList (x y : KListPatElemList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (__kayo_eq_KListPatElem a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (__kayo_eq_KListPatElem a0 b0) && (__kayo_eq_KListPatElemList a1 b1)
  | _, _ => false
termination_by structural x
def __kayo_eq_KPat (x y : KPat) : Bool :=
  match x, y with
  | .Wild, .Wild => true
  | .Var a0, .Var b0 => (a0 == b0)
  | .IntLit a0, .IntLit b0 => (a0 == b0)
  | .DecLit a0, .DecLit b0 => (a0 == b0)
  | .HexLit a0, .HexLit b0 => (a0 == b0)
  | .BoolTrue, .BoolTrue => true
  | .BoolFalse, .BoolFalse => true
  | .StrLit a0, .StrLit b0 => (a0 == b0)
  | .Unit, .Unit => true
  | .Tuple a0 a1, .Tuple b0 b1 => (__kayo_eq_KPat a0 b0) && (__kayo_eq_KPatList a1 b1)
  | .List a0, .List b0 => (__kayo_eq_KListPatElemList a0 b0)
  | .CtorTuple a0 a1 a2, .CtorTuple b0 b1 b2 => (a0 == b0) && (a1 == b1) && (__kayo_eq_KPatList a2 b2)
  | .CtorStruct a0 a1 a2, .CtorStruct b0 b1 b2 => (a0 == b0) && (a1 == b1) && (__kayo_eq_KFieldPatList a2 b2)
  | .CtorUnit a0 a1, .CtorUnit b0 b1 => (a0 == b0) && (a1 == b1)
  | .Struct a0 a1, .Struct b0 b1 => (a0 == b0) && (__kayo_eq_KFieldPatList a1 b1)
  | .AnonStruct a0, .AnonStruct b0 => (__kayo_eq_KFieldPatList a0 b0)
  | .Bits a0, .Bits b0 => (a0 == b0)
  | .At a0 a1, .At b0 b1 => (a0 == b0) && (__kayo_eq_KPat a1 b1)
  | .Or a0 a1, .Or b0 b1 => (__kayo_eq_KPat a0 b0) && (__kayo_eq_KPat a1 b1)
  | _, _ => false
termination_by structural x
def __kayo_eq_KPatList (x y : KPatList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (__kayo_eq_KPat a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (__kayo_eq_KPat a0 b0) && (__kayo_eq_KPatList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KFieldPat := ⟨__kayo_eq_KFieldPat⟩
instance : BEq KFieldPatList := ⟨__kayo_eq_KFieldPatList⟩
instance : BEq KListPatElem := ⟨__kayo_eq_KListPatElem⟩
instance : BEq KListPatElemList := ⟨__kayo_eq_KListPatElemList⟩
instance : BEq KPat := ⟨__kayo_eq_KPat⟩
instance : BEq KPatList := ⟨__kayo_eq_KPatList⟩
inductive KStatePat where
  | Unit : String → KStatePat
  | Tuple : String → KPatList → KStatePat
  | Struct : String → KFieldPatList → KStatePat
def __kayo_canon_KStatePat (x : KStatePat) : String :=
  match x with
  | .Unit a0 => "ctor(KStatePat::Unit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Tuple a0 a1 => "ctor(KStatePat::Tuple(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Struct a0 a1 => "ctor(KStatePat::Struct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KStatePat := ⟨__kayo_canon_KStatePat⟩
instance : Repr KStatePat where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KStatePat (x y : KStatePat) : Bool :=
  match x, y with
  | .Unit a0, .Unit b0 => (a0 == b0)
  | .Tuple a0 a1, .Tuple b0 b1 => (a0 == b0) && (a1 == b1)
  | .Struct a0 a1, .Struct b0 b1 => (a0 == b0) && (a1 == b1)
  | _, _ => false
instance : BEq KStatePat := ⟨__kayo_eq_KStatePat⟩
mutual
inductive KBlock where
  | Empty : KBlock
  | Tail : KExpr → KBlock
  | ExprSeq : KExpr → KBlock → KBlock
  | StmtSeq : KStmt → KBlock → KBlock
inductive KCondExpr where
  | Wrap : KExpr → KCondExpr
inductive KExpr where
  | Unit : KExpr
  | IntLit : Int → KExpr
  | FixedLit : KType → Int → KExpr
  | HexLit : String → KExpr
  | BoolTrue : KExpr
  | BoolFalse : KExpr
  | StrLit : String → KExpr
  | Var : String → KExpr
  | Block : KBlock → KExpr
  | Tuple : KExpr → KExprList → KExpr
  | List : KListElemList → KExpr
  | StructLit : String → KFieldInitList → KExpr
  | Call : String → KExprList → KExpr
  | QualPath : String → String → KExpr
  | QualCall : String → String → KExprList → KExpr
  | QualStruct : String → String → KFieldInitList → KExpr
  | MachineInit : String → KFieldInitList → KExpr
  | MachineRun : String → KFieldInitList → KExpr
  | Field : KExpr → String → KExpr
  | Index : KExpr → Int → KExpr
  | MethodCall : KExpr → String → KExprList → KExpr
  | Try : KExpr → KExpr
  | Handle : KExpr → KHandleArmList → KExpr
  | HandleEffect : KExpr → KEffectBindList → KExpr
  | IsPat : KExpr → KPat → KExpr
  | Neg : KExpr → KExpr
  | Not : KExpr → KExpr
  | Mul : KExpr → KExpr → KExpr
  | Div : KExpr → KExpr → KExpr
  | Rem : KExpr → KExpr → KExpr
  | Add : KExpr → KExpr → KExpr
  | Sub : KExpr → KExpr → KExpr
  | Concat : KExpr → KExpr → KExpr
  | Shl : KExpr → KExpr → KExpr
  | Shr : KExpr → KExpr → KExpr
  | BitAnd : KExpr → KExpr → KExpr
  | BitXor : KExpr → KExpr → KExpr
  | BitOr : KExpr → KExpr → KExpr
  | Eq : KExpr → KExpr → KExpr
  | Ne : KExpr → KExpr → KExpr
  | Lt : KExpr → KExpr → KExpr
  | Le : KExpr → KExpr → KExpr
  | Gt : KExpr → KExpr → KExpr
  | Ge : KExpr → KExpr → KExpr
  | And : KExpr → KExpr → KExpr
  | Or : KExpr → KExpr → KExpr
  | Implies : KExpr → KExpr → KExpr
  | Pipe : KExpr → KExpr → KExpr
  | If : KCondExpr → KBlock → (Option KExpr) → KExpr
  | Match : KCondExpr → KMatchArmList → KExpr
  | Lambda : KPatList → KExpr → KExpr
  | Forall : String → String → KExpr → KExpr
  | Exists : String → String → KExpr → KExpr
  | Let : KPat → (Option KType) → KExpr → KExpr → KExpr
inductive KExprList where
  | Nil : KExprList
  | Single : KExpr → KExprList
  | Cons : KExpr → KExprList → KExprList
inductive KFieldInit where
  | Shorthand : String → KFieldInit
  | Init : String → KExpr → KFieldInit
  | Spread : KExpr → KFieldInit
inductive KFieldInitList where
  | Nil : KFieldInitList
  | Single : KFieldInit → KFieldInitList
  | Cons : KFieldInit → KFieldInitList → KFieldInitList
inductive KHandleArm where
  | Arm : KStatePat → KExpr → KHandleArm
inductive KHandleArmList where
  | Nil : KHandleArmList
  | Single : KHandleArm → KHandleArmList
  | Cons : KHandleArm → KHandleArmList → KHandleArmList
inductive KListElem where
  | Expr : KExpr → KListElem
  | Spread : String → KListElem
inductive KListElemList where
  | Nil : KListElemList
  | Single : KListElem → KListElemList
  | Cons : KListElem → KListElemList → KListElemList
inductive KMatchArm where
  | Arm : KPat → (Option KBlock) → KExpr → KMatchArm
inductive KMatchArmList where
  | Nil : KMatchArmList
  | Single : KMatchArm → KMatchArmList
  | Cons : KMatchArm → KMatchArmList → KMatchArmList
inductive KStmt where
  | Let : KPat → (Option KType) → KExpr → KStmt
  | Requires : KExpr → KStmt
  | Emit : KExpr → KStmt
  | Discard : KExpr → KStmt
  | Expr : KExpr → KStmt
end
mutual
def __kayo_canon_KBlock (x : KBlock) : String :=
  match x with
  | .Empty => "ctor(KBlock::Empty" ++ String.intercalate ", " [] ++ ")"
  | .Tail a0 => "ctor(KBlock::Tail(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
  | .ExprSeq a0 a1 => "ctor(KBlock::ExprSeq(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KBlock a1)] ++ "))"
  | .StmtSeq a0 a1 => "ctor(KBlock::StmtSeq(" ++ String.intercalate ", " [(__kayo_canon_KStmt a0), (__kayo_canon_KBlock a1)] ++ "))"
termination_by structural x
def __kayo_canon_KCondExpr (x : KCondExpr) : String :=
  match x with
  | .Wrap a0 => "ctor(KCondExpr::Wrap(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
termination_by structural x
def __kayo_canon_KExpr (x : KExpr) : String :=
  match x with
  | .Unit => "ctor(KExpr::Unit" ++ String.intercalate ", " [] ++ ")"
  | .IntLit a0 => "ctor(KExpr::IntLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FixedLit a0 a1 => "ctor(KExpr::FixedLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .HexLit a0 => "ctor(KExpr::HexLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .BoolTrue => "ctor(KExpr::BoolTrue" ++ String.intercalate ", " [] ++ ")"
  | .BoolFalse => "ctor(KExpr::BoolFalse" ++ String.intercalate ", " [] ++ ")"
  | .StrLit a0 => "ctor(KExpr::StrLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Var a0 => "ctor(KExpr::Var(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Block a0 => "ctor(KExpr::Block(" ++ String.intercalate ", " [(__kayo_canon_KBlock a0)] ++ "))"
  | .Tuple a0 a1 => "ctor(KExpr::Tuple(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExprList a1)] ++ "))"
  | .List a0 => "ctor(KExpr::List(" ++ String.intercalate ", " [(__kayo_canon_KListElemList a0)] ++ "))"
  | .StructLit a0 a1 => "ctor(KExpr::StructLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KFieldInitList a1)] ++ "))"
  | .Call a0 a1 => "ctor(KExpr::Call(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KExprList a1)] ++ "))"
  | .QualPath a0 a1 => "ctor(KExpr::QualPath(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .QualCall a0 a1 a2 => "ctor(KExpr::QualCall(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KExprList a2)] ++ "))"
  | .QualStruct a0 a1 a2 => "ctor(KExpr::QualStruct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KFieldInitList a2)] ++ "))"
  | .MachineInit a0 a1 => "ctor(KExpr::MachineInit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KFieldInitList a1)] ++ "))"
  | .MachineRun a0 a1 => "ctor(KExpr::MachineRun(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KFieldInitList a1)] ++ "))"
  | .Field a0 a1 => "ctor(KExpr::Field(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Index a0 a1 => "ctor(KExpr::Index(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (KayoCanon.kCanon a1)] ++ "))"
  | .MethodCall a0 a1 a2 => "ctor(KExpr::MethodCall(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (KayoCanon.kCanon a1), (__kayo_canon_KExprList a2)] ++ "))"
  | .Try a0 => "ctor(KExpr::Try(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
  | .Handle a0 a1 => "ctor(KExpr::Handle(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KHandleArmList a1)] ++ "))"
  | .HandleEffect a0 a1 => "ctor(KExpr::HandleEffect(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (KayoCanon.kCanon a1)] ++ "))"
  | .IsPat a0 a1 => "ctor(KExpr::IsPat(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Neg a0 => "ctor(KExpr::Neg(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
  | .Not a0 => "ctor(KExpr::Not(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
  | .Mul a0 a1 => "ctor(KExpr::Mul(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Div a0 a1 => "ctor(KExpr::Div(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Rem a0 a1 => "ctor(KExpr::Rem(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Add a0 a1 => "ctor(KExpr::Add(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Sub a0 a1 => "ctor(KExpr::Sub(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Concat a0 a1 => "ctor(KExpr::Concat(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Shl a0 a1 => "ctor(KExpr::Shl(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Shr a0 a1 => "ctor(KExpr::Shr(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .BitAnd a0 a1 => "ctor(KExpr::BitAnd(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .BitXor a0 a1 => "ctor(KExpr::BitXor(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .BitOr a0 a1 => "ctor(KExpr::BitOr(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Eq a0 a1 => "ctor(KExpr::Eq(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Ne a0 a1 => "ctor(KExpr::Ne(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Lt a0 a1 => "ctor(KExpr::Lt(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Le a0 a1 => "ctor(KExpr::Le(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Gt a0 a1 => "ctor(KExpr::Gt(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Ge a0 a1 => "ctor(KExpr::Ge(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .And a0 a1 => "ctor(KExpr::And(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Or a0 a1 => "ctor(KExpr::Or(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Implies a0 a1 => "ctor(KExpr::Implies(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Pipe a0 a1 => "ctor(KExpr::Pipe(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .If a0 a1 a2 => "ctor(KExpr::If(" ++ String.intercalate ", " [(__kayo_canon_KCondExpr a0), (__kayo_canon_KBlock a1), (__kayo_canon_KBlock_nested0 a2)] ++ "))"
  | .Match a0 a1 => "ctor(KExpr::Match(" ++ String.intercalate ", " [(__kayo_canon_KCondExpr a0), (__kayo_canon_KMatchArmList a1)] ++ "))"
  | .Lambda a0 a1 => "ctor(KExpr::Lambda(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Forall a0 a1 a2 => "ctor(KExpr::Forall(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KExpr a2)] ++ "))"
  | .Exists a0 a1 a2 => "ctor(KExpr::Exists(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KExpr a2)] ++ "))"
  | .Let a0 a1 a2 a3 => "ctor(KExpr::Let(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KExpr a2), (__kayo_canon_KExpr a3)] ++ "))"
termination_by structural x
def __kayo_canon_KExprList (x : KExprList) : String :=
  match x with
  | .Nil => "ctor(KExprList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KExprList::Single(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KExprList::Cons(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExprList a1)] ++ "))"
termination_by structural x
def __kayo_canon_KFieldInit (x : KFieldInit) : String :=
  match x with
  | .Shorthand a0 => "ctor(KFieldInit::Shorthand(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Init a0 a1 => "ctor(KFieldInit::Init(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Spread a0 => "ctor(KFieldInit::Spread(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
termination_by structural x
def __kayo_canon_KFieldInitList (x : KFieldInitList) : String :=
  match x with
  | .Nil => "ctor(KFieldInitList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KFieldInitList::Single(" ++ String.intercalate ", " [(__kayo_canon_KFieldInit a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KFieldInitList::Cons(" ++ String.intercalate ", " [(__kayo_canon_KFieldInit a0), (__kayo_canon_KFieldInitList a1)] ++ "))"
termination_by structural x
def __kayo_canon_KHandleArm (x : KHandleArm) : String :=
  match x with
  | .Arm a0 a1 => "ctor(KHandleArm::Arm(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KExpr a1)] ++ "))"
termination_by structural x
def __kayo_canon_KHandleArmList (x : KHandleArmList) : String :=
  match x with
  | .Nil => "ctor(KHandleArmList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KHandleArmList::Single(" ++ String.intercalate ", " [(__kayo_canon_KHandleArm a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KHandleArmList::Cons(" ++ String.intercalate ", " [(__kayo_canon_KHandleArm a0), (__kayo_canon_KHandleArmList a1)] ++ "))"
termination_by structural x
def __kayo_canon_KListElem (x : KListElem) : String :=
  match x with
  | .Expr a0 => "ctor(KListElem::Expr(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
  | .Spread a0 => "ctor(KListElem::Spread(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
termination_by structural x
def __kayo_canon_KListElemList (x : KListElemList) : String :=
  match x with
  | .Nil => "ctor(KListElemList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KListElemList::Single(" ++ String.intercalate ", " [(__kayo_canon_KListElem a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KListElemList::Cons(" ++ String.intercalate ", " [(__kayo_canon_KListElem a0), (__kayo_canon_KListElemList a1)] ++ "))"
termination_by structural x
def __kayo_canon_KMatchArm (x : KMatchArm) : String :=
  match x with
  | .Arm a0 a1 a2 => "ctor(KMatchArm::Arm(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KBlock_nested1 a1), (__kayo_canon_KExpr a2)] ++ "))"
termination_by structural x
def __kayo_canon_KMatchArmList (x : KMatchArmList) : String :=
  match x with
  | .Nil => "ctor(KMatchArmList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KMatchArmList::Single(" ++ String.intercalate ", " [(__kayo_canon_KMatchArm a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KMatchArmList::Cons(" ++ String.intercalate ", " [(__kayo_canon_KMatchArm a0), (__kayo_canon_KMatchArmList a1)] ++ "))"
termination_by structural x
def __kayo_canon_KStmt (x : KStmt) : String :=
  match x with
  | .Let a0 a1 a2 => "ctor(KStmt::Let(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KExpr a2)] ++ "))"
  | .Requires a0 => "ctor(KStmt::Requires(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
  | .Emit a0 => "ctor(KStmt::Emit(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
  | .Discard a0 => "ctor(KStmt::Discard(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
  | .Expr a0 => "ctor(KStmt::Expr(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
termination_by structural x
def __kayo_canon_KBlock_nested0 (x : (Option KExpr)) : String :=
  match x with
  | none => "none"
  | some a => "some(" ++ (__kayo_canon_KExpr a) ++ ")"
termination_by structural x
def __kayo_canon_KBlock_nested1 (x : (Option KBlock)) : String :=
  match x with
  | none => "none"
  | some a => "some(" ++ (__kayo_canon_KBlock a) ++ ")"
termination_by structural x
end
instance : KayoCanon KBlock := ⟨__kayo_canon_KBlock⟩
instance : Repr KBlock where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KCondExpr := ⟨__kayo_canon_KCondExpr⟩
instance : Repr KCondExpr where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KExpr := ⟨__kayo_canon_KExpr⟩
instance : Repr KExpr where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KExprList := ⟨__kayo_canon_KExprList⟩
instance : Repr KExprList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KFieldInit := ⟨__kayo_canon_KFieldInit⟩
instance : Repr KFieldInit where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KFieldInitList := ⟨__kayo_canon_KFieldInitList⟩
instance : Repr KFieldInitList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KHandleArm := ⟨__kayo_canon_KHandleArm⟩
instance : Repr KHandleArm where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KHandleArmList := ⟨__kayo_canon_KHandleArmList⟩
instance : Repr KHandleArmList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KListElem := ⟨__kayo_canon_KListElem⟩
instance : Repr KListElem where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KListElemList := ⟨__kayo_canon_KListElemList⟩
instance : Repr KListElemList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KMatchArm := ⟨__kayo_canon_KMatchArm⟩
instance : Repr KMatchArm where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KMatchArmList := ⟨__kayo_canon_KMatchArmList⟩
instance : Repr KMatchArmList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KStmt := ⟨__kayo_canon_KStmt⟩
instance : Repr KStmt where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KBlock (x y : KBlock) : Bool :=
  match x, y with
  | .Empty, .Empty => true
  | .Tail a0, .Tail b0 => (__kayo_eq_KExpr a0 b0)
  | .ExprSeq a0 a1, .ExprSeq b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KBlock a1 b1)
  | .StmtSeq a0 a1, .StmtSeq b0 b1 => (__kayo_eq_KStmt a0 b0) && (__kayo_eq_KBlock a1 b1)
  | _, _ => false
termination_by structural x
def __kayo_eq_KCondExpr (x y : KCondExpr) : Bool :=
  match x, y with
  | .Wrap a0, .Wrap b0 => (__kayo_eq_KExpr a0 b0)
termination_by structural x
def __kayo_eq_KExpr (x y : KExpr) : Bool :=
  match x, y with
  | .Unit, .Unit => true
  | .IntLit a0, .IntLit b0 => (a0 == b0)
  | .FixedLit a0 a1, .FixedLit b0 b1 => (a0 == b0) && (a1 == b1)
  | .HexLit a0, .HexLit b0 => (a0 == b0)
  | .BoolTrue, .BoolTrue => true
  | .BoolFalse, .BoolFalse => true
  | .StrLit a0, .StrLit b0 => (a0 == b0)
  | .Var a0, .Var b0 => (a0 == b0)
  | .Block a0, .Block b0 => (__kayo_eq_KBlock a0 b0)
  | .Tuple a0 a1, .Tuple b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExprList a1 b1)
  | .List a0, .List b0 => (__kayo_eq_KListElemList a0 b0)
  | .StructLit a0 a1, .StructLit b0 b1 => (a0 == b0) && (__kayo_eq_KFieldInitList a1 b1)
  | .Call a0 a1, .Call b0 b1 => (a0 == b0) && (__kayo_eq_KExprList a1 b1)
  | .QualPath a0 a1, .QualPath b0 b1 => (a0 == b0) && (a1 == b1)
  | .QualCall a0 a1 a2, .QualCall b0 b1 b2 => (a0 == b0) && (a1 == b1) && (__kayo_eq_KExprList a2 b2)
  | .QualStruct a0 a1 a2, .QualStruct b0 b1 b2 => (a0 == b0) && (a1 == b1) && (__kayo_eq_KFieldInitList a2 b2)
  | .MachineInit a0 a1, .MachineInit b0 b1 => (a0 == b0) && (__kayo_eq_KFieldInitList a1 b1)
  | .MachineRun a0 a1, .MachineRun b0 b1 => (a0 == b0) && (__kayo_eq_KFieldInitList a1 b1)
  | .Field a0 a1, .Field b0 b1 => (__kayo_eq_KExpr a0 b0) && (a1 == b1)
  | .Index a0 a1, .Index b0 b1 => (__kayo_eq_KExpr a0 b0) && (a1 == b1)
  | .MethodCall a0 a1 a2, .MethodCall b0 b1 b2 => (__kayo_eq_KExpr a0 b0) && (a1 == b1) && (__kayo_eq_KExprList a2 b2)
  | .Try a0, .Try b0 => (__kayo_eq_KExpr a0 b0)
  | .Handle a0 a1, .Handle b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KHandleArmList a1 b1)
  | .HandleEffect a0 a1, .HandleEffect b0 b1 => (__kayo_eq_KExpr a0 b0) && (a1 == b1)
  | .IsPat a0 a1, .IsPat b0 b1 => (__kayo_eq_KExpr a0 b0) && (a1 == b1)
  | .Neg a0, .Neg b0 => (__kayo_eq_KExpr a0 b0)
  | .Not a0, .Not b0 => (__kayo_eq_KExpr a0 b0)
  | .Mul a0 a1, .Mul b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .Div a0 a1, .Div b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .Rem a0 a1, .Rem b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .Add a0 a1, .Add b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .Sub a0 a1, .Sub b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .Concat a0 a1, .Concat b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .Shl a0 a1, .Shl b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .Shr a0 a1, .Shr b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .BitAnd a0 a1, .BitAnd b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .BitXor a0 a1, .BitXor b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .BitOr a0 a1, .BitOr b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .Eq a0 a1, .Eq b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .Ne a0 a1, .Ne b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .Lt a0 a1, .Lt b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .Le a0 a1, .Le b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .Gt a0 a1, .Gt b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .Ge a0 a1, .Ge b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .And a0 a1, .And b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .Or a0 a1, .Or b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .Implies a0 a1, .Implies b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .Pipe a0 a1, .Pipe b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .If a0 a1 a2, .If b0 b1 b2 => (__kayo_eq_KCondExpr a0 b0) && (__kayo_eq_KBlock a1 b1) && (__kayo_eq_KBlock_nested0 a2 b2)
  | .Match a0 a1, .Match b0 b1 => (__kayo_eq_KCondExpr a0 b0) && (__kayo_eq_KMatchArmList a1 b1)
  | .Lambda a0 a1, .Lambda b0 b1 => (a0 == b0) && (__kayo_eq_KExpr a1 b1)
  | .Forall a0 a1 a2, .Forall b0 b1 b2 => (a0 == b0) && (a1 == b1) && (__kayo_eq_KExpr a2 b2)
  | .Exists a0 a1 a2, .Exists b0 b1 b2 => (a0 == b0) && (a1 == b1) && (__kayo_eq_KExpr a2 b2)
  | .Let a0 a1 a2 a3, .Let b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (__kayo_eq_KExpr a2 b2) && (__kayo_eq_KExpr a3 b3)
  | _, _ => false
termination_by structural x
def __kayo_eq_KExprList (x y : KExprList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (__kayo_eq_KExpr a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExprList a1 b1)
  | _, _ => false
termination_by structural x
def __kayo_eq_KFieldInit (x y : KFieldInit) : Bool :=
  match x, y with
  | .Shorthand a0, .Shorthand b0 => (a0 == b0)
  | .Init a0 a1, .Init b0 b1 => (a0 == b0) && (__kayo_eq_KExpr a1 b1)
  | .Spread a0, .Spread b0 => (__kayo_eq_KExpr a0 b0)
  | _, _ => false
termination_by structural x
def __kayo_eq_KFieldInitList (x y : KFieldInitList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (__kayo_eq_KFieldInit a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (__kayo_eq_KFieldInit a0 b0) && (__kayo_eq_KFieldInitList a1 b1)
  | _, _ => false
termination_by structural x
def __kayo_eq_KHandleArm (x y : KHandleArm) : Bool :=
  match x, y with
  | .Arm a0 a1, .Arm b0 b1 => (a0 == b0) && (__kayo_eq_KExpr a1 b1)
termination_by structural x
def __kayo_eq_KHandleArmList (x y : KHandleArmList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (__kayo_eq_KHandleArm a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (__kayo_eq_KHandleArm a0 b0) && (__kayo_eq_KHandleArmList a1 b1)
  | _, _ => false
termination_by structural x
def __kayo_eq_KListElem (x y : KListElem) : Bool :=
  match x, y with
  | .Expr a0, .Expr b0 => (__kayo_eq_KExpr a0 b0)
  | .Spread a0, .Spread b0 => (a0 == b0)
  | _, _ => false
termination_by structural x
def __kayo_eq_KListElemList (x y : KListElemList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (__kayo_eq_KListElem a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (__kayo_eq_KListElem a0 b0) && (__kayo_eq_KListElemList a1 b1)
  | _, _ => false
termination_by structural x
def __kayo_eq_KMatchArm (x y : KMatchArm) : Bool :=
  match x, y with
  | .Arm a0 a1 a2, .Arm b0 b1 b2 => (a0 == b0) && (__kayo_eq_KBlock_nested1 a1 b1) && (__kayo_eq_KExpr a2 b2)
termination_by structural x
def __kayo_eq_KMatchArmList (x y : KMatchArmList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (__kayo_eq_KMatchArm a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (__kayo_eq_KMatchArm a0 b0) && (__kayo_eq_KMatchArmList a1 b1)
  | _, _ => false
termination_by structural x
def __kayo_eq_KStmt (x y : KStmt) : Bool :=
  match x, y with
  | .Let a0 a1 a2, .Let b0 b1 b2 => (a0 == b0) && (a1 == b1) && (__kayo_eq_KExpr a2 b2)
  | .Requires a0, .Requires b0 => (__kayo_eq_KExpr a0 b0)
  | .Emit a0, .Emit b0 => (__kayo_eq_KExpr a0 b0)
  | .Discard a0, .Discard b0 => (__kayo_eq_KExpr a0 b0)
  | .Expr a0, .Expr b0 => (__kayo_eq_KExpr a0 b0)
  | _, _ => false
termination_by structural x
def __kayo_eq_KBlock_nested0 (x y : (Option KExpr)) : Bool :=
  match x, y with
  | none, none => true
  | some a, some b => (__kayo_eq_KExpr a b)
  | _, _ => false
termination_by structural x
def __kayo_eq_KBlock_nested1 (x y : (Option KBlock)) : Bool :=
  match x, y with
  | none, none => true
  | some a, some b => (__kayo_eq_KBlock a b)
  | _, _ => false
termination_by structural x
end
instance : BEq KBlock := ⟨__kayo_eq_KBlock⟩
instance : BEq KCondExpr := ⟨__kayo_eq_KCondExpr⟩
instance : BEq KExpr := ⟨__kayo_eq_KExpr⟩
instance : BEq KExprList := ⟨__kayo_eq_KExprList⟩
instance : BEq KFieldInit := ⟨__kayo_eq_KFieldInit⟩
instance : BEq KFieldInitList := ⟨__kayo_eq_KFieldInitList⟩
instance : BEq KHandleArm := ⟨__kayo_eq_KHandleArm⟩
instance : BEq KHandleArmList := ⟨__kayo_eq_KHandleArmList⟩
instance : BEq KListElem := ⟨__kayo_eq_KListElem⟩
instance : BEq KListElemList := ⟨__kayo_eq_KListElemList⟩
instance : BEq KMatchArm := ⟨__kayo_eq_KMatchArm⟩
instance : BEq KMatchArmList := ⟨__kayo_eq_KMatchArmList⟩
instance : BEq KStmt := ⟨__kayo_eq_KStmt⟩
inductive KParam where
  | Param : String → KType → KParam
def __kayo_canon_KParam (x : KParam) : String :=
  match x with
  | .Param a0 a1 => "ctor(KParam::Param(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KParam := ⟨__kayo_canon_KParam⟩
instance : Repr KParam where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KParam (x y : KParam) : Bool :=
  match x, y with
  | .Param a0 a1, .Param b0 b1 => (a0 == b0) && (a1 == b1)
instance : BEq KParam := ⟨__kayo_eq_KParam⟩
inductive KParamList where
  | Nil : KParamList
  | Single : KParam → KParamList
  | Cons : KParam → KParamList → KParamList
mutual
def __kayo_canon_KParamList (x : KParamList) : String :=
  match x with
  | .Nil => "ctor(KParamList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KParamList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KParamList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KParamList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KParamList := ⟨__kayo_canon_KParamList⟩
instance : Repr KParamList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KParamList (x y : KParamList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (a0 == b0)
  | .Cons a0 a1, .Cons b0 b1 => (a0 == b0) && (__kayo_eq_KParamList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KParamList := ⟨__kayo_eq_KParamList⟩
inductive KTapeDiff where
  | Read : String → KPat → KTapeDiff
  | Write : String → KPat → KExpr → KTapeDiff
def __kayo_canon_KTapeDiff (x : KTapeDiff) : String :=
  match x with
  | .Read a0 a1 => "ctor(KTapeDiff::Read(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Write a0 a1 a2 => "ctor(KTapeDiff::Write(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
instance : KayoCanon KTapeDiff := ⟨__kayo_canon_KTapeDiff⟩
instance : Repr KTapeDiff where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KTapeDiff (x y : KTapeDiff) : Bool :=
  match x, y with
  | .Read a0 a1, .Read b0 b1 => (a0 == b0) && (a1 == b1)
  | .Write a0 a1 a2, .Write b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | _, _ => false
instance : BEq KTapeDiff := ⟨__kayo_eq_KTapeDiff⟩
inductive KTapeDiffList where
  | Nil : KTapeDiffList
  | Single : KTapeDiff → KTapeDiffList
  | Cons : KTapeDiff → KTapeDiffList → KTapeDiffList
mutual
def __kayo_canon_KTapeDiffList (x : KTapeDiffList) : String :=
  match x with
  | .Nil => "ctor(KTapeDiffList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KTapeDiffList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KTapeDiffList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KTapeDiffList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KTapeDiffList := ⟨__kayo_canon_KTapeDiffList⟩
instance : Repr KTapeDiffList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KTapeDiffList (x y : KTapeDiffList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (a0 == b0)
  | .Cons a0 a1, .Cons b0 b1 => (a0 == b0) && (__kayo_eq_KTapeDiffList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KTapeDiffList := ⟨__kayo_eq_KTapeDiffList⟩
inductive KRuleSecondBrace where
  | None : KRuleSecondBrace
  | Diffs : KTapeDiffList → KRuleSecondBrace
def __kayo_canon_KRuleSecondBrace (x : KRuleSecondBrace) : String :=
  match x with
  | .None => "ctor(KRuleSecondBrace::None" ++ String.intercalate ", " [] ++ ")"
  | .Diffs a0 => "ctor(KRuleSecondBrace::Diffs(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KRuleSecondBrace := ⟨__kayo_canon_KRuleSecondBrace⟩
instance : Repr KRuleSecondBrace where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KRuleSecondBrace (x y : KRuleSecondBrace) : Bool :=
  match x, y with
  | .None, .None => true
  | .Diffs a0, .Diffs b0 => (a0 == b0)
  | _, _ => false
instance : BEq KRuleSecondBrace := ⟨__kayo_eq_KRuleSecondBrace⟩
mutual
inductive KStateExpr where
  | Unit : String → KStateExpr
  | Tuple : String → KExprList → KStateExpr
  | Struct : String → KFieldInitList → KStateExpr
  | If : KCondExpr → KStateExpr → KStateExpr → KStateExpr
  | Match : KCondExpr → KStateMatchArmList → KStateExpr
inductive KStateMatchArm where
  | Arm : KPat → KStateExpr → KStateMatchArm
inductive KStateMatchArmList where
  | Single : KStateMatchArm → KStateMatchArmList
  | Cons : KStateMatchArm → KStateMatchArmList → KStateMatchArmList
end
mutual
def __kayo_canon_KStateExpr (x : KStateExpr) : String :=
  match x with
  | .Unit a0 => "ctor(KStateExpr::Unit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Tuple a0 a1 => "ctor(KStateExpr::Tuple(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Struct a0 a1 => "ctor(KStateExpr::Struct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .If a0 a1 a2 => "ctor(KStateExpr::If(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KStateExpr a1), (__kayo_canon_KStateExpr a2)] ++ "))"
  | .Match a0 a1 => "ctor(KStateExpr::Match(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KStateMatchArmList a1)] ++ "))"
termination_by structural x
def __kayo_canon_KStateMatchArm (x : KStateMatchArm) : String :=
  match x with
  | .Arm a0 a1 => "ctor(KStateMatchArm::Arm(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KStateExpr a1)] ++ "))"
termination_by structural x
def __kayo_canon_KStateMatchArmList (x : KStateMatchArmList) : String :=
  match x with
  | .Single a0 => "ctor(KStateMatchArmList::Single(" ++ String.intercalate ", " [(__kayo_canon_KStateMatchArm a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KStateMatchArmList::Cons(" ++ String.intercalate ", " [(__kayo_canon_KStateMatchArm a0), (__kayo_canon_KStateMatchArmList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KStateExpr := ⟨__kayo_canon_KStateExpr⟩
instance : Repr KStateExpr where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KStateMatchArm := ⟨__kayo_canon_KStateMatchArm⟩
instance : Repr KStateMatchArm where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KStateMatchArmList := ⟨__kayo_canon_KStateMatchArmList⟩
instance : Repr KStateMatchArmList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KStateExpr (x y : KStateExpr) : Bool :=
  match x, y with
  | .Unit a0, .Unit b0 => (a0 == b0)
  | .Tuple a0 a1, .Tuple b0 b1 => (a0 == b0) && (a1 == b1)
  | .Struct a0 a1, .Struct b0 b1 => (a0 == b0) && (a1 == b1)
  | .If a0 a1 a2, .If b0 b1 b2 => (a0 == b0) && (__kayo_eq_KStateExpr a1 b1) && (__kayo_eq_KStateExpr a2 b2)
  | .Match a0 a1, .Match b0 b1 => (a0 == b0) && (__kayo_eq_KStateMatchArmList a1 b1)
  | _, _ => false
termination_by structural x
def __kayo_eq_KStateMatchArm (x y : KStateMatchArm) : Bool :=
  match x, y with
  | .Arm a0 a1, .Arm b0 b1 => (a0 == b0) && (__kayo_eq_KStateExpr a1 b1)
termination_by structural x
def __kayo_eq_KStateMatchArmList (x y : KStateMatchArmList) : Bool :=
  match x, y with
  | .Single a0, .Single b0 => (__kayo_eq_KStateMatchArm a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (__kayo_eq_KStateMatchArm a0 b0) && (__kayo_eq_KStateMatchArmList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KStateExpr := ⟨__kayo_eq_KStateExpr⟩
instance : BEq KStateMatchArm := ⟨__kayo_eq_KStateMatchArm⟩
instance : BEq KStateMatchArmList := ⟨__kayo_eq_KStateMatchArmList⟩
inductive KTapeOrInit where
  | ReadOrInit : String → KExpr → KTapeOrInit
  | ReadWild : String → KTapeOrInit
  | WriteExpr : String → KExpr → KExpr → KTapeOrInit
  | WriteWild : String → KExpr → KTapeOrInit
def __kayo_canon_KTapeOrInit (x : KTapeOrInit) : String :=
  match x with
  | .ReadOrInit a0 a1 => "ctor(KTapeOrInit::ReadOrInit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .ReadWild a0 => "ctor(KTapeOrInit::ReadWild(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .WriteExpr a0 a1 a2 => "ctor(KTapeOrInit::WriteExpr(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .WriteWild a0 a1 => "ctor(KTapeOrInit::WriteWild(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KTapeOrInit := ⟨__kayo_canon_KTapeOrInit⟩
instance : Repr KTapeOrInit where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KTapeOrInit (x y : KTapeOrInit) : Bool :=
  match x, y with
  | .ReadOrInit a0 a1, .ReadOrInit b0 b1 => (a0 == b0) && (a1 == b1)
  | .ReadWild a0, .ReadWild b0 => (a0 == b0)
  | .WriteExpr a0 a1 a2, .WriteExpr b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .WriteWild a0 a1, .WriteWild b0 b1 => (a0 == b0) && (a1 == b1)
  | _, _ => false
instance : BEq KTapeOrInit := ⟨__kayo_eq_KTapeOrInit⟩
inductive KTapeOrInitList where
  | Nil : KTapeOrInitList
  | Single : KTapeOrInit → KTapeOrInitList
  | Cons : KTapeOrInit → KTapeOrInitList → KTapeOrInitList
mutual
def __kayo_canon_KTapeOrInitList (x : KTapeOrInitList) : String :=
  match x with
  | .Nil => "ctor(KTapeOrInitList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KTapeOrInitList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KTapeOrInitList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KTapeOrInitList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KTapeOrInitList := ⟨__kayo_canon_KTapeOrInitList⟩
instance : Repr KTapeOrInitList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KTapeOrInitList (x y : KTapeOrInitList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (a0 == b0)
  | .Cons a0 a1, .Cons b0 b1 => (a0 == b0) && (__kayo_eq_KTapeOrInitList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KTapeOrInitList := ⟨__kayo_eq_KTapeOrInitList⟩
inductive KRuleBody where
  | Plain : KTapeDiffList → KRuleBody
  | TransTuple : KStatePat → String → KExprList → KTapeDiffList → KRuleBody
  | TransIf : KStatePat → KCondExpr → KStateExpr → KStateExpr → KTapeDiffList → KRuleBody
  | TransMatch : KStatePat → KCondExpr → KStateMatchArmList → KTapeDiffList → KRuleBody
  | TransBrace : KStatePat → String → KTapeOrInitList → KRuleSecondBrace → KRuleBody
def __kayo_canon_KRuleBody (x : KRuleBody) : String :=
  match x with
  | .Plain a0 => "ctor(KRuleBody::Plain(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .TransTuple a0 a1 a2 a3 => "ctor(KRuleBody::TransTuple(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .TransIf a0 a1 a2 a3 a4 => "ctor(KRuleBody::TransIf(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4)] ++ "))"
  | .TransMatch a0 a1 a2 a3 => "ctor(KRuleBody::TransMatch(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .TransBrace a0 a1 a2 a3 => "ctor(KRuleBody::TransBrace(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
instance : KayoCanon KRuleBody := ⟨__kayo_canon_KRuleBody⟩
instance : Repr KRuleBody where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KRuleBody (x y : KRuleBody) : Bool :=
  match x, y with
  | .Plain a0, .Plain b0 => (a0 == b0)
  | .TransTuple a0 a1 a2 a3, .TransTuple b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
  | .TransIf a0 a1 a2 a3 a4, .TransIf b0 b1 b2 b3 b4 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3) && (a4 == b4)
  | .TransMatch a0 a1 a2 a3, .TransMatch b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
  | .TransBrace a0 a1 a2 a3, .TransBrace b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
  | _, _ => false
instance : BEq KRuleBody := ⟨__kayo_eq_KRuleBody⟩
inductive KRuleDecl where
  | Rule : String → (Option KParamList) → (Option KType) → KRuleBody → (Option KBlock) → KRuleDecl
  | OverrideRule : String → (Option KParamList) → (Option KType) → KRuleBody → (Option KBlock) → KRuleDecl
def __kayo_canon_KRuleDecl (x : KRuleDecl) : String :=
  match x with
  | .Rule a0 a1 a2 a3 a4 => "ctor(KRuleDecl::Rule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4)] ++ "))"
  | .OverrideRule a0 a1 a2 a3 a4 => "ctor(KRuleDecl::OverrideRule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4)] ++ "))"
instance : KayoCanon KRuleDecl := ⟨__kayo_canon_KRuleDecl⟩
instance : Repr KRuleDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KRuleDecl (x y : KRuleDecl) : Bool :=
  match x, y with
  | .Rule a0 a1 a2 a3 a4, .Rule b0 b1 b2 b3 b4 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3) && (a4 == b4)
  | .OverrideRule a0 a1 a2 a3 a4, .OverrideRule b0 b1 b2 b3 b4 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3) && (a4 == b4)
  | _, _ => false
instance : BEq KRuleDecl := ⟨__kayo_eq_KRuleDecl⟩
structure CheckedMachine where
  tps : (KayoMap String (Bool × KType))
  sts : (List String)
  terminals : (KayoSet String)
  rules : (KayoMap String CheckedRule)
  rule_decls : (List KRuleDecl)
  has_emits : Bool
  hooks : (KayoSet String)
def __kayo_canon_CheckedMachine (x : CheckedMachine) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 => "struct(CheckedMachine{" ++ String.intercalate ", " [("has_emits: " ++ (KayoCanon.kCanon a5)), ("hooks: " ++ (KayoCanon.kCanon a6)), ("rule_decls: " ++ (KayoCanon.kCanon a4)), ("rules: " ++ (KayoCanon.kCanon a3)), ("sts: " ++ (KayoCanon.kCanon a1)), ("terminals: " ++ (KayoCanon.kCanon a2)), ("tps: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon CheckedMachine := ⟨__kayo_canon_CheckedMachine⟩
instance : Repr CheckedMachine where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_CheckedMachine (x y : CheckedMachine) : Bool :=
  match x, y with
  | .mk a0 a1 a2 a3 a4 a5 a6, .mk b0 b1 b2 b3 b4 b5 b6 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3) && (a4 == b4) && (a5 == b5) && (a6 == b6)
instance : BEq CheckedMachine := ⟨__kayo_eq_CheckedMachine⟩
inductive KFieldDecl where
  | Field : String → KType → KFieldDecl
def __kayo_canon_KFieldDecl (x : KFieldDecl) : String :=
  match x with
  | .Field a0 a1 => "ctor(KFieldDecl::Field(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KFieldDecl := ⟨__kayo_canon_KFieldDecl⟩
instance : Repr KFieldDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KFieldDecl (x y : KFieldDecl) : Bool :=
  match x, y with
  | .Field a0 a1, .Field b0 b1 => (a0 == b0) && (a1 == b1)
instance : BEq KFieldDecl := ⟨__kayo_eq_KFieldDecl⟩
inductive KTapeDecl where
  | Rw : String → KType → KTapeDecl
  | Ro : String → KType → KTapeDecl
  | Spread : String → KTapeDecl
def __kayo_canon_KTapeDecl (x : KTapeDecl) : String :=
  match x with
  | .Rw a0 a1 => "ctor(KTapeDecl::Rw(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Ro a0 a1 => "ctor(KTapeDecl::Ro(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Spread a0 => "ctor(KTapeDecl::Spread(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KTapeDecl := ⟨__kayo_canon_KTapeDecl⟩
instance : Repr KTapeDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KTapeDecl (x y : KTapeDecl) : Bool :=
  match x, y with
  | .Rw a0 a1, .Rw b0 b1 => (a0 == b0) && (a1 == b1)
  | .Ro a0 a1, .Ro b0 b1 => (a0 == b0) && (a1 == b1)
  | .Spread a0, .Spread b0 => (a0 == b0)
  | _, _ => false
instance : BEq KTapeDecl := ⟨__kayo_eq_KTapeDecl⟩
inductive KTapeDeclList where
  | Nil : KTapeDeclList
  | Single : KTapeDecl → KTapeDeclList
  | Cons : KTapeDecl → KTapeDeclList → KTapeDeclList
mutual
def __kayo_canon_KTapeDeclList (x : KTapeDeclList) : String :=
  match x with
  | .Nil => "ctor(KTapeDeclList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KTapeDeclList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KTapeDeclList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KTapeDeclList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KTapeDeclList := ⟨__kayo_canon_KTapeDeclList⟩
instance : Repr KTapeDeclList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KTapeDeclList (x y : KTapeDeclList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (a0 == b0)
  | .Cons a0 a1, .Cons b0 b1 => (a0 == b0) && (__kayo_eq_KTapeDeclList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KTapeDeclList := ⟨__kayo_eq_KTapeDeclList⟩
inductive KFieldDeclList where
  | Nil : KFieldDeclList
  | Single : KFieldDecl → KFieldDeclList
  | Cons : KFieldDecl → KFieldDeclList → KFieldDeclList
mutual
def __kayo_canon_KFieldDeclList (x : KFieldDeclList) : String :=
  match x with
  | .Nil => "ctor(KFieldDeclList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KFieldDeclList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KFieldDeclList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KFieldDeclList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KFieldDeclList := ⟨__kayo_canon_KFieldDeclList⟩
instance : Repr KFieldDeclList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KFieldDeclList (x y : KFieldDeclList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (a0 == b0)
  | .Cons a0 a1, .Cons b0 b1 => (a0 == b0) && (__kayo_eq_KFieldDeclList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KFieldDeclList := ⟨__kayo_eq_KFieldDeclList⟩
inductive KVariantDecl where
  | Unit : String → KVariantDecl
  | Tuple : String → KTypeList → KVariantDecl
  | Struct : String → KFieldDeclList → KVariantDecl
  | TermUnit : String → KVariantDecl
  | TermTuple : String → KTypeList → KVariantDecl
  | TermStruct : String → KFieldDeclList → KVariantDecl
def __kayo_canon_KVariantDecl (x : KVariantDecl) : String :=
  match x with
  | .Unit a0 => "ctor(KVariantDecl::Unit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Tuple a0 a1 => "ctor(KVariantDecl::Tuple(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Struct a0 a1 => "ctor(KVariantDecl::Struct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .TermUnit a0 => "ctor(KVariantDecl::TermUnit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .TermTuple a0 a1 => "ctor(KVariantDecl::TermTuple(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .TermStruct a0 a1 => "ctor(KVariantDecl::TermStruct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KVariantDecl := ⟨__kayo_canon_KVariantDecl⟩
instance : Repr KVariantDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KVariantDecl (x y : KVariantDecl) : Bool :=
  match x, y with
  | .Unit a0, .Unit b0 => (a0 == b0)
  | .Tuple a0 a1, .Tuple b0 b1 => (a0 == b0) && (a1 == b1)
  | .Struct a0 a1, .Struct b0 b1 => (a0 == b0) && (a1 == b1)
  | .TermUnit a0, .TermUnit b0 => (a0 == b0)
  | .TermTuple a0 a1, .TermTuple b0 b1 => (a0 == b0) && (a1 == b1)
  | .TermStruct a0 a1, .TermStruct b0 b1 => (a0 == b0) && (a1 == b1)
  | _, _ => false
instance : BEq KVariantDecl := ⟨__kayo_eq_KVariantDecl⟩
inductive KVariantList where
  | Nil : KVariantList
  | Single : KVariantDecl → KVariantList
  | Cons : KVariantDecl → KVariantList → KVariantList
mutual
def __kayo_canon_KVariantList (x : KVariantList) : String :=
  match x with
  | .Nil => "ctor(KVariantList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KVariantList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KVariantList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KVariantList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KVariantList := ⟨__kayo_canon_KVariantList⟩
instance : Repr KVariantList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KVariantList (x y : KVariantList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (a0 == b0)
  | .Cons a0 a1, .Cons b0 b1 => (a0 == b0) && (__kayo_eq_KVariantList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KVariantList := ⟨__kayo_eq_KVariantList⟩
inductive KMachineItem where
  | Tapes : KTapeDeclList → KMachineItem
  | States : KVariantList → KMachineItem
  | Rule : KRuleDecl → KMachineItem
  | RemoveRule : String → KMachineItem
def __kayo_canon_KMachineItem (x : KMachineItem) : String :=
  match x with
  | .Tapes a0 => "ctor(KMachineItem::Tapes(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .States a0 => "ctor(KMachineItem::States(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Rule a0 => "ctor(KMachineItem::Rule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .RemoveRule a0 => "ctor(KMachineItem::RemoveRule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KMachineItem := ⟨__kayo_canon_KMachineItem⟩
instance : Repr KMachineItem where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KMachineItem (x y : KMachineItem) : Bool :=
  match x, y with
  | .Tapes a0, .Tapes b0 => (a0 == b0)
  | .States a0, .States b0 => (a0 == b0)
  | .Rule a0, .Rule b0 => (a0 == b0)
  | .RemoveRule a0, .RemoveRule b0 => (a0 == b0)
  | _, _ => false
instance : BEq KMachineItem := ⟨__kayo_eq_KMachineItem⟩
structure CheckEnv where
  pending : (KayoMap String Bool)
  recovering : Bool
  private_items : (KayoMap String Bool)
  type_params : (KayoMap String (List String))
  resource_floor : (Option String)
  struct_kinds : (KayoMap String String)
  struct_fields : (KayoMap String (List KFieldDecl))
  enums : (KayoMap String (List String))
  variants : (KayoMap String (List KVariantDecl))
  local_types : (KayoMap String KType)
  tapes_groups : (KayoMap String (List KTapeDecl))
  tokens_groups : (KayoSet String)
  tokens_group_names : (KayoMap String (List String))
  hooks : (KayoSet String)
  effect_ops : (KayoMap String (List (String × UInt64)))
  queries : (KayoSet String)
  fns_ret : (KayoMap String KType)
  fn_args : (KayoMap String (List KType))
  generic_fns : (KayoMap String ((List String) × (List KType)))
  declared_machines : (KayoSet String)
  machine_items : (KayoMap String (List KMachineItem))
  machines : (KayoMap String CheckedMachine)
def __kayo_canon_CheckEnv (x : CheckEnv) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 => "struct(CheckEnv{" ++ String.intercalate ", " [("declared_machines: " ++ (KayoCanon.kCanon a19)), ("effect_ops: " ++ (KayoCanon.kCanon a14)), ("enums: " ++ (KayoCanon.kCanon a7)), ("fn_args: " ++ (KayoCanon.kCanon a17)), ("fns_ret: " ++ (KayoCanon.kCanon a16)), ("generic_fns: " ++ (KayoCanon.kCanon a18)), ("hooks: " ++ (KayoCanon.kCanon a13)), ("local_types: " ++ (KayoCanon.kCanon a9)), ("machine_items: " ++ (KayoCanon.kCanon a20)), ("machines: " ++ (KayoCanon.kCanon a21)), ("pending: " ++ (KayoCanon.kCanon a0)), ("private_items: " ++ (KayoCanon.kCanon a2)), ("queries: " ++ (KayoCanon.kCanon a15)), ("recovering: " ++ (KayoCanon.kCanon a1)), ("resource_floor: " ++ (KayoCanon.kCanon a4)), ("struct_fields: " ++ (KayoCanon.kCanon a6)), ("struct_kinds: " ++ (KayoCanon.kCanon a5)), ("tapes_groups: " ++ (KayoCanon.kCanon a10)), ("tokens_group_names: " ++ (KayoCanon.kCanon a12)), ("tokens_groups: " ++ (KayoCanon.kCanon a11)), ("type_params: " ++ (KayoCanon.kCanon a3)), ("variants: " ++ (KayoCanon.kCanon a8))] ++ "})"
instance : KayoCanon CheckEnv := ⟨__kayo_canon_CheckEnv⟩
instance : Repr CheckEnv where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_CheckEnv (x y : CheckEnv) : Bool :=
  match x, y with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21, .mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3) && (a4 == b4) && (a5 == b5) && (a6 == b6) && (a7 == b7) && (a8 == b8) && (a9 == b9) && (a10 == b10) && (a11 == b11) && (a12 == b12) && (a13 == b13) && (a14 == b14) && (a15 == b15) && (a16 == b16) && (a17 == b17) && (a18 == b18) && (a19 == b19) && (a20 == b20) && (a21 == b21)
instance : BEq CheckEnv := ⟨__kayo_eq_CheckEnv⟩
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
inductive EvalFlow where
  | Ok : KVal → EvalFlow
  | PropNone : EvalFlow
  | PropErr : KVal → EvalFlow
  | Refused : String → EvalFlow
def __kayo_canon_EvalFlow (x : EvalFlow) : String :=
  match x with
  | .Ok a0 => "ctor(EvalFlow::Ok(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .PropNone => "ctor(EvalFlow::PropNone" ++ String.intercalate ", " [] ++ ")"
  | .PropErr a0 => "ctor(EvalFlow::PropErr(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Refused a0 => "ctor(EvalFlow::Refused(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon EvalFlow := ⟨__kayo_canon_EvalFlow⟩
instance : Repr EvalFlow where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_EvalFlow (x y : EvalFlow) : Bool :=
  match x, y with
  | .Ok a0, .Ok b0 => (a0 == b0)
  | .PropNone, .PropNone => true
  | .PropErr a0, .PropErr b0 => (a0 == b0)
  | .Refused a0, .Refused b0 => (a0 == b0)
  | _, _ => false
instance : BEq EvalFlow := ⟨__kayo_eq_EvalFlow⟩
structure HookEntry where
  hook_ns : String
  op_name : String
  args : (List KVal)
  res : KVal
def __kayo_canon_HookEntry (x : HookEntry) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(HookEntry{" ++ String.intercalate ", " [("args: " ++ (KayoCanon.kCanon a2)), ("hook_ns: " ++ (KayoCanon.kCanon a0)), ("op_name: " ++ (KayoCanon.kCanon a1)), ("res: " ++ (KayoCanon.kCanon a3))] ++ "})"
instance : KayoCanon HookEntry := ⟨__kayo_canon_HookEntry⟩
instance : Repr HookEntry where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_HookEntry (x y : HookEntry) : Bool :=
  match x, y with
  | .mk a0 a1 a2 a3, .mk b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
instance : BEq HookEntry := ⟨__kayo_eq_HookEntry⟩
inductive KLawBody where
  | Expr : KExpr → KLawBody
  | ForallSlice : KListPatElemList → String → String → KExpr → KLawBody
  | ForallVals : KParamList → KExpr → KLawBody
def __kayo_canon_KLawBody (x : KLawBody) : String :=
  match x with
  | .Expr a0 => "ctor(KLawBody::Expr(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .ForallSlice a0 a1 a2 a3 => "ctor(KLawBody::ForallSlice(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .ForallVals a0 a1 => "ctor(KLawBody::ForallVals(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KLawBody := ⟨__kayo_canon_KLawBody⟩
instance : Repr KLawBody where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KLawBody (x y : KLawBody) : Bool :=
  match x, y with
  | .Expr a0, .Expr b0 => (a0 == b0)
  | .ForallSlice a0 a1 a2 a3, .ForallSlice b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
  | .ForallVals a0 a1, .ForallVals b0 b1 => (a0 == b0) && (a1 == b1)
  | _, _ => false
instance : BEq KLawBody := ⟨__kayo_eq_KLawBody⟩
inductive KIdList where
  | Nil : KIdList
  | Single : String → KIdList
  | Cons : String → KIdList → KIdList
mutual
def __kayo_canon_KIdList (x : KIdList) : String :=
  match x with
  | .Nil => "ctor(KIdList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KIdList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KIdList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KIdList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KIdList := ⟨__kayo_canon_KIdList⟩
instance : Repr KIdList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KIdList (x y : KIdList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (a0 == b0)
  | .Cons a0 a1, .Cons b0 b1 => (a0 == b0) && (__kayo_eq_KIdList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KIdList := ⟨__kayo_eq_KIdList⟩
inductive KGrammarRhs where
  | Ctor : String → String → KIdList → KGrammarRhs
  | UnitCtor : String → String → KGrammarRhs
  | BracketVar : String → KGrammarRhs
def __kayo_canon_KGrammarRhs (x : KGrammarRhs) : String :=
  match x with
  | .Ctor a0 a1 a2 => "ctor(KGrammarRhs::Ctor(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .UnitCtor a0 a1 => "ctor(KGrammarRhs::UnitCtor(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .BracketVar a0 => "ctor(KGrammarRhs::BracketVar(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KGrammarRhs := ⟨__kayo_canon_KGrammarRhs⟩
instance : Repr KGrammarRhs where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KGrammarRhs (x y : KGrammarRhs) : Bool :=
  match x, y with
  | .Ctor a0 a1 a2, .Ctor b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .UnitCtor a0 a1, .UnitCtor b0 b1 => (a0 == b0) && (a1 == b1)
  | .BracketVar a0, .BracketVar b0 => (a0 == b0)
  | _, _ => false
instance : BEq KGrammarRhs := ⟨__kayo_eq_KGrammarRhs⟩
inductive KGrammarSym where
  | Lit : String → KGrammarSym
  | TokCap : String → String → KGrammarSym
  | NonTerm : String → KGrammarSym
  | TypedOne : String → String → KGrammarSym
  | TypedOpt : String → String → KGrammarSym
  | TypedMany0 : String → String → KGrammarSym
  | TypedMany1 : String → String → KGrammarSym
  | TypedSep0 : String → String → String → KGrammarSym
  | TypedSep1 : String → String → String → KGrammarSym
def __kayo_canon_KGrammarSym (x : KGrammarSym) : String :=
  match x with
  | .Lit a0 => "ctor(KGrammarSym::Lit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .TokCap a0 a1 => "ctor(KGrammarSym::TokCap(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .NonTerm a0 => "ctor(KGrammarSym::NonTerm(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .TypedOne a0 a1 => "ctor(KGrammarSym::TypedOne(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .TypedOpt a0 a1 => "ctor(KGrammarSym::TypedOpt(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .TypedMany0 a0 a1 => "ctor(KGrammarSym::TypedMany0(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .TypedMany1 a0 a1 => "ctor(KGrammarSym::TypedMany1(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .TypedSep0 a0 a1 a2 => "ctor(KGrammarSym::TypedSep0(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .TypedSep1 a0 a1 a2 => "ctor(KGrammarSym::TypedSep1(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
instance : KayoCanon KGrammarSym := ⟨__kayo_canon_KGrammarSym⟩
instance : Repr KGrammarSym where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KGrammarSym (x y : KGrammarSym) : Bool :=
  match x, y with
  | .Lit a0, .Lit b0 => (a0 == b0)
  | .TokCap a0 a1, .TokCap b0 b1 => (a0 == b0) && (a1 == b1)
  | .NonTerm a0, .NonTerm b0 => (a0 == b0)
  | .TypedOne a0 a1, .TypedOne b0 b1 => (a0 == b0) && (a1 == b1)
  | .TypedOpt a0 a1, .TypedOpt b0 b1 => (a0 == b0) && (a1 == b1)
  | .TypedMany0 a0 a1, .TypedMany0 b0 b1 => (a0 == b0) && (a1 == b1)
  | .TypedMany1 a0 a1, .TypedMany1 b0 b1 => (a0 == b0) && (a1 == b1)
  | .TypedSep0 a0 a1 a2, .TypedSep0 b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .TypedSep1 a0 a1 a2, .TypedSep1 b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | _, _ => false
instance : BEq KGrammarSym := ⟨__kayo_eq_KGrammarSym⟩
structure ObjGrammarRule where
  lvl : Int
  assoc : String
  syms : (List KGrammarSym)
  rhs : KGrammarRhs
def __kayo_canon_ObjGrammarRule (x : ObjGrammarRule) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(ObjGrammarRule{" ++ String.intercalate ", " [("assoc: " ++ (KayoCanon.kCanon a1)), ("lvl: " ++ (KayoCanon.kCanon a0)), ("rhs: " ++ (KayoCanon.kCanon a3)), ("syms: " ++ (KayoCanon.kCanon a2))] ++ "})"
instance : KayoCanon ObjGrammarRule := ⟨__kayo_canon_ObjGrammarRule⟩
instance : Repr ObjGrammarRule where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_ObjGrammarRule (x y : ObjGrammarRule) : Bool :=
  match x, y with
  | .mk a0 a1 a2 a3, .mk b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
instance : BEq ObjGrammarRule := ⟨__kayo_eq_ObjGrammarRule⟩
structure ObjTokSpec where
  name : String
  ty : (Option KType)
  pat : String
  scope : String
  is_skip : Bool
def __kayo_canon_ObjTokSpec (x : ObjTokSpec) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 => "struct(ObjTokSpec{" ++ String.intercalate ", " [("is_skip: " ++ (KayoCanon.kCanon a4)), ("name: " ++ (KayoCanon.kCanon a0)), ("pat: " ++ (KayoCanon.kCanon a2)), ("scope: " ++ (KayoCanon.kCanon a3)), ("ty: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon ObjTokSpec := ⟨__kayo_canon_ObjTokSpec⟩
instance : Repr ObjTokSpec where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_ObjTokSpec (x y : ObjTokSpec) : Bool :=
  match x, y with
  | .mk a0 a1 a2 a3 a4, .mk b0 b1 b2 b3 b4 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3) && (a4 == b4)
instance : BEq ObjTokSpec := ⟨__kayo_eq_ObjTokSpec⟩
structure ObjGrammar where
  toks : (List ObjTokSpec)
  rls : (List ObjGrammarRule)
def __kayo_canon_ObjGrammar (x : ObjGrammar) : String :=
  match x with
  | .mk a0 a1 => "struct(ObjGrammar{" ++ String.intercalate ", " [("rls: " ++ (KayoCanon.kCanon a1)), ("toks: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon ObjGrammar := ⟨__kayo_canon_ObjGrammar⟩
instance : Repr ObjGrammar where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_ObjGrammar (x y : ObjGrammar) : Bool :=
  match x, y with
  | .mk a0 a1, .mk b0 b1 => (a0 == b0) && (a1 == b1)
instance : BEq ObjGrammar := ⟨__kayo_eq_ObjGrammar⟩
structure SealedFn where
  name : String
  params : (List KParam)
  ret_ty : KType
  req : (Option KExpr)
  decreases : (Option KExpr)
  body : KBlock
def __kayo_canon_SealedFn (x : SealedFn) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 => "struct(SealedFn{" ++ String.intercalate ", " [("body: " ++ (KayoCanon.kCanon a5)), ("decreases: " ++ (KayoCanon.kCanon a4)), ("name: " ++ (KayoCanon.kCanon a0)), ("params: " ++ (KayoCanon.kCanon a1)), ("req: " ++ (KayoCanon.kCanon a3)), ("ret_ty: " ++ (KayoCanon.kCanon a2))] ++ "})"
instance : KayoCanon SealedFn := ⟨__kayo_canon_SealedFn⟩
instance : Repr SealedFn where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_SealedFn (x y : SealedFn) : Bool :=
  match x, y with
  | .mk a0 a1 a2 a3 a4 a5, .mk b0 b1 b2 b3 b4 b5 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3) && (a4 == b4) && (a5 == b5)
instance : BEq SealedFn := ⟨__kayo_eq_SealedFn⟩
structure SealedRule where
  name : String
  has_params : Bool
  params : (List KParam)
  ret_ty : (Option KType)
  trans : (Option (KStatePat × KStateExpr))
  diffs : (List KTapeDiff)
  wh : (Option KBlock)
def __kayo_canon_SealedRule (x : SealedRule) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 => "struct(SealedRule{" ++ String.intercalate ", " [("diffs: " ++ (KayoCanon.kCanon a5)), ("has_params: " ++ (KayoCanon.kCanon a1)), ("name: " ++ (KayoCanon.kCanon a0)), ("params: " ++ (KayoCanon.kCanon a2)), ("ret_ty: " ++ (KayoCanon.kCanon a3)), ("trans: " ++ (KayoCanon.kCanon a4)), ("wh: " ++ (KayoCanon.kCanon a6))] ++ "})"
instance : KayoCanon SealedRule := ⟨__kayo_canon_SealedRule⟩
instance : Repr SealedRule where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_SealedRule (x y : SealedRule) : Bool :=
  match x, y with
  | .mk a0 a1 a2 a3 a4 a5 a6, .mk b0 b1 b2 b3 b4 b5 b6 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3) && (a4 == b4) && (a5 == b5) && (a6 == b6)
instance : BEq SealedRule := ⟨__kayo_eq_SealedRule⟩
structure SealedMachine where
  name : String
  tps : (KayoMap String KType)
  ro_tps : (KayoSet String)
  sts : (List KVariantDecl)
  terminals : (KayoSet String)
  rls : (List SealedRule)
def __kayo_canon_SealedMachine (x : SealedMachine) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 => "struct(SealedMachine{" ++ String.intercalate ", " [("name: " ++ (KayoCanon.kCanon a0)), ("rls: " ++ (KayoCanon.kCanon a5)), ("ro_tps: " ++ (KayoCanon.kCanon a2)), ("sts: " ++ (KayoCanon.kCanon a3)), ("terminals: " ++ (KayoCanon.kCanon a4)), ("tps: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon SealedMachine := ⟨__kayo_canon_SealedMachine⟩
instance : Repr SealedMachine where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_SealedMachine (x y : SealedMachine) : Bool :=
  match x, y with
  | .mk a0 a1 a2 a3 a4 a5, .mk b0 b1 b2 b3 b4 b5 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3) && (a4 == b4) && (a5 == b5)
instance : BEq SealedMachine := ⟨__kayo_eq_SealedMachine⟩
inductive KMappingArm where
  | Arm : KPat → KPat → KMappingArm
def __kayo_canon_KMappingArm (x : KMappingArm) : String :=
  match x with
  | .Arm a0 a1 => "ctor(KMappingArm::Arm(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KMappingArm := ⟨__kayo_canon_KMappingArm⟩
instance : Repr KMappingArm where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KMappingArm (x y : KMappingArm) : Bool :=
  match x, y with
  | .Arm a0 a1, .Arm b0 b1 => (a0 == b0) && (a1 == b1)
instance : BEq KMappingArm := ⟨__kayo_eq_KMappingArm⟩
structure SealedMapping where
  src_w : KWidth
  arms : (List KMappingArm)
def __kayo_canon_SealedMapping (x : SealedMapping) : String :=
  match x with
  | .mk a0 a1 => "struct(SealedMapping{" ++ String.intercalate ", " [("arms: " ++ (KayoCanon.kCanon a1)), ("src_w: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon SealedMapping := ⟨__kayo_canon_SealedMapping⟩
instance : Repr SealedMapping where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_SealedMapping (x y : SealedMapping) : Bool :=
  match x, y with
  | .mk a0 a1, .mk b0 b1 => (a0 == b0) && (a1 == b1)
instance : BEq SealedMapping := ⟨__kayo_eq_SealedMapping⟩
structure EvalWorld where
  consts : (KayoMap String KVal)
  fns : (KayoMap String SealedFn)
  queries : (KayoMap String ((List KParam) × (KType × KBlock)))
  laws : (KayoMap String KLawBody)
  mappings : (KayoMap String SealedMapping)
  grammars : (KayoMap String ObjGrammar)
  machines : (KayoMap String SealedMachine)
  struct_fields : (KayoMap String (KayoMap String KType))
  tapes_groups : (KayoMap String (List KTapeDecl))
  tokens_groups : (KayoMap String (List ObjTokSpec))
  hook_binds : (List HookEntry)
  prev_measures : (KayoMap String Int)
  in_rule_mode : Bool
def __kayo_canon_EvalWorld (x : EvalWorld) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => "struct(EvalWorld{" ++ String.intercalate ", " [("consts: " ++ (KayoCanon.kCanon a0)), ("fns: " ++ (KayoCanon.kCanon a1)), ("grammars: " ++ (KayoCanon.kCanon a5)), ("hook_binds: " ++ (KayoCanon.kCanon a10)), ("in_rule_mode: " ++ (KayoCanon.kCanon a12)), ("laws: " ++ (KayoCanon.kCanon a3)), ("machines: " ++ (KayoCanon.kCanon a6)), ("mappings: " ++ (KayoCanon.kCanon a4)), ("prev_measures: " ++ (KayoCanon.kCanon a11)), ("queries: " ++ (KayoCanon.kCanon a2)), ("struct_fields: " ++ (KayoCanon.kCanon a7)), ("tapes_groups: " ++ (KayoCanon.kCanon a8)), ("tokens_groups: " ++ (KayoCanon.kCanon a9))] ++ "})"
instance : KayoCanon EvalWorld := ⟨__kayo_canon_EvalWorld⟩
instance : Repr EvalWorld where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_EvalWorld (x y : EvalWorld) : Bool :=
  match x, y with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12, .mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3) && (a4 == b4) && (a5 == b5) && (a6 == b6) && (a7 == b7) && (a8 == b8) && (a9 == b9) && (a10 == b10) && (a11 == b11) && (a12 == b12)
instance : BEq EvalWorld := ⟨__kayo_eq_EvalWorld⟩
inductive KAttr where
  | Flag : String → KAttr
  | Arg : String → String → KAttr
  | Decreases : KExpr → KAttr
def __kayo_canon_KAttr (x : KAttr) : String :=
  match x with
  | .Flag a0 => "ctor(KAttr::Flag(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Arg a0 a1 => "ctor(KAttr::Arg(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Decreases a0 => "ctor(KAttr::Decreases(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KAttr := ⟨__kayo_canon_KAttr⟩
instance : Repr KAttr where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KAttr (x y : KAttr) : Bool :=
  match x, y with
  | .Flag a0, .Flag b0 => (a0 == b0)
  | .Arg a0 a1, .Arg b0 b1 => (a0 == b0) && (a1 == b1)
  | .Decreases a0, .Decreases b0 => (a0 == b0)
  | _, _ => false
instance : BEq KAttr := ⟨__kayo_eq_KAttr⟩
inductive KOptTypeParams where
  | None : KOptTypeParams
  | Some : KIdList → KOptTypeParams
def __kayo_canon_KOptTypeParams (x : KOptTypeParams) : String :=
  match x with
  | .None => "ctor(KOptTypeParams::None" ++ String.intercalate ", " [] ++ ")"
  | .Some a0 => "ctor(KOptTypeParams::Some(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KOptTypeParams := ⟨__kayo_canon_KOptTypeParams⟩
instance : Repr KOptTypeParams where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KOptTypeParams (x y : KOptTypeParams) : Bool :=
  match x, y with
  | .None, .None => true
  | .Some a0, .Some b0 => (a0 == b0)
  | _, _ => false
instance : BEq KOptTypeParams := ⟨__kayo_eq_KOptTypeParams⟩
inductive KFnDecl where
  | Fn : (List KAttr) → String → KOptTypeParams → KParamList → KType → (Option KExpr) → KBlock → KFnDecl
  | PartialFn : (List KAttr) → String → KOptTypeParams → KParamList → KType → (Option KExpr) → KBlock → KFnDecl
def __kayo_canon_KFnDecl (x : KFnDecl) : String :=
  match x with
  | .Fn a0 a1 a2 a3 a4 a5 a6 => "ctor(KFnDecl::Fn(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4), (KayoCanon.kCanon a5), (KayoCanon.kCanon a6)] ++ "))"
  | .PartialFn a0 a1 a2 a3 a4 a5 a6 => "ctor(KFnDecl::PartialFn(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4), (KayoCanon.kCanon a5), (KayoCanon.kCanon a6)] ++ "))"
instance : KayoCanon KFnDecl := ⟨__kayo_canon_KFnDecl⟩
instance : Repr KFnDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KFnDecl (x y : KFnDecl) : Bool :=
  match x, y with
  | .Fn a0 a1 a2 a3 a4 a5 a6, .Fn b0 b1 b2 b3 b4 b5 b6 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3) && (a4 == b4) && (a5 == b5) && (a6 == b6)
  | .PartialFn a0 a1 a2 a3 a4 a5 a6, .PartialFn b0 b1 b2 b3 b4 b5 b6 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3) && (a4 == b4) && (a5 == b5) && (a6 == b6)
  | _, _ => false
instance : BEq KFnDecl := ⟨__kayo_eq_KFnDecl⟩
inductive KQualCtor where
  | Ctor : String → String → KQualCtor
def __kayo_canon_KQualCtor (x : KQualCtor) : String :=
  match x with
  | .Ctor a0 a1 => "ctor(KQualCtor::Ctor(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KQualCtor := ⟨__kayo_canon_KQualCtor⟩
instance : Repr KQualCtor where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KQualCtor (x y : KQualCtor) : Bool :=
  match x, y with
  | .Ctor a0 a1, .Ctor b0 b1 => (a0 == b0) && (a1 == b1)
instance : BEq KQualCtor := ⟨__kayo_eq_KQualCtor⟩
inductive KQualCtorList where
  | Single : KQualCtor → KQualCtorList
  | Cons : KQualCtor → KQualCtorList → KQualCtorList
mutual
def __kayo_canon_KQualCtorList (x : KQualCtorList) : String :=
  match x with
  | .Single a0 => "ctor(KQualCtorList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KQualCtorList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KQualCtorList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KQualCtorList := ⟨__kayo_canon_KQualCtorList⟩
instance : Repr KQualCtorList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KQualCtorList (x y : KQualCtorList) : Bool :=
  match x, y with
  | .Single a0, .Single b0 => (a0 == b0)
  | .Cons a0 a1, .Cons b0 b1 => (a0 == b0) && (__kayo_eq_KQualCtorList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KQualCtorList := ⟨__kayo_eq_KQualCtorList⟩
inductive KPrecLevel where
  | Left : KQualCtorList → KPrecLevel
  | Right : KQualCtorList → KPrecLevel
  | NonAssoc : KQualCtorList → KPrecLevel
  | Default : KQualCtorList → KPrecLevel
def __kayo_canon_KPrecLevel (x : KPrecLevel) : String :=
  match x with
  | .Left a0 => "ctor(KPrecLevel::Left(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Right a0 => "ctor(KPrecLevel::Right(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .NonAssoc a0 => "ctor(KPrecLevel::NonAssoc(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Default a0 => "ctor(KPrecLevel::Default(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KPrecLevel := ⟨__kayo_canon_KPrecLevel⟩
instance : Repr KPrecLevel where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KPrecLevel (x y : KPrecLevel) : Bool :=
  match x, y with
  | .Left a0, .Left b0 => (a0 == b0)
  | .Right a0, .Right b0 => (a0 == b0)
  | .NonAssoc a0, .NonAssoc b0 => (a0 == b0)
  | .Default a0, .Default b0 => (a0 == b0)
  | _, _ => false
instance : BEq KPrecLevel := ⟨__kayo_eq_KPrecLevel⟩
mutual
inductive KGrammarIdentTail where
  | NonTermBlock : String → (List KGrammarItemDecl) → KGrammarIdentTail
  | NonTermBlockSelf : (List KGrammarItemDecl) → KGrammarIdentTail
  | TokCapRule : String → (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
  | TypedOneRule : String → (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
  | TypedOptRule : String → (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
  | TypedMany0Rule : String → (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
  | TypedMany1Rule : String → (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
  | TypedSep0Rule : String → String → (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
  | TypedSep1Rule : String → String → (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
  | NonTermRule : (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
inductive KGrammarItemDecl where
  | InlineToken : (List KAttr) → String → (Option KType) → String → KGrammarItemDecl
  | Precedence : (List KPrecLevel) → KGrammarItemDecl
  | RuleEmpty : KGrammarRhs → KGrammarItemDecl
  | RuleLead : KGrammarSym → (List KGrammarSym) → KGrammarRhs → KGrammarItemDecl
  | IdentRule : String → KGrammarIdentTail → KGrammarItemDecl
end
mutual
def __kayo_canon_KGrammarIdentTail (x : KGrammarIdentTail) : String :=
  match x with
  | .NonTermBlock a0 a1 => "ctor(KGrammarIdentTail::NonTermBlock(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), ("list([" ++ String.intercalate ", " (__kayo_canon_KGrammarIdentTail_nested0 a1) ++ "])" )] ++ "))"
  | .NonTermBlockSelf a0 => "ctor(KGrammarIdentTail::NonTermBlockSelf(" ++ String.intercalate ", " [("list([" ++ String.intercalate ", " (__kayo_canon_KGrammarIdentTail_nested0 a0) ++ "])" )] ++ "))"
  | .TokCapRule a0 a1 a2 => "ctor(KGrammarIdentTail::TokCapRule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .TypedOneRule a0 a1 a2 => "ctor(KGrammarIdentTail::TypedOneRule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .TypedOptRule a0 a1 a2 => "ctor(KGrammarIdentTail::TypedOptRule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .TypedMany0Rule a0 a1 a2 => "ctor(KGrammarIdentTail::TypedMany0Rule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .TypedMany1Rule a0 a1 a2 => "ctor(KGrammarIdentTail::TypedMany1Rule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .TypedSep0Rule a0 a1 a2 a3 => "ctor(KGrammarIdentTail::TypedSep0Rule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .TypedSep1Rule a0 a1 a2 a3 => "ctor(KGrammarIdentTail::TypedSep1Rule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .NonTermRule a0 a1 => "ctor(KGrammarIdentTail::NonTermRule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
termination_by structural x
def __kayo_canon_KGrammarItemDecl (x : KGrammarItemDecl) : String :=
  match x with
  | .InlineToken a0 a1 a2 a3 => "ctor(KGrammarItemDecl::InlineToken(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .Precedence a0 => "ctor(KGrammarItemDecl::Precedence(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .RuleEmpty a0 => "ctor(KGrammarItemDecl::RuleEmpty(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .RuleLead a0 a1 a2 => "ctor(KGrammarItemDecl::RuleLead(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .IdentRule a0 a1 => "ctor(KGrammarItemDecl::IdentRule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KGrammarIdentTail a1)] ++ "))"
termination_by structural x
def __kayo_canon_KGrammarIdentTail_nested0 (x : (List KGrammarItemDecl)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_KGrammarItemDecl a) :: __kayo_canon_KGrammarIdentTail_nested0 xs
termination_by structural x
end
instance : KayoCanon KGrammarIdentTail := ⟨__kayo_canon_KGrammarIdentTail⟩
instance : Repr KGrammarIdentTail where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KGrammarItemDecl := ⟨__kayo_canon_KGrammarItemDecl⟩
instance : Repr KGrammarItemDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KGrammarIdentTail (x y : KGrammarIdentTail) : Bool :=
  match x, y with
  | .NonTermBlock a0 a1, .NonTermBlock b0 b1 => (a0 == b0) && (__kayo_eq_KGrammarIdentTail_nested0 a1 b1)
  | .NonTermBlockSelf a0, .NonTermBlockSelf b0 => (__kayo_eq_KGrammarIdentTail_nested0 a0 b0)
  | .TokCapRule a0 a1 a2, .TokCapRule b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .TypedOneRule a0 a1 a2, .TypedOneRule b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .TypedOptRule a0 a1 a2, .TypedOptRule b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .TypedMany0Rule a0 a1 a2, .TypedMany0Rule b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .TypedMany1Rule a0 a1 a2, .TypedMany1Rule b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .TypedSep0Rule a0 a1 a2 a3, .TypedSep0Rule b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
  | .TypedSep1Rule a0 a1 a2 a3, .TypedSep1Rule b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
  | .NonTermRule a0 a1, .NonTermRule b0 b1 => (a0 == b0) && (a1 == b1)
  | _, _ => false
termination_by structural x
def __kayo_eq_KGrammarItemDecl (x y : KGrammarItemDecl) : Bool :=
  match x, y with
  | .InlineToken a0 a1 a2 a3, .InlineToken b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
  | .Precedence a0, .Precedence b0 => (a0 == b0)
  | .RuleEmpty a0, .RuleEmpty b0 => (a0 == b0)
  | .RuleLead a0 a1 a2, .RuleLead b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .IdentRule a0 a1, .IdentRule b0 b1 => (a0 == b0) && (__kayo_eq_KGrammarIdentTail a1 b1)
  | _, _ => false
termination_by structural x
def __kayo_eq_KGrammarIdentTail_nested0 (x y : (List KGrammarItemDecl)) : Bool :=
  match x, y with
  | [], [] => true
  | a :: xs, b :: ys => (__kayo_eq_KGrammarItemDecl a b) && __kayo_eq_KGrammarIdentTail_nested0 xs ys
  | _, _ => false
termination_by structural x
end
instance : BEq KGrammarIdentTail := ⟨__kayo_eq_KGrammarIdentTail⟩
instance : BEq KGrammarItemDecl := ⟨__kayo_eq_KGrammarItemDecl⟩
inductive KHookBind where
  | Bind : String → String → KExprList → KExpr → KHookBind
def __kayo_canon_KHookBind (x : KHookBind) : String :=
  match x with
  | .Bind a0 a1 a2 a3 => "ctor(KHookBind::Bind(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
instance : KayoCanon KHookBind := ⟨__kayo_canon_KHookBind⟩
instance : Repr KHookBind where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KHookBind (x y : KHookBind) : Bool :=
  match x, y with
  | .Bind a0 a1 a2 a3, .Bind b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
instance : BEq KHookBind := ⟨__kayo_eq_KHookBind⟩
inductive KHookBindList where
  | Nil : KHookBindList
  | Single : KHookBind → KHookBindList
  | Cons : KHookBind → KHookBindList → KHookBindList
mutual
def __kayo_canon_KHookBindList (x : KHookBindList) : String :=
  match x with
  | .Nil => "ctor(KHookBindList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KHookBindList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KHookBindList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KHookBindList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KHookBindList := ⟨__kayo_canon_KHookBindList⟩
instance : Repr KHookBindList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KHookBindList (x y : KHookBindList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (a0 == b0)
  | .Cons a0 a1, .Cons b0 b1 => (a0 == b0) && (__kayo_eq_KHookBindList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KHookBindList := ⟨__kayo_eq_KHookBindList⟩
inductive KLawDecl where
  | Law : String → KLawBody → KLawDecl
def __kayo_canon_KLawDecl (x : KLawDecl) : String :=
  match x with
  | .Law a0 a1 => "ctor(KLawDecl::Law(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KLawDecl := ⟨__kayo_canon_KLawDecl⟩
instance : Repr KLawDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KLawDecl (x y : KLawDecl) : Bool :=
  match x, y with
  | .Law a0 a1, .Law b0 b1 => (a0 == b0) && (a1 == b1)
instance : BEq KLawDecl := ⟨__kayo_eq_KLawDecl⟩
inductive KHookItem where
  | FnSig : String → KParamList → KType → KHookItem
  | Law : KLawDecl → KHookItem
def __kayo_canon_KHookItem (x : KHookItem) : String :=
  match x with
  | .FnSig a0 a1 a2 => "ctor(KHookItem::FnSig(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .Law a0 => "ctor(KHookItem::Law(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KHookItem := ⟨__kayo_canon_KHookItem⟩
instance : Repr KHookItem where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KHookItem (x y : KHookItem) : Bool :=
  match x, y with
  | .FnSig a0 a1 a2, .FnSig b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .Law a0, .Law b0 => (a0 == b0)
  | _, _ => false
instance : BEq KHookItem := ⟨__kayo_eq_KHookItem⟩
inductive KMachineDecl where
  | Machine : String → (Option KIdList) → (Option String) → (Option String) → (List KMachineItem) → KMachineDecl
def __kayo_canon_KMachineDecl (x : KMachineDecl) : String :=
  match x with
  | .Machine a0 a1 a2 a3 a4 => "ctor(KMachineDecl::Machine(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4)] ++ "))"
instance : KayoCanon KMachineDecl := ⟨__kayo_canon_KMachineDecl⟩
instance : Repr KMachineDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KMachineDecl (x y : KMachineDecl) : Bool :=
  match x, y with
  | .Machine a0 a1 a2 a3 a4, .Machine b0 b1 b2 b3 b4 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3) && (a4 == b4)
instance : BEq KMachineDecl := ⟨__kayo_eq_KMachineDecl⟩
inductive KMappingArmList where
  | Nil : KMappingArmList
  | Single : KMappingArm → KMappingArmList
  | Cons : KMappingArm → KMappingArmList → KMappingArmList
mutual
def __kayo_canon_KMappingArmList (x : KMappingArmList) : String :=
  match x with
  | .Nil => "ctor(KMappingArmList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KMappingArmList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KMappingArmList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KMappingArmList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KMappingArmList := ⟨__kayo_canon_KMappingArmList⟩
instance : Repr KMappingArmList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KMappingArmList (x y : KMappingArmList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (a0 == b0)
  | .Cons a0 a1, .Cons b0 b1 => (a0 == b0) && (__kayo_eq_KMappingArmList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KMappingArmList := ⟨__kayo_eq_KMappingArmList⟩
inductive KTestDecl where
  | Test : String → (Option KHookBindList) → KBlock → KTestDecl
def __kayo_canon_KTestDecl (x : KTestDecl) : String :=
  match x with
  | .Test a0 a1 a2 => "ctor(KTestDecl::Test(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
instance : KayoCanon KTestDecl := ⟨__kayo_canon_KTestDecl⟩
instance : Repr KTestDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KTestDecl (x y : KTestDecl) : Bool :=
  match x, y with
  | .Test a0 a1 a2, .Test b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
instance : BEq KTestDecl := ⟨__kayo_eq_KTestDecl⟩
inductive KTokenDecl where
  | Spread : String → KTokenDecl
  | Token : (List KAttr) → String → (Option KType) → String → KTokenDecl
def __kayo_canon_KTokenDecl (x : KTokenDecl) : String :=
  match x with
  | .Spread a0 => "ctor(KTokenDecl::Spread(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Token a0 a1 a2 a3 => "ctor(KTokenDecl::Token(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
instance : KayoCanon KTokenDecl := ⟨__kayo_canon_KTokenDecl⟩
instance : Repr KTokenDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KTokenDecl (x y : KTokenDecl) : Bool :=
  match x, y with
  | .Spread a0, .Spread b0 => (a0 == b0)
  | .Token a0 a1 a2 a3, .Token b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
  | _, _ => false
instance : BEq KTokenDecl := ⟨__kayo_eq_KTokenDecl⟩
inductive KTokenDeclList where
  | Nil : KTokenDeclList
  | Single : KTokenDecl → KTokenDeclList
  | Cons : KTokenDecl → KTokenDeclList → KTokenDeclList
mutual
def __kayo_canon_KTokenDeclList (x : KTokenDeclList) : String :=
  match x with
  | .Nil => "ctor(KTokenDeclList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KTokenDeclList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KTokenDeclList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KTokenDeclList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KTokenDeclList := ⟨__kayo_canon_KTokenDeclList⟩
instance : Repr KTokenDeclList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KTokenDeclList (x y : KTokenDeclList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (a0 == b0)
  | .Cons a0 a1, .Cons b0 b1 => (a0 == b0) && (__kayo_eq_KTokenDeclList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KTokenDeclList := ⟨__kayo_eq_KTokenDeclList⟩
inductive KTopItem where
  | Import : String → KIdList → KTopItem
  | Const : String → KType → KExpr → KTopItem
  | Struct : String → KOptTypeParams → KFieldDeclList → KTopItem
  | LinearStruct : String → KOptTypeParams → KFieldDeclList → KTopItem
  | AffineStruct : String → KOptTypeParams → KFieldDeclList → KTopItem
  | Enum : String → KOptTypeParams → KVariantList → KTopItem
  | Fn : KFnDecl → KTopItem
  | TapesGroup : String → KTapeDeclList → KTopItem
  | Machine : KMachineDecl → KTopItem
  | Effect : String → (List KHookItem) → KTopItem
  | Law : KLawDecl → KTopItem
  | Mapping : String → KType → KType → KMappingArmList → KTopItem
  | TokensGroup : String → KTokenDeclList → KTopItem
  | Grammar : String → String → String → (List KGrammarItemDecl) → KTopItem
  | Query : String → KParamList → KType → KBlock → KTopItem
  | Pub : KTopItem → KTopItem
mutual
def __kayo_canon_KTopItem (x : KTopItem) : String :=
  match x with
  | .Import a0 a1 => "ctor(KTopItem::Import(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Const a0 a1 a2 => "ctor(KTopItem::Const(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .Struct a0 a1 a2 => "ctor(KTopItem::Struct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .LinearStruct a0 a1 a2 => "ctor(KTopItem::LinearStruct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .AffineStruct a0 a1 a2 => "ctor(KTopItem::AffineStruct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .Enum a0 a1 a2 => "ctor(KTopItem::Enum(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .Fn a0 => "ctor(KTopItem::Fn(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .TapesGroup a0 a1 => "ctor(KTopItem::TapesGroup(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Machine a0 => "ctor(KTopItem::Machine(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Effect a0 a1 => "ctor(KTopItem::Effect(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Law a0 => "ctor(KTopItem::Law(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Mapping a0 a1 a2 a3 => "ctor(KTopItem::Mapping(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .TokensGroup a0 a1 => "ctor(KTopItem::TokensGroup(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Grammar a0 a1 a2 a3 => "ctor(KTopItem::Grammar(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .Query a0 a1 a2 a3 => "ctor(KTopItem::Query(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .Pub a0 => "ctor(KTopItem::Pub(" ++ String.intercalate ", " [(__kayo_canon_KTopItem a0)] ++ "))"
termination_by structural x
end
instance : KayoCanon KTopItem := ⟨__kayo_canon_KTopItem⟩
instance : Repr KTopItem where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KTopItem (x y : KTopItem) : Bool :=
  match x, y with
  | .Import a0 a1, .Import b0 b1 => (a0 == b0) && (a1 == b1)
  | .Const a0 a1 a2, .Const b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .Struct a0 a1 a2, .Struct b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .LinearStruct a0 a1 a2, .LinearStruct b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .AffineStruct a0 a1 a2, .AffineStruct b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .Enum a0 a1 a2, .Enum b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .Fn a0, .Fn b0 => (a0 == b0)
  | .TapesGroup a0 a1, .TapesGroup b0 b1 => (a0 == b0) && (a1 == b1)
  | .Machine a0, .Machine b0 => (a0 == b0)
  | .Effect a0 a1, .Effect b0 b1 => (a0 == b0) && (a1 == b1)
  | .Law a0, .Law b0 => (a0 == b0)
  | .Mapping a0 a1 a2 a3, .Mapping b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
  | .TokensGroup a0 a1, .TokensGroup b0 b1 => (a0 == b0) && (a1 == b1)
  | .Grammar a0 a1 a2 a3, .Grammar b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
  | .Query a0 a1 a2 a3, .Query b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
  | .Pub a0, .Pub b0 => (__kayo_eq_KTopItem a0 b0)
  | _, _ => false
termination_by structural x
end
instance : BEq KTopItem := ⟨__kayo_eq_KTopItem⟩
inductive KProgram where
  | Program : (List KTopItem) → (List KTestDecl) → KProgram
def __kayo_canon_KProgram (x : KProgram) : String :=
  match x with
  | .Program a0 a1 => "ctor(KProgram::Program(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KProgram := ⟨__kayo_canon_KProgram⟩
instance : Repr KProgram where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KProgram (x y : KProgram) : Bool :=
  match x, y with
  | .Program a0 a1, .Program b0 b1 => (a0 == b0) && (a1 == b1)
instance : BEq KProgram := ⟨__kayo_eq_KProgram⟩
inductive MPat where
  | Wild : MPat
  | Ctor : String → (List MPat) → MPat
  | Rec : String → (List (String × MPat)) → MPat
mutual
def __kayo_canon_MPat (x : MPat) : String :=
  match x with
  | .Wild => "ctor(MPat::Wild" ++ String.intercalate ", " [] ++ ")"
  | .Ctor a0 a1 => "ctor(MPat::Ctor(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), ("list([" ++ String.intercalate ", " (__kayo_canon_MPat_nested0 a1) ++ "])" )] ++ "))"
  | .Rec a0 a1 => "ctor(MPat::Rec(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), ("list([" ++ String.intercalate ", " (__kayo_canon_MPat_nested1 a1) ++ "])" )] ++ "))"
termination_by structural x
def __kayo_canon_MPat_nested0 (x : (List MPat)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_MPat a) :: __kayo_canon_MPat_nested0 xs
termination_by structural x
def __kayo_canon_MPat_nested1 (x : (List (String × MPat))) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_MPat_nested2 a) :: __kayo_canon_MPat_nested1 xs
termination_by structural x
def __kayo_canon_MPat_nested2 (x : (String × MPat)) : String :=
  match x with
  | (a,c) => "tuple(" ++ (KayoCanon.kCanon a) ++ ", " ++ (__kayo_canon_MPat c) ++ ")"
termination_by structural x
end
instance : KayoCanon MPat := ⟨__kayo_canon_MPat⟩
instance : Repr MPat where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_MPat (x y : MPat) : Bool :=
  match x, y with
  | .Wild, .Wild => true
  | .Ctor a0 a1, .Ctor b0 b1 => (a0 == b0) && (__kayo_eq_MPat_nested0 a1 b1)
  | .Rec a0 a1, .Rec b0 b1 => (a0 == b0) && (__kayo_eq_MPat_nested1 a1 b1)
  | _, _ => false
termination_by structural x
def __kayo_eq_MPat_nested0 (x y : (List MPat)) : Bool :=
  match x, y with
  | [], [] => true
  | a :: xs, b :: ys => (__kayo_eq_MPat a b) && __kayo_eq_MPat_nested0 xs ys
  | _, _ => false
termination_by structural x
def __kayo_eq_MPat_nested1 (x y : (List (String × MPat))) : Bool :=
  match x, y with
  | [], [] => true
  | a :: xs, b :: ys => (__kayo_eq_MPat_nested2 a b) && __kayo_eq_MPat_nested1 xs ys
  | _, _ => false
termination_by structural x
def __kayo_eq_MPat_nested2 (x y : (String × MPat)) : Bool :=
  match x, y with
  | (a,c), (b,d) => (a == b) && (__kayo_eq_MPat c d)
termination_by structural x
end
instance : BEq MPat := ⟨__kayo_eq_MPat⟩
inductive RuleFireResult where
  | Fired : KVal → KVal → RuleFireResult
  | NotEnabled : RuleFireResult
  | Refused : String → RuleFireResult
def __kayo_canon_RuleFireResult (x : RuleFireResult) : String :=
  match x with
  | .Fired a0 a1 => "ctor(RuleFireResult::Fired(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .NotEnabled => "ctor(RuleFireResult::NotEnabled" ++ String.intercalate ", " [] ++ ")"
  | .Refused a0 => "ctor(RuleFireResult::Refused(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon RuleFireResult := ⟨__kayo_canon_RuleFireResult⟩
instance : Repr RuleFireResult where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_RuleFireResult (x y : RuleFireResult) : Bool :=
  match x, y with
  | .Fired a0 a1, .Fired b0 b1 => (a0 == b0) && (a1 == b1)
  | .NotEnabled, .NotEnabled => true
  | .Refused a0, .Refused b0 => (a0 == b0)
  | _, _ => false
instance : BEq RuleFireResult := ⟨__kayo_eq_RuleFireResult⟩
inductive SubValShape where
  | Plain : SubValShape
  | Sub : String → (List String) → SubValShape
  | OptSub : String → (List String) → SubValShape
  | Tuple : (List SubValShape) → SubValShape
  | OptTuple : (List SubValShape) → SubValShape
  | MapOf : String → SubValShape
  | PoolOf : String → SubValShape
mutual
def __kayo_canon_SubValShape (x : SubValShape) : String :=
  match x with
  | .Plain => "ctor(SubValShape::Plain" ++ String.intercalate ", " [] ++ ")"
  | .Sub a0 a1 => "ctor(SubValShape::Sub(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .OptSub a0 a1 => "ctor(SubValShape::OptSub(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Tuple a0 => "ctor(SubValShape::Tuple(" ++ String.intercalate ", " [("list([" ++ String.intercalate ", " (__kayo_canon_SubValShape_nested0 a0) ++ "])" )] ++ "))"
  | .OptTuple a0 => "ctor(SubValShape::OptTuple(" ++ String.intercalate ", " [("list([" ++ String.intercalate ", " (__kayo_canon_SubValShape_nested0 a0) ++ "])" )] ++ "))"
  | .MapOf a0 => "ctor(SubValShape::MapOf(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .PoolOf a0 => "ctor(SubValShape::PoolOf(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
termination_by structural x
def __kayo_canon_SubValShape_nested0 (x : (List SubValShape)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_SubValShape a) :: __kayo_canon_SubValShape_nested0 xs
termination_by structural x
end
instance : KayoCanon SubValShape := ⟨__kayo_canon_SubValShape⟩
instance : Repr SubValShape where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_SubValShape (x y : SubValShape) : Bool :=
  match x, y with
  | .Plain, .Plain => true
  | .Sub a0 a1, .Sub b0 b1 => (a0 == b0) && (a1 == b1)
  | .OptSub a0 a1, .OptSub b0 b1 => (a0 == b0) && (a1 == b1)
  | .Tuple a0, .Tuple b0 => (__kayo_eq_SubValShape_nested0 a0 b0)
  | .OptTuple a0, .OptTuple b0 => (__kayo_eq_SubValShape_nested0 a0 b0)
  | .MapOf a0, .MapOf b0 => (a0 == b0)
  | .PoolOf a0, .PoolOf b0 => (a0 == b0)
  | _, _ => false
termination_by structural x
def __kayo_eq_SubValShape_nested0 (x y : (List SubValShape)) : Bool :=
  match x, y with
  | [], [] => true
  | a :: xs, b :: ys => (__kayo_eq_SubValShape a b) && __kayo_eq_SubValShape_nested0 xs ys
  | _, _ => false
termination_by structural x
end
instance : BEq SubValShape := ⟨__kayo_eq_SubValShape⟩
inductive WhereOutcome where
  | Matched : (KayoMap String KVal) → KVal → KVal → WhereOutcome
  | Rollback : WhereOutcome
  | Refused : String → WhereOutcome
def __kayo_canon_WhereOutcome (x : WhereOutcome) : String :=
  match x with
  | .Matched a0 a1 a2 => "ctor(WhereOutcome::Matched(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .Rollback => "ctor(WhereOutcome::Rollback" ++ String.intercalate ", " [] ++ ")"
  | .Refused a0 => "ctor(WhereOutcome::Refused(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon WhereOutcome := ⟨__kayo_canon_WhereOutcome⟩
instance : Repr WhereOutcome where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_WhereOutcome (x y : WhereOutcome) : Bool :=
  match x, y with
  | .Matched a0 a1 a2, .Matched b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .Rollback, .Rollback => true
  | .Refused a0, .Refused b0 => (a0 == b0)
  | _, _ => false
instance : BEq WhereOutcome := ⟨__kayo_eq_WhereOutcome⟩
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
structure __KayoHooks where
  __dummy : Unit := ()
  deriving Repr

def __KayoHooks.empty : __KayoHooks := {}


end KayoSpec
run_cmd if (← IO.getEnv "KAYO_HEARTBEATS").isSome then IO.println s!"heartbeats {(← IO.getNumHeartbeats) / 1000}"
