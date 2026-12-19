import KayoBridge.RuleSim

namespace KayoBridge
open KoreLean

structure KoreModel where
  op : String → List Pat → Pat

namespace KoreModel

def number : Pat → Nat
  | .app _ [_, .dv _ s] => (s.toNat?).getD 0
  | _ => 0

@[simp] theorem number_int (w n : Nat) : number (valInt w n) = n := by
  change (toString (Int.ofNat n) |>.toNat?).getD 0 = n
  rw [Int.toString_eq_repr]
  change n.repr.toNat?.getD 0 = n
  rw [Nat.toNat?_repr]
  rfl

def overflow := ctor "LblAbr" [ctor "LblRefused" [strDV "int-overflow"]]

def underflow := ctor "LblAbr" [ctor "LblRefused" [strDV "int-underflow"]]

def width : Pat → Nat
  | .app _ [.dv _ w, _] => w.toNat?.getD 3
  | _ => 3

theorem width_int (w : Nat) (n : Int) : width (valInt w n) = w := by
  change (toString (Int.ofNat w) |>.toNat?).getD 3 = w
  rw [Int.toString_eq_repr]
  change w.repr.toNat?.getD 3 = w
  rw [Nat.toNat?_repr]
  rfl

def limit : Nat → Nat
  | 0 => 255
  | 1 => 65535
  | 2 => 4294967295
  | _ => 18446744073709551615

def add (x y : Pat) : Pat :=
  let n := number x + number y
  if n > limit (width x) then overflow else valInt (width x) n

def mul (x y : Pat) : Pat :=
  let n := number x * number y
  if n > limit (width x) then overflow else valInt (width x) n

def sub (x y : Pat) : Pat :=
  if number x < number y then underflow else valInt (width x) (number x - number y : Nat)

def wrap : List Pat → Pat
  | [.app _ [x, .app _ [y, _]], _] => valInt 0 ((number x + number y) % 256)
  | _ => valUnit

def targetWidth : Pat → Nat
  | .app _ [w] => if w = intDV 0 then 0 else if w = intDV 1 then 1 else if w = intDV 2 then 2 else 3
  | _ => 3

def coerceInt (p : Pat) (target : Nat := 3) : Pat :=
  match p with
  | .app ⟨"LblVInt", []⟩ [w, x] => ctor "LblVInt" [if w = intDV 6 then intDV target else w, x]
  | p => p

def equalValue (x y : Pat) : Bool :=
  match y with
  | .app ⟨"LblVInt", []⟩ _ => decide (number x = number y)
  | _ => decide (x = y)

theorem equal_int (x : Pat) (w : Nat) (n : Int) :
    equalValue x (valInt w n) = decide (number x = number (valInt w n)) := rfl

theorem equal_ctor (a b c d : String) (xs ys : Pat) :
    equalValue (valCtor a b xs) (valCtor c d ys) =
      decide (valCtor a b xs = valCtor c d ys) := rfl

def apply (M : KoreModel) (f : String) (xs : List Pat) : Pat :=
  match f with
  | "LblBGt" => valBool (decide (number (xs[0]?.getD valUnit) > number (xs[1]?.getD valUnit)))
  | "LblBGe" => valBool (decide (number (xs[0]?.getD valUnit) ≥ number (xs[1]?.getD valUnit)))
  | "LblBLt" => valBool (decide (number (xs[0]?.getD valUnit) < number (xs[1]?.getD valUnit)))
  | "LblBLe" => valBool (decide (number (xs[0]?.getD valUnit) ≤ number (xs[1]?.getD valUnit)))
  | "LblBEq" => valBool (equalValue (xs[0]?.getD valUnit) (xs[1]?.getD valUnit))
  | "LblBAdd" => add (xs[0]?.getD valUnit) (xs[1]?.getD valUnit)
  | "LblBSub" => sub (xs[0]?.getD valUnit) (xs[1]?.getD valUnit)
  | "LblBMul" => mul (xs[0]?.getD valUnit) (xs[1]?.getD valUnit)
  | "LblCo" => coerceInt (xs[1]?.getD valUnit) (targetWidth (xs[0]?.getD valUnit))
  | "LblWL" => ctor "LblLCons" xs
  | "LblQC'U8'wrapping-5f-add" => wrap xs
  | "LblMCfg" | "LblMHalt" | "LblMErr" | "LblStepOk" | "LblStepStuck" | "LblAbr"
  | "LblPropNone" | "LblRefused" | "LblFCons" | "LblFNil" | "LblLCons" | "LblLNil" | "LblVList"
  | "LblVCtor" | "LblVCtorS" | "LblVSome" | "LblVNone" | "LblVUnit" | "LblVInt"
  | "LblVBool" | "LblHNil" | "LblTyW" => ctor f xs
  | _ => M.op f xs

def logic (M : KoreModel) (R : KSort → Pat → Pat → Prop) : KoreLean.Model where
  Val := Pat
  carrier := fun _ _ => True
  token := fun s v p => p = .dv s v
  rel := fun h xs p => p = M.apply h.name xs
  step := R

theorem co_val (w target : Nat) (n : Int) (h : w ≠ 6) :
    coerceInt (valInt w n) target = valInt w n := by
  simp [coerceInt, valInt, ctor, intDV_inj]; omega

theorem co_lit (n : Int) (w : Nat) : coerceInt (valInt 6 n) w = valInt w n := rfl
theorem co_overflow (w : Nat) : coerceInt overflow w = ctor "LblAbr" [ctor "LblRefused" [strDV "int-overflow"]] := rfl
theorem co_underflow (w : Nat) : coerceInt underflow w = ctor "LblAbr" [ctor "LblRefused" [strDV "int-underflow"]] := rfl
theorem wrap_add (a b h : Pat) (w : Nat) :
    coerceInt (wrap [listCons a (listCons b listNil), h]) w =
      valInt 0 ((number a + number b) % 256 : Nat) := rfl

end KoreModel

inductive EqTerm where
  | var (name sort : String)
  | dv (sort value : String)
  | app (name : String) (args : List EqTerm)
  deriving Inhabited

namespace EqTerm

abbrev Env := Var → Pat
def key (n t : String) : Var := ⟨n, .app t [], false⟩

mutual
  def eval (f : String → List Pat → Pat) (ρ : Env) : EqTerm → Pat
    | .var n t => ρ (key n t)
    | .dv t v => .dv (.app t []) v
    | .app n xs => f n (evalArgs f ρ xs)
  def evalArgs (f : String → List Pat → Pat) (ρ : Env) : List EqTerm → List Pat
    | [] => []
    | x :: xs => eval f ρ x :: evalArgs f ρ xs
end

def pat := eval ctor Pat.var
def pats := evalArgs ctor Pat.var

variable (M : KoreModel) (R : KSort → Pat → Pat → Prop) (σ : SortEnv)
  (ρ : Valuation (M.logic R))

mutual
  theorem denote (e : EqTerm) (z : Pat) :
      (M.logic R).denote σ ρ e.pat z ↔ z = e.eval M.apply ρ.elem := by
    cases e with
    | var => rfl
    | dv => rfl
    | app n xs =>
      change (∃ vs, (M.logic R).denoteArgs σ ρ (pats xs) vs ∧ z = M.apply n vs) ↔ _
      constructor
      · rintro ⟨vs,h,rfl⟩
        exact congrArg (M.apply n) ((denoteArgs xs vs).mp h)
      · intro h
        exact ⟨_, (denoteArgs xs _).mpr rfl, h⟩
  theorem denoteArgs (es : List EqTerm) (zs : List Pat) :
      (M.logic R).denoteArgs σ ρ (pats es) zs ↔ zs = evalArgs M.apply ρ.elem es := by
    cases es with
    | nil => rfl
    | cons e es =>
      change (∃ v vs, zs = v :: vs ∧ (M.logic R).denote σ ρ e.pat v ∧
        (M.logic R).denoteArgs σ ρ (pats es) vs) ↔ _
      simp [denote, denoteArgs, evalArgs]
end

mutual
  def bind (ρ : Env) : EqTerm → Pat → Env
    | .var n t, p => fun x => if x = key n t then p else ρ x
    | .app _ xs, .app _ ps => bindArgs ρ xs ps
    | _, _ => ρ
  def bindArgs (ρ : Env) : List EqTerm → List Pat → Env
    | x :: xs, p :: ps => bindArgs (bind ρ x p) xs ps
    | _, _ => ρ
end

end EqTerm

open EqTerm

structure EmittedEq where
  priority : Option Nat
  args : List EqTerm
  rhs : EqTerm
  deriving Inhabited

structure EqGroup where
  name : String
  sort : KSort
  clauses : List EmittedEq
  deriving Inhabited

abbrev EmittedEqSet := List EqGroup

def EmittedEq.formula (e : EmittedEq) (g : EqGroup) : Formula :=
  let r := KSort.var "R"
  let attrs := match e.priority with
    | some n => [ctor "priority" [.lit (toString n)]]
    | none => [ctor "owise" []]
  ⟨["R"], .bin .imp r (.top r) (.cmp .eq g.sort r (ctor g.name (pats e.args)) e.rhs.pat), attrs⟩

def EmittedEq.inputs (e : EmittedEq) (M : KoreModel) (ρ : Env) := evalArgs M.apply ρ e.args

def EmittedEq.Active (e : EmittedEq) (M : KoreModel) (g : EqGroup) (ρ : Env) : Prop :=
  ∀ a ∈ g.clauses, a.priority.getD 200 < e.priority.getD 200 →
    ∀ η, a.inputs M η ≠ e.inputs M ρ

def ModelsAxiom (M : KoreModel) (g : EqGroup) (e : EmittedEq) : Prop :=
  ∀ R σ (ρ : Valuation (M.logic R)), e.Active M g ρ.elem →
    ∀ z, (M.logic R).denote σ ρ (e.formula g).body z

def ModelsTheory (M : KoreModel) (g : EqGroup) := ∀ e ∈ g.clauses, ModelsAxiom M g e

def EqSound (M : KoreModel) (eqs : EmittedEqSet) := ∀ g ∈ eqs, ModelsTheory M g

theorem models_iff {M : KoreModel} {g : EqGroup} {e : EmittedEq} :
    ModelsAxiom M g e ↔ ∀ ρ, e.Active M g ρ →
      M.apply g.name (e.inputs M ρ) = e.rhs.eval M.apply ρ := by
  have eq (R σ) (ρ : Valuation (M.logic R)) (z : Pat) :
      (M.logic R).denote σ ρ (e.formula g).body z ↔
        M.apply g.name (e.inputs M ρ.elem) = e.rhs.eval M.apply ρ.elem := by
    change (True ∧ (True → True ∧ SameRegion
      ((M.logic R).denote σ ρ (EqTerm.app g.name e.args).pat)
      ((M.logic R).denote σ ρ e.rhs.pat))) ↔ _
    simp only [SameRegion, true_and, true_implies]
    have d := fun e z => EqTerm.denote M R σ ρ e z
    constructor
    · intro h
      exact (d e.rhs _).mp ((h _).mp ((d (.app g.name e.args) _).mpr rfl))
    · intro h p
      exact (d _ p).trans ((iff_of_eq (congrArg (p = ·) h)).trans (d _ p).symm)
  exact ⟨fun h ρ act => (eq (fun _ _ _ => False) KSort.var ⟨ρ, fun _ _ => False⟩ valUnit).mp
    (h _ _ _ act _), fun h R σ ρ act z => (eq R σ ρ z).mpr (h _ act)⟩

def EmittedEq.assign (e : EmittedEq) (xs : List Pat) := bindArgs (fun _ => valUnit) e.args xs

def interpret (M : KoreModel) (xs : List Pat) : List EmittedEq → Pat
  | [] => valUnit
  | e :: es =>
    let ρ := e.assign xs
    if e.inputs M ρ = xs then e.rhs.eval M.apply ρ else interpret M xs es

structure Evaluator where
  run : KoreModel → List Pat → List EmittedEq → Pat
  hit : ∀ {M xs} {e : EmittedEq} {es}, e.inputs M (e.assign xs) = xs →
    run M xs (e :: es) = e.rhs.eval M.apply (e.assign xs)
  miss : ∀ {M xs} {e : EmittedEq} {es}, (∀ η, e.inputs M η ≠ xs) →
    run M xs (e :: es) = run M xs es

def Evaluator.model (ev : Evaluator) (eqs : EmittedEqSet) : KoreModel :=
  eqs.foldr (fun g M => ⟨fun f xs =>
    if f = g.name then ev.run M xs g.clauses else M.op f xs⟩) ⟨ctor⟩

def termModel := Evaluator.model ⟨interpret, fun h => ite_eq_left h, fun h => ite_eq_right (h _)⟩

theorem EqSound.use {M : KoreModel} {eqs : EmittedEqSet} (sound : EqSound M eqs)
    (g : EqGroup) (hg : g ∈ eqs) (e : EmittedEq) (he : e ∈ g.clauses) (xs : List Pat)
    (matchArgs : e.inputs M (e.assign xs) = xs)
    (active : ∀ a ∈ g.clauses, a.priority.getD 200 < e.priority.getD 200 →
      ∀ η, a.inputs M η ≠ xs) :
    M.apply g.name xs = e.rhs.eval M.apply (e.assign xs) := by
  have act : e.Active M g (e.assign xs) := by rw [EmittedEq.Active, matchArgs]; exact active
  exact (congrArg (M.apply g.name) matchArgs.symm).trans (models_iff.mp (sound g hg e he) _ act)

namespace EqTerm

def v (s : String) := var s "SortVal"
def i (s : String) := var s "SortInt"
def sVar (s : String) := var s "SortString"
def str (s : String) := dv "SortString" s
def int (s : String) := dv "SortInt" s
def bool (s : String) := app "LblVBool" [dv "SortBool" s]
def field (n : String) (x xs : EqTerm) := app "LblFCons" [str n, x, xs]
def nilF := app "LblFNil" []
def nilL := app "LblLNil" []
def consL (x xs : EqTerm) := app "LblLCons" [x, xs]
def variant (n k : String) (xs : EqTerm) := app "LblVCtor" [str n, str k, xs]
def litInt (n : String) := app "LblVInt" [int "6", int n]
def co (w : String) (x : EqTerm) := app "LblCo" [app "LblTyW" [int w], x]
def stuck := app "LblStepStuck" []
def abr (x : EqTerm) := app "LblAbr" [x]
def ok (t s e : EqTerm) := app "LblStepOk" [t, s, e]

end EqTerm

def stepOk (t s e : Pat) := ctor "LblStepOk" [t,s,e]
def stepStuck := ctor "LblStepStuck" []
def abort (p : Pat) := ctor "LblAbr" [p]

theorem bool_clash : valBool true ≠ valBool false := by decide

def EmittedEq.lhs (e : EmittedEq) (g : EqGroup) : EquationOrder.Lhs :=
  ⟨.var "R", .top (.var "R"), ⟨g.name, []⟩, pats e.args⟩

theorem EqSound.holds {M : KoreModel} {eqs : EmittedEqSet} (sound : EqSound M eqs)
    {g : EqGroup} (hg : g ∈ eqs) {e : EmittedEq} (he : e ∈ g.clauses)
    (R : KSort → Pat → Pat → Prop) (sig : Signature) (c : Choice) (rank : Formula → Int)
    (decl : ∃ d ∈ sig.declarations, d.name = g.name ∧ FunctionAt c d)
    (present : ∀ a ∈ g.clauses, a.formula g ∈ sig.axioms)
    (order : ∀ a ∈ g.clauses, rank (a.formula g) = (a.priority.getD 200 : Int)) :
    EquationOrder.Holds sig c rank (M.logic R) (e.formula g) := by
  have compete (a : EmittedEq) : EquationOrder.Competes sig c (a.formula g) (a.lhs g) := by
    refine ⟨rfl, ?_, decl⟩
    cases a with
    | mk priority _ _ => cases priority <;> exact ⟨rfl, .inl rfl⟩
  intro _ _ σ ground ρ _ z _ clear
  apply sound g hg e he R σ ρ _ z
  intro a ha earlier η eq
  apply clear
  have lt : rank (a.formula g) < rank (e.formula g) := by
    rw [order a ha, order e he]
    exact Int.ofNat_lt.mpr earlier
  let ν : Valuation (M.logic R) := ⟨η, fun _ _ => False⟩
  exact ⟨_, compete e, _, present a ha, _, compete a, lt, σ, ground, rfl, rfl, ν,
    (fun _ _ => ⟨trivial, fun _ _ => trivial⟩), trivial, _,
    (EqTerm.denoteArgs M R σ ρ e.args _).mpr rfl,
    (EqTerm.denoteArgs M R σ ν a.args _).mpr eq.symm⟩

theorem EqSound.primary {M : KoreModel} {eqs : EmittedEqSet} (sound : EqSound M eqs)
    (g : EqGroup) (hg : g ∈ eqs) (e : EmittedEq) (he : e ∈ g.clauses) (xs : List Pat)
    (matchArgs : e.inputs M (e.assign xs) = xs)
    (first : g.clauses.all (fun a => decide (e.priority.getD 200 ≤ a.priority.getD 200)) = true) :
    M.apply g.name xs = e.rhs.eval M.apply (e.assign xs) :=
  sound.use g hg e he xs matchArgs fun a ha lt =>
    False.elim (Nat.not_lt.mpr (of_decide_eq_true (List.all_eq_true.mp first a ha)) lt)

end KayoBridge
