import KoreLean.Proofs.Mixed.Carrier
import KoreLean.Proofs.Integer.Algebra
import KoreLean.Proofs.Boolean.Algebra

namespace KoreLean.MixedModel

open Builtin

abbrev Other := IntegerModel.Other

/-- Comparisons consume integers and produce encoded bits. ITE returns
    the entire selected value, including unbounded integer branches. -/
def evaluate : String → List Int → Int
  | "INT.eq", [x,y] => bit (decide (x = y))
  | "INT.ne", [x,y] => bit (decide (x ≠ y))
  | "INT.lt", [x,y] => bit (decide (x < y))
  | "INT.le", [x,y] => bit (decide (x ≤ y))
  | "INT.gt", [x,y] => bit (decide (x > y))
  | "INT.ge", [x,y] => bit (decide (x ≥ y))
  | "KEQUAL.eq", [x,y] => bit (x == y)
  | "KEQUAL.ne", [x,y] => bit (x != y)
  | "KEQUAL.ite", [b,x,y] => if unpack b then x else y
  | key, xs =>
    if key ∈ Primitive.booleanKeys then
      bit (BooleanModel.evaluate (some key) (xs.map unpack))
    else IntegerModel.evaluate key xs

def call (other : Other) (sig : Signature) (h : Head) (xs : List Int) : Int :=
  let raw := match Primitive.keyOf sig h with
    | some key => evaluate key xs
    | none => other h xs
  match sig.profile? h with
  | some (_,s) => project sig s raw
  | none => raw

def algebra (other : Other) (sig : Signature) (R : Steps) : Model where
  Val := Int
  carrier := carrier sig
  rel := fun h xs z => call other sig h xs = z
  token := token sig
  step := R

variable {sig : Signature} {R : Steps} {other : Other} {d : SymbolDecl} {f : Operation}
    {h : Head} {ts : List KSort} {s : KSort} {key : String} {xs : List Int} {y : Int}

theorem declared (a : Declarations sig) (decl : Declared sig d f)
    (hook : hookName? d.attrs = some key) (value : evaluate key xs = y)
    (typed : carrier sig f.result y) : call other sig f.head xs = y := by
  rw [call,a.key decl hook,a.profile decl]
  change project sig f.result (evaluate key xs) = y
  rw [value,project_fixed typed]

theorem named (a : Declarations sig) (source : Collections.Named sig h ts s key)
    (value : evaluate key xs = y) (typed : carrier sig s y) :
    call other sig h xs = y := by
  obtain ⟨_,decl,attr⟩ := source
  exact declared a decl attr value typed

theorem sorted (steps : ∀ s x y, R s x y → carrier sig s x ∧ carrier sig s y) :
    (algebra other sig R).Sorted sig where
  nonempty := fun s _ => ⟨(0 : Int),zero sig s⟩
  symbols := by
    intro h ts s prof _ vs _ z rel
    change call other sig h vs = z at rel
    change carrier sig s z
    rw [← rel]
    unfold call
    rw [prof]
    exact project_sorted _ _ _
  tokens := fun _ _ _ _ proof => token_sorted proof
  steps := steps

theorem functional (f : Operation) : (algebra other sig R).Functional f :=
  ⟨fun xs _ => ⟨call other sig f.head xs,rfl⟩,fun _ _ _ _ hy hz => Eq.trans (Eq.symm hy) hz⟩

theorem attributes (a : Declarations sig) (c : Choice) :
    AttributeLaws sig c (algebra other sig R) :=
  a.attributes c functional

end KoreLean.MixedModel
