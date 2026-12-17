import KoreLean.SelfHost.Fidelity.Written.Forms
import KoreLean.Proofs.Parser.Inverse

namespace KoreLean.SelfHost.Written.Fidelity

open Parser (P Token)

def Gives {α : Type} (p : P α) (F : α → Prop) : Prop :=
  ∀ ts x tail, p.run ts = .ok (x,tail) → F x

abbrev All {α : Type} (F : α → Prop) (xs : List α) : Prop := ∀ x ∈ xs, F x

namespace Gives

variable {α β : Type} {p : P α} {F : α → Prop} {Q : β → Prop} {f : α → P β}

theorem bind (first : Gives p F) (nextStep : ∀ x, F x → Gives (f x) Q) :
    Gives (p >>= f) Q := by
  intro ts y tail ok
  obtain ⟨x, rest, got, after⟩ := Parser.bind_ok ok
  exact nextStep x (first _ _ _ got) _ _ _ after

theorem advance (nextStep : ∀ x, Gives (f x) Q) : Gives (p >>= f) Q := by
  intro ts y tail ok
  obtain ⟨x, rest, _, after⟩ := Parser.bind_ok ok
  exact nextStep x _ _ _ after

theorem pure_ok {x : α} (ok : F x) : Gives (pure x) F := by
  intro ts y tail got
  have eq : x = y := (Prod.mk.inj (Except.ok.inj got)).1
  exact eq ▸ ok

theorem failure (s : String) : Gives (throw s : P α) F := by
  intro ts y tail got
  contradiction

theorem items (item : Gives p F) (r : String) (n : Nat) (acc : List α) (ok : All F acc) :
    Gives (Parser.more p r acc n) (All F) := by
  induction n generalizing acc with
  | zero => exact failure _
  | succ n ih =>
    rw [Parser.more]
    refine item.bind ?_
    intro x good
    have cons : All F (x :: acc) := List.forall_mem_cons.mpr ⟨good,ok⟩
    apply advance
    intro last
    cases last with
    | true =>
      apply advance
      intro _
      exact pure_ok (fun y h => cons y (List.mem_reverse.mp h))
    | false =>
      apply advance
      intro _
      exact ih _ cons

theorem group (item : Gives p F) (n : Nat) (l r : String) :
    Gives (Parser.bracket n l r p) (All F) := by
  unfold Parser.bracket
  apply advance
  intro _
  apply advance
  intro empty
  cases empty with
  | true =>
    apply advance
    intro _
    exact pure_ok (fun _ mem => False.elim (List.not_mem_nil mem))
  | false => exact item.items r n [] (fun _ mem => False.elim (List.not_mem_nil mem))

theorem arguments {p : P Pat} (item : Gives p Good) (name : String) (n : Nat) :
    Gives (Parser.readArguments name n p) (All Good) := by
  unfold Parser.readArguments
  apply advance
  intro input
  cases h : Parser.argumentShape name input with
  | false => exact failure _
  | true => exact item.group _ _ _

private def varTail (n : Nat) (name : String) : P Pat := do
  Parser.expect ":"
  let (v,kind) := Parser.extract name
  unless Parser.identOK v do throw "invalid variable name"
  return .var ⟨v, ← Parser.readSort n, kind⟩

private theorem variableBranch (n : Nat) (name : String) : Gives (varTail n name) Good := by
  unfold varTail
  apply advance
  intro _
  cases h : Parser.extract name with
  | mk v kind =>
    simp only
    cases allowed : Parser.identOK v with
    | false => exact failure _
    | true =>
      apply advance
      intro s
      exact pure_ok (Good.var ⟨v,s,kind⟩)

theorem pattern (n : Nat) : Gives (Parser.Verbatim.reader n) Good := by
  unfold Parser.Verbatim.reader
  induction n with
  | zero => exact failure _
  | succ n ih =>
    rw [Parser.readPatWith]
    apply advance
    intro t
    cases t with
    | literal s => exact pure_ok (Good.literal s)
    | word name =>
      apply advance
      intro colon
      cases colon with
      | true => exact variableBranch n name
      | false =>
        cases allowed : Parser.symbolOK name with
        | false => exact failure _
        | true =>
          apply advance
          intro ss
          refine (ih.arguments name n).bind ?_
          intro ps args
          exact fun _ _ _ hit => built args hit

/-- Reading a complete token stream adds an end-of-input requirement
    but cannot change the value returned by the parser. -/
theorem tokens {reader : Nat → P α} {ts : List Token} {x : α}
    (good : ∀ n, Gives (reader n) F) (ok : Parser.parseTokens reader ts = .ok x) : F x := by
  unfold Parser.parseTokens at ok
  cases hit : (reader (ts.length + 1)).run ts with
  | error _ => rw [hit] at ok; contradiction
  | ok pair =>
    obtain ⟨a,tail⟩ := pair
    rw [hit] at ok
    cases tail with
    | nil =>
      have eq : a = x := Except.ok.inj ok
      exact eq ▸ good _ _ _ _ hit
    | cons _ _ => contradiction

theorem verbatim {text : String} {p : Pat} (ok : Parser.Verbatim.pattern text = .ok p) :
    Good p := by
  unfold Parser.Verbatim.pattern at ok
  cases scanned : Parser.Verbatim.tokens text with
  | error _ => rw [scanned] at ok; contradiction
  | ok ts =>
    rw [scanned] at ok
    exact tokens (reader := Parser.Verbatim.reader) (ts := ts) pattern ok

end Gives

end KoreLean.SelfHost.Written.Fidelity
