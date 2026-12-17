import KoreLean.Parser

/-! A written view for the exact syntax test in t446. Keep every
    nonbinary disjunction distinct while the aliases are instantiated.
    The rest of the KORE grammar, including t691, is unchanged. -/

namespace KoreLean.Parser.Disjunction

/-- Internal node of the written tree. The empty name is neither a
    plain KORE identifier nor a symbol, even with slash identifiers. -/
def tag := ""

theorem not_symbol {s : String} (valid : symbolOK s = true) : s ≠ tag := by
  intro eq
  subst s
  exact Bool.false_ne_true valid

theorem not_ident {s : String} (valid : identOK s = true) : s ≠ tag := by
  intro eq
  subst s
  exact Bool.false_ne_true valid

def written (s : KSort) : List Pat → Pat
  | [p,q] => .bin .disj s p q
  | ps => .app ⟨tag,[s]⟩ ps

def build (name : String) (ss : List KSort) (args : List Pat) : P Pat :=
  match name, ss with
  | "\\or", [s] => pure (written s args)
  | _, _ => application name ss args

def definition (text : String) : Except String Definition :=
  definitionWith (readPatWith build) text

/-- Remove the extra syntax only when comparing with the regular
    request. The omission test runs on the original operands. -/
def eraseNode (p : Pat) (cs : List Pat) : Pat :=
  match p, cs with
  | .app h _, _ =>
    match h.sorts with
    | [s] => if h.name == tag then junction .disj s (.bot s) cs else .app h cs
    | _ => .app h cs
  | .un op s _, [q] => .un op s q
  | .bin op s _ _, [q,r] => .bin op s q r
  | .bind op s x _, [q] => .bind op s x q
  | .test op a s _, [q] => .test op a s q
  | .cmp op a s _ _, [q,r] => .cmp op a s q r
  | _, _ => p

def erase : Pat → Pat := Pat.fold eraseNode

def formula (f : Formula) : Formula :=
  ⟨f.params, erase f.body, f.attrs.map erase⟩

theorem erase_list (ps : List Pat) : Pat.foldList eraseNode ps = ps.map erase := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [Pat.foldList, List.map_cons, ih] <;> rfl

theorem erase_written (s : KSort) (ps : List Pat) :
    erase (written s ps) = junction .disj s (.bot s) (ps.map erase) := by
  cases ps with
  | nil => rfl
  | cons p tail =>
    cases tail with
    | nil => rfl
    | cons q rest =>
      cases rest with
      | nil => rfl
      | cons r rs =>
        change junction .disj s (.bot s) (Pat.foldList eraseNode (p :: q :: r :: rs)) = _
        rw [erase_list]

theorem written_binary_iff (s t : KSort) (ps : List Pat) (p q : Pat) :
    written s ps = .bin .disj t p q ↔ s = t ∧ ps = [p,q] := by
  cases ps with
  | nil => simp [written]
  | cons x tail =>
    cases tail with
    | nil => simp [written]
    | cons y rest =>
      cases rest <;> simp [written]

theorem written_not_bottom (s t : KSort) (ps : List Pat) :
    written s ps ≠ .bot t := by
  unfold written
  split <;> intro h <;> contradiction

end KoreLean.Parser.Disjunction
