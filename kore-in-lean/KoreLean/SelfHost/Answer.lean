import KoreLean.SelfHost.Decode
import KoreLean.Comparison

namespace KoreLean.SelfHost

def asString : Pat → Option String
  | .dv s value => if s == ty "String" then some value else none
  | _ => none

def fromItem (source : String) : Pat → Option Pat
  | .app ⟨"inj", [a,b]⟩ [p] =>
    if a == ty source && b == ty "KItem" then some p else none
  | _ => none

def stringItem (p : Pat) : Option String := fromItem "String" p >>= asString

/-- K can flatten a pair of sort injections into a single injection.
    Restore the intermediate pattern sort at the set boundary. -/
def patternItem : Pat → Option Pat
  | .app ⟨"inj", [a,b]⟩ [p] => do
    guard (b == ty "KItem")
    if a == ty "KorePattern" then decodePattern p
    else decodePattern (.app ⟨"inj", [a, ty "KorePattern"]⟩ [p])
  | _ => none

def setNode : Pat → List (Option (List Pat)) → Option (List Pat)
  | .app ⟨"Lbl'Stop'Set", []⟩ [], _ => some []
  | .app ⟨"LblSetItem", []⟩ [x], _ => some [x]
  | .app ⟨"Lbl'Unds'Set'Unds'", []⟩ _, [some xs, some ys] => some (xs ++ ys)
  | _, _ => none

def setItems : Pat → Option (List Pat) := Pat.fold setNode

private def setItemsLoop (todo acc : List Pat) : Option (List Pat) :=
  match todo with
  | [] => some acc.reverse
  | .app ⟨"Lbl'Stop'Set", []⟩ [] :: rest => setItemsLoop rest acc
  | .app ⟨"LblSetItem", []⟩ [x] :: rest => setItemsLoop rest (x :: acc)
  | .app ⟨"Lbl'Unds'Set'Unds'", []⟩ [a, b] :: rest => setItemsLoop (a :: b :: rest) acc
  | _ => none
termination_by sizeOf todo
decreasing_by all_goals simp_wf; all_goals omega

private theorem setItems_shape {p : Pat} {xs : List Pat} (h : setItems p = some xs) :
    p = .app ⟨"Lbl'Stop'Set", []⟩ [] ∨ (∃ x, p = .app ⟨"LblSetItem", []⟩ [x]) ∨
      ∃ a b, p = .app ⟨"Lbl'Unds'Set'Unds'", []⟩ [a, b] := by
  cases p <;> try simp [setItems, Pat.fold, setNode] at h
  case app head args =>
    change setNode (.app head args) (Pat.foldList setNode args) = some xs at h
    unfold setNode at h
    split at h
    · exact .inl (by assumption)
    · exact .inr (.inl ⟨_, by assumption⟩)
    · rename_i written left right appEq children
      have len : ∀ ps, (Pat.foldList setNode ps).length = ps.length := by
        intro ps
        induction ps <;> simp_all [Pat.foldList]
      have two : args.length = 2 := by rw [← len, children]; rfl
      obtain ⟨a', b', rfl⟩ : ∃ a' b', args = [a', b'] := by
        match args, two with
        | [a', b'], _ => exact ⟨a', b', rfl⟩
      exact .inr (.inr ⟨a', b', congrArg (Pat.app · [a', b']) (Pat.app.inj appEq).1⟩)
    · contradiction

private theorem setItemsLoop_spec (todo acc : List Pat) :
    setItemsLoop todo acc = (todo.mapM setItems).map (fun xs => acc.reverse ++ xs.flatten) := by
  fun_induction setItemsLoop
  case case1 => simp
  case case2 acc rest ih =>
    rw [ih]
    cases h : rest.mapM setItems <;>
      simp [List.mapM_cons, show setItems (.app ⟨"Lbl'Stop'Set", []⟩ []) = some [] from rfl, h]
  case case3 acc x rest ih =>
    rw [ih]
    cases h : rest.mapM setItems <;>
      simp [List.mapM_cons, show setItems (.app ⟨"LblSetItem", []⟩ [x]) = some [x] from rfl, h]
  case case4 acc a b rest ih =>
    rw [ih]
    cases ha : setItems a <;> cases hb : setItems b <;> cases h : rest.mapM setItems <;>
      simp [List.mapM_cons, show setItems (.app ⟨"Lbl'Unds'Set'Unds'", []⟩ [a, b]) =
        setNode (.app ⟨"Lbl'Unds'Set'Unds'", []⟩ [a, b]) [setItems a, setItems b] from rfl,
        ha, hb, h, setNode, List.append_assoc]
  case case5 todo acc nonempty notStop notItem notUnion =>
    cases todo with
    | nil => contradiction
    | cons p rest =>
      cases hp : setItems p with
      | none => simp [hp]
      | some _ =>
        rcases setItems_shape hp with rfl | ⟨x, rfl⟩ | ⟨a, b, rfl⟩
        · exact False.elim (notStop _ rfl)
        · exact False.elim (notItem x _ rfl)
        · exact False.elim (notUnion a b _ rfl)

private def setItemsFast (p : Pat) : Option (List Pat) := setItemsLoop [p] []

@[csimp] private theorem setItems_eq_fast : setItems = setItemsFast := by
  funext p
  cases h : setItems p <;> simp [setItemsFast, setItemsLoop_spec, h]

def reasons (p : Pat) : Option Reasons := do
  let xs ← setItems p
  let first :: rest ← xs.mapM stringItem | none
  return ⟨first, rest⟩

def answer : Pat → Option End
  | .app ⟨"Lbldone", []⟩ [s] => do
    let xs ← setItems s
    return .finals (← xs.mapM patternItem)
  | .app ⟨"Lblopen", []⟩ [s] => (reasons s).map End.openPoints
  | .app ⟨"Lblnomodel", []⟩ [s] => (reasons s).map End.noModel
  | .app ⟨"Lblrefused", []⟩ [id] => (asString id).map End.refused
  | .app ⟨"Lblunsupported", []⟩ [id] => (asString id).map End.unsupported
  | .app ⟨"Lblundetermined", []⟩ [id] => (asString id).map End.undetermined
  | .app ⟨"Lblunwritable", []⟩ [tyText, id] => do
    let s ← asString tyText
    let sort ← (Parser.parseAll Parser.readSort s).toOption
    return .unwritable sort (← asString id)
  | _ => none

/-- Follow the actual generatedTop / kore / answer path. In particular
    neither a nested answer-shaped datum nor a pending answer cell counts. -/
def payload (p : Pat) : Option Pat := do
  let .app ⟨"Lbl'-LT-'generatedTop'-GT-'", []⟩ [core, _] := p | none
  let .app ⟨"Lbl'-LT-'kore'-GT-'", []⟩ [_,_,_,_,_,_,_,_,_,cell,_,_,_,_,_,_,_,_,_,_,_,_,_] := core | none
  let .app ⟨"Lbl'-LT-'answer'-GT-'", []⟩ [seq] := cell | none
  let .app ⟨"kseq", []⟩ [item, .app ⟨"dotk", []⟩ []] := seq | none
  fromItem "Answer" item

/-- Require a singleton *set* of outer configurations. This deliberately
    rejects missing results and nondeterministic responses, and preserves
    the distinction between an outer failure and a K-issued diagnostic. -/
def uniqueCell : List Pat → Option Pat
  | [] => none
  | x :: xs => if xs.all (· == x) then some x else none

def decode : End → Option End
  | .finals fs => uniqueCell fs >>= payload >>= answer
  | _ => none

theorem uniqueCell_iff {fs : List Pat} {x : Pat} :
    uniqueCell fs = some x ↔ SameSet fs [x] := by
  cases fs with
  | nil =>
    constructor
    · intro h
      contradiction
    · intro h
      exact False.elim (List.not_mem_nil ((h x).mpr (.head _)))
  | cons a rest =>
    constructor
    · intro h
      rw [uniqueCell] at h
      split at h
      · rename_i all
        have eq := Option.some.inj h
        subst a
        intro y
        rw [List.mem_singleton, List.mem_cons]
        exact ⟨fun m => m.elim id (fun hy => eq_of_beq (List.all_eq_true.mp all y hy)),
          Or.inl⟩
      · contradiction
    · intro same
      have eq := List.mem_singleton.mp ((same a).mp (.head _))
      subst a
      have all : rest.all (· == x) = true := List.all_eq_true.mpr fun y hy =>
        beq_iff_eq.mpr (List.mem_singleton.mp ((same y).mp (.tail _ hy)))
      simp only [uniqueCell, all, ite_true]

theorem uniqueCell_congr {fs gs : List Pat} (same : SameSet fs gs) :
    uniqueCell fs = uniqueCell gs := by
  cases h : uniqueCell fs with
  | some x => exact (uniqueCell_iff.mpr (same.symm.trans (uniqueCell_iff.mp h))).symm
  | none =>
    cases g : uniqueCell gs with
    | none => rfl
    | some y =>
      have someY := uniqueCell_iff.mpr (same.trans (uniqueCell_iff.mp g))
      rw [h] at someY
      contradiction

theorem decode_congr {fs gs : List Pat} (same : SameSet fs gs) :
    decode (.finals fs) = decode (.finals gs) := by
  rw [decode, decode, uniqueCell_congr same]

end KoreLean.SelfHost
