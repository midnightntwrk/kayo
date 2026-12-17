import KoreLean.SelfHost.Written
import KoreLean.SelfHost.Answer
import KoreLean.Proofs.FreeVars
import KoreLean.Proofs.Parser.Quoted

namespace KoreLean.SelfHost

theorem sort_app (n : String) (ss : List KSort) :
    sort (.app n ss) = node "Sort'Apos'App" [ident n, seqOf "Sorts" (ss.map sort)] := by
  have foldMap (v : String → Pat) (f : String → List Pat → Pat) :
      KSort.foldList v f ss = ss.map (KSort.fold v f) := by
    induction ss with
    | nil => rfl
    | cons s ss ih => rw [KSort.foldList, List.map_cons, ih]
  simp only [sort, KSort.fold, foldMap]

open Part (read)

theorem read_node (tag : String) (args : List Pat) :
    read (node tag args) = Part.label ("Lblkore'Apos'" ++ tag) (args.map read) := by
  have children : Pat.foldList Part.readNode args = args.map read := by
    induction args with
    | nil => rfl
    | cons p ps ih => rw [Pat.foldList, List.map_cons, ih] <;> rfl
  change Pat.fold Part.readNode (Pat.app ⟨"Lblkore'Apos'" ++ tag, []⟩ args) = _
  rw [Pat.fold, children] <;> rfl

theorem read_inj (a b : String) (p : Pat) :
    read (inj a b p) = Part.inject (ty a) (ty b) (read p) := rfl

theorem read_ident (n : String) : read (ident n) = .id n := rfl

theorem read_token (s : String) : read (token s) = .str s := by
  change Part.literal (Printer.quoted s) = _
  rw [Part.literal, Parser.lex_quoted]

theorem read_symbol (n : String) : read (symbol n) = .sym n := by
  unfold symbol
  split <;> rfl

mutual
  theorem read_sort (s : KSort) : read (sort s) = .sort s := by
    cases s with
    | var n => rfl
    | app n ss =>
      rw [sort_app, read_node]
      simp only [List.map_cons, List.map_nil, read_ident, read_sorts ss]
      rfl

  theorem read_sorts (ss : List KSort) :
      read (seqOf "Sorts" (ss.map sort)) = .sorts ss := by
    cases ss with
    | nil => rfl
    | cons s ss =>
      rw [List.map_cons, seqOf, read_node]
      simp only [List.map_cons, List.map_nil, read_sort s, read_sorts ss]
      rfl
end

private theorem read_set_id (s : String) :
    read (.dv (ty "KoreSetVarId") ("@" ++ s)) = .setId s := by
  change (match ("@" ++ s).toList with
    | '@' :: cs => Part.setId (String.ofList cs)
    | _ => Part.bad) = _
  rw [String.toList_append]
  change Part.setId (String.ofList s.toList) = _
  simp

theorem read_variable (x : Var) : read (variableTerm x) = .var x := by
  obtain ⟨name, s, set⟩ := x
  cases set <;>
    simp only [variableTerm, Bool.false_eq_true, ite_false, ite_true, read_node, List.map_cons,
      List.map_nil, read_sort, read_set_id, read_ident] <;> rfl

theorem read_app (h : Head) {ps qs : List Pat}
    (args : read (seqOf "Patterns" ps) = .pats qs) :
    read (appTerm h ps) = .app h qs := by
  rw [appTerm, read_node]
  simp only [List.map_cons, List.map_nil, read_symbol, read_sorts, args]
  rfl

/-- P1 enforces the two binder invariants lost when reifying as grammar
    terms. A fixed-point production does not store a second result sort. -/
def binderShape : Pat → Bool
  | .bind b s x _ => x.isSet == b.fixed && (!b.fixed || x.ty == s)
  | _ => true

theorem shape_of_checked {sig : Signature} {params : List String} {p : Pat}
    (ok : P1.patternOK sig params p = true) : p.every binderShape = true := by
  simp only [P1.patternOK, Bool.and_eq_true] at ok
  refine Pat.every_implies (g := binderShape) ?_ p ok.1.2
  intro q nodeOK
  cases q with
  | bind b s x body =>
    simp only [P1.nodeOK, Bool.and_eq_true] at nodeOK
    exact Bool.and_eq_true_iff.mpr nodeOK.2.1
  | _ => rfl

end KoreLean.SelfHost
