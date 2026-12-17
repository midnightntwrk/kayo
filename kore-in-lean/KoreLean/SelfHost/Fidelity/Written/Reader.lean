import KoreLean.SelfHost.Fidelity.Declarations

/-! Reuse the object grammar's Part decoder except at precisely those
    productions that distinguish verbatim and normalized inputs. In
    particular the encoded KoreString value already has its delimiters.
    Do not unescape it or lex it as an inner KORE literal. -/

namespace KoreLean.SelfHost.Written.Fidelity

private def promote : Part → Part
  | .app h ps => .pat (.app h ps)
  | x => x

private def association (n : String) : List Part → Part
  | [a] =>
    match promote a with
    | .pat p => .pat (.app ⟨n,[]⟩ [p])
    | _ => .bad
  | _ => .bad

private def variadic (n : String) : List Part → Part
  | [.sort s, .pats ps] => .pat (.app ⟨n,[s]⟩ ps)
  | _ => .bad

def label (n : String) (args : List Part) : Part :=
  if n == "Lblkore'Apos'And" then variadic "\\and" args
  else if n == "Lblkore'Apos'Or" then variadic "\\or" args
  else if n == "Lblkore'Apos'LeftAssoc" then association "\\left-assoc" args
  else if n == "Lblkore'Apos'RightAssoc" then association "\\right-assoc" args
  else Part.label n args

private def readNode : Pat → List Part → Part
  | .dv s v, [] => if s == ty "KoreString" then .str v else Part.atom s v
  | .app ⟨n,[]⟩ _, args => label n args
  | p, args => Part.readNode p args

def part : Pat → Part := Pat.fold readNode

def Good (p : Pat) : Prop := part (Written.pattern p) = .pat p

theorem part_node (tag : String) (args : List Pat) :
    part (node tag args) = label ("Lblkore'Apos'" ++ tag) (args.map part) := by
  have children : Pat.foldList readNode args = args.map part := by
    induction args with
    | nil => rfl
    | cons p ps ih => rw [Pat.foldList, List.map_cons, ih] <;> rfl
  change Pat.fold readNode (Pat.app ⟨"Lblkore'Apos'" ++ tag, []⟩ args) = _
  rw [Pat.fold, children] <;> rfl

theorem part_inj (a b : String) (p : Pat) :
    part (inj a b p) = Part.inject (ty a) (ty b) (part p) := rfl

private theorem part_ident (n : String) : part (ident n) = .id n := rfl

private theorem part_symbol (n : String) : part (symbol n) = .sym n := by
  unfold symbol
  split <;> rfl

mutual
  theorem part_sort (s : KSort) : part (sort s) = .sort s := by
    cases s with
    | var n => rfl
    | app n ss =>
      rw [sort_app, part_node]
      simp only [List.map_cons, List.map_nil, part_ident, part_sorts ss]
      rfl

  theorem part_sorts (ss : List KSort) :
      part (seqOf "Sorts" (ss.map sort)) = .sorts ss := by
    cases ss with
    | nil => rfl
    | cons s ss =>
      rw [List.map_cons, seqOf, part_node]
      simp only [List.map_cons, List.map_nil, part_sort s, part_sorts ss]
      rfl
end

private theorem part_set_id (s : String) :
    part (.dv (ty "KoreSetVarId") ("@" ++ s)) = .setId s := by
  change (match ("@" ++ s).toList with
    | '@' :: cs => Part.setId (String.ofList cs)
    | _ => Part.bad) = _
  rw [String.toList_append]
  change Part.setId (String.ofList s.toList) = _
  simp

theorem part_variable (x : Var) : part (variableTerm x) = .var x := by
  obtain ⟨name,s,set⟩ := x
  cases set <;>
    simp only [variableTerm, Bool.false_eq_true, ite_false, ite_true, part_node, List.map_cons,
      List.map_nil, part_sort, part_set_id, part_ident] <;> rfl

theorem part_token (s : String) : part (stringToken s) = .str s := rfl

theorem part_args (ps : List Pat) (ok : ∀ p ∈ ps, Good p) :
    part (seqOf "Patterns" (ps.map Written.pattern)) = .pats ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.forall_mem_cons] at ok
    have hd : part (Written.pattern p) = .pat p := ok.1
    rw [List.map_cons, seqOf, part_node]
    simp only [List.map_cons, List.map_nil, hd, ih ok.2]
    rfl

theorem part_app (h : Head) (ps : List Pat) (ok : ∀ p ∈ ps, Good p) :
    part (appTerm h (ps.map Written.pattern)) = .app h ps := by
  rw [appTerm, part_node]
  simp only [List.map_cons, List.map_nil, part_symbol, part_sorts, part_args ps ok]
  rfl

private theorem promoted {v : Part} {p : Pat}
    (ok : Part.inject (ty "KoreApp") (ty "KorePattern") v = .pat p) :
    promote v = .pat p := by
  cases v with
  | app _ _ => exact ok
  | var x =>
    obtain ⟨_,_,set⟩ := x
    cases set <;> contradiction
  | _ => contradiction

private theorem stripped {a p : Pat} (ok : part a = .pat p) :
    promote (part (asApp a)) = .pat p := by
  unfold asApp
  split <;> subst_vars
  · split
    next hit =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hit
      obtain ⟨rfl,rfl⟩ := hit
      apply promoted
      exact ok
    next => rw [ok] <;> rfl
  · rw [ok] <;> rfl

theorem associated (left : Bool) (p : Pat) (ok : Good p) :
    Good (.app ⟨if left then "\\left-assoc" else "\\right-assoc", []⟩ [p]) := by
  have child := stripped (a := Written.pattern p) (p := p) ok
  cases left
  · change part (node "RightAssoc" [asApp (Written.pattern p)]) = _
    rw [part_node]
    change (match promote (part (asApp (Written.pattern p))) with
      | .pat q => Part.pat (.app ⟨"\\right-assoc",[]⟩ [q])
      | _ => Part.bad) = _
    rw [child] <;> rfl
  · change part (node "LeftAssoc" [asApp (Written.pattern p)]) = _
    rw [part_node]
    change (match promote (part (asApp (Written.pattern p))) with
      | .pat q => Part.pat (.app ⟨"\\left-assoc",[]⟩ [q])
      | _ => Part.bad) = _
    rw [child] <;> rfl

theorem variadic_and (s : KSort) (ps : List Pat) (ok : ∀ p ∈ ps, Good p) :
    Good (.app ⟨"\\and", [s]⟩ ps) := by
  rw [Good, Written.conjunction, binary, part_node]
  simp only [List.map_cons, List.map_nil, part_sort, part_args ps ok]
  rfl

theorem variadic_or (s : KSort) (ps : List Pat) (ok : ∀ p ∈ ps, Good p) :
    Good (.app ⟨"\\or", [s]⟩ ps) := by
  rw [Good, Written.disjunction, binary, part_node]
  simp only [List.map_cons, List.map_nil, part_sort, part_args ps ok]
  rfl

end KoreLean.SelfHost.Written.Fidelity
