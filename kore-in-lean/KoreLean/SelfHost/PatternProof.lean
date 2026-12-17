import KoreLean.SelfHost.GrammarProof

namespace KoreLean.SelfHost

open Part (read)

private theorem read_pat_var (x : Var) : read (pattern (.var x)) = .pat (.var x) := by
  change read (inj (if x.isSet then "KoreSetVar" else "KoreElemVar")
    "KorePattern" (variableTerm x)) = _
  rw [read_inj, read_variable]
  obtain ⟨n, s, set⟩ := x
  cases set <;> rfl

private theorem read_pair {a b p q : Pat} (ha : read a = .pat p) (hb : read b = .pat q) :
    read (seqOf "Patterns" [a,b]) = .pats [p,q] := by
  simp only [seqOf, read_node, List.map_cons, List.map_nil, ha, hb]
  rfl

private theorem read_binary (op : Binary) (s : KSort) {a b p q : Pat}
    (ha : read a = .pat p) (hb : read b = .pat q) :
    read (binary op s [a,b]) = .pat (.bin op s p q) := by
  cases op <;> simp only [binary, read_node, List.map_cons, List.map_nil, read_sort,
    read_pair ha hb, ha, hb] <;> rfl

private theorem read_binder (op : Binder) (s : KSort) (x : Var) {a p : Pat}
    (kind : binderShape (.bind op s x p) = true) (ha : read a = .pat p) :
    read (binder op s x [a]) = .pat (.bind op s x p) := by
  obtain ⟨n, t, set⟩ := x
  cases op <;> cases set <;> simp [binderShape, Binder.fixed] at kind
  all_goals
    try subst t
    simp only [binder, read_node, List.map_cons, List.map_nil, read_sort, read_variable, ha]
    rfl

theorem pattern_app (h : Head) (ps : List Pat) :
    pattern (.app h ps) = inj "KoreApp" "KorePattern" (appTerm h (ps.map pattern)) := by
  have foldMap : Pat.foldList encodeNode ps = ps.map pattern := by
    induction ps with
    | nil => rfl
    | cons p ps ih => rw [Pat.foldList, List.map_cons, ih] <;> rfl
  change Pat.fold encodeNode (.app h ps) = _
  rw [Pat.fold, foldMap] <;> rfl

mutual
  /-- Reification preserves even binders, set variables, domain values and
      string literals. The only syntactic premise concerns binder profiles. -/
  theorem read_pattern (p : Pat) (ok : p.every binderShape = true) :
      read (pattern p) = .pat p := by
    cases p with
    | var x => exact read_pat_var x
    | lit v =>
      change read (inj "KoreString" "KorePattern" (token v)) = _
      rw [read_inj, read_token] <;> rfl
    | app h ps =>
      have rest := (Pat.every_app_iff binderShape h ps).mp ok
      have args := read_patterns ps rest.2
      rw [pattern_app, read_inj, read_app h args] <;> rfl
    | top _ | bot _ =>
      simp only [pattern, Pat.fold, encodeNode, read_node, List.map_cons, List.map_nil, read_sort]
      rfl
    | dv s v =>
      change read (node "Dv" [sort s, token v]) = _
      simp only [read_node, List.map_cons, List.map_nil, read_sort, read_token]
      rfl
    | un op s p =>
      rw [Pat.every, Pat.fold, Bool.and_eq_true, List.all_cons, Bool.and_eq_true] at ok
      have ih := read_pattern p ok.2.1
      change read (node (if op == .neg then "Not" else "Next") [sort s, pattern p]) = _
      simp only [read_node, List.map_cons, List.map_nil, read_sort, ih]
      cases op <;> rfl
    | bin op s p q =>
      simp only [Pat.every, Pat.fold, List.all_cons, Bool.and_eq_true, id_eq] at ok
      exact read_binary op s (read_pattern p ok.2.1) (read_pattern q ok.2.2.1)
    | bind op s x p =>
      rw [Pat.every, Pat.fold, Bool.and_eq_true, List.all_cons, Bool.and_eq_true] at ok
      exact read_binder op s x ok.1 (read_pattern p ok.2.1)
    | test op a s p =>
      rw [Pat.every, Pat.fold, Bool.and_eq_true, List.all_cons, Bool.and_eq_true] at ok
      have ih := read_pattern p ok.2.1
      change read (node (if op == .ceil then "Ceil" else "Floor") [sort a, sort s, pattern p]) = _
      simp only [read_node, List.map_cons, List.map_nil, read_sort, ih]
      cases op <;> rfl
    | cmp op a s p q =>
      simp only [Pat.every, Pat.fold, List.all_cons, Bool.and_eq_true, id_eq] at ok
      have left := read_pattern p ok.2.1
      have right := read_pattern q ok.2.2.1
      change read (node (if op == .eq then "Equals" else "In")
        [sort a, sort s, pattern p, pattern q]) = _
      simp only [read_node, List.map_cons, List.map_nil, read_sort, left, right]
      cases op <;> rfl

  theorem read_patterns (ps : List Pat) (ok : ∀ p ∈ ps, p.every binderShape = true) :
      read (seqOf "Patterns" (ps.map pattern)) = .pats ps := by
    cases ps with
    | nil => rfl
    | cons p ps =>
      rw [List.forall_mem_cons] at ok
      have hd := read_pattern p ok.1
      have tl := read_patterns ps ok.2
      rw [List.map_cons, seqOf, read_node]
      simp only [List.map_cons, List.map_nil, hd, tl]
      rfl
end

/-- SelfHost answers may retain variadic productions. Their decoded trees
    have exactly the parser's shape at every arity, including zero and one. -/
theorem read_junctions (s : KSort) (ps : List Pat)
    (ok : ∀ p ∈ ps, p.every binderShape = true) :
    read (binary .conj s (ps.map pattern)) = .pat (Parser.junction .conj s (.top s) ps) ∧
    read (binary .disj s (ps.map pattern)) = .pat (Parser.junction .disj s (.bot s) ps) := by
  constructor <;>
    simp only [binary, read_node, List.map_cons, List.map_nil, read_sort, read_patterns ps ok] <;>
    rfl

theorem decode_pattern {sig : Signature} {params : List String} {p : Pat}
    (checked : P1.patternOK sig params p = true) : decodePattern (pattern p) = some p := by
  rw [decodePattern, read_pattern p (shape_of_checked checked)]

end KoreLean.SelfHost
