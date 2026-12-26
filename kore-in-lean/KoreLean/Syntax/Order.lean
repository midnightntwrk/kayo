import KoreLean.Syntax

/-! SCHEMA §2.3. Structural order shared by collection writers and end comparison. -/
namespace KoreLean.PatternOrder

/- Keys are prefix encodings. Zero terminates variable-length fields, so
   shorter lists precede their proper extensions. -/
abbrev Key := List (Nat × String)
private def sortKey : KSort → Key :=
  KSort.fold (fun x => [(1,x)]) (fun x ks => (2,x) :: ks.flatten ++ [(0,"")])

private theorem sort_var (n : String) : sortKey (.var n) = [(1,n)] := rfl

private theorem sort_app (n : String) (ss : List KSort) :
    sortKey (.app n ss) = (2,n) :: ss.flatMap sortKey ++ [(0,"")] := by
  unfold sortKey
  rw [KSort.fold]
  congr 2
  induction ss <;> simp_all [KSort.foldList]

mutual
  private def sortKeyInto : KSort → Key → Key
    | .var n, tail => (1,n) :: tail
    | .app n ss, tail => (2,n) :: sortKeysInto ss ((0,"") :: tail)

  private def sortKeysInto : List KSort → Key → Key
    | [], tail => tail
    | s :: ss, tail => sortKeyInto s (sortKeysInto ss tail)
end

mutual
  private theorem sortKeyInto_eq (s : KSort) (tail : Key) :
      sortKeyInto s tail = sortKey s ++ tail := by
    cases s with
    | var => rfl
    | app => simp [sortKeyInto, sortKeysInto_eq, sort_app, List.append_assoc]

  private theorem sortKeysInto_eq (ss : List KSort) (tail : Key) :
      sortKeysInto ss tail = ss.flatMap sortKey ++ tail := by
    cases ss with
    | nil => rfl
    | cons => simp [sortKeysInto, sortKeyInto_eq, sortKeysInto_eq, List.append_assoc]
end

private def sortKeyFast (s : KSort) : Key := sortKeyInto s []

@[csimp] private theorem sortKey_eq_fast : @sortKey = @sortKeyFast := by
  funext s
  simp [sortKeyFast, sortKeyInto_eq]

private def varKey (v : Var) : Key := (if v.isSet then 2 else 1,v.name) :: sortKey v.ty

private def keyFields : Pat → Key
  | .lit t => [(1,t)]
  | .var v => (2,"") :: varKey v
  | .app h _ => (3,h.name) :: h.sorts.flatMap sortKey ++ [(0,"")]
  | .top s => (4,"") :: sortKey s
  | .bot s => (5,"") :: sortKey s
  | .bin op s .. =>
    let n := match op with
      | .conj => 6 | .disj => 7 | .imp => 10 | .iff => 11 | .rewrites => 12
    (n,"") :: sortKey s
  | .un op s _ => (if op == .neg then 8 else 9,"") :: sortKey s
  | .bind op s v _ =>
    let n := match op with
      | .ex => 13 | .all => 14 | .mu => 15 | .nu => 16
    (n,"") :: sortKey s ++ varKey v
  | .test op a s _ => (if op == .ceil then 17 else 18,"") :: sortKey a ++ sortKey s
  | .cmp op a s .. => (if op == .eq then 19 else 20,"") :: sortKey a ++ sortKey s
  | .dv s t => (21,"") :: sortKey s ++ [(1,t)]

private def keyStep (p : Pat) (ks : List Key) : Key :=
  keyFields p ++ ks.flatten ++ [(0,"")]

def key : Pat → Key := Pat.fold keyStep

def before (a b : Key) : Bool :=
  a.lex b fun x y => x.1 < y.1 || (x.1 == y.1 && x.2 < y.2)

mutual
  private theorem sort_prefix (s t : KSort) (xs ys : Key) :
      sortKey s ++ xs = sortKey t ++ ys ↔ s = t ∧ xs = ys := by
    cases s with
    | var => cases t <;> simp [sort_app,sort_var]
    | app n ss =>
      have ih := sorts_prefix ss
      cases t <;> simp [sort_app,sort_var,ih,and_assoc]

  private theorem sorts_prefix (ss ts : List KSort) (xs ys : Key) :
      ss.flatMap sortKey ++ (0,"") :: xs = ts.flatMap sortKey ++ (0,"") :: ys ↔
        ss = ts ∧ xs = ys := by
    cases ss with
    | nil =>
      cases ts with
      | nil => simp
      | cons t ts => cases t <;> simp [sort_app,sort_var]
    | cons s ss =>
      have ih := sort_prefix s
      have rest := sorts_prefix ss
      cases ts with
      | nil => cases s <;> simp [sort_app,sort_var]
      | cons => simp [ih,rest,and_assoc]
end

private theorem var_prefix (v w : Var) (xs ys : Key) :
    varKey v ++ xs = varKey w ++ ys ↔ v = w ∧ xs = ys := by
  obtain ⟨n,s,b⟩ := v
  obtain ⟨m,t,c⟩ := w
  cases b <;> cases c <;> simp [varKey,sort_prefix,and_assoc]

private theorem keys (ps : List Pat) :
    (Pat.foldList keyStep ps).flatten = ps.flatMap key := by
  induction ps <;> simp_all [Pat.foldList,key]

mutual
  private def keyInto (p : Pat) (tail : Key) : Key :=
    keyFields p ++
      let endKey := (0,"") :: tail
      match p with
      | .app _ ps => keysInto ps endKey
      | .un _ _ q | .bind _ _ _ q | .test _ _ _ q => keyInto q endKey
      | .bin _ _ a b | .cmp _ _ _ a b => keyInto a (keyInto b endKey)
      | _ => endKey

  private def keysInto : List Pat → Key → Key
    | [], tail => tail
    | p :: ps, tail => keyInto p (keysInto ps tail)
end

mutual
  private theorem keyInto_eq (p : Pat) (tail : Key) :
      keyInto p tail = key p ++ tail := by
    cases p <;> simp [keyInto, keyInto_eq, keysInto_eq, key, Pat.fold, keyStep, keys,
      List.append_assoc]

  private theorem keysInto_eq (ps : List Pat) (tail : Key) :
      keysInto ps tail = ps.flatMap key ++ tail := by
    cases ps with
    | nil => rfl
    | cons => simp [keysInto, keyInto_eq, keysInto_eq, List.append_assoc]
end

private def keyFast (p : Pat) : Key := keyInto p []

@[csimp] private theorem key_eq_fast : @key = @keyFast := by
  funext p
  simp [keyFast, keyInto_eq]

private def keyTag : Key → Nat
  | (1,_) :: _ => 1
  | (2,_) :: _ => 0
  | (3,_) :: _ => 2
  | (4,_) :: _ => 3
  | (5,_) :: _ => 4
  | (8,_) :: _ | (9,_) :: _ => 5
  | (6,_) :: _ | (7,_) :: _ | (10,_) :: _ | (11,_) :: _ | (12,_) :: _ => 6
  | (13,_) :: _ | (14,_) :: _ | (15,_) :: _ | (16,_) :: _ => 7
  | (17,_) :: _ | (18,_) :: _ => 8
  | (19,_) :: _ | (20,_) :: _ => 9
  | (21,_) :: _ => 10
  | _ => 11

private theorem key_tag (p : Pat) (xs : Key) : keyTag (key p ++ xs) = p.ctorIdx := by
  cases p <;> try rfl
  all_goals first | cases ‹Unary› | cases ‹Binary› | cases ‹Binder› | cases ‹TestOp› | cases ‹CompareOp›
  all_goals rfl

private theorem key_tag_eq {p q : Pat} {xs ys : Key} (h : key p ++ xs = key q ++ ys) :
    p.ctorIdx = q.ctorIdx := by
  rw [← key_tag p xs, h, key_tag]

private theorem key_ne_end (p : Pat) (xs ys : Key) : key p ++ xs ≠ (0,"") :: ys := by
  intro h
  have bad := key_tag p xs
  rw [h] at bad
  change 11 = _ at bad
  cases p <;> simp [Pat.ctorIdx] at bad

private theorem key_prefix (p q : Pat) (xs ys : Key) :
    key p ++ xs = key q ++ ys ↔ p = q ∧ xs = ys := by
  induction p using Pat.rec (motive_2 := fun ps => ∀ qs : List Pat, ∀ xs ys : Key,
      ps.flatMap key ++ (0,"") :: xs = qs.flatMap key ++ (0,"") :: ys ↔ ps = qs ∧ xs = ys)
      generalizing q xs ys with
  | nil =>
    rename_i qs xs ys
    cases qs <;> simp [Ne.symm (key_ne_end _ _ _)]
  | cons p ps ih rest =>
    rename_i qs xs ys
    cases qs <;> simp [key_ne_end,ih,rest,and_assoc]
  | _ =>
    refine ⟨fun h => ?_, by rintro ⟨rfl,rfl⟩; rfl⟩
    have tag := key_tag_eq h
    cases q <;> simp only [Pat.ctorIdx] at tag <;> try contradiction
    all_goals clear tag; revert h
    all_goals simp only [key,Pat.fold,keyStep,keyFields,List.flatten_cons,List.flatten_nil,List.append_nil,
      keys,List.append_assoc,List.cons_append,List.nil_append,List.cons.injEq,Prod.mk.injEq]
    all_goals simp_all [key,sort_prefix,sorts_prefix,var_prefix]
    all_goals grind [cases Binary, cases Unary, cases Binder, cases TestOp, cases CompareOp, Head]

theorem key_injective {p q : Pat} (h : key p = key q) : p = q :=
  ((key_prefix p q [] []).mp (by rw [h])).1

/-- Disjoint name spaces for free names and (unary) de Bruijn indices. -/
def indexVar (env : List Var) (x : Var) : Var :=
  let name := match env.idxOf? x with
    | some i => String.ofList ('#' :: List.replicate i '|')
    | none => String.ofList ('$' :: x.name.toList)
  {x with name}

mutual
  def indexed (env : List Var) : Pat → Pat
    | .var x => .var (indexVar env x)
    | .app h ps => .app h (indexedArgs env ps)
    | .un op s p => .un op s (indexed env p)
    | .bin op s p q => .bin op s (indexed env p) (indexed env q)
    | .bind op s x p => .bind op s {x with name := ""} (indexed (x :: env) p)
    | .test op u s p => .test op u s (indexed env p)
    | .cmp op u s p q => .cmp op u s (indexed env p) (indexed env q)
    | p => p

  def indexedArgs (env : List Var) : List Pat → List Pat
    | [] => []
    | p :: ps => indexed env p :: indexedArgs env ps
end

theorem indexedArgs_map (env : List Var) (ps : List Pat) :
    indexedArgs env ps = ps.map (indexed env) := by
  induction ps <;> simp_all [indexedArgs]

def alphaKey (env : List Var) (p : Pat) := key (indexed env p)

def orderKeyIn (env : List Var) (p : Pat) := (alphaKey env p, key p)

def orderKey := orderKeyIn []

theorem orderKey_injective {p q : Pat} (h : orderKey p = orderKey q) : p = q :=
  key_injective (congrArg Prod.snd h)

attribute [local instance] lexOrd

def leIn (env : List Var) (p q : Pat) : Bool :=
  (compare (orderKeyIn env p) (orderKeyIn env q)).isLE

private def leInFast (env : List Var) (p q : Pat) : Bool :=
  match compare (alphaKey env p) (alphaKey env q) with
  | .lt => true
  | .gt => false
  | .eq => (compare (key p) (key q)).isLE

@[csimp] private theorem leIn_eq_fast : @leIn = @leInFast := by
  funext env p q
  change ((compare (alphaKey env p) (alphaKey env q)).then (compare (key p) (key q))).isLE = _
  unfold leInFast
  cases compare (alphaKey env p) (alphaKey env q) <;> rfl

def le := leIn []

private theorem sorted (env : List Var) (xs : List Pat) :
    (xs.mergeSort (leIn env)).Pairwise (fun a b => leIn env a b = true) :=
  List.pairwise_mergeSort (le := leIn env)
    (fun _ _ _ => Std.TransOrd.isLE_trans) (by
      intro p q
      unfold leIn
      rw [← Std.OrientedCmp.isGE_eq_isLE (a := orderKeyIn env p)]
      cases compare (orderKeyIn env p) (orderKeyIn env q) <;> rfl) xs

theorem sort_perm {ps qs : List Pat} (perm : ps.Perm qs) :
    ps.mergeSort le = qs.mergeSort le :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h k =>
    orderKey_injective (Std.LawfulEqOrd.eq_of_compare (Std.OrientedCmp.isLE_antisymm h k)))
    (sorted [] ps) (sorted [] qs) (((List.mergeSort_perm _ _).trans perm).trans (List.mergeSort_perm _ _).symm)

theorem sorted_indexed (env : List Var) (ps : List Pat) :
    ((ps.mergeSort (leIn env)).map (indexed env)).Pairwise
      (fun a b => (compare (key a) (key b)).isLE = true) := by
  apply List.pairwise_map.mpr
  refine (sorted env ps).imp ?_
  intro a b h
  change ((compare (key (indexed env a)) (key (indexed env b))).then
    (compare (key a) (key b))).isLE = true at h
  cases e : compare (key (indexed env a)) (key (indexed env b)) <;> simp [e] at *

theorem sort_indexed {env env' : List Var} {ps qs : List Pat}
    (h : ps.map (indexed env) = qs.map (indexed env')) :
    (ps.mergeSort (leIn env)).map (indexed env) = (qs.mergeSort (leIn env')).map (indexed env') := by
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ h k =>
    key_injective (Std.LawfulEqOrd.eq_of_compare (Std.OrientedCmp.isLE_antisymm h k)))
    (sorted_indexed env ps) (sorted_indexed env' qs)
  exact ((List.mergeSort_perm _ _).map _).trans (h ▸ ((List.mergeSort_perm _ _).map _).symm)

end KoreLean.PatternOrder
