import KayoLangProofs.MatchBinding

open KayoSpec
namespace KayoLangProofs.Bridge

def Separate (xs ys : Names) := ∀ x ∈ ys, x ∉ xs

def Variant (env : CheckEnv) (en vn : String) (arity : Nat) :=
  ∃ ds, env.variants.get en = some ds ∧
    ((.Unit vn ∈ ds ∧ arity = 0) ∨
     ∃ types, .Tuple vn types ∈ ds ∧ (__kayo_fn_type_list_vec types).length = arity)

def RecordLayout (env : CheckEnv) (s : String) (fps : KFieldPatList)
    (vals : Bindings) (ns : Names) (vs : List Value) :=
  (keys ((unpack fps).map entry)).Nodup ∧ ns.Nodup ∧ ns.length = vs.length ∧
  ∃ ds, env.struct_fields.get s = some ds ∧
    (ds.map fun | .Field n _ => n).Perm (keys vals.entries) ∧
    (keys vals.entries).Nodup ∧ ∀ n ∈ ns, n ∈ keys vals.entries

def Binders (env : CheckEnv) (p : KPat) (xs : Names) :=
  __kayo_fn_check_pattern p env = .ok (.ok xs)

inductive Fits (env : CheckEnv) : Nat → Names → Job → Prop where
  | wild {k : Nat} {v : KVal} {t : Value} : Fits env (k + 1) [] (pat .Wild v t)
  | var {k : Nat} {x : String} {v : KVal} {t : Value} : Fits env (k + 1) [x] (pat (.Var x) v t)
  | atPat {xs : Names} {x : String} {k : Nat} {p : KPat} {v : KVal} {t : Value} :
      x ∉ xs → Fits env k xs (pat p v t) → Fits env (k + 1) (x :: xs) (pat (.At x p) v t)
  | either {k : Nat} {xs : Names} {p : KPat} {v : KVal} {t : Value} {ys : Names} {q : KPat} :
      xs.Perm ys → Fits env k xs (pat p v t) → Fits env k ys (pat q v t) →
      Fits env (k + 1) xs (pat (.Or p q) v t)
  | unit {k : Nat} : Fits env (k + 1) [] (pat .Unit .Unit (.node "()" [] []))
  | yes {k : Nat} {b : Bool} :
      Fits env (k + 1) [] (pat .BoolTrue (.Bool b) (.node (if b then "true" else "false") [] []))
  | no {k : Nat} {b : Bool} :
      Fits env (k + 1) [] (pat .BoolFalse (.Bool b) (.node (if b then "true" else "false") [] []))
  | int {k : Nat} {n : Int} {w : KWidth} {m : Int} :
      Fits env (k + 1) [] (pat (.IntLit n) (.Int w m) (.node ("#lit:i:" ++ toString m) [] []))
  | str {k : Nat} {s t : String} :
      Fits env (k + 1) [] (pat (.StrLit s) (.Str (kayoStrUnescapeLit t)) (.node ("#lit:s:" ++ t) [] []))
  | tuplePat {k : Nat} {xs : Names} {p : KPat} {rest : KPatList} {v : KVal} {t : Value} :
      Fits env k xs (tuple (p :: __kayo_fn_pat_list_vec rest) v t) →
      Fits env (k + 1) xs (pat (.Tuple p rest) v t)
  | last {k : Nat} {xs : Names} {p : KPat} {v : KVal} {t : Value} :
      Fits env k xs (pat p v t) → Fits env (k + 1) xs (tuple [p] v t)
  | pair {xs ys : Names} {k : Nat} {p : KPat} {v : KVal} {t : Value} {q : KPat} {ps : List KPat}
      {w : KVal} {u : Value} :
      Separate xs ys → Fits env k xs (pat p v t) → Fits env k ys (tuple (q :: ps) w u) →
      Fits env (k + 1) (xs ++ ys) (tuple (p :: q :: ps) (.Tuple v w) (.node "(,)" [] [t, u]))
  | listPat {k : Nat} {xs : Names} {es : KListPatElemList} {vs : List KVal} {t : Value} :
      Fits env k xs (elems (__kayo_fn_list_pat_elem_list_vec es) vs t) →
      Fits env (k + 1) xs (pat (.List es) (.List vs) t)
  | nil {k : Nat} : Fits env (k + 1) [] (elems [] [] (.node "[]" [] []))
  | excess {v : KVal} {vs : List KVal} {k : Nat} {t u : Value} : UInt64.ofNat (v :: vs).length ≠ 0 →
      Fits env (k + 1) [] (elems [] (v :: vs) (.node "::" [] [t, u]))
  | short {es : KListPatElemList} {ps : List KListPatElem} {p : KPat} {xs : Names} {k : Nat} :
      __kayo_fn_list_pat_elem_list_vec es = .Elem p :: ps →
      Binders env (.List es) xs → Fits env (k + 1) xs (elems (.Elem p :: ps) [] (.node "[]" [] []))
  | rest {k : Nat} {vs : List KVal} {t : Value} : Fits env (k + 1) [] (elems [.RestWild] vs t)
  | bindRest {k : Nat} {x : String} {vs : List KVal} {t : Value} :
      Fits env (k + 2) [x] (elems [.RestBind x] vs t)
  | cons {xs ys : Names} {k : Nat} {p : KPat} {v : KVal} {t : Value} {ps : List KListPatElem}
      {vs : List KVal} {u : Value} :
      Separate xs ys → Fits env k xs (pat p v t) → Fits env k ys (elems ps vs u) →
      Fits env (k + 1) (xs ++ ys) (elems (.Elem p :: ps) (v :: vs) (.node "::" [] [t, u]))
  | ctorUnit {en vn other : String} {k : Nat} {vs : List KVal} {ts : List Value} :
      Variant env en vn 0 → Variant env en other vs.length → vs.length = ts.length →
      Fits env (k + 1) [] (pat (.CtorUnit en vn) (.Ctor en other vs) (.node (en ++ "::" ++ other) [] ts))
  | ctorTuple {en vn : String} {ps : KPatList} {k : Nat} {xs : Names} {vs : List KVal}
      {ts : List Value} :
      Variant env en vn vs.length → (__kayo_fn_pat_list_vec ps).length = vs.length →
      Fits env k xs (args (__kayo_fn_pat_list_vec ps) vs ts) →
      Fits env (k + 1) xs (pat (.CtorTuple en vn ps) (.Ctor en vn vs) (.node (en ++ "::" ++ vn) [] ts))
  | other {vn alt en : String} {ps : KPatList} {xs : Names} {k : Nat} {vs : List KVal}
      {ts : List Value} :
      vn ≠ alt → Variant env en vn (__kayo_fn_pat_list_vec ps).length →
      Variant env en alt vs.length → vs.length = ts.length → Binders env (.CtorTuple en vn ps) xs →
      Fits env (k + 1) xs (pat (.CtorTuple en vn ps) (.Ctor en alt vs) (.node (en ++ "::" ++ alt) [] ts))
  | noArgs {k : Nat} : Fits env (k + 1) [] (args [] [] [])
  | arg {xs ys : Names} {k : Nat} {p : KPat} {v : KVal} {t : Value} {ps : List KPat}
      {vs : List KVal} {ts : List Value} :
      Separate xs ys → Fits env k xs (pat p v t) → Fits env k ys (args ps vs ts) →
      Fits env (k + 1) (xs ++ ys) (args (p :: ps) (v :: vs) (t :: ts))
  | noneVal {k : Nat} :
      Fits env (k + 1) [] (pat (.CtorUnit "Option" "None") .NoneVal (.node "Option::None" [] []))
  | someVal {ps : KPatList} {p : KPat} {k : Nat} {xs : Names} {v : KVal} {t : Value} :
      __kayo_fn_pat_list_vec ps = [p] → Fits env k xs (pat p v t) →
      Fits env (k + 1) xs (pat (.CtorTuple "Option" "Some" ps) (.SomeVal v) (.node "Option::Some" [] [t]))
  | okVal {ps : KPatList} {p : KPat} {k : Nat} {xs : Names} {v : KVal} {t : Value} :
      __kayo_fn_pat_list_vec ps = [p] → Fits env k xs (pat p v t) →
      Fits env (k + 1) xs (pat (.CtorTuple "Result" "Ok" ps) (.OkVal v) (.node "Result::Ok" [] [t]))
  | errVal {ps : KPatList} {p : KPat} {k : Nat} {xs : Names} {v : KVal} {t : Value} :
      __kayo_fn_pat_list_vec ps = [p] → Fits env k xs (pat p v t) →
      Fits env (k + 1) xs (pat (.CtorTuple "Result" "Err" ps) (.ErrVal v) (.node "Result::Err" [] [t]))
  | notNone {k : Nat} {v : KVal} {t : Value} :
      Fits env (k + 1) [] (pat (.CtorUnit "Option" "None") (.SomeVal v) (.node "Option::Some" [] [t]))
  | notSome {ps : KPatList} {xs : Names} {k : Nat} :
      Binders env (.CtorTuple "Option" "Some" ps) xs →
      Fits env (k + 1) xs (pat (.CtorTuple "Option" "Some" ps) .NoneVal (.node "Option::None" [] []))
  | notOk {ps : KPatList} {xs : Names} {k : Nat} {v : KVal} {t : Value} :
      Binders env (.CtorTuple "Result" "Ok" ps) xs →
      Fits env (k + 1) xs (pat (.CtorTuple "Result" "Ok" ps) (.ErrVal v) (.node "Result::Err" [] [t]))
  | notErr {ps : KPatList} {xs : Names} {k : Nat} {v : KVal} {t : Value} :
      Binders env (.CtorTuple "Result" "Err" ps) xs →
      Fits env (k + 1) xs (pat (.CtorTuple "Result" "Err" ps) (.OkVal v) (.node "Result::Ok" [] [t]))
  | named {s : String} {fps : KFieldPatList} {vals : Bindings} {ns : Names} {vs : List Value}
      {k : Nat} {xs : Names} :
      RecordLayout env s fps vals ns vs → Fits env k xs (fields (unpack fps) vals (ns.zip vs)) →
      Fits env (k + 1) xs (pat (.Struct s fps) (.Struct s vals) (.node ("%" ++ s) ns vs))
  | anon {s : String} {fps : KFieldPatList} {vals : Bindings} {ns : Names} {vs : List Value}
      {k : Nat} {xs : Names} :
      RecordLayout env s fps vals ns vs → Fits env k xs (fields (unpack fps) vals (ns.zip vs)) →
      Fits env (k + 1) xs (pat (.AnonStruct fps) (.Struct s vals) (.node ("%" ++ s) ns vs))
  | done {k : Nat} {vals : Bindings} {layout : List (String × Value)} :
      Fits env (k + 1) [] (fields [] vals layout)
  | field {xs ys : Names} {v : KVal} {layout : List (String × Value)} {f : KFieldPat} {t : Value}
      {k : Nat} {fs : List KFieldPat} {vals : Bindings} :
      Separate xs ys → vals.get (entry f).1 = some v → ((entry f).1, t) ∈ layout →
      Fits env k xs (pat (entry f).2 v t) → Fits env k ys (fields fs vals layout) →
      Fits env (k + 1) (xs ++ ys) (fields (f :: fs) vals layout)

theorem unary_hit {en vn ps p c t} (one : __kayo_fn_pat_list_vec ps = [p])
    (h : Hit (.CtorTuple en vn ps) (.node c [] [t])) : Hit p t := by
  have a := (ctor_hit h).2
  rw [one] at a
  cases a with
  | cons h _ => exact h

section Leaves
variable {k : Nat}

theorem wild_safe {v : KVal} {t : Value} : Safe (k + 1) [] (pat .Wild v t) :=
  Safe.pass (fun _ => rfl)

theorem unit_safe : Safe (k + 1) [] (pat .Unit .Unit (.node "()" [] [])) :=
  Safe.pass (fun _ => rfl)

theorem bool_true_safe (b : Bool) :
    Safe (k + 1) [] (pat .BoolTrue (.Bool b) (.node (if b then "true" else "false") [] [])) := by
  cases b <;> first | exact .pass (fun _ => rfl) | skip
  refine Safe.miss ?_ (fun _ => rfl)
  rintro ⟨m, ⟨_ | n, a, eq, i, mem⟩, h⟩
  · contradiction
  cases eq
  obtain ⟨rfl, _⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
  exact absurd (ctor_payload h).1 (by decide)

theorem bool_false_safe (b : Bool) :
    Safe (k + 1) [] (pat .BoolFalse (.Bool b) (.node (if b then "true" else "false") [] [])) := by
  cases b <;> first | exact .pass (fun _ => rfl) | skip
  refine Safe.miss ?_ (fun _ => rfl)
  rintro ⟨m, ⟨_ | n, a, eq, i, mem⟩, h⟩
  · contradiction
  cases eq
  obtain ⟨rfl, _⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
  exact absurd (ctor_payload h).1 (by decide)

theorem none_val_safe :
    Safe (k + 1) [] (pat (.CtorUnit "Option" "None") .NoneVal (.node "Option::None" [] [])) :=
  Safe.pass (fun _ => rfl)

theorem not_none_safe {v : KVal} {t : Value} :
    Safe (k + 1) []
      (pat (.CtorUnit "Option" "None") (.SomeVal v) (.node "Option::Some" [] [t])) :=
  Safe.miss (fun h => absurd (unit_hit h).1 (by decide)) (fun _ => rfl)

end Leaves

section Tuples
variable {k : Nat} {xs ys : Names} {p q : KPat} {v w : KVal} {t u : Value} {ps : List KPat}

theorem tuple_pat_safe {rest} (ih : Safe k xs (tuple (p :: __kayo_fn_pat_list_vec rest) v t)) :
    Safe (k + 1) xs (pat (.Tuple p rest) v t) :=
  ih.wrap tuple_hit (by intros; match_step)

theorem tuple_last_safe (ih : Safe k xs (pat p v t)) : Safe (k + 1) xs (tuple [p] v t) :=
  ih.wrap singleton_hit (by intros; match_step)

theorem tuple_pair_safe (dis : Separate xs ys) (l : Safe k xs (pat p v t))
    (r : Safe k ys (tuple (q :: ps) w u)) :
    Safe (k + 1) (xs ++ ys) (tuple (p :: q :: ps) (.Tuple v w) (.node "(,)" [] [t, u])) :=
  l.seq r dis pair_hit (by intros; match_step) (by intros; match_step)

end Tuples

section Lists
variable {k : Nat} {xs ys : Names} {p : KPat} {v : KVal} {t u : Value}
  {ps : List KListPatElem} {vs : List KVal}

theorem list_pat_safe {es}
    (ih : Safe k xs (elems (__kayo_fn_list_pat_elem_list_vec es) vs t)) :
    Safe (k + 1) xs (pat (.List es) (.List vs) t) :=
  ih.wrap list_hit (by intros; match_step)

theorem elems_nil_safe : Safe (k + 1) [] (elems [] [] (.node "[]" [] [])) :=
  Safe.pass (fun _ => rfl)

theorem elems_excess_safe (ne : UInt64.ofNat (v :: vs).length ≠ 0) :
    Safe (k + 1) [] (elems [] (v :: vs) (.node "::" [] [t, u])) := by
  apply Safe.miss
  · rintro ⟨m, ⟨_ | n, a, eq, i, mem⟩, h⟩
    · contradiction
    cases eq
    obtain ⟨rfl, _⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    exact absurd (ctor_payload h).1 (by decide)
  · have diff := beq_eq_false_iff_ne.mpr ne
    intro e; match_step

theorem elems_short_safe : Safe (k + 1) xs (elems (.Elem p :: ps) [] (.node "[]" [] [])) :=
  Safe.miss (fun h => absurd (cons_hit h).1 (by decide)) (fun _ => rfl)

theorem elems_rest_safe : Safe (k + 1) [] (elems [.RestWild] vs t) :=
  Safe.pass (fun _ => rfl)

theorem elems_bind_rest_safe (x : String) (vs : List KVal) (t : Value) :
    Safe (k + 2) [x] (elems [.RestBind x] vs t) := by
  intro e f
  have h := f x (.head _)
  refine .inr ⟨_, ?_, fresh_insert e x (.List vs) h⟩
  have r : Returns (k + 1) (pat (.Var x) (.List vs) t) e (some (e.insert x (.List vs))) := by match_step
  match_step

theorem elems_cons_safe (dis : Separate xs ys) (l : Safe k xs (pat p v t))
    (r : Safe k ys (elems ps vs u)) :
    Safe (k + 1) (xs ++ ys) (elems (.Elem p :: ps) (v :: vs) (.node "::" [] [t, u])) := by
  apply l.seq r dis _ (by intros; match_step) (by intros; match_step)
  intro h
  obtain ⟨_, _, _, eq, hx, hy⟩ := cons_hit h
  cases eq
  exact ⟨hx, hy⟩

end Lists

section Constructors
variable {k : Nat} {xs ys : Names} {p : KPat} {v : KVal} {t : Value}
  {ps : List KPat} {vs : List KVal} {ts : List Value}

theorem args_nil_safe : Safe (k + 1) [] (args [] [] []) :=
  Safe.pass (fun _ => rfl)

theorem args_cons_safe (dis : Separate xs ys) (l : Safe k xs (pat p v t))
    (r : Safe k ys (args ps vs ts)) :
    Safe (k + 1) (xs ++ ys) (args (p :: ps) (v :: vs) (t :: ts)) := by
  apply l.seq r dis _ (by intros; match_step) (by intros; match_step)
  intro h
  cases h with
  | cons a b => exact ⟨a, b⟩

theorem some_val_safe {pl} (one : __kayo_fn_pat_list_vec pl = [p]) (ih : Safe k xs (pat p v t)) :
    Safe (k + 1) xs
      (pat (.CtorTuple "Option" "Some" pl) (.SomeVal v) (.node "Option::Some" [] [t])) :=
  ih.wrap (unary_hit one) (by intros; match_step)

theorem ok_val_safe {pl} (one : __kayo_fn_pat_list_vec pl = [p]) (ih : Safe k xs (pat p v t)) :
    Safe (k + 1) xs
      (pat (.CtorTuple "Result" "Ok" pl) (.OkVal v) (.node "Result::Ok" [] [t])) :=
  ih.wrap (unary_hit one) (by intros; match_step)

theorem err_val_safe {pl} (one : __kayo_fn_pat_list_vec pl = [p]) (ih : Safe k xs (pat p v t)) :
    Safe (k + 1) xs
      (pat (.CtorTuple "Result" "Err" pl) (.ErrVal v) (.node "Result::Err" [] [t])) :=
  ih.wrap (unary_hit one) (by intros; match_step)

theorem not_some_safe {pl} :
    Safe (k + 1) xs
      (pat (.CtorTuple "Option" "Some" pl) .NoneVal (.node "Option::None" [] [])) := by
  refine .miss (fun h => absurd (ctor_hit h).1 (by decide)) ?_
  intro e
  simp only [Returns, pat, match_pat_raw_succ, __kayo_body_match_pat]
  generalize __kayo_fn_pat_list_vec pl = ps
  cases ps with
  | nil => rfl
  | cons p tail => cases tail <;> rfl

theorem not_ok_safe {pl} :
    Safe (k + 1) xs
      (pat (.CtorTuple "Result" "Ok" pl) (.ErrVal v) (.node "Result::Err" [] [t])) := by
  refine .miss (fun h => absurd (ctor_hit h).1 (by decide)) ?_
  intro e
  simp only [Returns, pat, match_pat_raw_succ, __kayo_body_match_pat]
  generalize __kayo_fn_pat_list_vec pl = ps
  cases ps with
  | nil => rfl
  | cons p tail => cases tail <;> rfl

theorem not_err_safe {pl} :
    Safe (k + 1) xs
      (pat (.CtorTuple "Result" "Err" pl) (.OkVal v) (.node "Result::Ok" [] [t])) := by
  refine .miss (fun h => absurd (ctor_hit h).1 (by decide)) ?_
  intro e
  simp only [Returns, pat, match_pat_raw_succ, __kayo_body_match_pat]
  generalize __kayo_fn_pat_list_vec pl = ps
  cases ps with
  | nil => rfl
  | cons p tail => cases tail <;> rfl

end Constructors

section Records
variable {env : CheckEnv} {k : Nat} {xs ys : Names} {s : String} {fps : KFieldPatList}
  {vals : Bindings} {ns : Names} {vs : List Value}

theorem struct_named_safe (shape : RecordLayout env s fps vals ns vs)
    (ih : Safe k xs (fields (unpack fps) vals (ns.zip vs))) :
    Safe (k + 1) xs (pat (.Struct s fps) (.Struct s vals) (.node ("%" ++ s) ns vs)) :=
  ih.wrap (struct_hit shape.1) (by intros; match_step)

theorem struct_anon_safe (shape : RecordLayout env s fps vals ns vs)
    (ih : Safe k xs (fields (unpack fps) vals (ns.zip vs))) :
    Safe (k + 1) xs (pat (.AnonStruct fps) (.Struct s vals) (.node ("%" ++ s) ns vs)) :=
  ih.wrap (anon_hit shape.1) (by intros; match_step)

theorem fields_nil_safe {layout : List (String × Value)} :
    Safe (k + 1) [] (fields [] vals layout) :=
  Safe.pass (fun _ => rfl)

theorem fields_cons_safe {f : KFieldPat} {v : KVal} {t : Value}
    {layout : List (String × Value)} {fs : List KFieldPat}
    (dis : Separate xs ys) (get : vals.get (entry f).1 = some v)
    (mem : ((entry f).1, t) ∈ layout) (l : Safe k xs (pat (entry f).2 v t))
    (r : Safe k ys (fields fs vals layout)) :
    Safe (k + 1) (xs ++ ys) (fields (f :: fs) vals layout) := by
  apply l.seq r dis
  · intro h
    exact ⟨h f (.head _) t mem, fun a ha => h a (.tail _ ha)⟩
  · intros; cases f <;> simp only [entry] at * <;> match_step
  · intros; cases f <;> simp only [entry] at * <;> match_step

end Records

theorem fits_safe {env k xs j} (wf : Fits env k xs j) : Safe k xs j := by
  induction wf with
  | wild => exact wild_safe
  | var => exact var_safe _ _ _
  | atPat ne _ ih => exact at_safe ih ne
  | either same _ _ l r => exact or_safe l r same
  | unit => exact unit_safe
  | yes => exact bool_true_safe _
  | no => exact bool_false_safe _
  | int => exact int_safe _ _ _
  | str => exact str_safe _ _
  | tuplePat _ ih => exact tuple_pat_safe ih
  | last _ ih => exact tuple_last_safe ih
  | pair dis _ _ l r => exact tuple_pair_safe dis l r
  | listPat _ ih => exact list_pat_safe ih
  | nil => exact elems_nil_safe
  | excess ne => exact elems_excess_safe ne
  | short => exact elems_short_safe
  | rest => exact elems_rest_safe
  | bindRest => exact elems_bind_rest_safe _ _ _
  | cons dis _ _ l r => exact elems_cons_safe dis l r
  | ctorUnit _ _ len => exact ctor_unit_safe len
  | ctorTuple _ _ _ ih => exact ctor_args_safe ih
  | other ne => exact ctor_other_safe ne
  | noArgs => exact args_nil_safe
  | arg dis _ _ l r => exact args_cons_safe dis l r
  | noneVal => exact none_val_safe
  | someVal one _ ih => exact some_val_safe one ih
  | okVal one _ ih => exact ok_val_safe one ih
  | errVal one _ ih => exact err_val_safe one ih
  | notNone => exact not_none_safe
  | notSome => exact not_some_safe
  | notOk => exact not_ok_safe
  | notErr => exact not_err_safe
  | named shape _ ih => exact struct_named_safe shape ih
  | anon shape _ ih => exact struct_anon_safe shape ih
  | done => exact fields_nil_safe
  | field dis get mem _ _ l r => exact fields_cons_safe dis get mem l r

end KayoLangProofs.Bridge
