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
  | wild : Fits env (k + 1) [] (pat .Wild v t)
  | var : Fits env (k + 1) [x] (pat (.Var x) v t)
  | atPat : x ∉ xs → Fits env k xs (pat p v t) → Fits env (k + 1) (x :: xs) (pat (.At x p) v t)
  | either : xs.Perm ys → Fits env k xs (pat p v t) → Fits env k ys (pat q v t) →
      Fits env (k + 1) xs (pat (.Or p q) v t)
  | unit : Fits env (k + 1) [] (pat .Unit .Unit (.node "()" [] []))
  | yes : Fits env (k + 1) [] (pat .BoolTrue (.Bool b) (.node (if b then "true" else "false") [] []))
  | no : Fits env (k + 1) [] (pat .BoolFalse (.Bool b) (.node (if b then "true" else "false") [] []))
  | int : Fits env (k + 1) [] (pat (.IntLit n) (.Int w m) (.node ("#lit:i:" ++ toString m) [] []))
  | str : Fits env (k + 1) [] (pat (.StrLit s) (.Str (kayoStrUnescapeLit t)) (.node ("#lit:s:" ++ t) [] []))
  | tuplePat : Fits env k xs (tuple (p :: __kayo_fn_pat_list_vec rest) v t) →
      Fits env (k + 1) xs (pat (.Tuple p rest) v t)
  | last : Fits env k xs (pat p v t) → Fits env (k + 1) xs (tuple [p] v t)
  | pair : Separate xs ys → Fits env k xs (pat p v t) → Fits env k ys (tuple (q :: ps) w u) →
      Fits env (k + 1) (xs ++ ys) (tuple (p :: q :: ps) (.Tuple v w) (.node "(,)" [] [t, u]))
  | listPat : Fits env k xs (elems (__kayo_fn_list_pat_elem_list_vec es) vs t) →
      Fits env (k + 1) xs (pat (.List es) (.List vs) t)
  | nil : Fits env (k + 1) [] (elems [] [] (.node "[]" [] []))
  | excess : UInt64.ofNat (v :: vs).length ≠ 0 →
      Fits env (k + 1) [] (elems [] (v :: vs) (.node "::" [] [t, u]))
  | short : __kayo_fn_list_pat_elem_list_vec es = .Elem p :: ps →
      Binders env (.List es) xs → Fits env (k + 1) xs (elems (.Elem p :: ps) [] (.node "[]" [] []))
  | rest : Fits env (k + 1) [] (elems [.RestWild] vs t)
  | bindRest : Fits env (k + 2) [x] (elems [.RestBind x] vs t)
  | cons : Separate xs ys → Fits env k xs (pat p v t) → Fits env k ys (elems ps vs u) →
      Fits env (k + 1) (xs ++ ys) (elems (.Elem p :: ps) (v :: vs) (.node "::" [] [t, u]))
  | ctorUnit : Variant env en vn 0 → Variant env en other vs.length → vs.length = ts.length →
      Fits env (k + 1) [] (pat (.CtorUnit en vn) (.Ctor en other vs) (.node (en ++ "::" ++ other) [] ts))
  | ctorTuple : Variant env en vn vs.length → (__kayo_fn_pat_list_vec ps).length = vs.length →
      Fits env k xs (args (__kayo_fn_pat_list_vec ps) vs ts) →
      Fits env (k + 1) xs (pat (.CtorTuple en vn ps) (.Ctor en vn vs) (.node (en ++ "::" ++ vn) [] ts))
  | other : vn ≠ alt → Variant env en vn (__kayo_fn_pat_list_vec ps).length →
      Variant env en alt vs.length → vs.length = ts.length → Binders env (.CtorTuple en vn ps) xs →
      Fits env (k + 1) xs (pat (.CtorTuple en vn ps) (.Ctor en alt vs) (.node (en ++ "::" ++ alt) [] ts))
  | noArgs : Fits env (k + 1) [] (args [] [] [])
  | arg : Separate xs ys → Fits env k xs (pat p v t) → Fits env k ys (args ps vs ts) →
      Fits env (k + 1) (xs ++ ys) (args (p :: ps) (v :: vs) (t :: ts))
  | noneVal : Fits env (k + 1) [] (pat (.CtorUnit "Option" "None") .NoneVal (.node "Option::None" [] []))
  | someVal : __kayo_fn_pat_list_vec ps = [p] → Fits env k xs (pat p v t) →
      Fits env (k + 1) xs (pat (.CtorTuple "Option" "Some" ps) (.SomeVal v) (.node "Option::Some" [] [t]))
  | okVal : __kayo_fn_pat_list_vec ps = [p] → Fits env k xs (pat p v t) →
      Fits env (k + 1) xs (pat (.CtorTuple "Result" "Ok" ps) (.OkVal v) (.node "Result::Ok" [] [t]))
  | errVal : __kayo_fn_pat_list_vec ps = [p] → Fits env k xs (pat p v t) →
      Fits env (k + 1) xs (pat (.CtorTuple "Result" "Err" ps) (.ErrVal v) (.node "Result::Err" [] [t]))
  | notNone : Fits env (k + 1) [] (pat (.CtorUnit "Option" "None") (.SomeVal v) (.node "Option::Some" [] [t]))
  | notSome : Binders env (.CtorTuple "Option" "Some" ps) xs →
      Fits env (k + 1) xs (pat (.CtorTuple "Option" "Some" ps) .NoneVal (.node "Option::None" [] []))
  | notOk : Binders env (.CtorTuple "Result" "Ok" ps) xs →
      Fits env (k + 1) xs (pat (.CtorTuple "Result" "Ok" ps) (.ErrVal v) (.node "Result::Err" [] [t]))
  | notErr : Binders env (.CtorTuple "Result" "Err" ps) xs →
      Fits env (k + 1) xs (pat (.CtorTuple "Result" "Err" ps) (.OkVal v) (.node "Result::Ok" [] [t]))
  | named : RecordLayout env s fps vals ns vs → Fits env k xs (fields (unpack fps) vals (ns.zip vs)) →
      Fits env (k + 1) xs (pat (.Struct s fps) (.Struct s vals) (.node ("%" ++ s) ns vs))
  | anon : RecordLayout env s fps vals ns vs → Fits env k xs (fields (unpack fps) vals (ns.zip vs)) →
      Fits env (k + 1) xs (pat (.AnonStruct fps) (.Struct s vals) (.node ("%" ++ s) ns vs))
  | done : Fits env (k + 1) [] (fields [] vals layout)
  | field : Separate xs ys → vals.get (entry f).1 = some v → ((entry f).1, t) ∈ layout →
      Fits env k xs (pat (entry f).2 v t) → Fits env k ys (fields fs vals layout) →
      Fits env (k + 1) (xs ++ ys) (fields (f :: fs) vals layout)

theorem unary_hit {en vn ps p c t} (one : __kayo_fn_pat_list_vec ps = [p])
    (h : Hit (.CtorTuple en vn ps) (.node c [] [t])) : Hit p t := by
  have a := (ctor_hit h).2
  rw [one] at a
  cases a with
  | cons h _ => exact h

theorem fits_safe {env k xs j} (wf : Fits env k xs j) : Safe k xs j := by
  induction wf with
  | wild | unit | nil | rest | noArgs | noneVal | done => exact .pass (fun _ => rfl)
  | var => exact var_safe _ _ _
  | atPat ne _ ih => exact at_safe ih ne
  | either same _ _ l r => exact or_safe l r same
  | @yes _ b | @no _ b =>
    cases b <;> first | exact .pass (fun _ => rfl) | skip
    refine Safe.miss ?_ (fun _ => rfl)
    rintro ⟨m, ⟨_ | n, a, eq, i, mem⟩, h⟩
    · contradiction
    cases eq
    obtain ⟨rfl, _⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    exact absurd (ctor_payload h).1 (by decide)
  | int => exact int_safe _ _ _
  | str => exact str_safe _ _
  | tuplePat _ ih => exact ih.wrap tuple_hit (by intros; match_step)
  | last _ ih => exact ih.wrap singleton_hit (by intros; match_step)
  | pair dis _ _ l r =>
    exact l.seq r dis pair_hit (by intros; match_step) (by intros; match_step)
  | listPat _ ih => exact ih.wrap list_hit (by intros; match_step)
  | excess ne =>
    apply Safe.miss
    · rintro ⟨m, ⟨_ | n, a, eq, i, mem⟩, h⟩
      · contradiction
      cases eq
      obtain ⟨rfl, _⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
      exact absurd (ctor_payload h).1 (by decide)
    · have diff := beq_eq_false_iff_ne.mpr ne
      intro e; match_step
  | short => exact .miss (fun h => absurd (cons_hit h).1 (by decide)) (fun _ => rfl)
  | @bindRest k x vs t =>
    intro e f
    have h := f x (.head _)
    refine .inr ⟨_, ?_, fresh_insert e x (.List vs) h⟩
    have r : Returns (k + 1) (pat (.Var x) (.List vs) t) e (some (e.insert x (.List vs))) := by match_step
    match_step
  | cons dis _ _ l r =>
    apply l.seq r dis _ (by intros; match_step) (by intros; match_step)
    intro h
    obtain ⟨_, _, _, eq, hx, hy⟩ := cons_hit h
    cases eq
    exact ⟨hx, hy⟩
  | ctorUnit _ _ len => exact ctor_unit_safe len
  | ctorTuple _ _ _ ih => exact ctor_args_safe ih
  | other ne => exact ctor_other_safe ne
  | arg dis _ _ l r =>
    apply l.seq r dis _ (by intros; match_step) (by intros; match_step)
    intro h
    cases h with
    | cons a b => exact ⟨a, b⟩
  | someVal one _ ih | okVal one _ ih | errVal one _ ih =>
    exact ih.wrap (unary_hit one) (by intros; match_step)
  | notNone => exact .miss (fun h => absurd (unit_hit h).1 (by decide)) (fun _ => rfl)
  | @notSome ps | @notOk ps | @notErr ps =>
    refine .miss (fun h => absurd (ctor_hit h).1 (by decide)) ?_
    intro e
    cases hp : __kayo_fn_pat_list_vec ps with
    | nil => match_step
    | cons p tail => cases tail <;> match_step
  | named shape _ ih => exact ih.wrap (struct_hit shape.1) (by intros; match_step)
  | anon shape _ ih => exact ih.wrap (anon_hit shape.1) (by intros; match_step)
  | @field xs ys v layout f t k fs vals dis get mem _ _ l r =>
    apply l.seq r dis
    · intro h
      exact ⟨h f (.head _) t mem, fun a ha => h a (.tail _ ha)⟩
    · intros; cases f <;> simp only [entry] at * <;> match_step
    · intros; cases f <;> simp only [entry] at * <;> match_step

end KayoLangProofs.Bridge
