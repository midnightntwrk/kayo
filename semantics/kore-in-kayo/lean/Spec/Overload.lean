module
public import Spec.OverloadDecls
public import Spec.OverloadCmp
public import Spec.OverloadCanon
public import Spec.Types
public import Spec.Ast
public import Spec.Signature

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
@[expose] def __kayo_fn_apart_key_m8overload (f : String) (g : String) : String :=
  Id.run ((pure (KayoConcat.kConcat (KayoConcat.kConcat f "|") g)) : Id String)
@[expose] def __kayo_fn_link_key (wide : String) (narrow : String) : String :=
  Id.run ((pure (KayoConcat.kConcat (KayoConcat.kConcat wide ">") narrow)) : Id String)
@[expose] def __kayo_fn_linked (o : Overloads) (wide : String) (narrow : String) : Bool :=
  Id.run ((pure (KayoSet.contains (o).links (__kayo_fn_link_key wide narrow))) : Id Bool)
@[expose] def __kayo_fn_common_parent (o : Overloads) (f : String) (g : String) : (Option String) :=
  Id.run ((let above := (KayoMap.getOr (o).parents g ([] : List String)); (do let __k_scrut_5 ← (do let __k_fl_1 ← (pure (KayoMap.getOr (o).parents f ([] : List String))); let __k_fi_2 ← (pure ([] : List String)); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (let q := __fold_el_1; (do let __k_if_4 ← (if (__kayo_fn_has above q) then (pure (!(__kayo_fn_linked o f q))) else pure false); if __k_if_4 then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_2); (match __k_scrut_5 with | [q] => (pure (Option.some q)) | _ => (pure Option.none)))) : Id (Option String))
@[expose] def __kayo_fn_cast_up (p : KoreSort) (q : KoreSort) (t : KorePattern) : KorePattern :=
  (match t with | (KorePattern.App (KoreApp.App "inj" (a :: [b]) [x])) => (if (b == p) then (KorePattern.App (KoreApp.App "inj" [a, q] [x])) else (KorePattern.App (KoreApp.App "inj" [p, q] [t]))) | _ => (KorePattern.App (KoreApp.App "inj" [p, q] [t])))
@[expose] section
inductive kayo_raisedIn where
  | call_raised (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern))
inductive kayo_raisedOut where
  | ret_raised : (List KorePattern) → kayo_raisedOut
abbrev __kayo_req_raised {ε : Type} (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) : KayoBody kayo_raisedIn kayo_raisedOut ε (List KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_raised ps qs ts)) fun
    | .ret_raised v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_raised (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) : KayoBody kayo_raisedIn kayo_raisedOut Empty (List KorePattern) :=
  (let __k_scrut_0 := (ps, (qs, ts)); (match __k_scrut_0 with | ((p :: pr), ((q :: qr), (t :: tr))) => (do let __k_a_2 ← (do let __k_el_1 ← (if (p == q) then (pure t) else (pure (__kayo_fn_cast_up p q t))); pure [__k_el_1]); let __k_b_3 ← ((__kayo_req_raised pr qr tr)); pure (__k_a_2 ++ __k_b_3)) | _ => (pure ts)))
def kayo_raised_body : kayo_raisedIn → KayoBody kayo_raisedIn kayo_raisedOut Empty kayo_raisedOut
  | .call_raised ps qs ts => do let v ← __kayo_body_raised ps qs ts; pure (.ret_raised v)
def kayo_raised_step (r : kayo_raisedIn → Outcome kayo_raisedOut) (s : kayo_raisedIn) := (kayo_raised_body s).run r
theorem kayo_raised_fuel_mono : FuelMono (runFuel kayo_raised_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_raised_body)
def __kayo_fn_raised_fuel (fuel : Nat) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) : Outcome (List KorePattern) := do
  match ← runFuel kayo_raised_step fuel (.call_raised ps qs ts) with
  | .ret_raised v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_raised := @__kayo_fn_raised_fuel
def __kayo_fn_raised (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) : Outcome (List KorePattern) := __kayo_fn_raised_fuel defaultFuel ps qs ts
end
@[expose] def __kayo_fn_plain_sig (syms : (KayoMap String SymInfo)) (f : String) : (Option ((List KoreSort) × KoreSort)) :=
  Id.run ((let __k_scrut_0 := (KayoMap.get syms f); (match __k_scrut_0 with | (Option.some (SymInfo.Sym [] args r)) => (pure (Option.some (args, r))) | _ => (pure Option.none))) : Id (Option ((List KoreSort) × KoreSort)))
@[expose] def __kayo_fn_args_of (syms : (KayoMap String SymInfo)) (f : String) : (List KoreSort) :=
  (match (__kayo_fn_plain_sig syms f) with | (Option.some (args, _)) => args | Option.none => [])
@[expose] def __kayo_fn_sorts_of (syms : (KayoMap String SymInfo)) (f : String) : (List KoreSort) :=
  (__kayo_fn_args_of syms f)
@[expose] def __kayo_fn_plain_result (syms : (KayoMap String SymInfo)) (f : String) : (Option KoreSort) :=
  (match (__kayo_fn_plain_sig syms f) with | (Option.some (_, r)) => (Option.some r) | Option.none => Option.none)
@[expose] def __kayo_fn_touches (o : Overloads) (f : String) : Bool :=
  Id.run ((if (o).on then (if (KayoSet.contains (o).members f) then pure true else (pure (KayoSet.contains (o).fn_heads f))) else pure false) : Id Bool)
@[expose] def __kayo_fn_attr_names (attrs : (List KoreApp)) (acc : (KayoSet String)) : (KayoSet String) :=
  Id.run ((do let __k_fl_0 ← (pure attrs); let __k_fi_1 ← (pure acc); __k_fl_0.foldlM (fun out a => (match a with | (KoreApp.App n _ xs) => (if (n == "symbol-overload") then (do let __k_fl_2 ← (pure xs); let __k_fi_3 ← (pure out); __k_fl_2.foldlM (fun o x => (match x with | (KorePattern.App (KoreApp.App f _ _)) => (pure (KayoSet.insert o f)) | _ => (pure o))) __k_fi_3) else (pure out)))) __k_fi_1) : Id (KayoSet String))
@[expose] def __kayo_fn_no_anywhere : Anywhere :=
  Id.run ((pure ({ apart := ([] : List String), fixed := (KayoSet.empty : KayoSet String) } : Anywhere)) : Id Anywhere)
@[expose] def __kayo_fn_attr_pairs (attrs : (List KoreApp)) : (List (String × String)) :=
  Id.run ((do let __k_fl_0 ← (pure attrs); let __k_fi_1 ← (pure ([] : List (String × String))); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let a := __fold_el_1; (do let __k_scrut_3 ← (match a with | (KoreApp.App n [] ((KorePattern.App (KoreApp.App q [] [])) :: [(KorePattern.App (KoreApp.App p [] []))])) => (if (n == "symbol-overload") then (pure (Option.some (q, p))) else (pure Option.none)) | _ => (pure Option.none)); (match __k_scrut_3 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1) : Id (List (String × String)))
@[expose] section
inductive kayo_lifted_argsIn where
  | call_lifted_args (xs : (List KorePattern)) (ks : (List KorePattern)) (ps : (List KoreSort)) (qs : (List KoreSort))
inductive kayo_lifted_argsOut where
  | ret_lifted_args : Bool → kayo_lifted_argsOut
abbrev __kayo_req_lifted_args {ε : Type} (xs : (List KorePattern)) (ks : (List KorePattern)) (ps : (List KoreSort)) (qs : (List KoreSort)) : KayoBody kayo_lifted_argsIn kayo_lifted_argsOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_lifted_args xs ks ps qs)) fun
    | .ret_lifted_args v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_lifted_args (xs : (List KorePattern)) (ks : (List KorePattern)) (ps : (List KoreSort)) (qs : (List KoreSort)) : KayoBody kayo_lifted_argsIn kayo_lifted_argsOut Empty Bool :=
  (let __k_scrut_0 := (xs, (ks, (ps, qs))); (match __k_scrut_0 with | ([], ([], ([], []))) => (pure true) | ((x :: xr), ((k :: kr), ((p :: pr), (q :: qr)))) => (do let __k_sc_1 ← (if (p == q) then (pure (x == k)) else (pure (x == (KorePattern.App (KoreApp.App "inj" [p, q] [k]))))); if __k_sc_1 then ((__kayo_req_lifted_args xr kr pr qr)) else pure false) | _ => (pure false)))
def kayo_lifted_args_body : kayo_lifted_argsIn → KayoBody kayo_lifted_argsIn kayo_lifted_argsOut Empty kayo_lifted_argsOut
  | .call_lifted_args xs ks ps qs => do let v ← __kayo_body_lifted_args xs ks ps qs; pure (.ret_lifted_args v)
def kayo_lifted_args_step (r : kayo_lifted_argsIn → Outcome kayo_lifted_argsOut) (s : kayo_lifted_argsIn) := (kayo_lifted_args_body s).run r
theorem kayo_lifted_args_fuel_mono : FuelMono (runFuel kayo_lifted_args_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_lifted_args_body)
def __kayo_fn_lifted_args_fuel (fuel : Nat) (xs : (List KorePattern)) (ks : (List KorePattern)) (ps : (List KoreSort)) (qs : (List KoreSort)) : Outcome Bool := do
  match ← runFuel kayo_lifted_args_step fuel (.call_lifted_args xs ks ps qs) with
  | .ret_lifted_args v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lifted_args := @__kayo_fn_lifted_args_fuel
def __kayo_fn_lifted_args (xs : (List KorePattern)) (ks : (List KorePattern)) (ps : (List KoreSort)) (qs : (List KoreSort)) : Outcome Bool := __kayo_fn_lifted_args_fuel defaultFuel xs ks ps qs
end
def __kayo_fn_axiom_shape (syms : (KayoMap String SymInfo)) (q : String) (xs : (List KorePattern)) (p : String) (ks : (List KorePattern)) : Outcome Bool :=
  ((do let __k_sc_0 ← (if (q != p) then (pure (__kayo_fn_distinct_vars ks)) else pure false); if __k_sc_0 then (let __k_scrut_1 := ((__kayo_fn_plain_sig syms q), (__kayo_fn_plain_sig syms p)); (match __k_scrut_1 with | ((Option.some (qs, _)), (Option.some (ps, _))) => (if (qs != ps) then (KayoBody.lift (__kayo_fn_lifted_args xs ks ps qs)) else pure false) | _ => (pure false))) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_pair_in (ps : (List (String × String))) (q : String) (p : String) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let a := __k_p1_4; (let b := __k_p2_5; (if acc then pure true else (if (a == q) then (pure (b == p)) else pure false)))))))) __k_fi_1) : Id Bool)
@[expose] def __kayo_fn_overload_link (syms : (KayoMap String SymInfo)) (funcs : (KayoSet String)) (hooks : (KayoMap String String)) (body : KorePattern) (attrs : (List KoreApp)) : Outcome Link :=
  ((let pairs := (__kayo_fn_attr_pairs attrs); (do let __k_if_1 ← (if (pairs == ([] : List (String × String))) then pure true else (KayoBody.lift (__kayo_fn_simplification_attr attrs))); if __k_if_1 then (pure Link.Unlinked) else (match body with | (KorePattern.Equals _ _ (KorePattern.App (KoreApp.App q [] xs)) (KorePattern.App (KoreApp.App p fs ks))) => (do let __k_if_2 ← (if (KayoSet.contains funcs q) then pure true else (pure (KayoMap.contains hooks q))); if __k_if_2 then (pure Link.Unlinked) else (do let __k_if_3 ← (if (fs == ([] : List KoreSort)) then (pure (__kayo_fn_pair_in pairs q p)) else pure false); if __k_if_3 then (do let __k_if_5 ← (if ((__kayo_fn_plain_result syms q) != (__kayo_fn_plain_result syms p)) then pure true else (do let __k_nb_4 ← (KayoBody.lift (__kayo_fn_axiom_shape syms q xs p ks)); pure (!__k_nb_4))); if __k_if_5 then (pure Link.Unlinked) else (if (KayoSet.contains funcs p) then (pure (Link.Function q p)) else (if (KayoMap.contains hooks p) then (pure Link.Unlinked) else (pure (Link.Family q p))))) else (let __k_scrut_6 := (p, (fs, ks)); (match __k_scrut_6 with | ("inj", ((lo :: [hi]), [(KorePattern.App (KoreApp.App g [] vs))])) => (do let __k_if_11 ← (do let __k_sc_10 ← (do let __k_sc_9 ← (do let __k_sc_8 ← (do let __k_sc_7 ← (if (lo != hi) then (pure (__kayo_fn_pair_in pairs q g)) else pure false); if __k_sc_7 then (pure (KayoSet.contains funcs g)) else pure false); if __k_sc_8 then (pure ((__kayo_fn_plain_result syms g) == (Option.some lo))) else pure false); if __k_sc_9 then (pure ((__kayo_fn_plain_result syms q) == (Option.some hi))) else pure false); if __k_sc_10 then (KayoBody.lift (__kayo_fn_axiom_shape syms q xs g vs)) else pure false); if __k_if_11 then (pure (Link.Function q g)) else (pure Link.Unlinked)) | _ => (pure Link.Unlinked))))) | _ => (pure Link.Unlinked)))) : KayoBody Unit Unit Empty Link).run (fun _ => .timeout)
@[expose] def __kayo_fn_no_overloads : Overloads :=
  Id.run ((pure ({ on := false, named := (KayoSet.empty : KayoSet String), members := (KayoSet.empty : KayoSet String), links := (KayoSet.empty : KayoSet String), parents := (KayoMap.empty : KayoMap String (List String)), closed := (KayoSet.empty : KayoSet String), «open» := (KayoSet.empty : KayoSet String), clean := (KayoSet.empty : KayoSet String), lawful := (KayoSet.empty : KayoSet String), commuting := (KayoSet.empty : KayoSet String), fn_heads := (KayoSet.empty : KayoSet String), inverse := (KayoMap.empty : KayoMap String Inverse), marked := (KayoSet.empty : KayoSet String) } : Overloads)) : Id Overloads)

end KayoSpec
