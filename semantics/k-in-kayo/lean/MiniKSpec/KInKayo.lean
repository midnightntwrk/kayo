module
public import MiniKSpec.Types
meta import Lean.Elab.Command

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace KayoSpec.MiniKSpec
inductive KEvent where
  | Compiled : (kore : String) → KEvent
  | Rewrote : (term : KAst) → KEvent
def __kayo_canon_KEvent (x : KEvent) : String :=
  match x with
  | .Compiled a0 => "ctor_struct(KEvent::Compiled{" ++ String.intercalate ", " [("kore: " ++ (KayoCanon.kCanon a0))] ++ "})"
  | .Rewrote a0 => "ctor_struct(KEvent::Rewrote{" ++ String.intercalate ", " [("term: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon KEvent := ⟨__kayo_canon_KEvent⟩
instance : Repr KEvent where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KEvent (x y : KEvent) : Bool :=
  match x, y with
  | .Compiled a0, .Compiled b0 => (a0 == b0)
  | .Rewrote a0, .Rewrote b0 => (a0 == b0)
  | _, _ => false
instance : BEq KEvent := ⟨__kayo_eq_KEvent⟩
def __kayo_tok_match_MiniK (pat tok : String) : Bool :=
  let cs := tok.toList
  if cs.isEmpty then false
  else if pat.startsWith "[0-9]" then
    match cs with
    | c0 :: rest => c0.isDigit && rest.all (fun c => c.isDigit || c == '_')
    | [] => false
  else if pat.startsWith "0x" then
    (tok.startsWith "0x" || tok.startsWith "0X") && cs.length > 2 && (cs.drop 2).all (fun c => c.isDigit || c == '_' || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F'))
  else if pat.startsWith "//" then tok.startsWith "//"
  else if pat.startsWith "\"" then tok.startsWith "\"" && tok.endsWith "\"" && cs.length >= 2
  else if pat.startsWith "[a-zA-Z_]" || pat.startsWith "[a-z_]" then
    match cs with
    | c0 :: rest => (c0.isAlpha || c0 == '_') && rest.all (fun c => c.isAlphanum || c == '_')
    | [] => false
  else pat == tok

def __kayo_fn_MiniK_highlight (toks : List String) : List (String × String) :=
  toks.map (fun t =>
    let cls : String :=
      if (["rule"] : List String).contains t then "keyword"
      else if (["+", "=>"] : List String).contains t then "operator"
      else if __kayo_tok_match_MiniK "[ \t\r\n]+" t then "whitespace"
      else if __kayo_tok_match_MiniK "[0-9]+" t then "number"
      else if __kayo_tok_match_MiniK "[a-zA-Z_][a-zA-Z0-9_]*" t then "ident"
      else "unknown"
    (t, cls))

namespace MiniKLR
def hexDigit (c : Char) : Bool :=
  c.isDigit || c == '_' || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

def blockEnd : List Char → List Char
  | [] => []
  | '*' :: '/' :: rest => rest
  | _ :: rest => blockEnd rest

def quoted : List Char → Nat
  | [] => 0
  | '"' :: _ => 1
  | '\\' :: _ :: rest => quoted rest + 2
  | _ :: rest => quoted rest + 1

def lex (symbols : List (List Char)) (src : String) : List String :=
  let rec loop : Nat → List Char → List String → List String
    | 0, _, acc | _, [], acc => acc.reverse
    | fuel+1, cs@(c :: rest), acc =>
      let emit := fun n => loop fuel (cs.drop n) (String.ofList (cs.take n) :: acc)
      if [9, 10, 12, 13, 32].contains c.toNat then loop fuel rest acc
      else if ['/','/'].isPrefixOf cs then loop fuel (rest.dropWhile (· != '\n')) acc
      else if ['/','*'].isPrefixOf cs then loop fuel (blockEnd rest.tail) acc
      else if c == '"' then emit (1 + quoted rest)
      else if c == '0' && (rest.head? == some 'x' || rest.head? == some 'X') then
        emit (2 + (rest.tail.takeWhile hexDigit).length)
      else if c.isDigit then emit (1 + (rest.takeWhile (fun d => d.isDigit || d == '_')).length)
      else if c.isAlpha || c == '_' then
        let n := 1 + (rest.takeWhile (fun d => d.isAlphanum || d == '_')).length
        emit (if cs[n]? == some '!' && symbols.contains (cs.take (n+1)) then n+1 else n)
      else emit (((symbols.find? (·.isPrefixOf cs)).map List.length).getD 1)
  loop src.length src.toList []
inductive Value where
  | literal : String → Value
  | n1 : KAst → Value
  | t5 : String → Value
  | t4 : Int → Value
def cols : Nat := 8
def digits : Nat := 2
def termCount : Nat := 6
def table : ByteArray := "0006000008100005000600000810000609000909000000001100111100000000010000160000000000001816000000000006000008100009000600000810001007000707000000000500051600000000".toUTF8
def symbols := (["=>", "+"] : List String).map String.toList
def literals : List (String × Nat) := [("+", 3), ("=>", 2), ("rule", 1)]
def tokens : List (Nat × (String → Option Value)) := [(4, fun t => if __kayo_tok_match_MiniK "[0-9]" t then (kayoParseIntTok (t.replace "_" "")).map (fun n => .t4 n) else none), (5, fun t => if __kayo_tok_match_MiniK "[a-zA-Z_]" t then some (.t5 t) else none)]
def reduce0 (xs : List Value) : Option Value := do
  xs.head?
def reduce1 (xs : List Value) : Option Value := do
  let .n1 v1 ← xs[1]? | none
  let .n1 v3 ← xs[3]? | none
  return .n1 (KAst.Rule v1 v3)
def reduce2 (xs : List Value) : Option Value := do
  let .n1 v0 ← xs[0]? | none
  let .n1 v2 ← xs[2]? | none
  return .n1 (KAst.Add v0 v2)
def reduce3 (xs : List Value) : Option Value := do
  let .t4 v0 ← xs[0]? | none
  return .n1 (KAst.Lit v0)
def reduce4 (xs : List Value) : Option Value := do
  let .t5 v0 ← xs[0]? | none
  return .n1 (KAst.Var v0)
def reductions : Array (Nat × Nat × (List Value → Option Value)) := #[(0, 1, reduce0),
  (1, 4, reduce1),
  (1, 3, reduce2),
  (1, 1, reduce3),
  (1, 1, reduce4)]
def cell (row col : Nat) : Nat :=
  let i := (row * cols + col) * digits
  (List.range digits).foldl (fun a d =>
    10*a + ((table[i+d]?.getD 48).toNat - 48)) 0

def choose (s : Nat) (t : String) : Option (Nat × Value) := do
  if let some (_, i) := literals.find? (fun p => p.1 == t) then
    let a := cell s i
    if a != 0 then return (a, .literal t)
  for (i, read) in tokens do
    let a := cell s i
    if a != 0 then
      if let some v := read t then return (a, v)
  none

-- A maximal punctuation token can close several nested types. Prefer the
-- whole token (including shifts), then the longest prefix the LR state accepts.
def lookahead (s : Nat) (ts : List String) : Option (Nat × Value × List String) := do
  match ts with
  | [] => return (cell s 0, .literal "", [])
  | t :: rest =>
    if let some (a, v) := choose s t then return (a, v, ts)
    let cs := t.toList
    for n in (List.range cs.length).reverse do
      if n > 0 then
        let pre := String.ofList (cs.take n)
        if let some (a, v) := choose s pre then
          return (a, v, pre :: String.ofList (cs.drop n) :: rest)
    none

def parseLoop : Nat → List Nat → List Value → List String → Option Value
  | 0, _, _, _ => none
  | n+1, states, vs, ts => do
    let s ← states.head?
    let (a, v, ts) ← lookahead s ts
    if a == 0 || a == 2 then none
    else if a == 1 then vs.head?
    else if a % 2 == 0 then parseLoop n ((a / 2 - 2) :: states) (v :: vs) ts.tail
    else
      let (lhs, count, reduceFn) ← reductions[a / 2 - 1]?
      let stack := states.drop count
      let top ← stack.head?
      let dest := cell top (termCount + lhs)
      if dest == 0 then none
      else
        let next ← reduceFn (vs.take count).reverse
        parseLoop n ((dest-1) :: stack) (next :: vs.drop count) ts
def parse (ts : List String) : Option KAst := do
  let .n1 v ← parseLoop ((ts.length + 1) * 25) [0] [] ts | none
  return v
end MiniKLR
def __kayo_fn_MiniK_lex (src : String) : List String := MiniKLR.lex MiniKLR.symbols src
def __kayo_fn_MiniK_parse (ts : List String) : Option KAst := MiniKLR.parse ts
def __kayo_fn_MiniK_parse_str (src : String) : Option KAst :=
  __kayo_fn_MiniK_parse (__kayo_fn_MiniK_lex src)
def __kayo_fn_int_digit (n : Int) : String :=
  (match n with | 0 => "0" | 1 => "1" | 2 => "2" | 3 => "3" | 4 => "4" | 5 => "5" | 6 => "6" | 7 => "7" | 8 => "8" | 9 => "9" | _ => "?")
def __kayo_fn_emit_kore_term (t : KAst) : String :=
  Id.run ((match t with | (KAst.Lit n) => (do let __k_c1_0 ← (do let __k_c1_2 ← (pure "\\dv{SortInt{}}(\""); let __k_c2_3 ← (pure (__kayo_fn_int_digit n)); pure (KayoConcat.kConcat __k_c1_2 __k_c2_3)); let __k_c2_1 ← (pure "\")"); pure (KayoConcat.kConcat __k_c1_0 __k_c2_1)) | (KAst.Var x) => (do let __k_c1_5 ← (pure x); let __k_c2_6 ← (pure ":SortInt{}"); pure (KayoConcat.kConcat __k_c1_5 __k_c2_6)) | (KAst.Add a b) => (do let __k_c1_7 ← (do let __k_c1_9 ← (do let __k_c1_11 ← (do let __k_c1_13 ← (pure "Lbl'_Plus_'{}("); let __k_c2_14 ← (pure (__kayo_fn_emit_kore_term a)); pure (KayoConcat.kConcat __k_c1_13 __k_c2_14)); let __k_c2_12 ← (pure ", "); pure (KayoConcat.kConcat __k_c1_11 __k_c2_12)); let __k_c2_10 ← (pure (__kayo_fn_emit_kore_term b)); pure (KayoConcat.kConcat __k_c1_9 __k_c2_10)); let __k_c2_8 ← (pure ")"); pure (KayoConcat.kConcat __k_c1_7 __k_c2_8)) | (KAst.Rule l r) => (do let __k_c1_17 ← (do let __k_c1_19 ← (do let __k_c1_21 ← (do let __k_c1_23 ← (pure "\x61xiom{} \\rewrites{SortInt{}}("); let __k_c2_24 ← (pure (__kayo_fn_emit_kore_term l)); pure (KayoConcat.kConcat __k_c1_23 __k_c2_24)); let __k_c2_22 ← (pure ", "); pure (KayoConcat.kConcat __k_c1_21 __k_c2_22)); let __k_c2_20 ← (pure (__kayo_fn_emit_kore_term r)); pure (KayoConcat.kConcat __k_c1_19 __k_c2_20)); let __k_c2_18 ← (pure ")"); pure (KayoConcat.kConcat __k_c1_17 __k_c2_18))) : Id String)
termination_by structural t
def __kayo_fn_match_and_subst (pat : KAst) (subj : KAst) (rhs : KAst) : (Option KAst) :=
  (match (pat, subj) with | ((KAst.Add (KAst.Var x) (KAst.Lit 0)), (KAst.Add a (KAst.Lit 0))) => (match rhs with | (KAst.Var y) => (if (x == y) then (Option.some a) else Option.none) | _ => Option.none) | _ => Option.none)
structure MiniKCompilerTapes where
  src_rules : (List (List String))
  kore_out : (List String)
  parsed_rules : (List KAst)
  term : KAst
  rewritten : Bool
  deriving Repr, BEq

instance : KayoCanon MiniKCompilerTapes where
  kCanon x := s!"struct(Tapes\{{String.intercalate ", " [s!"kore_out: {KayoCanon.kCanon x.kore_out}", s!"parsed_rules: {KayoCanon.kCanon x.parsed_rules}", s!"rewritten: {KayoCanon.kCanon x.rewritten}", s!"src_rules: {KayoCanon.kCanon x.src_rules}", s!"term: {KayoCanon.kCanon x.term}"]}})"

instance : HasKCompilerState MiniKCompilerTapes where
  get s := { src_rules := s.src_rules, kore_out := s.kore_out, parsed_rules := s.parsed_rules }
  set s g := { s with src_rules := g.src_rules, kore_out := g.kore_out, parsed_rules := g.parsed_rules }

abbrev MiniKCompilerState := Unit

structure MiniKCompilerCfg where
  tapes : MiniKCompilerTapes
  state : MiniKCompilerState
  deriving Repr, BEq

structure MiniKCompilerStepRec where
  tapes : MiniKCompilerTapes
  state : MiniKCompilerState
  event : Option KEvent
  deriving Repr, BEq

instance : KayoCanon MiniKCompilerStepRec where
  kCanon s := s!"step(MiniKCompiler, {KayoCanon.kCanon s.tapes}, {KayoCanon.kCanon s.state}, {KayoCanon.kCanon s.event})"

def MiniKCompiler_rule_compile_rule_0 (__kayo_hooks : __KayoHooks) (__kayo_cfg : MiniKCompilerCfg) : KayoRule (MiniKCompilerCfg × Option KEvent) :=
  (let src_rules := __kayo_cfg.tapes.src_rules; let kore_out := __kayo_cfg.tapes.kore_out; let parsed_rules := __kayo_cfg.tapes.parsed_rules; let term := __kayo_cfg.tapes.term; let rewritten := __kayo_cfg.tapes.rewritten; (match __kayo_cfg.tapes.src_rules with | __k_lh_14 :: __k_lt_15 => (let toks := __k_lh_14; (let rest := __k_lt_15; (let prs := __kayo_cfg.tapes.parsed_rules; (let ks := __kayo_cfg.tapes.kore_out; (do let __k_wl_0 ← (do let __k_tr_1 ← (pure (__kayo_fn_MiniK_parse toks)); KayoRule.unwrap __k_tr_1); (let parsed := __k_wl_0; (do let __k_wev_3 ← (do let __k_cf_4 ← (pure (__kayo_fn_emit_kore_term parsed)); pure (KEvent.Compiled __k_cf_4)); (do let __k_nt_6 ← (pure rest); let __k_nt_7 ← (do let __k_l_8 ← (pure ks); let __k_e_9 ← (pure (__kayo_fn_emit_kore_term parsed)); pure (__k_l_8 ++ [__k_e_9])); let __k_nt_11 ← (do let __k_l_12 ← (pure prs); let __k_e_13 ← (pure parsed); pure (__k_l_12 ++ [__k_e_13])); pure ({ tapes := { __kayo_cfg.tapes with src_rules := __k_nt_6, kore_out := __k_nt_7, parsed_rules := __k_nt_11 }, state := __kayo_cfg.state }, (Option.some __k_wev_3)))))))))) | [] => KayoRule.propNone))

def MiniKCompiler_rule_apply_k_rule_1 (__kayo_hooks : __KayoHooks) (__kayo_cfg : MiniKCompilerCfg) : KayoRule (MiniKCompilerCfg × Option KEvent) :=
  (let src_rules := __kayo_cfg.tapes.src_rules; let kore_out := __kayo_cfg.tapes.kore_out; let parsed_rules := __kayo_cfg.tapes.parsed_rules; let term := __kayo_cfg.tapes.term; let rewritten := __kayo_cfg.tapes.rewritten; (match __kayo_cfg.tapes.src_rules with | [] => (match __kayo_cfg.tapes.parsed_rules with | __k_lh_9 :: __k_lt_10 => (match __k_lh_9 with | KAst.Rule __k_cv_11 __k_cv_12 => (let lhs := __k_cv_11; (let rhs := __k_cv_12; (let t := __kayo_cfg.tapes.term; (if __kayo_cfg.tapes.rewritten == false then (do let __k_wl_0 ← (do let __k_tr_1 ← (pure (__kayo_fn_match_and_subst lhs t rhs)); KayoRule.unwrap __k_tr_1); (let next_t := __k_wl_0; (do let __k_wev_5 ← (do let __k_cf_6 ← (pure next_t); pure (KEvent.Rewrote __k_cf_6)); (do let __k_nt_7 ← (pure next_t); let __k_nt_8 ← (pure true); pure ({ tapes := { __kayo_cfg.tapes with term := __k_nt_7, rewritten := __k_nt_8 }, state := __kayo_cfg.state }, (Option.some __k_wev_5)))))) else KayoRule.propNone)))) | _ => KayoRule.propNone) | [] => KayoRule.propNone) | _ => KayoRule.propNone))

inductive MiniKCompilerStep (hooks : __KayoHooks) : MiniKCompilerCfg → Option KEvent → MiniKCompilerCfg → Prop where
  | rule_compile_rule_0 {c c' : MiniKCompilerCfg} {ev : Option KEvent} (hit : MiniKCompiler_rule_compile_rule_0 hooks c = .ok (c', ev)) : MiniKCompilerStep hooks c ev c'
  | rule_apply_k_rule_1 {c c' : MiniKCompilerCfg} {ev : Option KEvent} (skip0 : MiniKCompiler_rule_compile_rule_0 hooks c = .propNone) (hit : MiniKCompiler_rule_apply_k_rule_1 hooks c = .ok (c', ev)) : MiniKCompilerStep hooks c ev c'

def MiniKCompiler_step_fn (hooks : __KayoHooks) (c : MiniKCompilerCfg) : KayoRule (MiniKCompilerCfg × Option KEvent) :=
  (kayoDispatch (MiniKCompiler_rule_compile_rule_0 hooks c) (fun _ => (kayoDispatch (MiniKCompiler_rule_apply_k_rule_1 hooks c) (fun _ => KayoRule.propNone))))

section
variable {hooks : __KayoHooks} {c c' c₁ c₂ : MiniKCompilerCfg} {ev ev₁ ev₂ : Option KEvent}

theorem MiniKCompiler_step_sound (h : MiniKCompiler_step_fn hooks c = .ok (c', ev)) : MiniKCompilerStep hooks c ev c' := by
  unfold MiniKCompiler_step_fn at h
  rcases kayoDispatch_ok.mp h with hit | ⟨skip0, h⟩
  · exact .rule_compile_rule_0 hit
  rcases kayoDispatch_ok.mp h with hit | ⟨skip1, h⟩
  · exact .rule_apply_k_rule_1 skip0 hit
  cases h

theorem MiniKCompiler_step_complete (h : MiniKCompilerStep hooks c ev c') : MiniKCompiler_step_fn hooks c = .ok (c', ev) := by
  unfold MiniKCompiler_step_fn
  cases h with
  | rule_compile_rule_0 hit => exact (kayoDispatch_ok.mpr (.inl hit))
  | rule_apply_k_rule_1 skip0 hit => exact (kayoDispatch_ok.mpr (.inr ⟨skip0, (kayoDispatch_ok.mpr (.inl hit))⟩))

theorem MiniKCompiler_step_deterministic (a : MiniKCompilerStep hooks c ev₁ c₁) (b : MiniKCompilerStep hooks c ev₂ c₂) :
    c₁ = c₂ ∧ ev₁ = ev₂ :=
  Prod.mk.inj (KayoRule.ok.inj ((MiniKCompiler_step_complete a).symm.trans (MiniKCompiler_step_complete b)))

def MiniKCompilerStepRel (hooks : __KayoHooks) (c c' : MiniKCompilerCfg) : Prop := ∃ ev, MiniKCompilerStep hooks c ev c'

theorem MiniKCompiler_deterministic (hooks : __KayoHooks) : Deterministic (MiniKCompilerStepRel hooks) := by
  rintro a b d ⟨_, h⟩ ⟨_, k⟩
  exact (MiniKCompiler_step_deterministic h k).1

abbrev MiniKCompilerStar (hooks : __KayoHooks) := Star (MiniKCompilerStepRel hooks)
abbrev MiniKCompilerPreserved (hooks : __KayoHooks) := Preserved (MiniKCompilerStepRel hooks)
abbrev MiniKCompilerProgress (hooks : __KayoHooks) := Progress (MiniKCompilerStepRel hooks)
end

def MiniKCompiler_init_trace (tapes : MiniKCompilerTapes) : List MiniKCompilerStepRec :=
  [{ tapes := tapes, state := (), event := Option.none }]

def MiniKCompiler_step_exec (hooks : __KayoHooks) (c : MiniKCompilerCfg) : Outcome (Option (MiniKCompilerCfg × Option KEvent)) :=
  match MiniKCompiler_step_fn hooks c with
  | .ok r => .ok (some r)
  | .timeout => .timeout
  | .refused code => .refused code
  | .propNone => .ok none

def MiniKCompiler_run_loop (__kayo_hooks : __KayoHooks) : Nat → List MiniKCompilerStepRec → (MiniKCompilerCfg → Outcome (Option (MiniKCompilerCfg × Option KEvent))) → Outcome (List MiniKCompilerStepRec)
  | 0, tr, _ => .ok tr
  | n + 1, tr, handler => do
    let last ← KayoLift.kLift (kayoListLast tr)
    let cur : MiniKCompilerCfg := { tapes := last.tapes, state := last.state }
    match (← MiniKCompiler_step_exec __kayo_hooks cur) with
    | Option.some (nxt, ev) => MiniKCompiler_run_loop __kayo_hooks n (tr ++ [{ tapes := nxt.tapes, state := nxt.state, event := ev }]) handler
    | Option.none =>
      match (← handler cur) with
      | Option.some (nxt, ev) => MiniKCompiler_run_loop __kayo_hooks n (tr ++ [{ tapes := nxt.tapes, state := nxt.state, event := ev }]) handler
      | Option.none => .ok tr

def MiniKCompiler_run_with (__kayo_hooks : __KayoHooks) (tapes : MiniKCompilerTapes) (handler : MiniKCompilerCfg → Outcome (Option (MiniKCompilerCfg × Option KEvent))) : Outcome (List MiniKCompilerStepRec) :=
  MiniKCompiler_run_loop __kayo_hooks 200000 (MiniKCompiler_init_trace tapes) handler

def MiniKCompiler_resume (__kayo_hooks : __KayoHooks) (tr : List MiniKCompilerStepRec) : Outcome (List MiniKCompilerStepRec) :=
  MiniKCompiler_run_loop __kayo_hooks 200000 tr (fun _ => .ok Option.none)

def __kayo_query_compiled_kore_and_term (__kayo_hooks : __KayoHooks) (trace : (List MiniKCompilerStepRec)) : Outcome ((List String) × (KAst × (List (String × String)))) :=
  (do let __k_lv_2 ← (do let __k_fb_0 ← (do let __k_fb_1 ← (pure trace); KayoLift.kLift (kayoListLast __k_fb_1)); pure (__k_fb_0).tapes); (let last := __k_lv_2; (do let __k_t1_3 ← (do let __k_fb_5 ← (pure last); pure (__k_fb_5).kore_out); let __k_t2_4 ← (do let __k_t1_6 ← (do let __k_fb_8 ← (pure last); pure (__k_fb_8).term); let __k_t2_7 ← (do let __k_arg_9 ← (do let __k_el_10 ← (pure "rule"); let __k_el_11 ← (pure "X"); let __k_el_12 ← (pure "+"); let __k_el_13 ← (pure "0"); let __k_el_14 ← (pure "=>"); let __k_el_15 ← (pure "X"); pure [__k_el_10, __k_el_11, __k_el_12, __k_el_13, __k_el_14, __k_el_15]); pure (__kayo_fn_MiniK_highlight __k_arg_9)); pure (__k_t1_6, __k_t2_7)); pure (__k_t1_3, __k_t2_4))))

def __kayo_test_main : String :=
  let res : Outcome _ := do
    let __kayo_hooks := __KayoHooks.empty
    let __kayo_hooks ← (pure __kayo_hooks)
    (do let __k_lv_18 ← (do let __k_mt_0 ← (do let __k_el_1 ← (do let __k_el_2 ← (pure "rule"); let __k_el_3 ← (pure "X"); let __k_el_4 ← (pure "+"); let __k_el_5 ← (pure "0"); let __k_el_6 ← (pure "=>"); let __k_el_7 ← (pure "X"); pure [__k_el_2, __k_el_3, __k_el_4, __k_el_5, __k_el_6, __k_el_7]); pure [__k_el_1]); let __k_mt_8 ← (pure ([] : List String)); let __k_mt_9 ← (pure ([] : List KAst)); let __k_mt_10 ← (do let __k_ca_11 ← (do let __k_ca_12 ← (pure (7 : Int)); pure (KAst.Lit __k_ca_12)); let __k_ca_13 ← (do let __k_ca_14 ← (pure (0 : Int)); pure (KAst.Lit __k_ca_14)); pure (KAst.Add __k_ca_11 __k_ca_13)); let __k_mt_15 ← (pure false); let __k_hk_16 ← (pure __kayo_hooks); let __k_tp_17 := ({ src_rules := __k_mt_0, kore_out := __k_mt_8, parsed_rules := __k_mt_9, term := __k_mt_10, rewritten := __k_mt_15 } : MiniKCompilerTapes); (MiniKCompiler_run_with __k_hk_16 __k_tp_17 (fun _ => pure Option.none))); (let t := __k_lv_18; (__kayo_query_compiled_kore_and_term __kayo_hooks t)))
  kayoFormatOutcome res


end KayoSpec.MiniKSpec
run_cmd if (← IO.getEnv "KAYO_HEARTBEATS").isSome then IO.println s!"heartbeats {(← IO.getNumHeartbeats) / 1000}"
