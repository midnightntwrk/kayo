module
public import MiniKSpec.Types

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
def __kayo_tag_KEvent : KEvent → Nat
  | .Compiled _ => 0
  | .Rewrote _ => 1
def __kayo_lt_KEvent (x y : KEvent) : Bool :=
  match x, y with
  | .Compiled a0, .Compiled b0 => (KayoKeyOrd.kLt a0 b0)
  | .Rewrote a0, .Rewrote b0 => (KayoKeyOrd.kLt a0 b0)
  | x', y' => __kayo_tag_KEvent x' < __kayo_tag_KEvent y'
instance : KayoKeyOrd KEvent := ⟨__kayo_lt_KEvent⟩
def __kayo_tok_dfa_MiniK_0_step (st : Nat) (b : UInt8) : Option Nat :=
  match st with
  | 0 => (if 9 ≤ b && b ≤ 10 then some 1 else (if b == 13 then some 1 else (if b == 32 then some 1 else none)))
  | 1 => (if 9 ≤ b && b ≤ 10 then some 1 else (if b == 13 then some 1 else (if b == 32 then some 1 else none)))
  | _ => none

def __kayo_tok_dfa_MiniK_0 (tok : String) : Bool :=
  match tok.toUTF8.toList.foldlM __kayo_tok_dfa_MiniK_0_step 0 with
  | some st => st == 1
  | none => false

def __kayo_tok_dfa_MiniK_1_step (st : Nat) (b : UInt8) : Option Nat :=
  match st with
  | 0 => (if 48 ≤ b && b ≤ 57 then some 1 else none)
  | 1 => (if 48 ≤ b && b ≤ 57 then some 1 else none)
  | _ => none

def __kayo_tok_dfa_MiniK_1 (tok : String) : Bool :=
  match tok.toUTF8.toList.foldlM __kayo_tok_dfa_MiniK_1_step 0 with
  | some st => st == 1
  | none => false

def __kayo_tok_dfa_MiniK_2_step (st : Nat) (b : UInt8) : Option Nat :=
  match st with
  | 0 => (if 65 ≤ b && b ≤ 90 then some 1 else (if b == 95 then some 1 else (if 97 ≤ b && b ≤ 122 then some 1 else none)))
  | 1 => (if 48 ≤ b && b ≤ 57 then some 1 else (if 65 ≤ b && b ≤ 90 then some 1 else (if b == 95 then some 1 else (if 97 ≤ b && b ≤ 122 then some 1 else none))))
  | _ => none

def __kayo_tok_dfa_MiniK_2 (tok : String) : Bool :=
  match tok.toUTF8.toList.foldlM __kayo_tok_dfa_MiniK_2_step 0 with
  | some st => st == 1
  | none => false

def __kayo_fn_MiniK_highlight (toks : List String) : List (String × String) :=
  toks.map (fun t =>
    let cls : String :=
      if (["rule"] : List String).contains t then "keyword"
      else if (["+", "=>"] : List String).contains t then "operator"
      else if __kayo_tok_dfa_MiniK_0 t then "whitespace"
      else if __kayo_tok_dfa_MiniK_1 t then "number"
      else if __kayo_tok_dfa_MiniK_2 t then "ident"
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

def lex (skipLineComment skipBlockComment : Bool) (symbols : List (List Char)) (src : String) : List String :=
  let rec loop : Nat → List Char → List String → List String
    | 0, _, acc | _, [], acc => acc.reverse
    | fuel+1, cs@(c :: rest), acc =>
      let emit := fun n => loop fuel (cs.drop n) (String.ofList (cs.take n) :: acc)
      if [9, 10, 12, 13, 32].contains c.toNat then loop fuel rest acc
      else if skipLineComment && ['/','/'].isPrefixOf cs then loop fuel (rest.dropWhile (· != '\n')) acc
      else if skipBlockComment && ['/','*'].isPrefixOf cs then loop fuel (blockEnd rest.tail) acc
      else if c == '"' then emit (1 + quoted rest)
      else if c == '0' && (rest.head? == some 'x' || rest.head? == some 'X') then
        emit (2 + (rest.tail.takeWhile hexDigit).length)
      else if c.isDigit then emit (1 + (rest.takeWhile (fun d => d.isDigit || d == '_')).length)
      else if c.isAlpha || c == '_' then
        let n := 1 + (rest.takeWhile (fun d => d.isAlphanum || d == '_')).length
        emit (max n (((symbols.find? (·.isPrefixOf cs)).map List.length).getD 0))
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
def tokens : List (Nat × (String → Option Value)) := [(4, fun t => if __kayo_tok_dfa_MiniK_1 t then (kayoParseIntTok (t.replace "_" "")).map (fun n => .t4 n) else none), (5, fun t => if __kayo_tok_dfa_MiniK_2 t then some (.t5 t) else none)]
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
def __kayo_fn_MiniK_lex (src : String) : List String := MiniKLR.lex false false MiniKLR.symbols src
def __kayo_fn_MiniK_parse (ts : List String) : Option KAst := MiniKLR.parse ts
def __kayo_fn_MiniK_parse_str (src : String) : Option KAst :=
  __kayo_fn_MiniK_parse (__kayo_fn_MiniK_lex src)
def __kayo_fn_int_digit (n : Int) : String :=
  (match n with | 0 => "0" | 1 => "1" | 2 => "2" | 3 => "3" | 4 => "4" | 5 => "5" | 6 => "6" | 7 => "7" | 8 => "8" | 9 => "9" | _ => "?")
def __kayo_fn_emit_kore_term (t : KAst) : String :=
  Id.run ((match t with | (KAst.Lit n) => (do let __k_a_1 ← (do let __k_b_0 ← (pure (__kayo_fn_int_digit n)); pure (KayoConcat.kConcat "\\dv{SortInt{}}(\"" __k_b_0)); pure (KayoConcat.kConcat __k_a_1 "\")")) | (KAst.Var x) => (pure (KayoConcat.kConcat x ":SortInt{}")) | (KAst.Add a b) => (do let __k_a_6 ← (do let __k_a_4 ← (do let __k_a_3 ← (do let __k_b_2 ← (pure (__kayo_fn_emit_kore_term a)); pure (KayoConcat.kConcat "Lbl'_Plus_'{}(" __k_b_2)); pure (KayoConcat.kConcat __k_a_3 ", ")); let __k_b_5 ← (pure (__kayo_fn_emit_kore_term b)); pure (KayoConcat.kConcat __k_a_4 __k_b_5)); pure (KayoConcat.kConcat __k_a_6 ")")) | (KAst.Rule l r) => (do let __k_a_11 ← (do let __k_a_9 ← (do let __k_a_8 ← (do let __k_b_7 ← (pure (__kayo_fn_emit_kore_term l)); pure (KayoConcat.kConcat "axiom{} \\rewrites{SortInt{}}(" __k_b_7)); pure (KayoConcat.kConcat __k_a_8 ", ")); let __k_b_10 ← (pure (__kayo_fn_emit_kore_term r)); pure (KayoConcat.kConcat __k_a_9 __k_b_10)); pure (KayoConcat.kConcat __k_a_11 ")"))) : Id String)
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

instance : KayoKeyOrd MiniKCompilerTapes where
  kLt a b := (if a.src_rules == b.src_rules then (if a.kore_out == b.kore_out then (if a.parsed_rules == b.parsed_rules then (if a.term == b.term then (KayoKeyOrd.kLt a.rewritten b.rewritten) else (KayoKeyOrd.kLt a.term b.term)) else (KayoKeyOrd.kLt a.parsed_rules b.parsed_rules)) else (KayoKeyOrd.kLt a.kore_out b.kore_out)) else (KayoKeyOrd.kLt a.src_rules b.src_rules))

instance : HasKCompilerState MiniKCompilerTapes where
  get s := { src_rules := s.src_rules, kore_out := s.kore_out, parsed_rules := s.parsed_rules }
  set s g := { s with src_rules := g.src_rules, kore_out := g.kore_out, parsed_rules := g.parsed_rules }

abbrev MiniKCompilerState := Unit

structure MiniKCompilerCfg where
  tapes : MiniKCompilerTapes
  state : MiniKCompilerState
  deriving Repr, BEq

instance : KayoKeyOrd MiniKCompilerCfg where
  kLt a b := if a.tapes == b.tapes then KayoKeyOrd.kLt a.state b.state else KayoKeyOrd.kLt a.tapes b.tapes

structure MiniKCompilerStepRec where
  tapes : MiniKCompilerTapes
  state : MiniKCompilerState
  event : Option KEvent
  deriving Repr, BEq

instance : KayoCanon MiniKCompilerStepRec where
  kCanon s := s!"step(MiniKCompiler, {KayoCanon.kCanon s.tapes}, {KayoCanon.kCanon s.state}, {KayoCanon.kCanon s.event})"

instance : KayoKeyOrd MiniKCompilerStepRec where
  kLt a b := if a.tapes == b.tapes then (if a.state == b.state then KayoKeyOrd.kLt a.event b.event else KayoKeyOrd.kLt a.state b.state) else KayoKeyOrd.kLt a.tapes b.tapes

def MiniKCompiler_rule_compile_rule_0 (__kayo_hooks : __KayoHooks) (__kayo_cfg : MiniKCompilerCfg) : KayoRule (MiniKCompilerCfg × Option KEvent) :=
  (let src_rules := __kayo_cfg.tapes.src_rules; let kore_out := __kayo_cfg.tapes.kore_out; let parsed_rules := __kayo_cfg.tapes.parsed_rules; let term := __kayo_cfg.tapes.term; let rewritten := __kayo_cfg.tapes.rewritten; (match __kayo_cfg.tapes.src_rules with | __k_lh_11 :: __k_lt_12 => (let toks := __k_lh_11; (let rest := __k_lt_12; (let prs := __kayo_cfg.tapes.parsed_rules; (let ks := __kayo_cfg.tapes.kore_out; (do let __k_wl_0 ← (do let __k_tr_1 ← (pure (__kayo_fn_MiniK_parse toks)); KayoRule.unwrap __k_tr_1); (let parsed := __k_wl_0; (do let __k_wev_2 ← (do let __k_cf_3 ← (pure (__kayo_fn_emit_kore_term parsed)); pure (KEvent.Compiled __k_cf_3)); (do let __k_nt_4 ← (pure rest); let __k_nt_5 ← (do let __k_l_6 ← (pure ks); let __k_e_7 ← (pure (__kayo_fn_emit_kore_term parsed)); pure (__k_l_6 ++ [__k_e_7])); let __k_nt_8 ← (do let __k_l_9 ← (pure prs); let __k_e_10 ← (pure parsed); pure (__k_l_9 ++ [__k_e_10])); pure ({ tapes := { __kayo_cfg.tapes with src_rules := __k_nt_4, kore_out := __k_nt_5, parsed_rules := __k_nt_8 }, state := __kayo_cfg.state }, (Option.some __k_wev_2)))))))))) | [] => KayoRule.propNone))

def MiniKCompiler_rule_apply_k_rule_1 (__kayo_hooks : __KayoHooks) (__kayo_cfg : MiniKCompilerCfg) : KayoRule (MiniKCompilerCfg × Option KEvent) :=
  (let src_rules := __kayo_cfg.tapes.src_rules; let kore_out := __kayo_cfg.tapes.kore_out; let parsed_rules := __kayo_cfg.tapes.parsed_rules; let term := __kayo_cfg.tapes.term; let rewritten := __kayo_cfg.tapes.rewritten; (match __kayo_cfg.tapes.src_rules with | [] => (match __kayo_cfg.tapes.parsed_rules with | __k_lh_5 :: __k_lt_6 => (match __k_lh_5 with | KAst.Rule __k_cv_7 __k_cv_8 => (let lhs := __k_cv_7; (let rhs := __k_cv_8; (let t := __kayo_cfg.tapes.term; (if __kayo_cfg.tapes.rewritten == false then (do let __k_wl_0 ← (do let __k_tr_1 ← (pure (__kayo_fn_match_and_subst lhs t rhs)); KayoRule.unwrap __k_tr_1); (let next_t := __k_wl_0; (do let __k_wev_2 ← (pure (KEvent.Rewrote next_t)); (do let __k_nt_3 ← (pure next_t); let __k_nt_4 ← (pure true); pure ({ tapes := { __kayo_cfg.tapes with term := __k_nt_3, rewritten := __k_nt_4 }, state := __kayo_cfg.state }, (Option.some __k_wev_2)))))) else KayoRule.propNone)))) | _ => KayoRule.propNone) | [] => KayoRule.propNone) | _ => KayoRule.propNone))

inductive MiniKCompilerLabel where
  | auto

inductive MiniKCompilerStep (hooks : __KayoHooks) : MiniKCompilerCfg → MiniKCompilerLabel → KayoStepOut MiniKCompilerCfg KEvent → Prop where
  | rule_compile_rule_0 {c c' : MiniKCompilerCfg} {ev : Option KEvent} (hit : MiniKCompiler_rule_compile_rule_0 hooks c = .ok (c', ev)) : MiniKCompilerStep hooks c .auto (.ok c' ev)
  | rule_compile_rule_0_refused {c : MiniKCompilerCfg} {code : String} (hit : MiniKCompiler_rule_compile_rule_0 hooks c = .refused code) : MiniKCompilerStep hooks c .auto (.refused code)
  | rule_compile_rule_0_timeout {c : MiniKCompilerCfg} (hit : MiniKCompiler_rule_compile_rule_0 hooks c = .timeout) : MiniKCompilerStep hooks c .auto .timeout
  | rule_apply_k_rule_1 {c c' : MiniKCompilerCfg} {ev : Option KEvent} (skip0 : MiniKCompiler_rule_compile_rule_0 hooks c = .propNone) (hit : MiniKCompiler_rule_apply_k_rule_1 hooks c = .ok (c', ev)) : MiniKCompilerStep hooks c .auto (.ok c' ev)
  | rule_apply_k_rule_1_refused {c : MiniKCompilerCfg} {code : String} (skip0 : MiniKCompiler_rule_compile_rule_0 hooks c = .propNone) (hit : MiniKCompiler_rule_apply_k_rule_1 hooks c = .refused code) : MiniKCompilerStep hooks c .auto (.refused code)
  | rule_apply_k_rule_1_timeout {c : MiniKCompilerCfg} (skip0 : MiniKCompiler_rule_compile_rule_0 hooks c = .propNone) (hit : MiniKCompiler_rule_apply_k_rule_1 hooks c = .timeout) : MiniKCompilerStep hooks c .auto .timeout

def MiniKCompiler_step_fn (hooks : __KayoHooks) (c : MiniKCompilerCfg) : KayoRule (MiniKCompilerCfg × Option KEvent) :=
  (kayoDispatch (MiniKCompiler_rule_compile_rule_0 hooks c) (fun _ => (kayoDispatch (MiniKCompiler_rule_apply_k_rule_1 hooks c) (fun _ => KayoRule.propNone))))

def MiniKCompiler_eval_label (hooks : __KayoHooks) (c : MiniKCompilerCfg) : MiniKCompilerLabel → KayoRule (MiniKCompilerCfg × Option KEvent)
  | .auto => MiniKCompiler_step_fn hooks c

def MiniKCompilerAutoStep (hooks : __KayoHooks) (c : MiniKCompilerCfg) (ev : Option KEvent) (c' : MiniKCompilerCfg) : Prop :=
  MiniKCompilerStep hooks c .auto (.ok c' ev)

def MiniKCompilerHandledStep (hooks : __KayoHooks) (c : MiniKCompilerCfg) (ev : Option KEvent) (c' : MiniKCompilerCfg) : Prop :=
  ∃ lbl, MiniKCompilerStep hooks c lbl (.ok c' ev)

section
variable {hooks : __KayoHooks} {c c' c₁ c₂ : MiniKCompilerCfg} {ev ev₁ ev₂ : Option KEvent} {code : String}

theorem MiniKCompiler_step_sound (h : MiniKCompiler_step_fn hooks c = .ok (c', ev)) : MiniKCompilerAutoStep hooks c ev c' := by
  unfold MiniKCompiler_step_fn at h
  rcases kayoDispatch_ok.mp h with hit | ⟨skip0, h⟩
  · exact .rule_compile_rule_0 hit
  rcases kayoDispatch_ok.mp h with hit | ⟨skip1, h⟩
  · exact .rule_apply_k_rule_1 skip0 hit
  cases h

theorem MiniKCompiler_step_complete (h : MiniKCompilerAutoStep hooks c ev c') : MiniKCompiler_step_fn hooks c = .ok (c', ev) := by
  unfold MiniKCompiler_step_fn
  cases h with
  | rule_compile_rule_0 hit => exact (kayoDispatch_ok.mpr (.inl hit))
  | rule_apply_k_rule_1 skip0 hit => exact (kayoDispatch_ok.mpr (.inr ⟨skip0, (kayoDispatch_ok.mpr (.inl hit))⟩))

theorem MiniKCompiler_step_refused_sound (h : MiniKCompiler_step_fn hooks c = .refused code) : MiniKCompilerStep hooks c .auto (.refused code) := by
  unfold MiniKCompiler_step_fn at h
  rcases kayoDispatch_refused.mp h with hit | ⟨skip0, h⟩
  · exact .rule_compile_rule_0_refused hit
  rcases kayoDispatch_refused.mp h with hit | ⟨skip1, h⟩
  · exact .rule_apply_k_rule_1_refused skip0 hit
  cases h

theorem MiniKCompiler_step_refused_complete (h : MiniKCompilerStep hooks c .auto (.refused code)) : MiniKCompiler_step_fn hooks c = .refused code := by
  unfold MiniKCompiler_step_fn
  cases h with
  | rule_compile_rule_0_refused hit => exact (kayoDispatch_refused.mpr (.inl hit))
  | rule_apply_k_rule_1_refused skip0 hit => exact (kayoDispatch_refused.mpr (.inr ⟨skip0, (kayoDispatch_refused.mpr (.inl hit))⟩))

theorem MiniKCompiler_step_timeout_sound (h : MiniKCompiler_step_fn hooks c = .timeout) : MiniKCompilerStep hooks c .auto .timeout := by
  unfold MiniKCompiler_step_fn at h
  rcases kayoDispatch_timeout.mp h with hit | ⟨skip0, h⟩
  · exact .rule_compile_rule_0_timeout hit
  rcases kayoDispatch_timeout.mp h with hit | ⟨skip1, h⟩
  · exact .rule_apply_k_rule_1_timeout skip0 hit
  cases h

theorem MiniKCompiler_step_timeout_complete (h : MiniKCompilerStep hooks c .auto .timeout) : MiniKCompiler_step_fn hooks c = .timeout := by
  unfold MiniKCompiler_step_fn
  cases h with
  | rule_compile_rule_0_timeout hit => exact (kayoDispatch_timeout.mpr (.inl hit))
  | rule_apply_k_rule_1_timeout skip0 hit => exact (kayoDispatch_timeout.mpr (.inr ⟨skip0, (kayoDispatch_timeout.mpr (.inl hit))⟩))

theorem MiniKCompiler_labeled_step_sound {lbl : MiniKCompilerLabel} {out : KayoStepOut MiniKCompilerCfg KEvent}
    (h : MiniKCompiler_eval_label hooks c lbl = match out with
      | .ok c' ev => .ok (c', ev)
      | .refused code => .refused code
      | .timeout => .timeout) : MiniKCompilerStep hooks c lbl out := by
  cases lbl with
  | auto =>
    cases out with
    | ok c' ev => exact MiniKCompiler_step_sound h
    | refused code => exact MiniKCompiler_step_refused_sound h
    | timeout => exact MiniKCompiler_step_timeout_sound h

theorem MiniKCompiler_labeled_step_complete {lbl : MiniKCompilerLabel} {out : KayoStepOut MiniKCompilerCfg KEvent}
    (h : MiniKCompilerStep hooks c lbl out) :
    MiniKCompiler_eval_label hooks c lbl = match out with
      | .ok c' ev => .ok (c', ev)
      | .refused code => .refused code
      | .timeout => .timeout := by
  unfold MiniKCompiler_eval_label
  cases h with
  | rule_compile_rule_0 hit => exact (kayoDispatch_ok.mpr (.inl hit))
  | rule_compile_rule_0_refused hit => exact (kayoDispatch_refused.mpr (.inl hit))
  | rule_compile_rule_0_timeout hit => exact (kayoDispatch_timeout.mpr (.inl hit))
  | rule_apply_k_rule_1 skip0 hit => exact (kayoDispatch_ok.mpr (.inr ⟨skip0, (kayoDispatch_ok.mpr (.inl hit))⟩))
  | rule_apply_k_rule_1_refused skip0 hit => exact (kayoDispatch_refused.mpr (.inr ⟨skip0, (kayoDispatch_refused.mpr (.inl hit))⟩))
  | rule_apply_k_rule_1_timeout skip0 hit => exact (kayoDispatch_timeout.mpr (.inr ⟨skip0, (kayoDispatch_timeout.mpr (.inl hit))⟩))

theorem MiniKCompiler_step_deterministic (a : MiniKCompilerAutoStep hooks c ev₁ c₁) (b : MiniKCompilerAutoStep hooks c ev₂ c₂) :
    c₁ = c₂ ∧ ev₁ = ev₂ :=
  Prod.mk.inj (KayoRule.ok.inj ((MiniKCompiler_step_complete a).symm.trans (MiniKCompiler_step_complete b)))

theorem MiniKCompiler_labeled_deterministic {lbl : MiniKCompilerLabel} {out₁ out₂ : KayoStepOut MiniKCompilerCfg KEvent}
    (a : MiniKCompilerStep hooks c lbl out₁) (b : MiniKCompilerStep hooks c lbl out₂) : out₁ = out₂ := by
  have eq := (MiniKCompiler_labeled_step_complete a).symm.trans (MiniKCompiler_labeled_step_complete b)
  cases out₁ <;> cases out₂ <;> simp_all

def MiniKCompilerStepRel (hooks : __KayoHooks) (c c' : MiniKCompilerCfg) : Prop := ∃ ev, MiniKCompilerAutoStep hooks c ev c'

def MiniKCompilerHandledStepRel (hooks : __KayoHooks) (c c' : MiniKCompilerCfg) : Prop := ∃ ev, MiniKCompilerHandledStep hooks c ev c'

theorem MiniKCompiler_deterministic (hooks : __KayoHooks) : Deterministic (MiniKCompilerStepRel hooks) := by
  rintro a b d ⟨_, h⟩ ⟨_, k⟩
  exact (MiniKCompiler_step_deterministic h k).1

abbrev MiniKCompilerStar (hooks : __KayoHooks) := Star (MiniKCompilerStepRel hooks)
abbrev MiniKCompilerPreserved (hooks : __KayoHooks) := Preserved (MiniKCompilerStepRel hooks)
abbrev MiniKCompilerProgress (hooks : __KayoHooks) := Progress (MiniKCompilerStepRel hooks)
abbrev MiniKCompilerHandledStar (hooks : __KayoHooks) := Star (MiniKCompilerHandledStepRel hooks)
abbrev MiniKCompilerHandledPreserved (hooks : __KayoHooks) := Preserved (MiniKCompilerHandledStepRel hooks)
end

def MiniKCompiler_init_trace (tapes : MiniKCompilerTapes) : List MiniKCompilerStepRec :=
  [{ tapes := tapes, state := (), event := Option.none }]

def MiniKCompiler_step_exec (hooks : __KayoHooks) (c : MiniKCompilerCfg) : Outcome (Option (MiniKCompilerCfg × Option KEvent)) :=
  match MiniKCompiler_step_fn hooks c with
  | .ok r => .ok (some r)
  | .timeout => .timeout
  | .refused code => .refused code
  | .propNone => .ok none

def MiniKCompiler_run_loop (__kayo_hooks : __KayoHooks) (n : Nat) (tr : List MiniKCompilerStepRec) (handler : MiniKCompilerCfg → Outcome (Option (MiniKCompilerCfg × Option KEvent))) : Outcome (List MiniKCompilerStepRec) :=
  kayoRunLoop (fun r => { tapes := r.tapes, state := r.state }) (fun c ev => { tapes := c.tapes, state := c.state, event := ev }) (MiniKCompiler_step_exec __kayo_hooks) handler n tr

def MiniKCompiler_run_with (__kayo_hooks : __KayoHooks) (tapes : MiniKCompilerTapes) (handler : MiniKCompilerCfg → Outcome (Option (MiniKCompilerCfg × Option KEvent))) : Outcome (List MiniKCompilerStepRec) :=
  MiniKCompiler_run_loop __kayo_hooks 200000 (MiniKCompiler_init_trace tapes) handler

def MiniKCompiler_resume (__kayo_hooks : __KayoHooks) (tr : List MiniKCompilerStepRec) : Outcome (List MiniKCompilerStepRec) :=
  MiniKCompiler_run_loop __kayo_hooks 200000 tr (fun _ => .ok Option.none)

def MiniKCompilerTrace (hooks : __KayoHooks) : List MiniKCompilerStepRec → Prop :=
  KayoTrace (fun r => { tapes := r.tapes, state := r.state }) (fun r => r.event) (MiniKCompilerStep hooks)

def MiniKCompilerRun (hooks : __KayoHooks) : List MiniKCompilerStepRec → Prop :=
  KayoRun (fun r => r.state = () ∧ r.event = Option.none)
    (fun r => { tapes := r.tapes, state := r.state }) (fun r => r.event) (MiniKCompilerStep hooks)

theorem MiniKCompiler_step_exec_sound (hooks : __KayoHooks) (c nxt : MiniKCompilerCfg) (ev : Option KEvent)
    (h : MiniKCompiler_step_exec hooks c = .ok (Option.some (nxt, ev))) :
    ∃ lbl, MiniKCompilerStep hooks c lbl (.ok nxt ev) := by
  unfold MiniKCompiler_step_exec at h
  cases h_fn : MiniKCompiler_step_fn hooks c with
  | ok pair =>
    rw [h_fn] at h
    have eq := Option.some.inj (Outcome.ok.inj h)
    subst eq
    exact ⟨.auto, MiniKCompiler_step_sound h_fn⟩
  | timeout => rw [h_fn] at h; cases h
  | refused _ => rw [h_fn] at h; cases h
  | propNone => rw [h_fn] at h; cases h

theorem MiniKCompiler_run_with_sound (hooks : __KayoHooks) (tapes : MiniKCompilerTapes)
    (handler : MiniKCompilerCfg → Outcome (Option (MiniKCompilerCfg × Option KEvent)))
    (h_handler : ∀ c nxt ev, handler c = .ok (Option.some (nxt, ev)) → ∃ lbl, MiniKCompilerStep hooks c lbl (.ok nxt ev))
    {tr : List MiniKCompilerStepRec}
    (h_run : MiniKCompiler_run_with hooks tapes handler = .ok tr) :
    MiniKCompilerRun hooks tr :=
  kayoRunLoop_sound
    (fun _ _ => rfl) (fun _ _ => rfl)
    (MiniKCompiler_step_exec_sound hooks) h_handler
    200000 (MiniKCompiler_init_trace tapes) tr (KayoRun.single ⟨rfl, rfl⟩) h_run

def __kayo_query_compiled_kore_and_term (__kayo_hooks : __KayoHooks) (trace : (List MiniKCompilerStepRec)) : Outcome ((List String) × (KAst × (List (String × String)))) :=
  (do let __k_lv_1 ← (do let __k_fb_0 ← (KayoLift.kLift (kayoListLast trace)); pure (__k_fb_0).tapes); (let last := __k_lv_1; (do let __k_t2_3 ← (do let __k_t2_2 ← (pure (__kayo_fn_MiniK_highlight ["rule", "X", "+", "0", "=>", "X"])); pure ((last).term, __k_t2_2)); pure ((last).kore_out, __k_t2_3))))

def __kayo_test_main : String :=
  let res : Outcome _ := do
    let __kayo_hooks := __KayoHooks.empty
    let __kayo_hooks ← (pure __kayo_hooks)
    (do let __k_lv_7 ← (do let __k_mt_0 ← (pure [["rule", "X", "+", "0", "=>", "X"]]); let __k_mt_1 ← (pure ([] : List String)); let __k_mt_2 ← (pure ([] : List KAst)); let __k_mt_3 ← (pure (KAst.Add (KAst.Lit (7 : Int)) (KAst.Lit (0 : Int)))); let __k_mt_4 ← (pure false); let __k_hk_5 ← (pure __kayo_hooks); let __k_tp_6 := ({ src_rules := __k_mt_0, kore_out := __k_mt_1, parsed_rules := __k_mt_2, term := __k_mt_3, rewritten := __k_mt_4 } : MiniKCompilerTapes); (MiniKCompiler_run_with __k_hk_5 __k_tp_6 (fun _ => pure Option.none))); (let t := __k_lv_7; (__kayo_query_compiled_kore_and_term __kayo_hooks t)))
  kayoFormatOutcome res


end KayoSpec.MiniKSpec
