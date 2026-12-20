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

end KayoSpec.MiniKSpec
end

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace KayoSpec.MiniKSpec
def __kayo_canon_KEvent (x : KEvent) : String :=
  match x with
  | .Compiled a0 => "ctor_struct(KEvent::Compiled{" ++ String.intercalate ", " [("kore: " ++ (KayoCanon.kCanon a0))] ++ "})"
  | .Rewrote a0 => "ctor_struct(KEvent::Rewrote{" ++ String.intercalate ", " [("term: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon KEvent := ⟨__kayo_canon_KEvent⟩
instance : Repr KEvent where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KEvent : KEvent → Nat
  | .Compiled _ => 0
  | .Rewrote _ => 1
def __kayo_cmp_KEvent (x y : KEvent) : Ordering :=
  match x with
  | .Compiled a0 => match y with | .Compiled b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KEvent y)
  | .Rewrote a0 => match y with | .Rewrote b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KEvent y)
instance : KayoCmp KEvent := ⟨__kayo_cmp_KEvent⟩
instance : BEq KEvent := ⟨fun x y => __kayo_cmp_KEvent x y == .eq⟩
instance : KayoKeyOrd KEvent := ⟨fun x y => __kayo_cmp_KEvent x y == .lt⟩

end KayoSpec.MiniKSpec
end

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace KayoSpec.MiniKSpec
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
  | v0 : KAst → Value
  | v1 : String → Value
  | v2 : Int → Value
def as_v0 : Value → Option KAst | .v0 x => some x | _ => none
def as_v1 : Value → Option String | .v1 x => some x | _ => none
def as_v2 : Value → Option Int | .v2 x => some x | _ => none
def termCount : Nat := 6
def rowOffsets : ByteArray := "AAAAEAAAIAAALAAAOAAAQAAASAAAWAAAaAAAdAAAgAAA".toUTF8
def entries : ByteArray := "BAAGAAEAAIAAFAAKAAHAAFAABAAGAAEAAIAAFAAKAAHAAGAAAAAJAACAAJAADAAJAAAAALAACAALAADAALAAAAABAADAAQAACAASAADAAQAABAAGAAEAAIAAFAAKAAHAAJAABAAGAAEAAIAAFAAKAAHAAKAAAAAHAACAAHAADAAHAAAAAFAACAAFAADAAQAA".toUTF8
def prodMeta : ByteArray := "AAABAABAAEAABAADAABAABAABAABAA".toUTF8
def reductions : Array (List Value → Option Value) := #[
  fun xs => xs.head?,
  fun xs => do let v1 ← xs[1]?.bind as_v0; let v3 ← xs[3]?.bind as_v0; return .v0 (KAst.Rule v1 v3),
  fun xs => do let v0 ← xs[0]?.bind as_v0; let v2 ← xs[2]?.bind as_v0; return .v0 (KAst.Add v0 v2),
  fun xs => do let v0 ← xs[0]?.bind as_v2; return .v0 (KAst.Lit v0),
  fun xs => do let v0 ← xs[0]?.bind as_v1; return .v0 (KAst.Var v0)
]
def b64 (b : UInt8) : Nat :=
  if b ≥ 65 && b ≤ 90 then (b - 65).toNat
  else if b ≥ 97 && b ≤ 122 then (b - 97).toNat + 26
  else if b ≥ 48 && b ≤ 57 then (b - 48).toNat + 52
  else if b == 43 then 62
  else 63

def readU16 (buf : ByteArray) (idx : Nat) : Nat :=
  let o := idx * 3
  b64 (buf[o]?.getD 65)
    + 64 * b64 (buf[o + 1]?.getD 65)
    + 4096 * b64 (buf[o + 2]?.getD 65)

def readU24 (buf : ByteArray) (idx : Nat) : Nat :=
  let o := idx * 4
  b64 (buf[o]?.getD 65)
    + 64 * b64 (buf[o + 1]?.getD 65)
    + 4096 * b64 (buf[o + 2]?.getD 65)
    + 262144 * b64 (buf[o + 3]?.getD 65)

def dfaScan (trans : ByteArray) (bn : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, k =>
    let pair := readU16 trans (2 * k)
    let lo := pair % 256
    let hi := pair / 256
    if lo ≤ bn && bn ≤ hi then some (readU16 trans (2 * k + 1))
    else dfaScan trans bn fuel (k + 1)

def runDfa (start : Nat) (stateOff trans accept : ByteArray) (tok : String) : Bool :=
  let step (st : Nat) (b : UInt8) : Option Nat :=
    let lo := readU24 stateOff st
    let hi := readU24 stateOff (st + 1)
    dfaScan trans b.toNat (hi - lo) lo
  match tok.toUTF8.toList.foldlM step start with
  | some st => accept[st]?.getD 48 == 49
  | none => false

def bsearch (col : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, lo, hi =>
    if lo ≥ hi then 0
    else
      let mid := (lo + hi) / 2
      let c := readU16 entries (2 * mid)
      if col == c then readU16 entries (2 * mid + 1)
      else if col < c then bsearch col fuel lo mid
      else bsearch col fuel (mid + 1) hi

def cell (row col : Nat) : Nat :=
  let lo := readU24 rowOffsets row
  let hi := readU24 rowOffsets (row + 1)
  bsearch col (hi - lo) lo hi

def tokDfa_0 (tok : String) : Bool :=
  runDfa 0 "AAAADAAAGAAA".toUTF8 "JoABAAN0ABAAgACBAAJoABAAN0ABAAgACBAA".toUTF8 "01".toUTF8 tok
def tokDfa_1 (tok : String) : Bool :=
  runDfa 0 "AAAABAAACAAA".toUTF8 "wkDBAAwkDBAA".toUTF8 "01".toUTF8 tok
def tokDfa_2 (tok : String) : Bool :=
  runDfa 0 "AAAADAAAHAAA".toUTF8 "BpFBAAf9FBAAhpHBAAwkDBAABpFBAAf9FBAAhpHBAA".toUTF8 "01".toUTF8 tok
def symbols := (["=>", "+"] : List String).map String.toList
def literals : List (String × Nat) := [("+", 3), ("=>", 2), ("rule", 1)]
def tokens : List (Nat × (String → Option Value)) := [(4, fun t => if tokDfa_1 t then (kayoParseIntTok (t.replace "_" "")).map (fun n => .v2 n) else none), (5, fun t => if tokDfa_2 t then some (.v1 t) else none)]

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
      let prodIdx := a / 2 - 1
      let reduceFn ← reductions[prodIdx]?
      let lhs := readU16 prodMeta (2 * prodIdx)
      let count := readU16 prodMeta (2 * prodIdx + 1)
      let stack := states.drop count
      let top ← stack.head?
      let dest := cell top (termCount + lhs)
      if dest == 0 then none
      else
        let next ← reduceFn (vs.take count).reverse
        parseLoop n ((dest-1) :: stack) (next :: vs.drop count) ts
def parse (ts : List String) : Option KAst := do
  let v ← parseLoop ((ts.length + 1) * 25) [0] [] ts
  as_v0 v
end MiniKLR
def __kayo_fn_MiniK_lex (src : String) : List String := MiniKLR.lex false false MiniKLR.symbols src
def __kayo_fn_MiniK_parse (ts : List String) : Option KAst := MiniKLR.parse ts
def __kayo_fn_MiniK_parse_str (src : String) : Option KAst :=
  __kayo_fn_MiniK_parse (__kayo_fn_MiniK_lex src)
def __kayo_fn_MiniK_highlight (toks : List String) : List (String × String) :=
  toks.map (fun t =>
    let cls : String :=
      if (["rule"] : List String).contains t then "keyword"
      else if (["+", "=>"] : List String).contains t then "operator"
      else if MiniKLR.tokDfa_0 t then "whitespace"
      else if MiniKLR.tokDfa_1 t then "number"
      else if MiniKLR.tokDfa_2 t then "ident"
      else "unknown"
    (t, cls))

def __kayo_fn_int_digit (n : Int) : String :=
  (match n with | 0 => "0" | 1 => "1" | 2 => "2" | 3 => "3" | 4 => "4" | 5 => "5" | 6 => "6" | 7 => "7" | 8 => "8" | 9 => "9" | _ => "?")
def __kayo_fn_emit_kore_term (t : KAst) : String :=
  Id.run ((match t with | (KAst.Lit n) => (pure (KayoConcat.kConcat (KayoConcat.kConcat "\\dv{SortInt{}}(\"" (__kayo_fn_int_digit n)) "\")")) | (KAst.Var x) => (pure (KayoConcat.kConcat x ":SortInt{}")) | (KAst.Add a b) => (pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "Lbl'_Plus_'{}(" (__kayo_fn_emit_kore_term a)) ", ") (__kayo_fn_emit_kore_term b)) ")")) | (KAst.Rule l r) => (pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "axiom{} \\rewrites{SortInt{}}(" (__kayo_fn_emit_kore_term l)) ", ") (__kayo_fn_emit_kore_term r)) ")"))) : Id String)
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

instance : KayoCmp MiniKCompilerTapes where
  kCmp a b := (match (KayoCmp.kCmp a.src_rules b.src_rules) with | .eq => (match (KayoCmp.kCmp a.kore_out b.kore_out) with | .eq => (match (KayoCmp.kCmp a.parsed_rules b.parsed_rules) with | .eq => (match (KayoCmp.kCmp a.term b.term) with | .eq => (KayoCmp.kCmp a.rewritten b.rewritten) | o => o) | o => o) | o => o) | o => o)

instance : KayoKeyOrd MiniKCompilerTapes where
  kLt a b := KayoCmp.kCmp a b == .lt

instance : HasKCompilerState MiniKCompilerTapes where
  get s := { src_rules := s.src_rules, kore_out := s.kore_out, parsed_rules := s.parsed_rules }
  set s g := { s with src_rules := g.src_rules, kore_out := g.kore_out, parsed_rules := g.parsed_rules }

abbrev MiniKCompilerState := Unit

structure MiniKCompilerCfg where
  tapes : MiniKCompilerTapes
  state : MiniKCompilerState
  deriving Repr, BEq

instance : KayoCmp MiniKCompilerCfg where
  kCmp a b := match KayoCmp.kCmp a.tapes b.tapes with | .eq => KayoCmp.kCmp a.state b.state | o => o

instance : KayoKeyOrd MiniKCompilerCfg where
  kLt a b := KayoCmp.kCmp a b == .lt

structure MiniKCompilerStepRec where
  tapes : MiniKCompilerTapes
  state : MiniKCompilerState
  event : Option KEvent
  deriving Repr, BEq

instance : KayoCanon MiniKCompilerStepRec where
  kCanon s := s!"step(MiniKCompiler, {KayoCanon.kCanon s.tapes}, {KayoCanon.kCanon s.state}, {KayoCanon.kCanon s.event})"

instance : KayoCmp MiniKCompilerStepRec where
  kCmp a b := match KayoCmp.kCmp a.tapes b.tapes with | .eq => (match KayoCmp.kCmp a.state b.state with | .eq => KayoCmp.kCmp a.event b.event | o => o) | o => o

instance : KayoKeyOrd MiniKCompilerStepRec where
  kLt a b := KayoCmp.kCmp a b == .lt

def MiniKCompiler_rule_compile_rule_0 (__kayo_hooks : __KayoHooks) (__kayo_cfg : MiniKCompilerCfg) : KayoRule (MiniKCompilerCfg × Option KEvent) :=
  (let src_rules := __kayo_cfg.tapes.src_rules; let kore_out := __kayo_cfg.tapes.kore_out; let parsed_rules := __kayo_cfg.tapes.parsed_rules; let term := __kayo_cfg.tapes.term; let rewritten := __kayo_cfg.tapes.rewritten; (match __kayo_cfg.tapes.src_rules with | __k_lh_6 :: __k_lt_7 => (let toks := __k_lh_6; (let rest := __k_lt_7; (let prs := __kayo_cfg.tapes.parsed_rules; (let ks := __kayo_cfg.tapes.kore_out; (do let __k_wl_0 ← (do let __k_tr_1 ← (pure (__kayo_fn_MiniK_parse toks)); KayoRule.unwrap __k_tr_1); (let parsed := __k_wl_0; (do let __k_wev_2 ← (pure (KEvent.Compiled (__kayo_fn_emit_kore_term parsed))); (do let __k_nt_3 ← (pure rest); let __k_nt_4 ← (pure (ks ++ [(__kayo_fn_emit_kore_term parsed)])); let __k_nt_5 ← (pure (prs ++ [parsed])); pure ({ tapes := { __kayo_cfg.tapes with src_rules := __k_nt_3, kore_out := __k_nt_4, parsed_rules := __k_nt_5 }, state := __kayo_cfg.state }, (Option.some __k_wev_2)))))))))) | [] => KayoRule.propNone))

def MiniKCompiler_rule_apply_k_rule_1 (__kayo_hooks : __KayoHooks) (__kayo_cfg : MiniKCompilerCfg) : KayoRule (MiniKCompilerCfg × Option KEvent) :=
  (let src_rules := __kayo_cfg.tapes.src_rules; let kore_out := __kayo_cfg.tapes.kore_out; let parsed_rules := __kayo_cfg.tapes.parsed_rules; let term := __kayo_cfg.tapes.term; let rewritten := __kayo_cfg.tapes.rewritten; (match __kayo_cfg.tapes.src_rules with | [] => (match __kayo_cfg.tapes.parsed_rules with | __k_lh_5 :: __k_lt_6 => (match __k_lh_5 with | KAst.Rule __k_cv_7 __k_cv_8 => (let lhs := __k_cv_7; (let rhs := __k_cv_8; (let t := __kayo_cfg.tapes.term; (if __kayo_cfg.tapes.rewritten == false then (do let __k_wl_0 ← (do let __k_tr_1 ← (pure (__kayo_fn_match_and_subst lhs t rhs)); KayoRule.unwrap __k_tr_1); (let next_t := __k_wl_0; (do let __k_wev_2 ← (pure (KEvent.Rewrote next_t)); (do let __k_nt_3 ← (pure next_t); let __k_nt_4 ← (pure true); pure ({ tapes := { __kayo_cfg.tapes with term := __k_nt_3, rewritten := __k_nt_4 }, state := __kayo_cfg.state }, (Option.some __k_wev_2)))))) else KayoRule.propNone)))) | _ => KayoRule.propNone) | [] => KayoRule.propNone) | _ => KayoRule.propNone))

inductive MiniKCompilerLabel where
  | auto

inductive MiniKCompilerAutoFrom (hooks : __KayoHooks) (c : MiniKCompilerCfg) : Nat → KayoStepOut MiniKCompilerCfg KEvent → Prop where
  | rule_compile_rule_0 {out : KayoStepOut MiniKCompilerCfg KEvent} (hit : MiniKCompiler_rule_compile_rule_0 hooks c = (KayoStepOut.toRule out)) : MiniKCompilerAutoFrom hooks c 2 out
  | skip_compile_rule_0 {out : KayoStepOut MiniKCompilerCfg KEvent} (skip : MiniKCompiler_rule_compile_rule_0 hooks c = .propNone) (next : MiniKCompilerAutoFrom hooks c 1 out) : MiniKCompilerAutoFrom hooks c 2 out
  | rule_apply_k_rule_1 {out : KayoStepOut MiniKCompilerCfg KEvent} (hit : MiniKCompiler_rule_apply_k_rule_1 hooks c = (KayoStepOut.toRule out)) : MiniKCompilerAutoFrom hooks c 1 out
  | skip_apply_k_rule_1 {out : KayoStepOut MiniKCompilerCfg KEvent} (skip : MiniKCompiler_rule_apply_k_rule_1 hooks c = .propNone) (next : MiniKCompilerAutoFrom hooks c 0 out) : MiniKCompilerAutoFrom hooks c 1 out

inductive MiniKCompilerStep (hooks : __KayoHooks) : MiniKCompilerCfg → MiniKCompilerLabel → KayoStepOut MiniKCompilerCfg KEvent → Prop where
  | auto {c : MiniKCompilerCfg} {out : KayoStepOut MiniKCompilerCfg KEvent} (h : MiniKCompilerAutoFrom hooks c 2 out) : MiniKCompilerStep hooks c .auto out

def MiniKCompiler_step_from (hooks : __KayoHooks) (c : MiniKCompilerCfg) : Nat → KayoRule (MiniKCompilerCfg × Option KEvent)
  | 0 => .propNone
  | k + 1 =>
    let rest := fun _ : Unit => MiniKCompiler_step_from hooks c k
    match k with
      | 1 => kayoDispatch (MiniKCompiler_rule_compile_rule_0 hooks c) rest
      | 0 => kayoDispatch (MiniKCompiler_rule_apply_k_rule_1 hooks c) rest
      | _ => .propNone

def MiniKCompiler_step_fn (hooks : __KayoHooks) (c : MiniKCompilerCfg) : KayoRule (MiniKCompilerCfg × Option KEvent) :=
  MiniKCompiler_step_from hooks c 2

def MiniKCompiler_eval_label (hooks : __KayoHooks) (c : MiniKCompilerCfg) : MiniKCompilerLabel → KayoRule (MiniKCompilerCfg × Option KEvent)
  | .auto => MiniKCompiler_step_fn hooks c

def MiniKCompilerAutoStep (hooks : __KayoHooks) (c : MiniKCompilerCfg) (ev : Option KEvent) (c' : MiniKCompilerCfg) : Prop :=
  MiniKCompilerStep hooks c .auto (.ok c' ev)

def MiniKCompilerHandledStep (hooks : __KayoHooks) (c : MiniKCompilerCfg) (ev : Option KEvent) (c' : MiniKCompilerCfg) : Prop :=
  ∃ lbl, MiniKCompilerStep hooks c lbl (.ok c' ev)

section
variable {hooks : __KayoHooks} {c c' c₁ c₂ : MiniKCompilerCfg} {ev ev₁ ev₂ : Option KEvent} {code : String}

theorem MiniKCompiler_auto_from_sound {out : KayoStepOut MiniKCompilerCfg KEvent}
    (h : MiniKCompiler_step_fn hooks c = (KayoStepOut.toRule out)) : MiniKCompilerAutoFrom hooks c 2 out := by
  unfold MiniKCompiler_step_fn at h
  unfold MiniKCompiler_step_from at h
  dsimp only at h
  rcases kayoDispatch_toRule.mp h with hit | ⟨skip, h⟩
  · exact .rule_compile_rule_0 hit
  refine .skip_compile_rule_0 skip ?_
  unfold MiniKCompiler_step_from at h
  dsimp only at h
  rcases kayoDispatch_toRule.mp h with hit | ⟨skip, h⟩
  · exact .rule_apply_k_rule_1 hit
  refine .skip_apply_k_rule_1 skip ?_
  unfold MiniKCompiler_step_from at h
  cases out <;> cases h

theorem MiniKCompiler_auto_from_complete {k : Nat} {out : KayoStepOut MiniKCompilerCfg KEvent}
    (h : MiniKCompilerAutoFrom hooks c k out) : MiniKCompiler_step_from hooks c k = (KayoStepOut.toRule out) := by
  induction h with
  | rule_compile_rule_0 hit => rw [MiniKCompiler_step_from]; exact kayoDispatch_toRule.mpr (.inl hit)
  | skip_compile_rule_0 skip _ ih => rw [MiniKCompiler_step_from]; exact kayoDispatch_toRule.mpr (.inr ⟨skip, ih⟩)
  | rule_apply_k_rule_1 hit => rw [MiniKCompiler_step_from]; exact kayoDispatch_toRule.mpr (.inl hit)
  | skip_apply_k_rule_1 skip _ ih => rw [MiniKCompiler_step_from]; exact kayoDispatch_toRule.mpr (.inr ⟨skip, ih⟩)


theorem MiniKCompiler_step_sound (h : MiniKCompiler_step_fn hooks c = .ok (c', ev)) : MiniKCompilerAutoStep hooks c ev c' :=
  .auto (MiniKCompiler_auto_from_sound (out := .ok c' ev) h)

theorem MiniKCompiler_step_complete (h : MiniKCompilerAutoStep hooks c ev c') : MiniKCompiler_step_fn hooks c = .ok (c', ev) := by
  cases h with
  | auto ha => exact MiniKCompiler_auto_from_complete ha

theorem MiniKCompiler_step_refused_sound (h : MiniKCompiler_step_fn hooks c = .refused code) : MiniKCompilerStep hooks c .auto (.refused code) :=
  .auto (MiniKCompiler_auto_from_sound (out := .refused code) h)

theorem MiniKCompiler_step_refused_complete (h : MiniKCompilerStep hooks c .auto (.refused code)) : MiniKCompiler_step_fn hooks c = .refused code := by
  cases h with
  | auto ha => exact MiniKCompiler_auto_from_complete ha

theorem MiniKCompiler_step_timeout_sound (h : MiniKCompiler_step_fn hooks c = .timeout) : MiniKCompilerStep hooks c .auto .timeout :=
  .auto (MiniKCompiler_auto_from_sound (out := .timeout) h)

theorem MiniKCompiler_step_timeout_complete (h : MiniKCompilerStep hooks c .auto .timeout) : MiniKCompiler_step_fn hooks c = .timeout := by
  cases h with
  | auto ha => exact MiniKCompiler_auto_from_complete ha

theorem MiniKCompiler_labeled_step_sound {lbl : MiniKCompilerLabel} {out : KayoStepOut MiniKCompilerCfg KEvent}
    (h : MiniKCompiler_eval_label hooks c lbl = (KayoStepOut.toRule out)) : MiniKCompilerStep hooks c lbl out := by
  cases lbl with
  | auto => exact .auto (MiniKCompiler_auto_from_sound h)

theorem MiniKCompiler_labeled_step_complete {lbl : MiniKCompilerLabel} {out : KayoStepOut MiniKCompilerCfg KEvent}
    (h : MiniKCompilerStep hooks c lbl out) :
    MiniKCompiler_eval_label hooks c lbl = (KayoStepOut.toRule out) := by
  unfold MiniKCompiler_eval_label
  cases h with
  | auto h => exact MiniKCompiler_auto_from_complete h

theorem MiniKCompiler_step_deterministic (a : MiniKCompilerAutoStep hooks c ev₁ c₁) (b : MiniKCompilerAutoStep hooks c ev₂ c₂) :
    c₁ = c₂ ∧ ev₁ = ev₂ :=
  Prod.mk.inj (KayoRule.ok.inj ((MiniKCompiler_step_complete a).symm.trans (MiniKCompiler_step_complete b)))

theorem MiniKCompiler_labeled_deterministic {lbl : MiniKCompilerLabel} {out₁ out₂ : KayoStepOut MiniKCompilerCfg KEvent}
    (a : MiniKCompilerStep hooks c lbl out₁) (b : MiniKCompilerStep hooks c lbl out₂) : out₁ = out₂ := by
  have eq := (MiniKCompiler_labeled_step_complete a).symm.trans (MiniKCompiler_labeled_step_complete b)
  cases out₁ <;> cases out₂ <;> simp_all [KayoStepOut.toRule]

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
  (do let __k_lv_1 ← (do let __k_fb_0 ← (KayoLift.kLift (kayoListLast trace)); pure (__k_fb_0).tapes); (let last := __k_lv_1; (pure ((last).kore_out, ((last).term, (__kayo_fn_MiniK_highlight ["rule", "X", "+", "0", "=>", "X"]))))))

def __kayo_test_main : String :=
  let res : Outcome _ := do
    let __kayo_hooks := __KayoHooks.empty
    let __kayo_hooks ← (pure __kayo_hooks)
    (do let __k_lv_7 ← (do let __k_mt_0 ← (pure [["rule", "X", "+", "0", "=>", "X"]]); let __k_mt_1 ← (pure ([] : List String)); let __k_mt_2 ← (pure ([] : List KAst)); let __k_mt_3 ← (pure (KAst.Add (KAst.Lit (7 : Int)) (KAst.Lit (0 : Int)))); let __k_mt_4 ← (pure false); let __k_hk_5 ← (pure __kayo_hooks); let __k_tp_6 := ({ src_rules := __k_mt_0, kore_out := __k_mt_1, parsed_rules := __k_mt_2, term := __k_mt_3, rewritten := __k_mt_4 } : MiniKCompilerTapes); (MiniKCompiler_run_with __k_hk_5 __k_tp_6 (fun _ => pure Option.none))); (let t := __k_lv_7; (__kayo_query_compiled_kore_and_term __kayo_hooks t)))
  kayoFormatOutcome res


end KayoSpec.MiniKSpec
