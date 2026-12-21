#![forbid(unsafe_code)]
#![expect(
    clippy::too_many_lines,
    reason = "grammar runtime is one literal equation table; bindings mirror the emitted DSL variables"
)]
//! Grammar entry points (`<g>_lex`, `<g>_parse`, `<g>_parse_str`, `<g>_highlight`) lowered to
//! equations that mirror `core_eval`: the maximal-munch lexer of `grammar_lr::lex_grammar_source`,
//! the split-search parser of single-nonterminal grammars, the `LALR(1)` table of
//! `grammar_lr::cached_lalr1_table` for multi-nonterminal grammars, and token highlighting.
//!
//! Every branch selects its continuation through a constructor-headed helper over an already
//! evaluated boolean or option, so no equation depends on refuting a false guard.

use super::kdsl::{EqnAttr, KSort, Term};
use super::lower::{Cx, Lowerer, esc, lit_str, wl};
use super::prelude::{MAX256, rf};
use kayo_lang_core::lang::core_ir::{GrammarItem, GrammarRepeat, GrammarRhs, TypeExpr};
use kayo_lang_core::lang::core_ir::{CoreGrammar, CoreTokenSpec, IntWidth};
use kayo_lang_core::lang::grammar_lr::{CfgAction, LrAction, cached_lalr1_table};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// Grammar-independent lexer and token-class runtime (part of the prelude).
#[must_use]
pub fn runtime_dsl() -> String {
    let mut s = String::from(
        r#"
sym IsWs(I) : B fn
sym IsDig(I) : B fn
sym IsAlpha(I) : B fn
sym IsHex(I) : B fn
sym IsIdS(I) : B fn
sym IsIdC(I) : B fn
sym Cls(I, I) : B fn
sym Ch(T, I) : I fn
sym ChOr(T, I, I) : I fn
sym ChOrK(B, T, I) : I fn
sym SpanCls(I, T, I, I) : I fn
sym SpanK(B, I, T, I, I) : I fn
sym SpanK2(B, I, T, I, I) : I fn
sym AllCls(I, T) : B fn
sym StrIn(T, V) : B fn
sym AllStr(V) : B fn
sym U8Len(I) : I fn
sym U8LenA(B, I) : I fn
sym U8LenB(B, I) : I fn
sym U8LenC(B) : I fn
sym LineEnd(T, I, I) : I fn
sym LineEndK(B, T, I, I) : I fn
sym LineEndK2(B, T, I, I) : I fn
sym BlockEnd(T, I, I) : I fn
sym BlockEndK(B, T, I, I) : I fn
sym BlockEndK2(B, T, I, I) : I fn
sym StrEnd(T, I, I) : I fn
sym StrEndK(B, T, I, I) : I fn
sym StrEndC(I, T, I, I) : I fn
sym StrEndE(B, T, I, I) : I fn
sym LitAt(T, I, I, V) : I fn
sym LitAtK(B, T, I, I, T, V) : I fn
sym PrefAt(T, I, I, T) : B fn
sym PrefAtK(B, T, I, T) : B fn
sym GLexLits(V, I) : V fn
sym GLex(T, V) : V fn
sym GLexL(T, I, I, V, V) : V fn
sym GLexA(B, T, I, I, V, V) : V fn
sym GLexWs(B, I, T, I, I, V, V) : V fn
sym GLexSl(I, I, T, I, I, V, V) : V fn
sym GLexD(B, I, T, I, I, V, V) : V fn
sym GLexI(B, I, T, I, I, V, V) : V fn
sym GLexLit(I, I, T, I, I, V, V) : V fn
sym GLexLitK(B, I, I, T, I, I, V, V) : V fn
sym GLexPush(T, I, I, I, V, V) : V fn
sym TkCm(T) : V fn
sym TkCmK(B, T) : V fn
sym TkSl(T) : V fn
sym TkSlK(B, T) : V fn
sym TkHex(T, I, B, B) : V fn
sym TkHexA(B, T, I, B) : V fn
sym TkHexB(B, T, I, B) : V fn
sym TkHexS(B, T, I) : V fn
sym TkNum(T, I) : V fn
sym TkNumK(B, T, I) : V fn
sym TkInt(I, I) : V fn
sym TkHexC(T, I) : V fn
sym TkHexD(B, T, I) : V fn
sym TkIntR(B, I, I) : V fn
sym TkId(T, V) : V fn
sym TkIdK(B, T) : V fn
sym TkIntStr(T, I) : V fn
sym TkIntStrNeg(B, T, I) : V fn
sym TkIntStrPos(B, T, I) : V fn
sym TkIntStrHex(B, T, I, B) : V fn
sym TkIntStrC(T, I, I, B) : V fn
sym TkIntStrD(B, T, I, I, B) : V fn
sym IntCls(I) : I fn
sym TkIntNeg(B, I, I) : V fn
sym TkBool(T) : V fn
sym TkDfaVal(B, T, I, I) : V fn
sym OptOr(V, V) : V fn
sym LRAcc(V) : V fn

IsWs(c) => BoolOr(BoolOr(IntEq(c, 32), IntEq(c, 9)), BoolOr(BoolOr(IntEq(c, 10), IntEq(c, 13)), IntEq(c, 12))) @20
IsDig(c) => BoolAnd(IntGe(c, 48), IntLe(c, 57)) @20
IsAlpha(c) => BoolOr(BoolAnd(IntGe(c, 65), IntLe(c, 90)), BoolAnd(IntGe(c, 97), IntLe(c, 122))) @20
IsHex(c) => BoolOr(IsDig(c), BoolOr(BoolAnd(IntGe(c, 65), IntLe(c, 70)), BoolAnd(IntGe(c, 97), IntLe(c, 102)))) @20
IsIdS(c) => BoolOr(IsAlpha(c), IntEq(c, 95)) @20
IsIdC(c) => BoolOr(IsIdS(c), IsDig(c)) @20
Cls(0, c) => BoolOr(IsDig(c), IntEq(c, 95)) @20
Cls(1, c) => IsIdC(c) @20
Cls(2, c) => BoolOr(IsHex(c), IntEq(c, 95)) @20
Cls(3, c) => IsDig(c) @20
Cls(4, c) => IsHex(c) @20
IntCls(16) => 4 @10
IntCls(b) => 3 @owise
Ch(s, i) => StrOrd(SafeSub(s, i, IntAdd(i, 1))) @20
ChOr(s, i, n) => ChOrK(BoolAnd(IntGe(i, 0), IntLt(i, n)), s, i) @20
ChOrK(true, s, i) => Ch(s, i) @20
ChOrK(false, s, i) => -1 @20
SpanCls(k, s, i, n) => SpanK(IntGe(i, n), k, s, i, n) @20
SpanK(true, k, s, i, n) => i @20
SpanK(false, k, s, i, n) => SpanK2(Cls(k, Ch(s, i)), k, s, i, n) @20
SpanK2(true, k, s, i, n) => SpanCls(k, s, IntAdd(i, 1), n) @20
SpanK2(false, k, s, i, n) => i @20
AllCls(k, s) => IntEq(SpanCls(k, s, 0, StrLen(s)), StrLen(s)) @20
StrIn(t, LNil()) => false @20
StrIn(t, LCons(VStr(u), r)) => BoolOr(StrEq(t, u), StrIn(t, r)) @20
AllStr(LNil()) => true @20
AllStr(LCons(VStr(u), r)) => AllStr(r) @20
AllStr(c) => false @owise
U8Len(c) => U8LenA(IntLt(c, 128), c) @20
U8LenA(true, c) => 1 @20
U8LenA(false, c) => U8LenB(IntLt(c, 224), c) @20
U8LenB(true, c) => 2 @20
U8LenB(false, c) => U8LenC(IntLt(c, 240)) @20
U8LenC(true) => 3 @20
U8LenC(false) => 4 @20
LineEnd(s, i, n) => LineEndK(IntGe(i, n), s, i, n) @20
LineEndK(true, s, i, n) => i @20
LineEndK(false, s, i, n) => LineEndK2(IntEq(Ch(s, i), 10), s, i, n) @20
LineEndK2(true, s, i, n) => i @20
LineEndK2(false, s, i, n) => LineEnd(s, IntAdd(i, 1), n) @20
BlockEnd(s, i, n) => BlockEndK(IntLt(IntAdd(i, 1), n), s, i, n) @20
BlockEndK(false, s, i, n) => IntMin(IntAdd(i, 2), n) @20
BlockEndK(true, s, i, n) => BlockEndK2(BoolAnd(IntEq(Ch(s, i), 42), IntEq(Ch(s, IntAdd(i, 1)), 47)), s, i, n) @20
BlockEndK2(true, s, i, n) => IntMin(IntAdd(i, 2), n) @20
BlockEndK2(false, s, i, n) => BlockEnd(s, IntAdd(i, 1), n) @20
StrEnd(s, i, n) => StrEndK(IntLt(i, n), s, i, n) @20
StrEndK(false, s, i, n) => i @20
StrEndK(true, s, i, n) => StrEndC(Ch(s, i), s, i, n) @20
StrEndC(92, s, i, n) => StrEndE(IntLt(IntAdd(i, 1), n), s, i, n) @20
StrEndC(34, s, i, n) => IntAdd(i, 1) @20
StrEndC(c, s, i, n) => StrEnd(s, IntAdd(i, 1), n) @owise
StrEndE(true, s, i, n) => StrEnd(s, IntAdd(i, 2), n) @20
StrEndE(false, s, i, n) => StrEnd(s, IntAdd(i, 1), n) @20
LitAt(s, i, n, LNil()) => 0 @20
LitAt(s, i, n, LCons(VStr(l), r)) => LitAtK(PrefAt(s, i, n, l), s, i, n, l, r) @20
LitAtK(true, s, i, n, l, r) => StrLen(l) @20
LitAtK(false, s, i, n, l, r) => LitAt(s, i, n, r) @20
PrefAt(s, i, n, l) => PrefAtK(IntLe(IntAdd(i, StrLen(l)), n), s, i, l) @20
PrefAtK(true, s, i, l) => StrEq(SafeSub(s, i, IntAdd(i, StrLen(l))), l) @20
PrefAtK(false, s, i, l) => false @20
GLexLits(tag, c) => LNil() @owise
GLex(s, lits) => LRev(GLexL(s, 0, StrLen(s), lits, LNil()), LNil()) @20
GLexL(s, i, n, lits, acc) => GLexA(IntGe(i, n), s, i, n, lits, acc) @20
GLexA(true, s, i, n, lits, acc) => acc @20
GLexA(false, s, i, n, lits, acc) => GLexWs(IsWs(Ch(s, i)), Ch(s, i), s, i, n, lits, acc) @20
GLexWs(true, c, s, i, n, lits, acc) => GLexL(s, IntAdd(i, 1), n, lits, acc) @20
GLexWs(false, c, s, i, n, lits, acc) => GLexSl(c, ChOr(s, IntAdd(i, 1), n), s, i, n, lits, acc) @20
GLexSl(47, 47, s, i, n, lits, acc) => GLexL(s, LineEnd(s, IntAdd(i, 2), n), n, lits, acc) @20
GLexSl(47, 42, s, i, n, lits, acc) => GLexL(s, BlockEnd(s, IntAdd(i, 2), n), n, lits, acc) @20
GLexSl(34, d, s, i, n, lits, acc) => GLexPush(s, i, StrEnd(s, IntAdd(i, 1), n), n, lits, acc) @20
GLexSl(48, 120, s, i, n, lits, acc) => GLexPush(s, i, SpanCls(2, s, IntAdd(i, 2), n), n, lits, acc) @20
GLexSl(48, 88, s, i, n, lits, acc) => GLexPush(s, i, SpanCls(2, s, IntAdd(i, 2), n), n, lits, acc) @20
GLexSl(c, d, s, i, n, lits, acc) => GLexD(IsDig(c), c, s, i, n, lits, acc) @owise
GLexD(true, c, s, i, n, lits, acc) => GLexPush(s, i, SpanCls(0, s, i, n), n, lits, acc) @20
GLexD(false, c, s, i, n, lits, acc) => GLexI(IsIdS(c), c, s, i, n, lits, acc) @20
GLexI(true, c, s, i, n, lits, acc) => GLexPush(s, i, IntMax(SpanCls(1, s, i, n), IntAdd(i, LitAt(s, i, n, GLexLits(lits, c)))), n, lits, acc) @20
GLexI(false, c, s, i, n, lits, acc) => GLexLit(LitAt(s, i, n, GLexLits(lits, c)), c, s, i, n, lits, acc) @20
GLexLit(m, c, s, i, n, lits, acc) => GLexLitK(IntGt(m, 0), m, c, s, i, n, lits, acc) @20
GLexLitK(true, m, c, s, i, n, lits, acc) => GLexPush(s, i, IntAdd(i, m), n, lits, acc) @20
GLexLitK(false, m, c, s, i, n, lits, acc) => GLexPush(s, i, IntMin(IntAdd(i, U8Len(c)), n), n, lits, acc) @20
GLexPush(s, i, j, n, lits, acc) => GLexL(s, j, n, lits, LCons(VStr(SafeSub(s, i, j)), acc)) @20
TkCm(t) => TkCmK(StrPre(t, "//"), t) @20
TkCmK(true, t) => VSome(VStr(t)) @20
TkCmK(false, t) => VNone() @20
TkSl(t) => TkSlK(BoolAnd(IntGe(StrLen(t), 2), BoolAnd(StrPre(t, "\""), StrSuf(t, "\""))), t) @20
TkSlK(true, t) => VSome(VStr(t)) @20
TkSlK(false, t) => VNone() @20
TkHex(t, w, up, asstr) => TkHexA(BoolOr(StrPre(t, "0x"), BoolAnd(up, StrPre(t, "0X"))), t, w, asstr) @20
TkHexA(false, t, w, asstr) => VNone() @20
TkHexA(true, t, w, asstr) => TkHexB(BoolAnd(IntGt(StrLen(t), 2), AllCls(2, SafeSub(t, 2, StrLen(t)))), t, w, asstr) @20
TkHexB(false, t, w, asstr) => VNone() @20
TkHexB(true, t, w, asstr) => TkHexS(asstr, t, w) @20
TkHexS(true, t, w) => VSome(VStr(t)) @20
TkHexS(false, t, w) => TkHexC(StrReplaceAll(SafeSub(t, 2, StrLen(t)), "_", ""), w) @20
TkHexC(c, w) => TkHexD(IntGt(StrLen(c), 0), c, w) @20
TkHexD(true, c, w) => TkInt(StrToBase(c, 16), w) @20
TkHexD(false, c, w) => VNone() @20
TkNum(t, w) => TkNumK(BoolAnd(IntGt(StrLen(t), 0), BoolAnd(IsDig(ChOr(t, 0, StrLen(t))), AllCls(0, t))), t, w) @20
TkNumK(false, t, w) => VNone() @20
TkNumK(true, t, w) => TkInt(StrToBase(StrReplaceAll(t, "_", ""), 10), w) @20
TkIntR(true, n, 5) => VSome(VU256(n)) @10
TkIntR(true, n, w) => VSome(VInt(w, n)) @20
TkIntR(false, n, w) => VNone() @20
TkId(t, lits) => TkIdK(BoolAnd(IntGt(StrLen(t), 0), BoolAnd(IsIdS(ChOr(t, 0, StrLen(t))), BoolAnd(AllCls(1, t), BoolNot(StrIn(t, lits))))), t) @20
TkIdK(true, t) => VSome(VStr(t)) @20
TkIdK(false, t) => VNone() @20
TkIntStr(t, w) => TkIntStrNeg(StrPre(t, "-"), t, w) @20
TkIntStrNeg(true, t, w) => TkIntStrHex(BoolOr(StrPre(SafeSub(t, 1, StrLen(t)), "0x"), StrPre(SafeSub(t, 1, StrLen(t)), "0X")), SafeSub(t, 1, StrLen(t)), w, true) @20
TkIntStrNeg(false, t, w) => TkIntStrPos(StrPre(t, "+"), t, w) @20
TkIntStrPos(true, t, w) => TkIntStrHex(BoolOr(StrPre(SafeSub(t, 1, StrLen(t)), "0x"), StrPre(SafeSub(t, 1, StrLen(t)), "0X")), SafeSub(t, 1, StrLen(t)), w, false) @20
TkIntStrPos(false, t, w) => TkIntStrHex(BoolOr(StrPre(t, "0x"), StrPre(t, "0X")), t, w, false) @20
TkIntStrHex(true, t, w, neg) => TkIntStrC(StrReplaceAll(SafeSub(t, 2, StrLen(t)), "_", ""), 16, w, neg) @20
TkIntStrHex(false, t, w, neg) => TkIntStrC(StrReplaceAll(t, "_", ""), 10, w, neg) @20
TkIntStrC(c, base, w, neg) => TkIntStrD(BoolAnd(IntGt(StrLen(c), 0), AllCls(IntCls(base), c)), c, base, w, neg) @20
TkIntStrD(true, c, base, w, neg) => TkIntNeg(neg, StrToBase(c, base), w) @20
TkIntStrD(false, c, base, w, neg) => VNone() @20
TkIntNeg(true, n, w) => TkInt(IntSub(0, n), w) @20
TkIntNeg(false, n, w) => TkInt(n, w) @20
TkBool("true") => VSome(VBool(true)) @10
TkBool("false") => VSome(VBool(false)) @10
TkBool(t) => VNone() @owise
TkDfaVal(false, t, w, kind) => VNone() @20
TkDfaVal(true, t, w, 1) => TkIntStr(t, w) @10
TkDfaVal(true, t, w, 2) => TkBool(t) @10
TkDfaVal(true, t, w, kind) => VSome(VStr(t)) @owise
OptOr(VSome(v), y) => VSome(v) @20
OptOr(VNone(), y) => y @20
LRAcc(LCons(x, r)) => VSome(x) @20
LRAcc(LNil()) => VNone() @20
"#,
    );
    let _ = writeln!(s, "TkInt(n, 0) => TkIntR(BoolAnd(IntGe(n, 0), IntLe(n, 255)), n, 0) @10");
    let _ = writeln!(s, "TkInt(n, 1) => TkIntR(BoolAnd(IntGe(n, 0), IntLe(n, 65535)), n, 1) @10");
    let _ = writeln!(s, "TkInt(n, 2) => TkIntR(BoolAnd(IntGe(n, 0), IntLe(n, 4294967295)), n, 2) @10");
    let _ = writeln!(s, "TkInt(n, 3) => TkIntR(BoolAnd(IntGe(n, 0), IntLe(n, 18446744073709551615)), n, 3) @10");
    let _ = writeln!(s, "TkInt(n, 4) => TkIntR(BoolAnd(IntGe(n, -9223372036854775808), IntLe(n, 9223372036854775807)), n, 4) @10");
    let _ = writeln!(s, "TkInt(n, 5) => TkIntR(BoolAnd(IntGe(n, 0), IntLe(n, {MAX256})), n, 5) @10");
    let _ = writeln!(s, "TkInt(n, 6) => TkIntR(true, n, 6) @10");
    let _ = writeln!(s, "TkInt(n, w) => TkIntR(false, n, w) @20");
    s
}

fn width_code(ty: &TypeExpr) -> u8 {
    match IntWidth::from_type(ty) {
        IntWidth::U8 => 0,
        IntWidth::U16 => 1,
        IntWidth::U32 => 2,
        IntWidth::U64 => 3,
        IntWidth::I64 => 4,
        IntWidth::U256 => 5,
        IntWidth::Int => 6,
    }
}

const fn tok_decoder_kind_code(ty: &TypeExpr) -> u8 {
    use kayo_lang_core::lang::grammar_lr::{TokenDecoder, token_decoder_for_type};
    match token_decoder_for_type(ty) {
        TokenDecoder::Str => 0,
        TokenDecoder::Int(_) => 1,
        TokenDecoder::Bool => 2,
    }
}

fn str_chain(items: &[String]) -> String {
    let mut out = "LNil()".to_owned();
    for it in items.iter().rev() {
        out = format!("LCons(VStr({}), {out})", lit_str(it));
    }
    out
}

fn chain(items: &[String]) -> String {
    let mut out = "LNil()".to_owned();
    for it in items.iter().rev() {
        out = format!("LCons({it}, {out})");
    }
    out
}

fn ctor(e: &str, v: &str, args: &[String]) -> String {
    format!("VCtor({}, {}, {})", lit_str(e), lit_str(v), chain(args))
}

/// Literal punctuation/operator strings of `lex_grammar_source`, longest first.
fn sym_lits(g: &CoreGrammar) -> Vec<String> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for nt in &g.nonterms {
        for r in &nt.rules {
            for it in &r.items {
                match it {
                    GrammarItem::Lit(lit) => {
                        if !lit.is_empty()
                            && !lit.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                            && seen.insert(lit.clone())
                        {
                            out.push(lit.clone());
                        }
                    }
                    GrammarItem::TypedNonTerm {
                        repeat:
                            GrammarRepeat::Sep0(sep)
                            | GrammarRepeat::Sep1(sep)
                            | GrammarRepeat::Sep0Trailing(sep)
                            | GrammarRepeat::Sep1Trailing(sep),
                        ..
                    } if !sep.is_empty() && seen.insert(sep.clone()) => {
                        out.push(sep.clone());
                    }
                    _ => {}
                }
            }
        }
    }
    out.sort_by(|a, b| b.len().cmp(&a.len()).then_with(|| a.cmp(b)));
    out
}

// Literal classification uses `kayo_lang_core::lang::cst::GrammarLiteralClasses` as the SSOT.

impl Lowerer<'_> {
    /// Lower a grammar entry-point call when `callee` names one.
    pub fn grammar_call(&mut self, callee: &str, items: &[String], _cx: &Cx) -> Option<String> {
        for suffix in ["_parse_str", "_lex", "_parse", "_highlight"] {
            if let Some(gname) = callee.strip_suffix(suffix)
                && let Some(g) = self.core.grammars.iter().find(|gr| gr.name == gname)
            {
                let g = g.clone();
                let entry = self.grammar_entry(&g, suffix);
                return Some(format!("{entry}({})", wl(items)));
            }
        }
        None
    }

    fn gsym(&mut self, name: &str, params: &[KSort]) -> bool {
        if self.u.has(name) {
            return false;
        }
        self.sym(name, params);
        true
    }

    fn grammar_entry(&mut self, g: &CoreGrammar, suffix: &str) -> String {
        let ge = esc(&g.name);
        let name = format!("G'{ge}'{}", esc(suffix));
        if !self.gsym(&name, &[KSort::Val]) {
            return name;
        }
        self.eq(&format!("{name}(Abr(x)) => Abr(x) @10"));
        // Index longest-first punctuation candidates by their leading byte.
        // A single ASCII byte is already the lexer's fallback.
        let lits = format!("VStr({})", lit_str(&name));
        if matches!(suffix, "_lex" | "_parse_str") {
            let mut buckets: BTreeMap<i32, Vec<String>> = BTreeMap::new();
            for literal in sym_lits(g) {
                if literal.len() > 1 {
                    let first = i32::from(literal.as_bytes()[0]);
                    buckets.entry(first).or_default().push(literal);
                }
            }
            for (first, candidates) in buckets {
                self.eq(&format!(
                    "GLexLits({lits}, {first}) => {} @20",
                    str_chain(&candidates)
                ));
            }
        }
        match suffix {
            "_lex" => {
                self.eq(&format!(
                    "{name}(LCons(VStr(s), LNil())) => VList(GLex(s, {lits})) @20"
                ));
                self.eq(&format!(
                    "{name}(a) => {} @owise",
                    rf("grammar-lex-non-str")
                ));
            }
            "_parse_str" => {
                let p = self.grammar_parser(g);
                self.eq(&format!(
                    "{name}(LCons(VStr(s), LNil())) => {p}(GLex(s, {lits})) @20"
                ));
                self.eq(&format!(
                    "{name}(a) => {} @owise",
                    rf("grammar-parse-non-str")
                ));
            }
            "_parse" => {
                let p = self.grammar_parser(g);
                let k = format!("{name}K");
                self.sym(&k, &[KSort::Bool, KSort::Val]);
                self.eq(&format!(
                    "{name}(LCons(VList(c), LNil())) => {k}(AllStr(c), c) @20"
                ));
                self.eq(&format!(
                    "{name}(a) => {} @owise",
                    rf("grammar-parse-non-list")
                ));
                self.eq(&format!("{k}(true, c) => {p}(c) @20"));
                self.eq(&format!("{k}(false, c) => VNone() @20"));
            }
            _ => {
                let hl = self.grammar_highlighter(g);
                self.eq(&format!(
                    "{name}(LCons(VList(c), LNil())) => VList({hl}(c)) @20"
                ));
                self.eq(&format!(
                    "{name}(a) => {} @owise",
                    rf("grammar-highlight-non-list")
                ));
            }
        }
        name
    }

    /// Parser over a raw chain of `VStr` tokens, returning `VSome(ast)` or `VNone()`.
    fn grammar_parser(&mut self, g: &CoreGrammar) -> String {
        let lr = self.lr_parser(g);
        let name = format!("GP'{}", esc(&g.name));
        if self.gsym(&name, &[KSort::Val]) {
            self.eq(&format!(
                "{name}(c) => {lr}(LCons(VInt(6, 0), LNil()), LNil(), c) @20"
            ));
        }
        name
    }

    fn emit_token_dfa(&mut self, g: &CoreGrammar, idx: usize, spec: &CoreTokenSpec) -> String {
        let ge = esc(&g.name);
        let entry = format!("TDfa'{ge}'{idx}");
        if self.u.has(&entry) {
            return entry;
        }
        let dfa = g
            .token_dfas
            .get(&spec.name)
            .cloned()
            .or_else(|| kayo_lang_core::lang::grammar_lr::compile_token_dfa(&spec.pattern).ok());
        self.sym_ret(&entry, &[KSort::Str], KSort::Bool);
        let Some(dfa) = dfa else {
            self.eq(&format!("{entry}(s) => StrEq(s, {}) @20", lit_str(&spec.pattern)));
            return entry;
        };
        let loop_sym = format!("{entry}'L");
        let done_sym = format!("{entry}'D");
        let acc_sym = format!("{entry}'A");
        let step_sym = format!("{entry}'S");
        let next_sym = format!("{entry}'N");
        self.sym_ret(&loop_sym, &[KSort::Str, KSort::Int, KSort::Int, KSort::Int], KSort::Bool);
        self.sym_ret(&done_sym, &[KSort::Bool, KSort::Str, KSort::Int, KSort::Int, KSort::Int], KSort::Bool);
        self.sym_ret(&acc_sym, &[KSort::Int], KSort::Bool);
        self.sym_ret(&step_sym, &[KSort::Int, KSort::Int], KSort::Int);
        self.sym_ret(&next_sym, &[KSort::Int, KSort::Str, KSort::Int, KSort::Int], KSort::Bool);

        self.eq(&format!("{entry}(s) => {loop_sym}(s, 0, StrLen(s), {}) @20", dfa.start));
        self.eq(&format!("{loop_sym}(s, i, n, st) => {done_sym}(IntGe(i, n), s, i, n, st) @20"));
        self.eq(&format!("{done_sym}(true, s, i, n, st) => {acc_sym}(st) @20"));
        self.eq(&format!("{done_sym}(false, s, i, n, st) => {next_sym}({step_sym}(st, Ch(s, i)), s, IntAdd(i, 1), n) @20"));
        self.eq(&format!("{next_sym}(-1, s, i, n) => false @20"));
        self.eq(&format!("{next_sym}(st, s, i, n) => {loop_sym}(s, i, n, st) @owise"));

        for (sid, st) in dfa.states.iter().enumerate() {
            if st.accept {
                self.eq(&format!("{acc_sym}({sid}) => true @20"));
            }
            for &(lo, hi, next) in &st.transitions {
                if lo == hi {
                    self.eq(&format!("{step_sym}({sid}, {lo}) => {next} @20"));
                } else {
                    self.eq(&format!(
                        "{step_sym}({sid}, c) => {next} @20 if BoolAnd(IntGe(c, {lo}), IntLe(c, {hi}))"
                    ));
                }
            }
        }
        self.eq(&format!("{acc_sym}(st) => false @owise"));
        self.eq(&format!("{step_sym}(st, c) => -1 @owise"));
        entry
    }

    fn token_match_dfa(&mut self, g: &CoreGrammar, idx: usize, spec: &CoreTokenSpec, var: &str) -> String {
        let dfa_fn = self.emit_token_dfa(g, idx, spec);
        format!(
            "TkDfaVal({dfa_fn}({var}), {var}, {}, {})",
            width_code(&spec.ty),
            tok_decoder_kind_code(&spec.ty)
        )
    }

    fn grammar_highlighter(&mut self, g: &CoreGrammar) -> String {
        let ge = esc(&g.name);
        let list = format!("GH'{ge}");
        if !self.gsym(&list, &[KSort::Val]) {
            return list;
        }
        let tok = format!("GHT'{ge}");
        self.sym_ret(&tok, &[KSort::Str], KSort::Str);
        self.eq(&format!("{list}(LNil()) => LNil() @20"));
        self.eq(&format!(
            "{list}(LCons(VStr(s), r)) => LCons(VTuple(VStr(s), VStr({tok}(s))), {list}(r)) @20"
        ));
        self.eq(&format!("{list}(LCons(x, r)) => {list}(r) @owise"));
        let classes = kayo_lang_core::lang::cst::GrammarLiteralClasses::from_grammar(g);
        for l in &classes.punctuation {
            self.eq(&format!("{tok}({}) => \"punctuation\" @20", lit_str(l)));
        }
        for l in &classes.keywords {
            self.eq(&format!("{tok}({}) => \"keyword\" @20", lit_str(l)));
        }
        for l in &classes.operators {
            self.eq(&format!("{tok}({}) => \"operator\" @20", lit_str(l)));
        }
        let specs: Vec<(usize, &CoreTokenSpec)> = g
            .tokens
            .iter()
            .enumerate()
            .filter(|(_, t)| !t.is_skip)
            .collect();
        let step = |i: usize| format!("GHS'{ge}'{i}");
        for i in 0..=specs.len() {
            self.sym_ret(&step(i), &[KSort::Str], KSort::Str);
        }
        self.eq(&format!("{tok}(s) => {}(s) @owise", step(0)));
        for (i, &(tok_idx, spec)) in specs.iter().enumerate() {
            let si = step(i);
            let k = format!("{si}K");
            let dfa_fn = self.emit_token_dfa(g, tok_idx, spec);
            let scope = if spec.scope.is_empty() {
                "token"
            } else {
                spec.scope.as_str()
            };
            self.sym_ret(&k, &[KSort::Bool, KSort::Str], KSort::Str);
            self.eq(&format!("{si}(s) => {k}({dfa_fn}(s), s) @20"));
            self.eq(&format!("{k}(true, s) => {} @20", lit_str(scope)));
            self.eq(&format!("{k}(false, s) => {}(s) @20", step(i + 1)));
        }
        self.eq(&format!("{}(s) => \"unknown\" @20", step(specs.len())));
        list
    }

    fn lr_split_tokens(
        &mut self,
        g: &CoreGrammar,
        table: &kayo_lang_core::lang::grammar_lr::LrTable,
        look: &str,
        lr: &str,
    ) {
        // Once classification of a whole compound token fails, retry its
        // longest accepted punctuation prefix, keeping the suffix as lookahead.
        let literals = sym_lits(g);
        let suffixes = literals
            .iter()
            .flat_map(|s| s.char_indices().map(|(i, _)| &s[i..]))
            .collect::<BTreeSet<_>>();
        for token in suffixes {
            let prefixes: Vec<_> = token
                .char_indices()
                .rev()
                .filter(|(i, _)| *i > 0)
                .filter_map(|(i, _)| {
                    let (head, tail) = token.split_at(i);
                    Some((table.cfg.lit_to_term.get(head)?, head, tail))
                })
                .collect();
            if prefixes.is_empty() {
                continue;
            }
            for (state, acts) in table.actions.iter().enumerate() {
                if let Some((_, head, tail)) =
                    prefixes.iter().find(|(tid, ..)| acts.contains_key(*tid))
                {
                    let state_s = state.to_string();
                    let lhs = Term::App(
                        look.to_owned(),
                        vec![
                            Term::App("VNone".to_owned(), vec![]),
                            Term::App(
                                "LCons".to_owned(),
                                vec![
                                    Term::App(
                                        "VInt".to_owned(),
                                        vec![Term::Var("w".to_owned()), Term::Int(state_s.clone())],
                                    ),
                                    Term::Var("st".to_owned()),
                                ],
                            ),
                            Term::Var("vs".to_owned()),
                            Term::App(
                                "LCons".to_owned(),
                                vec![
                                    Term::App("VStr".to_owned(), vec![Term::RawStr(token.to_owned())]),
                                    Term::Var("ts".to_owned()),
                                ],
                            ),
                        ],
                    );
                    let rhs = Term::App(
                        lr.to_owned(),
                        vec![
                            Term::App(
                                "LCons".to_owned(),
                                vec![
                                    Term::App(
                                        "VInt".to_owned(),
                                        vec![Term::Var("w".to_owned()), Term::Int(state_s)],
                                    ),
                                    Term::Var("st".to_owned()),
                                ],
                            ),
                            Term::Var("vs".to_owned()),
                            Term::App(
                                "LCons".to_owned(),
                                vec![
                                    Term::App("VStr".to_owned(), vec![Term::RawStr((*head).to_owned())]),
                                    Term::App(
                                        "LCons".to_owned(),
                                        vec![
                                            Term::App(
                                                "VStr".to_owned(),
                                                vec![Term::RawStr((*tail).to_owned())],
                                            ),
                                            Term::Var("ts".to_owned()),
                                        ],
                                    ),
                                ],
                            ),
                        ],
                    );
                    self.eq_t(lhs, rhs, None, EqnAttr::Priority(20));
                }
            }
        }
    }

    /// Ground KORE evaluation searches equations linearly within a symbol.
    /// Split large LR tables into smaller symbols indexed by state residue.
    /// Each bucket still tests the complete state and token, so collisions
    /// do not change classification or action selection.
    fn lr_buckets(&mut self, name: &str, sorts: &[KSort], args: &str, count: usize) -> Vec<String> {
        self.sym(name, sorts);
        if count == 1 {
            return vec![name.to_owned()];
        }
        let index = format!("{name}'Index");
        let mut sig = vec![KSort::Int];
        sig.extend_from_slice(sorts);
        self.sym(&index, &sig);
        self.eq(&format!(
            "{name}({args}) => {index}(IntEMod(s, {count}), {args}) @20"
        ));
        (0..count)
            .map(|i| {
                let bucket = format!("{name}'{i}");
                self.sym(&bucket, sorts);
                self.eq(&format!("{index}({i}, {args}) => {bucket}({args}) @20"));
                bucket
            })
            .collect()
    }

    fn lr_classes(
        &mut self,
        g: &CoreGrammar,
        table: &kayo_lang_core::lang::grammar_lr::LrTable,
        ge: &str,
        disp: &str,
        classes: &[String],
    ) {
        let specs: Vec<(usize, &CoreTokenSpec)> = g
            .tokens
            .iter()
            .enumerate()
            .filter(|(_, t)| !t.is_skip)
            .collect();
        let mut chains: BTreeMap<Vec<(usize, usize)>, String> = BTreeMap::new();
        for (state, acts) in table.actions.iter().enumerate() {
            let cls = &classes[state % classes.len()];
            for (lit, &tid) in &table.cfg.lit_to_term {
                if acts.contains_key(&tid) {
                    let lhs = Term::App(
                        cls.clone(),
                        vec![Term::Int(state.to_string()), Term::RawStr(lit.clone())],
                    );
                    let rhs = Term::App(
                        "VTuple".to_owned(),
                        vec![
                            Term::App(
                                "VInt".to_owned(),
                                vec![Term::Int("6".to_owned()), Term::Int(tid.to_string())],
                            ),
                            Term::App("VStr".to_owned(), vec![Term::RawStr(lit.clone())]),
                        ],
                    );
                    self.eq_t(lhs, rhs, None, EqnAttr::Priority(20));
                }
            }
            let active: Vec<(usize, usize)> = specs
                .iter()
                .enumerate()
                .filter_map(|(si, (_, spec))| {
                    let tid = *table.cfg.tok_to_term.get(&spec.name)?;
                    acts.contains_key(&tid).then_some((si, tid))
                })
                .collect();
            let next_id = chains.len();
            let chain_name = chains
                .entry(active.clone())
                .or_insert_with(|| format!("LRT'{ge}'{next_id}"))
                .clone();
            if !self.u.has(&chain_name) {
                let step = |i: usize| format!("{chain_name}'{i}");
                self.sym(&chain_name, &[KSort::Str]);
                for i in 0..=active.len() {
                    self.sym(&step(i), &[KSort::Str]);
                }
                self.eq(&format!("{chain_name}(t) => {}(t) @20", step(0)));
                for (i, (si, tid)) in active.iter().enumerate() {
                    let st = step(i);
                    let k = format!("{st}K");
                    let (tok_idx, spec) = specs[*si];
                    let m = self.token_match_dfa(g, tok_idx, spec, "t");
                    self.sym(&k, &[KSort::Val, KSort::Str]);
                    self.eq(&format!("{st}(t) => {k}({m}, t) @20"));
                    self.eq(&format!(
                        "{k}(VSome(v), t) => VTuple(VInt(6, {tid}), v) @20"
                    ));
                    self.eq(&format!("{k}(VNone(), t) => {}(t) @20", step(i + 1)));
                }
                self.eq(&format!("{}(t) => VNone() @20", step(active.len())));
            }
            self.eq(&format!("{disp}({state}, t) => {chain_name}(t) @20"));
        }
        for cls in classes {
            self.eq(&format!("{cls}(s, t) => {disp}(s, t) @owise"));
        }
        self.eq(&format!("{disp}(s, t) => VNone() @owise"));
    }

    /// Table-driven `parse_tokens_lr` over `cached_lalr1_table`.
    #[expect(
        clippy::too_many_lines,
        clippy::large_stack_frames,
        reason = "one equation family per LR table component"
    )]
    fn lr_parser(&mut self, g: &CoreGrammar) -> String {
        let ge = esc(&g.name);
        let lr = format!("LR'{ge}");
        if !self.gsym(&lr, &[KSort::Val, KSort::Val, KSort::Val]) {
            return lr;
        }
        let table = cached_lalr1_table(g);
        let cls = format!("LRC'{ge}");
        let disp = format!("LRCD'{ge}");
        let look = format!("LRL'{ge}");
        let act = format!("LRA'{ge}");
        let goto = format!("LRG'{ge}");
        let push = format!("LRP'{ge}");
        let entries: usize = table.actions.iter().map(BTreeMap::len).sum();
        let count = if entries < 256 {
            1
        } else {
            entries.isqrt().min(64)
        };
        let classes = self.lr_buckets(&cls, &[KSort::Int, KSort::Str], "s, t", count);
        self.sym(&disp, &[KSort::Int, KSort::Str]);
        self.sym(&look, &[KSort::Val, KSort::Val, KSort::Val, KSort::Val]);
        let actions = self.lr_buckets(
            &act,
            &[
                KSort::Int,
                KSort::Int,
                KSort::Val,
                KSort::Val,
                KSort::Val,
                KSort::Val,
            ],
            "s, tid, v, st, vs, ts",
            count,
        );
        self.sym(&goto, &[KSort::Int, KSort::Int]);
        self.sym(&push, &[KSort::Val, KSort::Val, KSort::Val, KSort::Val]);
        for p in 0..table.cfg.prods.len() {
            self.sym(
                &format!("LRR'{ge}'{p}"),
                &[KSort::Val, KSort::Val, KSort::Val],
            );
        }
        self.eq(&format!(
            "{lr}(LCons(VInt(w, s), st), vs, LNil()) => {act}(s, 0, VUnit(), LCons(VInt(w, s), st), vs, LNil()) @20"
        ));
        self.eq(&format!(
            "{lr}(LCons(VInt(w, s), st), vs, LCons(VStr(t), ts)) => {look}({cls}(s, t), LCons(VInt(w, s), st), vs, LCons(VStr(t), ts)) @20"
        ));
        self.eq(&format!("{lr}(st, vs, ts) => VNone() @owise"));
        self.eq(&format!(
            "{look}(VTuple(VInt(w, tid), v), LCons(VInt(w2, s), st), vs, ts) => {act}(s, tid, v, LCons(VInt(w2, s), st), vs, ts) @20"
        ));
        self.lr_split_tokens(g, &table, &look, &lr);
        self.eq(&format!("{look}(x, st, vs, ts) => VNone() @owise"));

        self.lr_classes(g, &table, &ge, &disp, &classes);

        for (state, acts) in table.actions.iter().enumerate() {
            let act = &actions[state % count];
            let state_s = state.to_string();
            for (&tid, a) in acts {
                let tid_s = tid.to_string();
                let (lhs, rhs) = match a {
                    LrAction::Shift(ns) => (
                        Term::App(
                            act.clone(),
                            vec![
                                Term::Int(state_s.clone()),
                                Term::Int(tid_s),
                                Term::Var("v".to_owned()),
                                Term::Var("st".to_owned()),
                                Term::Var("vs".to_owned()),
                                Term::App(
                                    "LCons".to_owned(),
                                    vec![Term::Var("x".to_owned()), Term::Var("ts".to_owned())],
                                ),
                            ],
                        ),
                        Term::App(
                            lr.clone(),
                            vec![
                                Term::App(
                                    "LCons".to_owned(),
                                    vec![
                                        Term::App(
                                            "VInt".to_owned(),
                                            vec![
                                                Term::Int("6".to_owned()),
                                                Term::Int(ns.to_string()),
                                            ],
                                        ),
                                        Term::Var("st".to_owned()),
                                    ],
                                ),
                                Term::App(
                                    "LCons".to_owned(),
                                    vec![Term::Var("v".to_owned()), Term::Var("vs".to_owned())],
                                ),
                                Term::Var("ts".to_owned()),
                            ],
                        ),
                    ),
                    LrAction::Reduce(p) => (
                        Term::App(
                            act.clone(),
                            vec![
                                Term::Int(state_s.clone()),
                                Term::Int(tid_s),
                                Term::Var("v".to_owned()),
                                Term::Var("st".to_owned()),
                                Term::Var("vs".to_owned()),
                                Term::Var("ts".to_owned()),
                            ],
                        ),
                        Term::App(
                            format!("LRR'{ge}'{p}"),
                            vec![
                                Term::Var("st".to_owned()),
                                Term::Var("vs".to_owned()),
                                Term::Var("ts".to_owned()),
                            ],
                        ),
                    ),
                    LrAction::Accept => (
                        Term::App(
                            act.clone(),
                            vec![
                                Term::Int(state_s.clone()),
                                Term::Int(tid_s),
                                Term::Var("v".to_owned()),
                                Term::Var("st".to_owned()),
                                Term::Var("vs".to_owned()),
                                Term::Var("ts".to_owned()),
                            ],
                        ),
                        Term::App("LRAcc".to_owned(), vec![Term::Var("vs".to_owned())]),
                    ),
                    LrAction::NonAssocError => (
                        Term::App(
                            act.clone(),
                            vec![
                                Term::Int(state_s.clone()),
                                Term::Int(tid_s),
                                Term::Var("v".to_owned()),
                                Term::Var("st".to_owned()),
                                Term::Var("vs".to_owned()),
                                Term::Var("ts".to_owned()),
                            ],
                        ),
                        Term::App("VNone".to_owned(), vec![]),
                    ),
                };
                self.eq_t(lhs, rhs, None, EqnAttr::Priority(20));
            }
        }
        for act in actions {
            self.eq(&format!("{act}(s, tid, v, st, vs, ts) => VNone() @owise"));
        }

        for (state, gs) in table.gotos.iter().enumerate() {
            let state_s = state.to_string();
            for (&nt, &ns) in gs {
                let lhs = Term::App(
                    goto.clone(),
                    vec![Term::Int(state_s.clone()), Term::Int(nt.to_string())],
                );
                let rhs = Term::App(
                    "VSome".to_owned(),
                    vec![Term::App(
                        "VInt".to_owned(),
                        vec![Term::Int("6".to_owned()), Term::Int(ns.to_string())],
                    )],
                );
                self.eq_t(lhs, rhs, None, EqnAttr::Priority(20));
            }
        }
        self.eq(&format!("{goto}(s, nt) => VNone() @owise"));
        self.eq(&format!(
            "{push}(VSome(x), st, vs, ts) => {lr}(LCons(x, st), vs, ts) @20"
        ));
        self.eq(&format!("{push}(VNone(), st, vs, ts) => VNone() @20"));

        for (p, prod) in table.cfg.prods.iter().enumerate() {
            let name = format!("LRR'{ge}'{p}");
            let n = prod.rhs.len();
            let kids: Vec<String> = (1..=n).map(|i| format!("v{i}")).collect();
            let mut kid_pats = kids.clone();
            let reduced = match &prod.action {
                CfgAction::ListPush if n >= 2 => {
                    "VList(xs)".clone_into(&mut kid_pats[0]);
                    Some("VList(LPush(xs, v2))".to_owned())
                }
                CfgAction::ListSepPush if n >= 3 => {
                    "VList(xs)".clone_into(&mut kid_pats[0]);
                    Some("VList(LPush(xs, v3))".to_owned())
                }
                CfgAction::Accept | CfgAction::ListPush | CfgAction::ListSepPush => None,
                CfgAction::OptNone => Some("VNone()".to_owned()),
                CfgAction::OptSome => kids.first().map(|k| format!("VSome({k})")),
                CfgAction::ListEmpty => Some("VList(LNil())".to_owned()),
                CfgAction::ListSingle => kids.first().map(|k| format!("VList(LCons({k}, LNil()))")),
                CfgAction::PassThrough => kids.first().cloned(),
                CfgAction::UserRule { rhs, arg_slots } => match rhs {
                    GrammarRhs::BracketVar(_) => {
                        arg_slots.first().and_then(|&s| kids.get(s).cloned())
                    }
                    GrammarRhs::UnitCtor { enum_name, variant } => {
                        Some(ctor(enum_name, variant, &[]))
                    }
                    GrammarRhs::Ctor {
                        enum_name, variant, ..
                    } => {
                        let args: Vec<String> = arg_slots
                            .iter()
                            .filter_map(|&s| kids.get(s).cloned())
                            .collect();
                        Some(ctor(enum_name, variant, &args))
                    }
                },
            };
            let mut st_pat = "LCons(VInt(wt, top), st)".to_owned();
            let mut vs_pat = "vs".to_owned();
            for (i, kp) in kid_pats.iter().enumerate() {
                st_pat = format!("LCons(s{i}, {st_pat})");
                vs_pat = format!("LCons({kp}, {vs_pat})");
            }
            if matches!(prod.action, CfgAction::Accept) {
                let out = kids
                    .first()
                    .map_or_else(|| "VNone()".to_owned(), |k| format!("VSome({k})"));
                self.eq(&format!("{name}({st_pat}, {vs_pat}, ts) => {out} @20"));
            } else if let Some(red) = reduced {
                self.eq(&format!(
                    "{name}({st_pat}, {vs_pat}, ts) => {push}({goto}(top, {}), LCons(VInt(wt, top), st), LCons({red}, vs), ts) @20",
                    prod.lhs
                ));
            }
            self.eq(&format!("{name}(a, b, ts) => VNone() @owise"));
        }
        lr
    }
}
