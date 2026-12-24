#![forbid(unsafe_code)]
#![expect(
    clippy::too_many_lines,
    clippy::large_stack_frames,
    reason = "the prelude is a static equation table generated section by section"
)]
//! Static KORE runtime mirroring `core_eval::Val` semantics, written in the checked [`super::kdsl`]
//! DSL.
//!
//! Integers carry their `IntWidth` tag (`U8=0 .. I64=4, U256=5, Int=6`) so arithmetic, coercion,
//! map ordering, and equality follow `core_eval` exactly. Abrupt control flow travels as
//! `Abr(Refused(code) | PropNone() | PropErr(v))` and is propagated by every strict helper before
//! any value equation applies. Guards only use hooked builtins over domain values, except the
//! equality guards that patterns need for re-bound variables.

use std::fmt::Write as _;

/// `2^256`.
pub const M256: &str =
    "115792089237316195423570985008687907853269984665640564039457584007913129639936";
/// `2^256 - 1`.
pub const MAX256: &str =
    "115792089237316195423570985008687907853269984665640564039457584007913129639935";
/// `2^64`.
pub const P64: &str = "18446744073709551616";
const P63: &str = "9223372036854775808";
/// `u64::MAX`.
pub const U64MAX: &str = "18446744073709551615";
const U32MAX: &str = "4294967295";

/// Width code of `IntWidth::Int`.
pub const W_INT: u8 = 6;

/// Wrap `x` (a DSL `SortInt` term) into the range of width `w`.
#[must_use]
pub fn mask(w: u8, x: &str) -> String {
    match w {
        0 => format!("IntEMod({x}, 256)"),
        1 => format!("IntEMod({x}, 65536)"),
        2 => format!("IntEMod({x}, 4294967296)"),
        3 => format!("IntEMod({x}, {P64})"),
        4 => format!("IntSub(IntEMod(IntAdd({x}, {P63}), {P64}), {P63})"),
        _ => x.to_owned(),
    }
}

/// Inclusive bounds of width `w`.
#[must_use]
pub const fn bounds(w: u8) -> Option<(&'static str, &'static str)> {
    match w {
        0 => Some(("0", "255")),
        1 => Some(("0", "65535")),
        2 => Some(("0", U32MAX)),
        3 => Some(("0", U64MAX)),
        4 => Some(("-9223372036854775808", "9223372036854775807")),
        5 => Some(("0", MAX256)),
        _ => None,
    }
}

/// `Abr(Refused("code"))`.
#[must_use]
pub fn rf(code: &str) -> String {
    format!("Abr(Refused(\"{code}\"))")
}

struct P(String);

impl P {
    fn l(&mut self, line: impl AsRef<str>) {
        self.0.push_str(line.as_ref());
        self.0.push('\n');
    }
}

const DECLS: &str = r"
sym IntAdd(I, I) : I hook:INT.add total
sym IntSub(I, I) : I hook:INT.sub total
sym IntMul(I, I) : I hook:INT.mul total
sym IntTDiv(I, I) : I hook:INT.tdiv
sym IntTMod(I, I) : I hook:INT.tmod
sym IntEDiv(I, I) : I hook:INT.ediv
sym IntEMod(I, I) : I hook:INT.emod
sym IntAnd(I, I) : I hook:INT.and total
sym IntOr(I, I) : I hook:INT.or total
sym IntXor(I, I) : I hook:INT.xor total
sym IntShl(I, I) : I hook:INT.shl
sym IntShr(I, I) : I hook:INT.shr
sym IntMin(I, I) : I hook:INT.min total
sym IntMax(I, I) : I hook:INT.max total
sym IntEq(I, I) : B hook:INT.eq total
sym IntNe(I, I) : B hook:INT.ne total
sym IntLt(I, I) : B hook:INT.lt total
sym IntLe(I, I) : B hook:INT.le total
sym IntGt(I, I) : B hook:INT.gt total
sym IntGe(I, I) : B hook:INT.ge total
sym BoolAnd(B, B) : B hook:BOOL.and total
sym BoolOr(B, B) : B hook:BOOL.or total
sym BoolNot(B) : B hook:BOOL.not total
sym BoolEq(B, B) : B hook:BOOL.eq total
sym StrConcat(T, T) : T hook:STRING.concat total
sym StrLen(T) : I hook:STRING.length total
sym StrLt(T, T) : B hook:STRING.lt total
sym StrEq(T, T) : B hook:STRING.eq total
sym StrNe(T, T) : B hook:STRING.ne total
sym StrSubstr(T, I, I) : T hook:STRING.substr
sym StrOrd(T) : I hook:STRING.ord
sym StrChr(I) : T hook:STRING.chr
sym StrFind(T, T, I) : I hook:STRING.find
sym StrReplaceAll(T, T, T) : T hook:STRING.replaceAll
sym StrToBase(T, I) : I hook:STRING.string2base
sym IntToStr(I) : T hook:STRING.int2string total
sym BaseToStr(I, I) : T hook:STRING.base2string
sym FwSgn(I, I) : I fn
sym FwU(I, I) : I fn
sym FwClz(I, I, I) : I fn
sym FwCtz(I, I, I) : I fn
sym FwPop(I) : I fn

sym VUnit() : V ctor
sym VBool(B) : V ctor
sym VInt(I, I) : V ctor
sym VU256(I) : V ctor
sym VF32(I) : V ctor
sym VF64(I) : V ctor
sym VBytes(V) : V ctor
sym VStr(T) : V ctor
sym VSome(V) : V ctor
sym VNone() : V ctor
sym VOk(V) : V ctor
sym VErr(V) : V ctor
sym VTuple(V, V) : V ctor
sym VList(V) : V ctor
sym VMap(V) : V ctor
sym VSet(V) : V ctor
sym VStruct(T, V) : V ctor
sym VCtor(T, T, V) : V ctor
sym VCtorS(T, T, V) : V ctor
sym VStep(T, V, V, V) : V ctor
sym LNil() : V ctor
sym LCons(V, V) : V ctor
sym MNil() : V ctor
sym MCons(V, V, V) : V ctor
sym SNil() : V ctor
sym SCons(V, V) : V ctor
sym FNil() : V ctor
sym FCons(T, V, V) : V ctor
sym BNil() : V ctor
sym BCons(I, V) : V ctor
sym Abr(V) : V ctor
sym Refused(T) : V ctor
sym Incomplete(T) : V ctor
sym PropNone() : V ctor
sym PropErr(V) : V ctor
sym HNil() : V ctor
sym HBind(T, T, V, V, V) : V ctor
sym StepOk(V, V, V) : V ctor
sym StepStuck() : V ctor

sym EqB(V, V) : B fn
sym LEq(V, V) : B fn
sym FEq(V, V) : B fn
sym BsEq(V, V) : B fn
sym CmpI(I, I) : I fn
sym CmpS(T, T) : I fn
sym Lex(I, I) : I fn
sym Rank(V) : I fn
sym Cmp(V, V) : I fn
sym LCmp(V, V) : I fn
sym MCmp(V, V) : I fn
sym SCmp(V, V) : I fn
sym FCmp(V, V) : I fn
sym BCmp(V, V) : I fn
sym VarRank(T, T) : I fn
sym FCmpFor(T, V, V) : I fn
sym VCmpFor(T, T, V, V) : I fn

sym UNot(V) : V fn
sym UNeg(V) : V fn
sym CheckedQuotient(I, I) : V fn
sym CheckedOptQuotient(I, I) : V fn
sym WSome(V) : V fn
sym WOk(V) : V fn
sym WErr(V) : V fn
sym WTuple(V, V) : V fn
sym WL(V, V) : V fn
sym WVList(V) : V fn
sym WCons(V, V) : V fn
sym WBytes(V) : V fn
sym Try0(V) : V fn
sym Try1(V) : V fn
sym Fin(V) : V fn
sym Field(V, T) : V fn
sym FGet(V, T) : V fn
sym FPut(V, T, V) : V fn
sym FPutK(I, T, V, V, T, V) : V fn
sym SBase(V) : V fn

sym LLen(V) : I fn
sym LLast(V) : V fn
sym LPush(V, V) : V fn
sym LGet(V, I) : V fn
sym LGetOr(V, I, V) : V fn
sym LSet(V, I, V) : V fn
sym LTake(V, I) : V fn
sym LDrop(V, I) : V fn
sym LRev(V, V) : V fn
sym LApp(V, V) : V fn
sym LInit(V) : V fn

sym MapGet(V, V) : V fn
sym MapGetK(B, V, V) : V fn
sym MapGetOr(V, V, V) : V fn
sym MapGetOrK(B, V, V) : V fn
sym MapHas(V, V) : B fn
sym MapFindKey(V, V) : V fn
sym MapFindKeyK(B, V, V) : V fn
sym MapIns(V, V, V) : V fn
sym MapInsK(V, V, V, V) : V fn
sym MapPut(V, V, V) : V fn
sym MapPutK(I, V, V, V, V, V) : V fn
sym MapRem(V, V) : V fn
sym MapRemK(V, V) : V fn
sym MapDel(V, V) : V fn
sym MapDelK(I, V, V, V, V) : V fn
sym MapEntries(V) : V fn
sym SetFind(V, V) : V fn
sym SetFindK(B, V, V) : V fn
sym SetIns(V, V) : V fn
sym SetInsK(V, V, V) : V fn
sym SetPut(V, V) : V fn
sym SetPutK(I, V, V, V) : V fn
sym SetHas(V, V) : B fn

sym BLen(V) : I fn
sym BApp(V, V) : V fn
sym BGet(V, I) : V fn
sym BGetOr(V, I, I) : I fn
sym BTake(V, I) : V fn
sym BDrop(V, I) : V fn
sym BZeros(I) : V fn
sym BToInt(V, I) : I fn
sym BFromInt(I, I, V) : V fn
sym BFL(V) : V fn
sym BFLc(I, V) : V fn
sym BHex(V) : T fn
sym HexNib(I) : T fn

sym USz(V) : I fn
sym USzK(B, I) : I fn
sym U8Of(V) : I fn
sym SafeSub(T, I, I) : T fn
sym StrPre(T, T) : B fn
sym StrSuf(T, T) : B fn
sym StripPre(B, T, T) : V fn
sym StripSuf(B, T, T) : V fn
sym IsBound(T, I) : B fn
sym SliceK(T, I, I, V, V) : V fn
sym SliceB(B, T, I, I) : V fn
sym ByteAtK(T, I, V, V) : V fn
sym StripQ(T) : T fn
sym StripQK(B, B, T) : T fn
sym Unesc(T, I, T) : T fn
sym UnescK(I, T, I, T) : T fn
sym Esc(T) : T fn
sym Hex64(I) : T fn
sym Lower(T) : T fn
sym Strip0x(T) : T fn
sym Strip0xK(B, T) : T fn
sym NonHex(T) : T fn
sym FromHex(T) : V fn
sym FromHexK(I) : V fn
sym FromHexA(I, I, T) : V fn
sym ZerosK(I, V, V) : V fn
sym BGetK(V, I, V, V) : V fn
sym BGetOrK(V, I, I, V, V) : V fn
sym BSliceK(V, I, I, V, V) : V fn

sym Co(V, V) : V fn
sym CoL(V, V) : V fn
sym TyW(I) : V ctor
sym TyU256() : V ctor
sym TyInt() : V ctor
sym TyX() : V ctor
sym TyO(V) : V ctor
sym TyR(V, V) : V ctor
sym TyT(V, V) : V ctor
sym TyL(V) : V ctor
sym Seq(V, V) : V fn
sym WCtor(T, T, V) : V fn
sym Unsupported(T) : V fn
sym IT(V) : V fn
sym InvK(V) : V fn

sym HookFind(V, T, T, V) : V fn
sym HookFindK(B, V, V) : V fn
sym HAppend(V, V) : V fn
sym HB(T, T, V, V, V) : V fn
sym QC(T, T, V, V) : V fn
sym QFall(T, T, V, V) : V fn
sym QFallK(V, T, T, V) : V fn
sym QMiss(T, T, V) : V fn
sym UnknownFn(V) : V fn
sym Unbound() : V fn
";

const BINOPS: [&str; 17] = [
    "BAdd", "BSub", "BMul", "BDiv", "BRem", "BAnd", "BOr", "BXor", "BShl", "BShr", "BConcat",
    "BEq", "BNe", "BLt", "BLe", "BGt", "BGe",
];

fn chain(items: &[String], tail: &str, cons: &str) -> String {
    let mut out = tail.to_owned();
    for it in items.iter().rev() {
        out = format!("{cons}({it}, {out})");
    }
    out
}

fn args_chain(items: &[&str]) -> String {
    let owned: Vec<String> = items.iter().map(|s| (*s).to_owned()).collect();
    chain(&owned, "LNil()", "LCons")
}

/// Build the full prelude DSL text.
#[must_use]
pub fn prelude_dsl() -> String {
    let mut p = P(String::with_capacity(200_000));
    p.l(DECLS);
    for op in BINOPS {
        p.l(format!("sym {op}(V, V) : V fn"));
        p.l(format!("{op}(Abr(x), b) => Abr(x) @10"));
        p.l(format!("{op}(a, Abr(x)) => Abr(x) @11"));
    }
    equality_and_order(&mut p);
    arithmetic(&mut p);
    wrappers(&mut p);
    lists_maps_sets(&mut p);
    bytes(&mut p);
    strings(&mut p);
    coercions_and_hooks(&mut p);
    qual_calls(&mut p);
    p.l(super::float_prelude::float_runtime_dsl());
    p.l(super::grammar::runtime_dsl());
    p.0
}

fn equality_and_order(p: &mut P) {
    p.l("EqB(VInt(w1, x), VInt(w2, y)) => IntEq(x, y) @20");
    p.l("EqB(VU256(x), VU256(y)) => IntEq(x, y) @20");
    p.l("EqB(VU256(x), VInt(w, y)) => IntEq(x, y) @20");
    p.l("EqB(VInt(w, y), VU256(x)) => IntEq(x, y) @20");
    p.l("EqB(VBool(x), VBool(y)) => BoolEq(x, y) @20");
    p.l("EqB(VStr(x), VStr(y)) => StrEq(x, y) @20");
    p.l("EqB(VUnit(), VUnit()) => true @20");
    p.l("EqB(VNone(), VNone()) => true @20");
    p.l("EqB(VBytes(x), VBytes(y)) => BsEq(x, y) @20");
    for c in ["VSome", "VOk", "VErr"] {
        p.l(format!("EqB({c}(x), {c}(y)) => EqB(x, y) @20"));
    }
    p.l("EqB(VTuple(a, b), VTuple(c, e)) => BoolAnd(EqB(a, c), EqB(b, e)) @20");
    p.l("EqB(VList(x), VList(y)) => LEq(x, y) @20");
    p.l("EqB(VCtor(e1, v1, x), VCtor(e2, v2, y)) => BoolAnd(BoolAnd(StrEq(e1, e2), StrEq(v1, v2)), LEq(x, y)) @20");
    p.l("EqB(VCtorS(e1, v1, x), VCtorS(e2, v2, y)) => BoolAnd(BoolAnd(StrEq(e1, e2), StrEq(v1, v2)), FEq(x, y)) @20");
    p.l("EqB(VStruct(s1, x), VStruct(s2, y)) => BoolAnd(StrEq(s1, s2), FEq(x, y)) @20");
    p.l("EqB(VMap(x), VMap(y)) => IntEq(MCmp(x, y), 0) @20");
    p.l("EqB(VSet(x), VSet(y)) => IntEq(SCmp(x, y), 0) @20");
    p.l("EqB(VStep(m1, t1, s1, e1), VStep(m2, t2, s2, e2)) => IntEq(Cmp(VStep(m1, t1, s1, e1), VStep(m2, t2, s2, e2)), 0) @20");
    p.l("EqB(x, y) => false @owise");
    p.l("LEq(LNil(), LNil()) => true @20");
    p.l("LEq(LCons(a, x), LCons(b, y)) => BoolAnd(EqB(a, b), LEq(x, y)) @20");
    p.l("LEq(x, y) => false @owise");
    p.l("FEq(FNil(), FNil()) => true @20");
    p.l("FEq(FCons(k1, a, x), FCons(k2, b, y)) => BoolAnd(StrEq(k1, k2), BoolAnd(EqB(a, b), FEq(x, y))) @20");
    p.l("FEq(x, y) => false @owise");
    p.l("BsEq(BNil(), BNil()) => true @20");
    p.l("BsEq(BCons(a, x), BCons(b, y)) => BoolAnd(IntEq(a, b), BsEq(x, y)) @20");
    p.l("BsEq(x, y) => false @owise");

    p.l("CmpI(a, b) => -1 @20 if IntLt(a, b)");
    p.l("CmpI(a, b) => 0 @20 if IntEq(a, b)");
    p.l("CmpI(a, b) => 1 @20 if IntGt(a, b)");
    p.l("CmpS(a, b) => -1 @20 if StrLt(a, b)");
    p.l("CmpS(a, b) => 0 @20 if StrEq(a, b)");
    p.l("CmpS(a, b) => 1 @20 if StrLt(b, a)");
    p.l("Lex(x, y) => y @20 if IntEq(x, 0)");
    p.l("Lex(x, y) => x @20 if IntNe(x, 0)");
    let ranks = [
        ("VUnit()", 0),
        ("VBool(x)", 1),
        ("VInt(w, x)", 2),
        ("VU256(x)", 3),
        ("VBytes(x)", 4),
        ("VStr(x)", 5),
        ("VSome(x)", 6),
        ("VNone()", 7),
        ("VOk(x)", 8),
        ("VErr(x)", 9),
        ("VTuple(x, y)", 10),
        ("VList(x)", 11),
        ("VMap(x)", 12),
        ("VSet(x)", 13),
        ("VStruct(s, x)", 14),
        ("VCtor(s, t, x)", 15),
        ("VCtorS(s, t, x)", 16),
        ("VStep(s, x, y, z)", 17),
        ("VF32(x)", 18),
        ("VF64(x)", 19),
    ];
    for (pat, r) in ranks {
        p.l(format!("Rank({pat}) => {r} @20"));
    }
    p.l("Cmp(VUnit(), VUnit()) => 0 @20");
    p.l("Cmp(VBool(false), VBool(false)) => 0 @20");
    p.l("Cmp(VBool(false), VBool(true)) => -1 @20");
    p.l("Cmp(VBool(true), VBool(false)) => 1 @20");
    p.l("Cmp(VBool(true), VBool(true)) => 0 @20");
    p.l("Cmp(VInt(w1, a), VInt(w2, b)) => CmpI(a, b) @20");
    p.l("Cmp(VInt(w, a), VU256(b)) => CmpI(a, b) @20");
    p.l("Cmp(VU256(a), VInt(w, b)) => CmpI(a, b) @20");
    p.l("Cmp(VU256(a), VU256(b)) => CmpI(a, b) @20");
    p.l("Cmp(VBytes(a), VBytes(b)) => BCmp(a, b) @20");
    p.l("Cmp(VStr(a), VStr(b)) => CmpS(a, b) @20");
    for c in ["VSome", "VOk", "VErr"] {
        p.l(format!("Cmp({c}(a), {c}(b)) => Cmp(a, b) @20"));
    }
    p.l("Cmp(VNone(), VNone()) => 0 @20");
    p.l("Cmp(VTuple(a, b), VTuple(c, e)) => Lex(Cmp(a, c), Cmp(b, e)) @20");
    p.l("Cmp(VList(a), VList(b)) => LCmp(a, b) @20");
    p.l("Cmp(VMap(a), VMap(b)) => MCmp(a, b) @20");
    p.l("Cmp(VSet(a), VSet(b)) => SCmp(a, b) @20");
    p.l("Cmp(VStruct(s1, a), VStruct(s2, b)) => Lex(CmpS(s1, s2), FCmpFor(s1, a, b)) @20");
    p.l("Cmp(VCtor(e1, v1, a), VCtor(e2, v2, b)) => Lex(CmpS(e1, e2), Lex(CmpI(VarRank(e1, v1), VarRank(e2, v2)), Lex(CmpS(v1, v2), LCmp(a, b)))) @20");
    p.l("Cmp(VCtorS(e1, v1, a), VCtorS(e2, v2, b)) => Lex(CmpS(e1, e2), Lex(CmpI(VarRank(e1, v1), VarRank(e2, v2)), Lex(CmpS(v1, v2), VCmpFor(e1, v1, a, b)))) @20");
    p.l("Cmp(VCtor(e1, v1, a), VCtorS(e2, v2, b)) => Lex(CmpS(e1, e2), Lex(CmpI(VarRank(e1, v1), VarRank(e2, v2)), Lex(CmpS(v1, v2), -1))) @20");
    p.l("Cmp(VCtorS(e1, v1, a), VCtor(e2, v2, b)) => Lex(CmpS(e1, e2), Lex(CmpI(VarRank(e1, v1), VarRank(e2, v2)), Lex(CmpS(v1, v2), 1))) @20");
    p.l("Cmp(VStep(m1, t1, s1, e1), VStep(m2, t2, s2, e2)) => Lex(CmpS(m1, m2), Lex(FCmpFor(m1, t1, t2), Lex(Cmp(s1, s2), Cmp(e1, e2)))) @20");
    p.l("Cmp(a, b) => CmpI(Rank(a), Rank(b)) @owise");
    p.l("VarRank(e, v) => 0 @owise");
    p.l("FCmpFor(s, a, b) => FCmp(a, b) @owise");
    p.l("VCmpFor(e, v, a, b) => FCmp(a, b) @owise");
    for (f, nil, cons_a, cons_b, body) in [
        (
            "LCmp",
            "LNil()",
            "LCons(a, x)",
            "LCons(b, y)",
            "Lex(Cmp(a, b), LCmp(x, y))",
        ),
        (
            "SCmp",
            "SNil()",
            "SCons(a, x)",
            "SCons(b, y)",
            "Lex(Cmp(a, b), SCmp(x, y))",
        ),
        (
            "MCmp",
            "MNil()",
            "MCons(a, c, x)",
            "MCons(b, e, y)",
            "Lex(Cmp(a, b), Lex(Cmp(c, e), MCmp(x, y)))",
        ),
        (
            "FCmp",
            "FNil()",
            "FCons(a, c, x)",
            "FCons(b, e, y)",
            "Lex(CmpS(a, b), Lex(Cmp(c, e), FCmp(x, y)))",
        ),
        (
            "BCmp",
            "BNil()",
            "BCons(a, x)",
            "BCons(b, y)",
            "Lex(CmpI(a, b), BCmp(x, y))",
        ),
    ] {
        p.l(format!("{f}({nil}, {nil}) => 0 @20"));
        p.l(format!("{f}({nil}, {cons_b}) => -1 @20"));
        p.l(format!("{f}({cons_a}, {nil}) => 1 @20"));
        p.l(format!("{f}({cons_a}, {cons_b}) => {body} @20"));
    }
}

fn int_cases() -> Vec<(String, u8)> {
    let mut out = Vec::new();
    for w in 0..W_INT {
        out.push((format!("VInt({w}, a), VInt(w2, b)"), w));
    }
    for w in 0..=W_INT {
        out.push((format!("VInt({W_INT}, a), VInt({w}, b)"), w));
    }
    out
}

fn u256_cases() -> Vec<(String, String, String)> {
    let ma = format!("IntEMod(a, {M256})");
    let mb = format!("IntEMod(b, {M256})");
    vec![
        (
            "VU256(a), VU256(b)".to_owned(),
            "a".to_owned(),
            "b".to_owned(),
        ),
        ("VU256(a), VInt(wb, b)".to_owned(), "a".to_owned(), mb),
        ("VInt(wa, a), VU256(b)".to_owned(), ma, "b".to_owned()),
    ]
}

fn checked(p: &mut P, op: &str, args: &str, w: u8, val: &str) {
    let lhs = format!("{op}({args})");
    match bounds(w) {
        Some((lo, hi)) => {
            p.l(format!(
                "{lhs} => VInt({w}, {val}) @20 if BoolAnd(IntGe({val}, {lo}), IntLe({val}, {hi}))"
            ));
            p.l(format!(
                "{lhs} => {} @20 if IntLt({val}, {lo})",
                rf("int-underflow")
            ));
            p.l(format!(
                "{lhs} => {} @20 if IntGt({val}, {hi})",
                rf("int-overflow")
            ));
        }
        None => p.l(format!("{lhs} => VInt({w}, {val}) @20")),
    }
}

fn arithmetic(p: &mut P) {
    for (op, hook) in [("BAdd", "IntAdd"), ("BSub", "IntSub"), ("BMul", "IntMul")] {
        for (lhs, w) in int_cases() {
            checked(p, op, &lhs, w, &format!("{hook}(a, b)"));
        }
    }
    p.l("CheckedOptQuotient(6, q) => VSome(VInt(6, q)) @20");
    for w in 0..=W_INT {
        checked(p, "CheckedQuotient", &format!("{w}, q"), w, "q");
        if let Some((lo, hi)) = bounds(w) {
            p.l(format!(
                "CheckedOptQuotient({w}, q) => VSome(VInt({w}, q)) @20 if BoolAnd(IntGe(q, {lo}), IntLe(q, {hi}))"
            ));
            p.l(format!(
                "CheckedOptQuotient({w}, q) => VNone() @20 if BoolOr(IntLt(q, {lo}), IntGt(q, {hi}))"
            ));
        }
    }
    for (lhs, w) in int_cases() {
        p.l(format!(
            "BDiv({lhs}) => {} @20 if IntEq(b, 0)",
            rf("div-by-zero")
        ));
        p.l(format!(
            "BDiv({lhs}) => CheckedQuotient({w}, IntEDiv(a, b)) @20 if IntNe(b, 0)"
        ));
        p.l(format!(
            "BRem({lhs}) => {} @20 if IntEq(b, 0)",
            rf("div-by-zero")
        ));
        p.l(format!(
            "BRem({lhs}) => CheckedQuotient({w}, IntEMod(a, b)) @20 if IntNe(b, 0)"
        ));
        for (op, hook) in [("BAnd", "IntAnd"), ("BOr", "IntOr"), ("BXor", "IntXor")] {
            p.l(format!(
                "{op}({lhs}) => VInt({w}, {}) @20",
                mask(w, &format!("{hook}(a, b)"))
            ));
        }
    }
    for w in 0..=W_INT {
        // A count at least 64 shifts out every bit, except for sign extension.
        // Clamp before calling the unbounded hook to avoid huge intermediates.
        for (op, hook) in [("BShl", "IntShl"), ("BShr", "IntShr")] {
            let lhs = format!("{op}(VInt({w}, a), VInt(w2, b))");
            for (count, guard) in [
                ("0", "IntLt(b, 0)"),
                ("b", "BoolAnd(IntGe(b, 0), IntLt(b, 64))"),
                ("64", "IntGe(b, 64)"),
            ] {
                let value = mask(w, &format!("{hook}(a, {count})"));
                p.l(format!("{lhs} => VInt({w}, {value}) @20 if {guard}"));
            }
        }
    }
    for (op, hook) in [
        ("BLt", "IntLt"),
        ("BLe", "IntLe"),
        ("BGt", "IntGt"),
        ("BGe", "IntGe"),
    ] {
        p.l(format!(
            "{op}(VInt(w1, a), VInt(w2, b)) => VBool({hook}(a, b)) @20"
        ));
    }
    for (lhs, a, b) in u256_cases() {
        let s = format!("IntAdd({a}, {b})");
        p.l(format!(
            "BAdd({lhs}) => VU256({s}) @20 if IntLe({s}, {MAX256})"
        ));
        p.l(format!(
            "BAdd({lhs}) => {} @20 if IntGt({s}, {MAX256})",
            rf("int-overflow")
        ));
        let d = format!("IntSub({a}, {b})");
        p.l(format!("BSub({lhs}) => VU256({d}) @20 if IntGe({d}, 0)"));
        p.l(format!(
            "BSub({lhs}) => {} @20 if IntLt({d}, 0)",
            rf("int-underflow")
        ));
        let m = format!("IntMul({a}, {b})");
        p.l(format!(
            "BMul({lhs}) => VU256({m}) @20 if IntLe({m}, {MAX256})"
        ));
        p.l(format!(
            "BMul({lhs}) => {} @20 if IntGt({m}, {MAX256})",
            rf("int-overflow")
        ));
        p.l(format!(
            "BDiv({lhs}) => {} @20 if IntEq({b}, 0)",
            rf("div-by-zero")
        ));
        p.l(format!(
            "BDiv({lhs}) => VU256(IntEDiv({a}, {b})) @20 if IntNe({b}, 0)"
        ));
        p.l(format!(
            "BRem({lhs}) => {} @20 if IntEq({b}, 0)",
            rf("div-by-zero")
        ));
        p.l(format!(
            "BRem({lhs}) => VU256(IntEMod({a}, {b})) @20 if IntNe({b}, 0)"
        ));
        for (op, hook) in [("BAnd", "IntAnd"), ("BOr", "IntOr"), ("BXor", "IntXor")] {
            p.l(format!("{op}({lhs}) => VU256({hook}({a}, {b})) @20"));
        }
        p.l(format!(
            "BShl({lhs}) => VU256(IntEMod(IntShl({a}, {b}), {M256})) @20 if IntLt({b}, 256)"
        ));
        p.l(format!("BShl({lhs}) => VU256(0) @20 if IntGe({b}, 256)"));
        p.l(format!(
            "BShr({lhs}) => VU256(IntShr({a}, {b})) @20 if IntLt({b}, 256)"
        ));
        p.l(format!("BShr({lhs}) => VU256(0) @20 if IntGe({b}, 256)"));
        for (op, hook) in [
            ("BLt", "IntLt"),
            ("BLe", "IntLe"),
            ("BGt", "IntGt"),
            ("BGe", "IntGe"),
        ] {
            p.l(format!("{op}({lhs}) => VBool({hook}({a}, {b})) @20"));
        }
    }
    p.l("BConcat(VStr(a), VStr(b)) => VStr(StrConcat(a, b)) @20");
    p.l("BConcat(VList(a), VList(b)) => VList(LApp(a, b)) @20");
    p.l("BConcat(VBytes(a), VBytes(b)) => VBytes(BApp(a, b)) @20");
    p.l("BEq(a, b) => VBool(EqB(a, b)) @20");
    p.l("BNe(a, b) => VBool(BoolNot(EqB(a, b))) @20");
    for op in BINOPS {
        if op != "BEq" && op != "BNe" {
            p.l(format!(
                "{op}(a, b) => {} @owise",
                rf("type-mismatch-binop")
            ));
        }
    }
    p.l("UNot(Abr(x)) => Abr(x) @10");
    p.l("UNot(VBool(b)) => VBool(BoolNot(b)) @20");
    p.l(format!("UNot(v) => {} @owise", rf("not-non-bool")));
    p.l("UNeg(Abr(x)) => Abr(x) @10");
    for w in 0..=W_INT {
        checked(p, "UNeg", &format!("VInt({w}, a)"), w, "IntSub(0, a)");
    }
    p.l(format!("UNeg(v) => {} @owise", rf("neg-non-int")));
}

fn wrappers(p: &mut P) {
    for (f, c) in [
        ("WSome", "VSome"),
        ("WOk", "VOk"),
        ("WErr", "VErr"),
        ("WVList", "VList"),
        ("WBytes", "VBytes"),
    ] {
        p.l(format!("{f}(Abr(x)) => Abr(x) @10"));
        p.l(format!("{f}(v) => {c}(v) @20"));
    }
    p.l("WTuple(Abr(x), b) => Abr(x) @10");
    p.l("WTuple(a, Abr(x)) => Abr(x) @11");
    p.l("WTuple(a, b) => VTuple(a, b) @20");
    p.l("WL(Abr(x), t) => Abr(x) @10");
    p.l("WL(h, Abr(x)) => Abr(x) @11");
    p.l("WL(h, t) => LCons(h, t) @20");
    p.l("WCons(Abr(x), t) => Abr(x) @10");
    p.l("WCons(h, Abr(x)) => Abr(x) @11");
    p.l("WCons(h, VList(c)) => VList(LCons(h, c)) @20");
    p.l(format!(
        "WCons(h, t) => {} @owise",
        rf("cons-tail-not-list")
    ));
    for (f, res) in [("Try0", None), ("Try1", Some(rf("result-try-in-rule")))] {
        p.l(format!("{f}(Abr(x)) => Abr(x) @10"));
        p.l(format!("{f}(VSome(v)) => v @20"));
        p.l(format!("{f}(VNone()) => Abr(PropNone()) @20"));
        match &res {
            None => {
                p.l(format!("{f}(VOk(v)) => v @20"));
                p.l(format!("{f}(VErr(e)) => Abr(PropErr(e)) @20"));
            }
            Some(r) => {
                p.l(format!("{f}(VOk(v)) => {r} @20"));
                p.l(format!("{f}(VErr(e)) => {r} @20"));
            }
        }
        p.l(format!("{f}(v) => {} @owise", rf("try-non-option-result")));
    }
    p.l("Fin(Abr(PropNone())) => VNone() @10");
    p.l("Fin(Abr(PropErr(e))) => VErr(e) @10");
    p.l("Fin(v) => v @20");
    p.l("Unbound() => Abr(Refused(\"unbound-var\")) @20");
    p.l("UnknownFn(Abr(x)) => Abr(x) @10");
    p.l(format!("UnknownFn(v) => {} @20", rf("unknown-fn")));

    p.l("Field(Abr(x), f) => Abr(x) @10");
    p.l("Field(VTuple(a, b), \"0\") => a @20");
    p.l("Field(VTuple(a, b), \"1\") => b @20");
    p.l("Field(VStruct(s, m), f) => FGet(m, f) @20");
    p.l("Field(VCtorS(e, v, m), f) => FGet(m, f) @20");
    p.l("Field(VStep(n, t, s, e), \"tapes\") => VStruct(\"Tapes\", t) @20");
    p.l("Field(VStep(n, t, s, e), \"state\") => s @20");
    p.l("Field(VStep(n, t, s, e), \"event\") => e @20");
    p.l("Field(VList(LCons(h, t)), \"last\") => LLast(LCons(h, t)) @20");
    p.l("Field(VList(LCons(h, t)), \"first\") => h @20");
    p.l(format!("Field(v, f) => {} @owise", rf("missing-field")));
    // A shallow pattern lets the CBV evaluator reuse the tail by pointer.
    // Unrolling repeats the prefix comparisons and traverses large fields.
    p.l("FGet(FCons(k, v, r), f) => v @20 if StrEq(k, f)");
    p.l("FGet(FCons(k, v, r), f) => FGet(r, f) @20 if StrNe(k, f)");
    p.l(format!("FGet(m, f) => {} @owise", rf("missing-field")));
    p.l("FPut(FNil(), k, v) => FCons(k, v, FNil()) @20");
    p.l("FPut(FCons(k1, v1, r), k, v) => FPutK(CmpS(k, k1), k1, v1, r, k, v) @20");
    p.l("FPutK(-1, k1, v1, r, k, v) => FCons(k, v, FCons(k1, v1, r)) @20");
    p.l("FPutK(0, k1, v1, r, k, v) => FCons(k1, v, r) @20");
    p.l("FPutK(1, k1, v1, r, k, v) => FCons(k1, v1, FPut(r, k, v)) @20");
    p.l("SBase(Abr(x)) => Abr(x) @10");
    p.l("SBase(VStruct(s, m)) => VStruct(s, m) @20");
    p.l(format!("SBase(v) => {} @owise", rf("update-non-struct")));
}

/// Conjoin boolean DSL terms.
#[must_use]
pub fn and_all(conds: &[String]) -> String {
    match conds {
        [] => "true".to_owned(),
        [one] => one.clone(),
        [first, rest @ ..] => format!("BoolAnd({first}, {})", and_all(rest)),
    }
}

fn cons_n(n: usize, var: &str, tail: &str) -> String {
    let mut out = tail.to_owned();
    for i in (0..n).rev() {
        out = format!("LCons({var}{i}, {out})");
    }
    out
}

fn lists_maps_sets(p: &mut P) {
    for n in 0..4 {
        p.l(format!("LLen({}) => {n} @20", cons_n(n, "a", "LNil()")));
    }
    p.l(format!(
        "LLen({}) => IntAdd(4, LLen(t)) @20",
        cons_n(4, "a", "t")
    ));
    for n in 1..5 {
        p.l(format!(
            "LLast({}) => a{} @20",
            cons_n(n, "a", "LNil()"),
            n - 1
        ));
    }
    p.l(format!(
        "LLast({}) => LLast(LCons(a4, t)) @20",
        cons_n(5, "a", "t")
    ));
    p.l("LPush(LNil(), v) => LCons(v, LNil()) @20");
    for n in 1..4 {
        p.l(format!(
            "LPush({}, v) => {} @20",
            cons_n(n, "a", "LNil()"),
            cons_n(n, "a", "LCons(v, LNil())")
        ));
    }
    p.l(format!(
        "LPush({}, v) => {} @20",
        cons_n(4, "a", "t"),
        cons_n(4, "a", "LPush(t, v)")
    ));
    for j in 0..4 {
        p.l(format!(
            "LGet({}, {j}) => VSome(a{j}) @20",
            cons_n(j + 1, "a", "t")
        ));
        p.l(format!(
            "LGetOr({}, {j}, d) => a{j} @20",
            cons_n(j + 1, "a", "t")
        ));
    }
    p.l(format!(
        "LGet({}, i) => LGet(t, IntSub(i, 4)) @20 if IntGe(i, 4)",
        cons_n(4, "a", "t")
    ));
    p.l(format!(
        "LGetOr({}, i, d) => LGetOr(t, IntSub(i, 4), d) @20 if IntGe(i, 4)",
        cons_n(4, "a", "t")
    ));
    p.l("LGet(c, i) => VNone() @owise");
    p.l("LGetOr(c, i, d) => d @owise");
    p.l("LSet(LNil(), i, v) => LNil() @20");
    p.l("LSet(LCons(a, t), i, v) => LCons(v, t) @20 if IntEq(i, 0)");
    p.l("LSet(LCons(a, t), i, v) => LCons(a, LSet(t, IntSub(i, 1), v)) @20 if IntGt(i, 0)");
    p.l("LTake(LNil(), n) => LNil() @20");
    p.l("LTake(LCons(a, t), n) => LNil() @20 if IntLe(n, 0)");
    p.l("LTake(LCons(a, t), n) => LCons(a, LTake(t, IntSub(n, 1))) @20 if IntGt(n, 0)");
    p.l("LDrop(LNil(), n) => LNil() @20");
    p.l("LDrop(LCons(a, t), n) => LCons(a, t) @20 if IntLe(n, 0)");
    p.l("LDrop(LCons(a, t), n) => LDrop(t, IntSub(n, 1)) @20 if IntGt(n, 0)");
    p.l("LRev(LNil(), acc) => acc @20");
    for n in 1..4 {
        let mut acc = "acc".to_owned();
        for i in 0..n {
            acc = format!("LCons(a{i}, {acc})");
        }
        p.l(format!(
            "LRev({}, acc) => {acc} @20",
            cons_n(n, "a", "LNil()")
        ));
    }
    let mut acc4 = "acc".to_owned();
    for i in 0..4 {
        acc4 = format!("LCons(a{i}, {acc4})");
    }
    p.l(format!(
        "LRev({}, acc) => LRev(t, {acc4}) @20",
        cons_n(4, "a", "t")
    ));
    p.l("LApp(LNil(), b) => b @20");
    for n in 1..4 {
        p.l(format!(
            "LApp({}, b) => {} @20",
            cons_n(n, "a", "LNil()"),
            cons_n(n, "a", "b")
        ));
    }
    p.l(format!(
        "LApp({}, b) => {} @20",
        cons_n(4, "a", "t"),
        cons_n(4, "a", "LApp(t, b)")
    ));
    p.l("LInit(LNil()) => LNil() @20");
    p.l("LInit(LCons(a, LNil())) => LNil() @20");
    p.l("LInit(LCons(a, LCons(b, t))) => LCons(a, LInit(LCons(b, t))) @20");

    p.l("MapGet(MNil(), k) => VNone() @20");
    p.l("MapGet(MCons(k1, v1, r), k) => MapGetK(EqB(k1, k), VSome(v1), MapGet(r, k)) @20");
    p.l("MapGetK(true, x, y) => x @20");
    p.l("MapGetK(false, x, y) => y @20");
    p.l("MapGetOr(MNil(), k, d) => d @20");
    p.l("MapGetOr(MCons(k1, v1, r), k, d) => MapGetOrK(EqB(k1, k), v1, MapGetOr(r, k, d)) @20");
    p.l("MapGetOrK(true, x, y) => x @20");
    p.l("MapGetOrK(false, x, y) => y @20");
    p.l("MapHas(MNil(), k) => false @20");
    p.l("MapHas(MCons(k1, v1, r), k) => BoolOr(EqB(k1, k), MapHas(r, k)) @20");
    p.l("MapFindKey(MNil(), k) => VNone() @20");
    p.l("MapFindKey(MCons(k1, v1, r), k) => MapFindKeyK(EqB(k1, k), VSome(k1), MapFindKey(r, k)) @20");
    p.l("MapFindKeyK(true, x, y) => x @20");
    p.l("MapFindKeyK(false, x, y) => y @20");
    p.l("MapIns(m, k, v) => MapInsK(MapFindKey(m, k), m, k, v) @20");
    p.l("MapInsK(VSome(k1), m, k, v) => MapPut(m, k1, v) @20");
    p.l("MapInsK(VNone(), m, k, v) => MapPut(m, k, v) @20");
    p.l("MapPut(MNil(), k, v) => MCons(k, v, MNil()) @20");
    p.l("MapPut(MCons(k1, v1, r), k, v) => MapPutK(Cmp(k, k1), k1, v1, r, k, v) @20");
    p.l("MapPutK(-1, k1, v1, r, k, v) => MCons(k, v, MCons(k1, v1, r)) @20");
    p.l("MapPutK(0, k1, v1, r, k, v) => MCons(k1, v, r) @20");
    p.l("MapPutK(1, k1, v1, r, k, v) => MCons(k1, v1, MapPut(r, k, v)) @20");
    p.l("MapRem(m, k) => MapRemK(MapFindKey(m, k), m) @20");
    p.l("MapRemK(VSome(k1), m) => MapDel(m, k1) @20");
    p.l("MapRemK(VNone(), m) => m @20");
    p.l("MapDel(MNil(), k) => MNil() @20");
    p.l("MapDel(MCons(k1, v1, r), k) => MapDelK(Cmp(k, k1), k1, v1, r, k) @20");
    p.l("MapDelK(-1, k1, v1, r, k) => MCons(k1, v1, r) @20");
    p.l("MapDelK(0, k1, v1, r, k) => r @20");
    p.l("MapDelK(1, k1, v1, r, k) => MCons(k1, v1, MapDel(r, k)) @20");
    p.l("MapEntries(MNil()) => LNil() @20");
    p.l("MapEntries(MCons(k, v, r)) => LCons(VTuple(k, v), MapEntries(r)) @20");
    p.l("SetFind(SNil(), v) => VNone() @20");
    p.l("SetFind(SCons(x, r), v) => SetFindK(EqB(x, v), VSome(x), SetFind(r, v)) @20");
    p.l("SetFindK(true, x, y) => x @20");
    p.l("SetFindK(false, x, y) => y @20");
    p.l("SetIns(s, v) => SetInsK(SetFind(s, v), s, v) @20");
    p.l("SetInsK(VSome(x), s, v) => SetPut(s, x) @20");
    p.l("SetInsK(VNone(), s, v) => SetPut(s, v) @20");
    p.l("SetPut(SNil(), v) => SCons(v, SNil()) @20");
    p.l("SetPut(SCons(x, r), v) => SetPutK(Cmp(v, x), x, r, v) @20");
    p.l("SetPutK(-1, x, r, v) => SCons(v, SCons(x, r)) @20");
    p.l("SetPutK(0, x, r, v) => SCons(x, r) @20");
    p.l("SetPutK(1, x, r, v) => SCons(x, SetPut(r, v)) @20");
    p.l("SetHas(SNil(), v) => false @20");
    p.l("SetHas(SCons(x, r), v) => BoolOr(EqB(x, v), SetHas(r, v)) @20");
}

fn bcons_n(n: usize, tail: &str) -> String {
    let mut out = tail.to_owned();
    for i in (0..n).rev() {
        out = format!("BCons(a{i}, {out})");
    }
    out
}

fn bytes(p: &mut P) {
    for n in 0..4 {
        p.l(format!("BLen({}) => {n} @20", bcons_n(n, "BNil()")));
    }
    p.l(format!(
        "BLen({}) => IntAdd(4, BLen(t)) @20",
        bcons_n(4, "t")
    ));
    p.l("BApp(BNil(), b) => b @20");
    for n in 1..4 {
        p.l(format!(
            "BApp({}, b) => {} @20",
            bcons_n(n, "BNil()"),
            bcons_n(n, "b")
        ));
    }
    p.l(format!(
        "BApp({}, b) => {} @20",
        bcons_n(4, "t"),
        bcons_n(4, "BApp(t, b)")
    ));
    for j in 0..4 {
        p.l(format!(
            "BGet({}, {j}) => VSome(VInt(0, a{j})) @20",
            bcons_n(j + 1, "t")
        ));
        p.l(format!(
            "BGetOr({}, {j}, d) => a{j} @20",
            bcons_n(j + 1, "t")
        ));
    }
    p.l(format!(
        "BGet({}, i) => BGet(t, IntSub(i, 4)) @20 if IntGe(i, 4)",
        bcons_n(4, "t")
    ));
    p.l(format!(
        "BGetOr({}, i, d) => BGetOr(t, IntSub(i, 4), d) @20 if IntGe(i, 4)",
        bcons_n(4, "t")
    ));
    p.l("BGet(c, i) => VNone() @owise");
    p.l("BGetOr(c, i, d) => d @owise");
    p.l("BTake(BNil(), n) => BNil() @20");
    p.l("BTake(BCons(a, t), n) => BNil() @20 if IntLe(n, 0)");
    p.l("BTake(BCons(a, t), n) => BCons(a, BTake(t, IntSub(n, 1))) @20 if IntGt(n, 0)");
    p.l("BDrop(BNil(), n) => BNil() @20");
    p.l("BDrop(BCons(a, t), n) => BCons(a, t) @20 if IntLe(n, 0)");
    p.l("BDrop(BCons(a, t), n) => BDrop(t, IntSub(n, 1)) @20 if IntGt(n, 0)");
    p.l("BZeros(n) => BNil() @20 if IntLe(n, 0)");
    p.l("BZeros(n) => BCons(0, BZeros(IntSub(n, 1))) @20 if BoolAnd(IntGt(n, 0), IntLt(n, 8))");
    p.l(format!(
        "BZeros(n) => {} @20 if IntGe(n, 8)",
        (0..8).fold("BZeros(IntSub(n, 8))".to_owned(), |acc, _| format!(
            "BCons(0, {acc})"
        ))
    ));
    p.l("BToInt(BNil(), acc) => acc @20");
    p.l("BToInt(BCons(a, t), acc) => BToInt(t, IntAdd(IntMul(acc, 256), a)) @20");
    p.l("BFromInt(x, k, acc) => acc @20 if IntLe(k, 0)");
    p.l("BFromInt(x, k, acc) => BFromInt(IntShr(x, 8), IntSub(k, 1), BCons(IntAnd(x, 255), acc)) @20 if BoolAnd(IntGt(k, 0), IntLt(k, 8))");
    let mut acc8 = "acc".to_owned();
    for j in 0..8 {
        acc8 = format!("BCons(IntAnd(IntShr(x, {}), 255), {acc8})", 8 * j);
    }
    p.l(format!(
        "BFromInt(x, k, acc) => BFromInt(IntShr(x, 64), IntSub(k, 8), {acc8}) @20 if IntGe(k, 8)"
    ));
    p.l("BFL(LNil()) => BNil() @20");
    p.l("BFL(LCons(VInt(w, n), t)) => BFLc(IntEMod(n, 256), BFL(t)) @20");
    p.l("BFL(LCons(VU256(n), t)) => BFLc(IntEMod(n, 256), BFL(t)) @20");
    p.l(format!("BFL(c) => {} @owise", rf("bytes-from-list-non-u8")));
    p.l("BFLc(b, Abr(x)) => Abr(x) @10");
    p.l("BFLc(b, c) => BCons(b, c) @20");
    for (i, ch) in "0123456789abcdef".chars().enumerate() {
        p.l(format!("HexNib({i}) => \"{ch}\" @20"));
    }
    p.l("BHex(BNil()) => \"\" @20");
    p.l("BHex(BCons(a, t)) => StrConcat(StrConcat(HexNib(IntTDiv(a, 16)), HexNib(IntTMod(a, 16))), BHex(t)) @20");
}

fn strings(p: &mut P) {
    p.l("SafeSub(s, a, b) => \"\" @20 if IntGe(a, b)");
    p.l("SafeSub(s, a, b) => StrSubstr(s, a, b) @20 if IntLt(a, b)");
    p.l("StrPre(a, b) => false @20 if IntGt(StrLen(b), StrLen(a))");
    p.l("StrPre(a, b) => StrEq(SafeSub(a, 0, StrLen(b)), b) @20 if IntLe(StrLen(b), StrLen(a))");
    p.l("StrSuf(a, b) => false @20 if IntGt(StrLen(b), StrLen(a))");
    p.l("StrSuf(a, b) => StrEq(SafeSub(a, IntSub(StrLen(a), StrLen(b)), StrLen(a)), b) @20 if IntLe(StrLen(b), StrLen(a))");
    p.l("StripPre(true, a, b) => VSome(VStr(SafeSub(a, StrLen(b), StrLen(a)))) @20");
    p.l("StripPre(false, a, b) => VNone() @20");
    p.l("StripSuf(true, a, b) => VSome(VStr(SafeSub(a, 0, IntSub(StrLen(a), StrLen(b))))) @20");
    p.l("StripSuf(false, a, b) => VNone() @20");
    p.l("IsBound(s, i) => true @20 if IntGe(i, StrLen(s))");
    p.l("IsBound(s, i) => BoolOr(IntLt(StrOrd(StrSubstr(s, i, IntAdd(i, 1))), 128), IntGe(StrOrd(StrSubstr(s, i, IntAdd(i, 1))), 192)) @20 if IntLt(i, StrLen(s))");
    p.l("SliceK(s, i, j, as, h) => QFall(\"Str\", \"slice\", as, h) @20 if BoolOr(IntLt(i, 0), IntLt(j, 0))");
    p.l("SliceK(s, i, j, as, h) => SliceB(BoolAnd(IsBound(s, IntMin(i, StrLen(s))), IsBound(s, IntMax(IntMin(j, StrLen(s)), IntMin(i, StrLen(s))))), s, IntMin(i, StrLen(s)), IntMax(IntMin(j, StrLen(s)), IntMin(i, StrLen(s)))) @20 if BoolAnd(IntGe(i, 0), IntGe(j, 0))");
    p.l("SliceB(true, s, a, b) => VStr(SafeSub(s, a, b)) @20");
    p.l("SliceB(false, s, a, b) => VStr(\"\") @20");
    p.l("ByteAtK(s, i, as, h) => QFall(\"Str\", \"byte_at\", as, h) @20 if IntLt(i, 0)");
    p.l("ByteAtK(s, i, as, h) => VNone() @20 if IntGe(i, StrLen(s))");
    p.l("ByteAtK(s, i, as, h) => VSome(VInt(0, StrOrd(StrSubstr(s, i, IntAdd(i, 1))))) @20 if BoolAnd(IntGe(i, 0), IntLt(i, StrLen(s)))");
    p.l("StripQ(s) => s @20 if IntLt(StrLen(s), 2)");
    p.l("StripQ(s) => StripQK(StrEq(StrSubstr(s, 0, 1), \"\\\"\"), StrEq(StrSubstr(s, IntSub(StrLen(s), 1), StrLen(s)), \"\\\"\"), s) @20 if IntGe(StrLen(s), 2)");
    p.l("StripQK(true, true, s) => SafeSub(s, 1, IntSub(StrLen(s), 1)) @20");
    p.l("StripQK(a, b, s) => s @owise");
    p.l("Unesc(s, i, acc) => acc @20 if IntGe(i, StrLen(s))");
    p.l(
        "Unesc(s, i, acc) => UnescK(StrFind(s, \"\\\\\", i), s, i, acc) @20 if IntLt(i, StrLen(s))",
    );
    p.l("UnescK(j, s, i, acc) => StrConcat(acc, SafeSub(s, i, StrLen(s))) @20 if IntLt(j, 0)");
    p.l("UnescK(j, s, i, acc) => StrConcat(StrConcat(acc, SafeSub(s, i, j)), \"\\\\\") @20 if BoolAnd(IntGe(j, 0), IntEq(IntAdd(j, 1), StrLen(s)))");
    p.l("UnescK(j, s, i, acc) => Unesc(s, IntAdd(j, 2), StrConcat(StrConcat(acc, SafeSub(s, i, j)), Esc(StrSubstr(s, IntAdd(j, 1), IntAdd(j, 2))))) @20 if BoolAnd(IntGe(j, 0), IntLt(IntAdd(j, 1), StrLen(s)))");
    p.l("Esc(\"n\") => \"\\n\" @20");
    p.l("Esc(\"r\") => \"\\r\" @20");
    p.l("Esc(\"t\") => \"\\t\" @20");
    p.l("Esc(\"\\\\\") => \"\\\\\" @20");
    p.l("Esc(\"\\\"\") => \"\\\"\" @20");
    p.l("Esc(c) => StrConcat(\"\\\\\", c) @owise");
    let zeros = "0".repeat(64);
    p.l(format!(
        "Hex64(u) => Lower(StrSubstr(StrConcat(\"{zeros}\", BaseToStr(u, 16)), StrLen(BaseToStr(u, 16)), IntAdd(StrLen(BaseToStr(u, 16)), 64))) @20"
    ));
    let mut lower = "x".to_owned();
    for (u, l) in [
        ("A", "a"),
        ("B", "b"),
        ("C", "c"),
        ("D", "d"),
        ("E", "e"),
        ("F", "f"),
    ] {
        lower = format!("StrReplaceAll({lower}, \"{u}\", \"{l}\")");
    }
    p.l(format!("Lower(x) => {lower} @20"));
    p.l("Strip0x(s) => s @20 if IntLt(StrLen(s), 2)");
    p.l("Strip0x(s) => Strip0xK(BoolOr(StrEq(StrSubstr(s, 0, 2), \"0x\"), StrEq(StrSubstr(s, 0, 2), \"0X\")), s) @20 if IntGe(StrLen(s), 2)");
    p.l("Strip0xK(true, s) => SafeSub(s, 2, StrLen(s)) @20");
    p.l("Strip0xK(false, s) => s @20");
    let mut nonhex = "x".to_owned();
    for ch in "0123456789abcdefABCDEF".chars() {
        nonhex = format!("StrReplaceAll({nonhex}, \"{ch}\", \"\")");
    }
    p.l(format!("NonHex(x) => {nonhex} @20"));
    p.l("FromHex(c) => FromHexA(StrLen(c), StrLen(NonHex(c)), c) @20");
    p.l("FromHexA(n, k, c) => VNone() @20 if BoolOr(IntEq(n, 0), IntGt(k, 0))");
    p.l("FromHexA(n, k, c) => FromHexK(StrToBase(c, 16)) @20 if BoolAnd(IntGt(n, 0), IntEq(k, 0))");
    p.l(format!(
        "FromHexK(v) => VSome(VU256(v)) @20 if IntLe(v, {MAX256})"
    ));
    p.l(format!("FromHexK(v) => VNone() @20 if IntGt(v, {MAX256})"));
}

fn coercions_and_hooks(p: &mut P) {
    p.l("Co(t, Abr(x)) => Abr(x) @10");
    p.l(format!(
        "Co(TyU256(), VInt(w, n)) => VU256(IntEMod(n, {M256})) @20"
    ));
    p.l("Co(TyInt(), VU256(u)) => VInt(6, u) @20");
    for w in 0..5u8 {
        p.l(format!(
            "Co(TyW({w}), VInt(w2, n)) => VInt({w}, {}) @20",
            mask(w, "n")
        ));
        p.l(format!(
            "Co(TyW({w}), VU256(u)) => VInt({w}, {}) @20",
            mask(w, &format!("IntEMod(u, {P64})"))
        ));
    }
    p.l("Co(TyInt(), VInt(w, n)) => VInt(6, n) @20");
    p.l("Co(TyO(t), VSome(x)) => VSome(Co(t, x)) @20");
    p.l("Co(TyR(a, b), VOk(x)) => VOk(Co(a, x)) @20");
    p.l("Co(TyR(a, b), VErr(x)) => VErr(Co(b, x)) @20");
    p.l("Co(TyT(a, b), VTuple(x, y)) => VTuple(Co(a, x), Co(b, y)) @20");
    p.l("Co(TyL(t), VList(c)) => VList(CoL(t, c)) @20");
    p.l("Co(t, v) => v @owise");
    p.l("CoL(t, LNil()) => LNil() @20");
    for n in 1..4 {
        let mut rhs = "LNil()".to_owned();
        for i in (0..n).rev() {
            rhs = format!("LCons(Co(t, a{i}), {rhs})");
        }
        p.l(format!("CoL(t, {}) => {rhs} @20", cons_n(n, "a", "LNil()")));
    }
    let mut rhs4 = "CoL(t, r)".to_owned();
    for i in (0..4).rev() {
        rhs4 = format!("LCons(Co(t, a{i}), {rhs4})");
    }
    p.l(format!("CoL(t, {}) => {rhs4} @20", cons_n(4, "a", "r")));
    p.l("Seq(Abr(x), r) => Abr(x) @10");
    p.l("Seq(a, r) => r @20");
    p.l("WCtor(e, v, Abr(x)) => Abr(x) @10");
    p.l("WCtor(e, v, c) => VCtor(e, v, c) @20");

    p.l("HookFind(HNil(), ns, op, as) => VNone() @20");
    p.l("HookFind(HBind(hk, o, a, r, rest), ns, op, as) => HookFindK(BoolAnd(BoolAnd(StrEq(hk, ns), StrEq(o, op)), LEq(a, as)), VSome(r), HookFind(rest, ns, op, as)) @20");
    p.l("HookFindK(true, x, y) => x @20");
    p.l("HookFindK(false, x, y) => y @20");
    p.l("HAppend(Abr(x), h) => Abr(x) @10");
    p.l("HAppend(HNil(), h) => h @20");
    p.l("IT(Abr(Refused(c))) => Abr(Refused(c)) @10");
    p.l(format!("IT(Abr(x)) => {} @11", rf("init-tape-eval-error")));
    p.l("IT(v) => v @20");
    p.l("InvK(StepStuck()) => Abr(Refused(\"input-rule-not-enabled\")) @20");
    p.l("InvK(x) => x @owise");
    p.l("HAppend(HBind(a, b, c, e, r), h) => HBind(a, b, c, e, HAppend(r, h)) @20");
    p.l("HB(hk, op, Abr(Refused(c)), r, t) => Abr(Refused(c)) @10");
    p.l(format!(
        "HB(hk, op, Abr(x), r, t) => {} @11",
        rf("hook-arg-error")
    ));
    p.l("HB(hk, op, a, Abr(Refused(c)), t) => Abr(Refused(c)) @12");
    p.l(format!(
        "HB(hk, op, a, Abr(x), t) => {} @13",
        rf("hook-res-error")
    ));
    p.l("HB(hk, op, a, r, Abr(x)) => Abr(x) @14");
    p.l("HB(hk, op, a, r, t) => HBind(hk, op, a, r, t) @20");
    p.l("QFall(ns, op, as, h) => QFallK(HookFind(h, ns, op, as), ns, op, as) @20");
    p.l("QFallK(VSome(r), ns, op, as) => r @20");
    p.l("QFallK(VNone(), ns, op, as) => QMiss(ns, op, as) @20");
}

fn qc(p: &mut P, ns: &str, op: &str, args: &[&str], rhs: &str, guard: Option<&str>) {
    let g = guard.map_or(String::new(), |g| format!(" if {g}"));
    p.l(format!(
        "QC(\"{ns}\", \"{op}\", {}, h) => {rhs} @20{g}",
        args_chain(args)
    ));
}

fn qual_call_eqs(p: &mut P) {
    p.l("QC(ns, op, Abr(x), h) => Abr(x) @10");
    p.l("QC(ns, op, as, h) => QFall(ns, op, as, h) @owise");
    p.l(format!(
        "USz(VInt(w, n)) => USzK(BoolAnd(IntGe(n, 0), IntLe(n, {U64MAX})), n) @20"
    ));
    p.l(format!("USz(VU256(n)) => USzK(IntLe(n, {U64MAX}), n) @20"));
    p.l("USzK(true, n) => n @20");
    p.l("USzK(false, n) => -1 @20");
    p.l("USz(v) => -1 @owise");
    p.l("U8Of(VInt(w, n)) => IntEMod(n, 256) @20");
    p.l("U8Of(VU256(n)) => IntEMod(n, 256) @20");
    p.l("U8Of(v) => -1 @owise");

    qc(p, "Map", "empty", &[], "VMap(MNil())", None);
    qc(
        p,
        "Map",
        "insert",
        &["VMap(m)", "k", "v"],
        "VMap(MapIns(m, k, v))",
        None,
    );
    qc(p, "Map", "get", &["VMap(m)", "k"], "MapGet(m, k)", None);
    qc(
        p,
        "Map",
        "get_or",
        &["VMap(m)", "k", "d"],
        "MapGetOr(m, k, d)",
        None,
    );
    qc(
        p,
        "Map",
        "contains",
        &["VMap(m)", "k"],
        "VBool(MapHas(m, k))",
        None,
    );
    qc(
        p,
        "Map",
        "remove",
        &["VMap(m)", "k"],
        "VMap(MapRem(m, k))",
        None,
    );
    qc(
        p,
        "Map",
        "entries",
        &["VMap(m)"],
        "VList(MapEntries(m))",
        None,
    );
    qc(p, "Set", "empty", &[], "VSet(SNil())", None);
    qc(
        p,
        "Set",
        "insert",
        &["VSet(s)", "v"],
        "VSet(SetIns(s, v))",
        None,
    );
    qc(
        p,
        "Set",
        "contains",
        &["VSet(s)", "v"],
        "VBool(SetHas(s, v))",
        None,
    );
    qc(p, "List", "len", &["VList(c)"], "VInt(3, LLen(c))", None);
    qc(
        p,
        "List",
        "push",
        &["VList(c)", "v"],
        "VList(LPush(c, v))",
        None,
    );
    qc(
        p,
        "List",
        "reverse",
        &["VList(c)"],
        "VList(LRev(c, LNil()))",
        None,
    );
    qc(
        p,
        "List",
        "concat",
        &["VList(a)", "VList(b)"],
        "VList(LApp(a, b))",
        None,
    );
    for (op, extra, rhs) in [
        ("get", "", "LGet(c, i)"),
        ("get_or", ", d", "LGetOr(c, i, d)"),
        ("set", ", d", "VList(LSet(c, i, d))"),
        ("take", "", "VList(LTake(c, i))"),
        ("drop", "", "VList(LDrop(c, i))"),
    ] {
        let k = format!("LIdx'{}", super::lower::esc(op));
        p.l(format!("sym {k}(I, V, V, V, V) : V fn"));
        p.l(format!(
            "{k}(i, c, d, as, h) => {rhs} @20 if BoolAnd(IntGe(i, 0), IntLe(i, {U64MAX}))"
        ));
        p.l(format!("{k}(i, c, d, as, h) => QFall(\"List\", \"{op}\", as, h) @20 if BoolOr(IntLt(i, 0), IntGt(i, {U64MAX}))"));
        for idx in ["VInt(wi, i)", "VU256(i)"] {
            let args = if extra.is_empty() {
                format!("LCons(VList(c), LCons({idx}, LNil()))")
            } else {
                format!("LCons(VList(c), LCons({idx}, LCons(d, LNil())))")
            };
            let dv = if extra.is_empty() { "VUnit()" } else { "d" };
            p.l(format!(
                "QC(\"List\", \"{op}\", {args}, h) => {k}(i, c, {dv}, {args}, h) @20"
            ));
        }
    }

    qc(p, "Str", "len", &["VStr(s)"], "VInt(3, StrLen(s))", None);
    qc(
        p,
        "Str",
        "concat",
        &["VStr(a)", "VStr(b)"],
        "VStr(StrConcat(a, b))",
        None,
    );
    qc(
        p,
        "Str",
        "starts_with",
        &["VStr(a)", "VStr(b)"],
        "VBool(StrPre(a, b))",
        None,
    );
    qc(
        p,
        "Str",
        "ends_with",
        &["VStr(a)", "VStr(b)"],
        "VBool(StrSuf(a, b))",
        None,
    );
    qc(
        p,
        "Str",
        "strip_prefix",
        &["VStr(a)", "VStr(b)"],
        "StripPre(StrPre(a, b), a, b)",
        None,
    );
    qc(
        p,
        "Str",
        "strip_suffix",
        &["VStr(a)", "VStr(b)"],
        "StripSuf(StrSuf(a, b), a, b)",
        None,
    );
    p.l("QC(\"Str\", \"slice\", LCons(VStr(s), LCons(x, LCons(y, LNil()))), h) => SliceK(s, USz(x), USz(y), LCons(VStr(s), LCons(x, LCons(y, LNil()))), h) @20");
    p.l("QC(\"Str\", \"byte_at\", LCons(VStr(s), LCons(x, LNil())), h) => ByteAtK(s, USz(x), LCons(VStr(s), LCons(x, LNil())), h) @20");
    qc(
        p,
        "Str",
        "unescape_lit",
        &["VStr(s)"],
        "VStr(Unesc(StripQ(s), 0, \"\"))",
        None,
    );
    for ns in ["Int", "U8", "U16", "U32", "U64", "I64"] {
        qc(p, ns, "to_str", &["VInt(w, n)"], "VStr(IntToStr(n))", None);
    }
    let u256_forms = [
        ("VU256(u)", "u".to_owned()),
        ("VInt(w, n)", format!("IntEMod(n, {M256})")),
    ];
    for (pat, v) in &u256_forms {
        qc(
            p,
            "U256",
            "to_str",
            &[pat],
            &format!("VStr(IntToStr({v}))"),
            None,
        );
        qc(
            p,
            "U256",
            "to_hex",
            &[pat],
            &format!("VStr(Hex64({v}))"),
            None,
        );
    }
    qc(
        p,
        "U256",
        "from_hex",
        &["VStr(s)"],
        "FromHex(StrReplaceAll(Strip0x(s), \"_\", \"\"))",
        None,
    );

    qc(p, "Bytes", "empty", &[], "VBytes(BNil())", None);
    for (pat, v) in [
        ("VInt(w, n)", "IntEMod(n, 256)"),
        ("VU256(n)", "IntEMod(n, 256)"),
    ] {
        qc(
            p,
            "Bytes",
            "from_u8",
            &[pat],
            &format!("VBytes(BCons({v}, BNil()))"),
            None,
        );
    }
    qc(
        p,
        "Bytes",
        "from_list",
        &["VList(c)"],
        "WBytes(BFL(c))",
        None,
    );
    p.l("QC(\"Bytes\", \"zeros\", LCons(x, LNil()), h) => ZerosK(USz(x), LCons(x, LNil()), h) @20");
    p.l("ZerosK(i, as, h) => QFall(\"Bytes\", \"zeros\", as, h) @20 if IntLt(i, 0)");
    p.l("ZerosK(i, as, h) => VBytes(BZeros(i)) @20 if IntGe(i, 0)");
    qc(p, "Bytes", "len", &["VBytes(c)"], "VInt(3, BLen(c))", None);
    p.l("QC(\"Bytes\", \"get\", LCons(VBytes(c), LCons(x, LNil())), h) => BGetK(c, USz(x), LCons(VBytes(c), LCons(x, LNil())), h) @20");
    p.l("BGetK(c, i, as, h) => QFall(\"Bytes\", \"get\", as, h) @20 if IntLt(i, 0)");
    p.l("BGetK(c, i, as, h) => BGet(c, i) @20 if IntGe(i, 0)");
    p.l("QC(\"Bytes\", \"get_or\", LCons(VBytes(c), LCons(x, LCons(y, LNil()))), h) => BGetOrK(c, USz(x), U8Of(y), LCons(VBytes(c), LCons(x, LCons(y, LNil()))), h) @20");
    p.l("BGetOrK(c, i, d, as, h) => QFall(\"Bytes\", \"get_or\", as, h) @20 if BoolOr(IntLt(i, 0), IntLt(d, 0))");
    p.l("BGetOrK(c, i, d, as, h) => VInt(0, BGetOr(c, i, d)) @20 if BoolAnd(IntGe(i, 0), IntGe(d, 0))");
    p.l("QC(\"Bytes\", \"slice\", LCons(VBytes(c), LCons(x, LCons(y, LNil()))), h) => BSliceK(c, USz(x), USz(y), LCons(VBytes(c), LCons(x, LCons(y, LNil()))), h) @20");
    p.l("BSliceK(c, o, l, as, h) => QFall(\"Bytes\", \"slice\", as, h) @20 if BoolOr(IntLt(o, 0), IntLt(l, 0))");
    p.l("BSliceK(c, o, l, as, h) => VBytes(BTake(BDrop(c, IntMin(o, BLen(c))), IntSub(IntMin(IntAdd(IntMin(o, BLen(c)), l), BLen(c)), IntMin(o, BLen(c))))) @20 if BoolAnd(IntGe(o, 0), IntGe(l, 0))");
    qc(
        p,
        "Bytes",
        "concat",
        &["VBytes(a)", "VBytes(b)"],
        "VBytes(BApp(a, b))",
        None,
    );
    qc(
        p,
        "Bytes",
        "to_u256_be",
        &["VBytes(c)"],
        &format!("VU256(IntEMod(BToInt(c, 0), {M256}))"),
        None,
    );
    for (pat, v) in &u256_forms {
        qc(
            p,
            "Bytes",
            "from_u256_be",
            &[pat],
            &format!("VBytes(BFromInt({v}, 32, BNil()))"),
            None,
        );
    }

    let int_forms = [
        ("VInt(w, n)", "n".to_owned()),
        ("VU256(n)", format!("IntEMod(n, {P64})")),
    ];
    for (pat, v) in &int_forms {
        for (ns, src) in [("U8", 0), ("U64", 3)] {
            let v = &mask(src, v);
            qc(
                p,
                ns,
                "to_u32",
                &[pat],
                &format!("VInt(2, {})", mask(2, v)),
                None,
            );
        }
        for (ns, src) in [("U8", 0), ("U16", 1), ("U32", 2), ("I64", 4), ("Int", 6)] {
            let v = &mask(src, v);
            qc(
                p,
                ns,
                "to_u64",
                &[pat],
                &format!("VInt(3, {})", mask(3, v)),
                None,
            );
        }
        qc(
            p,
            "U64",
            "to_i64",
            &[pat],
            &format!("VInt(4, {})", mask(4, v)),
            None,
        );
        for (ns, src) in [("U8", 0), ("U16", 1), ("U32", 2), ("U64", 3), ("I64", 4)] {
            qc(
                p,
                ns,
                "to_int",
                &[pat],
                &format!("VInt(6, {})", mask(src, v)),
                None,
            );
        }
    }
    for ns in ["U32", "U64", "U256"] {
        qc(
            p,
            ns,
            "to_u8",
            &["VInt(w, n)"],
            "VInt(0, IntEMod(n, 256))",
            None,
        );
        qc(
            p,
            ns,
            "to_u8",
            &["VU256(n)"],
            "VInt(0, IntEMod(n, 256))",
            None,
        );
    }
    for (ns, op) in [
        ("U8", "to_u256"),
        ("U64", "to_u256"),
        ("Int", "to_u256"),
        ("U256", "from_u64"),
        ("U256", "from_int"),
    ] {
        for (pat, v) in &u256_forms {
            let raw = match (ns, op) {
                ("U8", _) => mask(0, v),
                ("U64", _) | (_, "from_u64") => mask(3, v),
                _ => v.clone(),
            };
            qc(p, ns, op, &[pat], &format!("VU256({raw})"), None);
        }
    }
    for (pat, v) in &u256_forms {
        qc(
            p,
            "U256",
            "to_u64",
            &[pat],
            &format!("VInt(3, IntEMod({v}, {P64}))"),
            None,
        );
        qc(p, "U256", "to_int", &[pat], &format!("VInt(6, {v})"), None);
    }

    for (w, ns) in ["U8", "U16", "U32", "U64", "I64"].iter().enumerate() {
        let w = u8::try_from(w).unwrap_or(0);
        let Some((lo, hi)) = bounds(w) else { continue };
        let lhs = format!("QC(\"{ns}\", OP, LCons(VInt(w1, a), LCons(VInt(w2, b), LNil())), h)");
        for (name, hook) in [("add", "IntAdd"), ("sub", "IntSub"), ("mul", "IntMul")] {
            let r = format!("{hook}(a, b)");
            let l = lhs.replace("OP", &format!("\"wrapping_{name}\""));
            p.l(format!("{l} => VInt({w}, {}) @20", mask(w, &r)));
            let l = lhs.replace("OP", &format!("\"checked_{name}\""));
            p.l(format!(
                "{l} => VSome(VInt({w}, {r})) @20 if BoolAnd(IntGe({r}, {lo}), IntLe({r}, {hi}))"
            ));
            p.l(format!(
                "{l} => VNone() @20 if BoolOr(IntLt({r}, {lo}), IntGt({r}, {hi}))"
            ));
            let l = lhs.replace("OP", &format!("\"saturating_{name}\""));
            p.l(format!(
                "{l} => VInt({w}, IntMax({lo}, IntMin({hi}, {r}))) @20"
            ));
        }
        for (name, hook) in [("div", "IntEDiv"), ("rem", "IntEMod")] {
            let l = lhs.replace("OP", &format!("\"checked_{name}\""));
            p.l(format!("{l} => VNone() @20 if IntEq(b, 0)"));
            p.l(format!(
                "{l} => CheckedOptQuotient({w}, {hook}(a, b)) @20 if IntNe(b, 0)"
            ));
        }
        for (name, hook) in [("div", "IntTDiv"), ("rem", "IntTMod")] {
            let l = lhs.replace("OP", &format!("\"trunc_{name}\""));
            p.l(format!("{l} => {} @20 if IntEq(b, 0)", rf("div-by-zero")));
            p.l(format!(
                "{l} => CheckedQuotient({w}, {hook}(a, b)) @20 if IntNe(b, 0)"
            ));
        }
        p.l(format!(
            "{} => {} @60",
            lhs.replace("OP", "op"),
            rf("unknown-width-op")
        ));
    }
    {
        let lhs = "QC(\"Int\", OP, LCons(VInt(w1, a), LCons(VInt(w2, b), LNil())), h)";
        for (name, hook) in [("div", "IntEDiv"), ("rem", "IntEMod")] {
            let l = lhs.replace("OP", &format!("\"checked_{name}\""));
            p.l(format!("{l} => VNone() @20 if IntEq(b, 0)"));
            p.l(format!(
                "{l} => CheckedOptQuotient({W_INT}, {hook}(a, b)) @20 if IntNe(b, 0)"
            ));
        }
        for (name, hook) in [("div", "IntTDiv"), ("rem", "IntTMod")] {
            let l = lhs.replace("OP", &format!("\"trunc_{name}\""));
            p.l(format!("{l} => {} @20 if IntEq(b, 0)", rf("div-by-zero")));
            p.l(format!(
                "{l} => CheckedQuotient({W_INT}, {hook}(a, b)) @20 if IntNe(b, 0)"
            ));
        }
    }
    for (pair, a, b) in u256_cases().into_iter().chain(std::iter::once((
        "VInt(wa, a), VInt(wb, b)".to_owned(),
        format!("IntEMod(a, {M256})"),
        format!("IntEMod(b, {M256})"),
    ))) {
        let parts: Vec<&str> = pair.splitn(2, ", V").collect();
        let (pa, pb) = (parts[0].to_owned(), format!("V{}", parts[1]));
        let lhs = format!("QC(\"U256\", OP, LCons({pa}, LCons({pb}, LNil())), h)");
        for (name, hook) in [("add", "IntAdd"), ("sub", "IntSub"), ("mul", "IntMul")] {
            let r = format!("{hook}({a}, {b})");
            let l = lhs.replace("OP", &format!("\"wrapping_{name}\""));
            p.l(format!("{l} => VU256(IntEMod({r}, {M256})) @20"));
            let l = lhs.replace("OP", &format!("\"checked_{name}\""));
            p.l(format!(
                "{l} => VSome(VU256({r})) @20 if BoolAnd(IntGe({r}, 0), IntLe({r}, {MAX256}))"
            ));
            p.l(format!(
                "{l} => VNone() @20 if BoolOr(IntLt({r}, 0), IntGt({r}, {MAX256}))"
            ));
            let l = lhs.replace("OP", &format!("\"saturating_{name}\""));
            p.l(format!(
                "{l} => VU256(IntMax(0, IntMin({MAX256}, {r}))) @20"
            ));
        }
        for (name, hook) in [("div", "IntEDiv"), ("rem", "IntEMod")] {
            let l = lhs.replace("OP", &format!("\"checked_{name}\""));
            p.l(format!("{l} => VNone() @20 if IntEq({b}, 0)"));
            p.l(format!(
                "{l} => VSome(VU256({hook}({a}, {b}))) @20 if IntNe({b}, 0)"
            ));
        }
        for (name, hook) in [("div", "IntTDiv"), ("rem", "IntTMod")] {
            let l = lhs.replace("OP", &format!("\"trunc_{name}\""));
            p.l(format!("{l} => {} @20 if IntEq({b}, 0)", rf("div-by-zero")));
            p.l(format!(
                "{l} => VU256({hook}({a}, {b})) @20 if IntNe({b}, 0)"
            ));
        }
        p.l(format!(
            "{} => {} @60",
            lhs.replace("OP", "op"),
            rf("unknown-width-op")
        ));
    }
    fixed_width_eqs(p);
    let _ = writeln!(p.0);
}

/// `2^255`.
const HALF256: &str =
    "57896044618658097711785492504343953926634992332820282019728792003956564819968";

fn fixed_width_eqs(p: &mut P) {
    p.l("FwSgn(n, a) => a @20 if IntLt(a, IntShl(1, IntSub(n, 1)))");
    p.l("FwSgn(n, a) => IntSub(a, IntShl(1, n)) @20 if IntGe(a, IntShl(1, IntSub(n, 1)))");
    p.l("FwU(n, x) => IntEMod(x, IntShl(1, n)) @20");
    p.l("FwClz(n, a, i) => n @20 if IntLt(i, 0)");
    p.l("FwClz(n, a, i) => IntSub(IntSub(n, 1), i) @20 if BoolAnd(IntGe(i, 0), IntEq(IntAnd(IntShr(a, i), 1), 1))");
    p.l("FwClz(n, a, i) => FwClz(n, a, IntSub(i, 1)) @20 if BoolAnd(IntGe(i, 0), IntNe(IntAnd(IntShr(a, i), 1), 1))");
    p.l("FwCtz(n, a, i) => n @20 if IntGe(i, n)");
    p.l("FwCtz(n, a, i) => i @20 if BoolAnd(IntLt(i, n), IntEq(IntAnd(IntShr(a, i), 1), 1))");
    p.l("FwCtz(n, a, i) => FwCtz(n, a, IntAdd(i, 1)) @20 if BoolAnd(IntLt(i, n), IntNe(IntAnd(IntShr(a, i), 1), 1))");
    p.l("FwPop(a) => 0 @20 if IntEq(a, 0)");
    p.l("FwPop(a) => IntAdd(1, FwPop(IntAnd(a, IntSub(a, 1)))) @20 if IntNe(a, 0)");
    for (w, (ns, bits)) in [("U8", 8_u32), ("U16", 16), ("U32", 32), ("U64", 64)]
        .into_iter()
        .enumerate()
    {
        let half = (1_u128 << (bits - 1)).to_string();
        let maxu = ((1_u128 << bits) - 1).to_string();
        let unary = [("VInt(w1, a)".to_owned(), "a".to_owned())];
        let binary = [(
            "VInt(w1, a), VInt(w2, b)".to_owned(),
            "a".to_owned(),
            "b".to_owned(),
        )];
        let wrap = |x: &str| format!("VInt({w}, {x})");
        fixed_width_family(p, ns, bits, &half, &maxu, &unary, &binary, &wrap);
    }
    let unary = [
        ("VU256(a)".to_owned(), "a".to_owned()),
        ("VInt(wa, a)".to_owned(), format!("IntEMod(a, {M256})")),
    ];
    let binary: Vec<(String, String, String)> = u256_cases()
        .into_iter()
        .chain(std::iter::once((
            "VInt(wa, a), VInt(wb, b)".to_owned(),
            format!("IntEMod(a, {M256})"),
            format!("IntEMod(b, {M256})"),
        )))
        .collect();
    let wrap = |x: &str| format!("VU256({x})");
    fixed_width_family(p, "U256", 256, HALF256, MAX256, &unary, &binary, &wrap);
}

#[expect(
    clippy::too_many_arguments,
    reason = "one equation family per width and operand representation"
)]
fn fixed_width_family(
    p: &mut P,
    ns: &str,
    n: u32,
    half: &str,
    maxu: &str,
    unary: &[(String, String)],
    binary: &[(String, String, String)],
    wrap: &dyn Fn(&str) -> String,
) {
    let sg = |x: &str| format!("FwSgn({n}, {x})");
    let u = |x: &str| format!("FwU({n}, {x})");
    for (pa, a) in unary {
        let lhs = |op: &str| format!("QC(\"{ns}\", \"{op}\", LCons({pa}, LNil()), h)");
        p.l(format!("{} => {} @20", lhs("clz"), wrap(&format!("FwClz({n}, {a}, {})", n - 1))));
        p.l(format!("{} => {} @20", lhs("ctz"), wrap(&format!("FwCtz({n}, {a}, 0)"))));
        p.l(format!("{} => {} @20", lhs("popcnt"), wrap(&format!("FwPop({a})"))));
    }
    for (pair, a, b) in binary {
        let parts: Vec<&str> = pair.splitn(2, ", V").collect();
        let (pa, pb) = (parts[0].to_owned(), format!("V{}", parts.get(1).copied().unwrap_or("")));
        let lhs = |op: &str| format!("QC(\"{ns}\", \"{op}\", LCons({pa}, LCons({pb}, LNil())), h)");
        let rot = |k: &str| u(&format!("IntOr(IntShl({a}, {k}), IntShr({a}, IntSub({n}, {k})))"));
        p.l(format!("{} => {} @20", lhs("rotl"), wrap(&rot(&format!("IntEMod({b}, {n})")))));
        p.l(format!(
            "{} => {} @20",
            lhs("rotr"),
            wrap(&rot(&format!("IntEMod(IntSub({n}, IntEMod({b}, {n})), {n})")))
        ));
        for (op, hook) in [("lt_s", "IntLt"), ("le_s", "IntLe"), ("gt_s", "IntGt"), ("ge_s", "IntGe")] {
            p.l(format!("{} => VBool({hook}({}, {})) @20", lhs(op), sg(a), sg(b)));
        }
        let overflow = format!("BoolAnd(IntEq({a}, {half}), IntEq({b}, {maxu}))");
        let quotient = u(&format!("IntTDiv({}, {})", sg(a), sg(b)));
        let remainder = u(&format!("IntTMod({}, {})", sg(a), sg(b)));
        p.l(format!("{} => {} @20 if IntEq({b}, 0)", lhs("div_s"), rf("div-by-zero")));
        p.l(format!(
            "{} => {} @20 if BoolAnd(IntNe({b}, 0), {overflow})",
            lhs("div_s"),
            rf("signed-div-overflow")
        ));
        p.l(format!(
            "{} => {} @20 if BoolAnd(IntNe({b}, 0), BoolNot({overflow}))",
            lhs("div_s"),
            wrap(&quotient)
        ));
        p.l(format!("{} => VNone() @20 if IntEq({b}, 0)", lhs("checked_div_s")));
        p.l(format!(
            "{} => VNone() @20 if BoolAnd(IntNe({b}, 0), {overflow})",
            lhs("checked_div_s")
        ));
        p.l(format!(
            "{} => VSome({}) @20 if BoolAnd(IntNe({b}, 0), BoolNot({overflow}))",
            lhs("checked_div_s"),
            wrap(&quotient)
        ));
        p.l(format!("{} => {} @20 if IntEq({b}, 0)", lhs("rem_s"), rf("div-by-zero")));
        p.l(format!("{} => {} @20 if IntNe({b}, 0)", lhs("rem_s"), wrap(&remainder)));
        p.l(format!("{} => VNone() @20 if IntEq({b}, 0)", lhs("checked_rem_s")));
        p.l(format!(
            "{} => VSome({}) @20 if IntNe({b}, 0)",
            lhs("checked_rem_s"),
            wrap(&remainder)
        ));
        p.l(format!(
            "{} => {} @20",
            lhs("shr_s_masked"),
            wrap(&u(&format!("IntShr({}, IntEMod({b}, {n}))", sg(a))))
        ));
        p.l(format!(
            "{} => {} @20",
            lhs("shr_s_sat"),
            wrap(&u(&format!("IntShr({}, IntMin({b}, {}))", sg(a), n - 1)))
        ));
        p.l(format!("{} => {} @20 if IntEq({b}, 0)", lhs("sext"), rf("sext-zero-width")));
        p.l(format!("{} => {} @20 if IntGe({b}, {n})", lhs("sext"), wrap(a)));
        p.l(format!(
            "{} => {} @20 if BoolAnd(IntGt({b}, 0), IntLt({b}, {n}))",
            lhs("sext"),
            wrap(&u(&format!("FwSgn({b}, IntEMod({a}, IntShl(1, {b})))")))
        ));
    }
}

/// Symbol of the dispatcher specialised to one statically known `ns::op`.
#[must_use]
pub fn qc_symbol(ns: &str, op: &str) -> String {
    format!("QC'{}'{}", super::lower::esc(ns), super::lower::esc(op))
}

fn literal_key(rest: &str) -> Option<(String, String, &str)> {
    let rest = rest.strip_prefix('"')?;
    let (ns, rest) = rest.split_once('"')?;
    let rest = rest.strip_prefix(", \"")?;
    let (op, rest) = rest.split_once('"')?;
    let rest = rest.strip_prefix(", ")?;
    Some((ns.to_owned(), op.to_owned(), rest))
}

pub(crate) const CONSTRUCTOR_FALLBACK: &str = "QMiss(ns, op, as) => VCtor(ns, op, as) @owise";

fn qual_calls(p: &mut P) {
    let mut raw = P(String::new());
    qual_call_eqs(&mut raw);
    let mut keys: std::collections::BTreeSet<(String, String)> = std::collections::BTreeSet::new();
    let mut catch_alls: Vec<(String, String)> = Vec::new();
    let mut specific = Vec::new();
    for line in raw.0.lines() {
        let Some(rest) = line.strip_prefix("QC(") else {
            p.l(line);
            continue;
        };
        if let Some((ns, op, tail)) = literal_key(rest) {
            specific.push(format!("{}({tail}", qc_symbol(&ns, &op)));
            keys.insert((ns, op));
        } else if let Some(tail) = rest
            .strip_prefix('"')
            .and_then(|r| r.split_once("\", op, "))
        {
            catch_alls.push((tail.0.to_owned(), tail.1.to_owned()));
            p.l(line);
        } else {
            p.l(line);
        }
    }
    for (ns, op) in &keys {
        let sym = qc_symbol(ns, op);
        p.l(format!("sym {sym}(V, V) : V fn"));
        p.l(format!("{sym}(Abr(x), h) => Abr(x) @10"));
        p.l(format!(
            "{sym}(as, h) => QFall(\"{ns}\", \"{op}\", as, h) @owise"
        ));
        for (cns, tail) in &catch_alls {
            if cns == ns {
                p.l(format!("{sym}({tail}"));
            }
        }
    }
    for line in specific {
        p.l(line);
    }
}

/// Sort declarations opening the frozen `KAYO-PRELUDE` module
/// (or `KAYO-SPEC` under `KoreProfile::StrictExpression`).
pub const SORTS: &str = "  sort SortVal{} []
  hooked-sort SortInt{} [hook{}(\"INT.Int\"), hasDomainValues{}()]
  hooked-sort SortBool{} [hook{}(\"BOOL.Bool\"), hasDomainValues{}()]
  hooked-sort SortString{} [hook{}(\"STRING.String\"), hasDomainValues{}()]
";

/// Compile the prelude into a fresh DSL unit.
///
/// # Errors
///
/// Returns the first malformed or ill-sorted prelude line (a generator bug).
pub fn prelude_unit() -> Result<super::kdsl::Unit, String> {
    let mut u = super::kdsl::Unit::default();
    u.feed(&prelude_dsl())?;
    Ok(u)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[expect(clippy::disallowed_methods, reason = "leaf crate without kayo-process; test output location")]
    fn prelude_renders_valid_kore() {
        let u = prelude_unit().expect("prelude compiles");
        let def = format!(
            "[]\nmodule KAYO-SPEC\n{SORTS}{}endmodule []\n",
            u.render_module_body()
        );
        if let Ok(dir) = std::env::var("KAYO_PRELUDE_DUMP") {
            std::fs::write(format!("{dir}/prelude.kore"), &def).expect("dump");
        }
        let parsed = kayo_kore::parse_definition(&def).expect("parses");
        kayo_kore::validate_definition(&parsed).expect("validates");
    }
}
