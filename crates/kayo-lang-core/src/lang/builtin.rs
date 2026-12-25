use super::core_ir::{FloatWidth, IntWidth};
use serde::Serialize;
/// Standard operations resolved once at the boundary of the core.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum BuiltinOp {
    /// `Map::empty` operation.
    MapEmpty,
    /// `Map::insert` operation.
    MapInsert,
    /// `Map::get` operation.
    MapGet,
    /// `Map::get_or` operation.
    MapGetOr,
    /// `Map::contains` operation.
    MapContains,
    /// `Map::remove` operation.
    MapRemove,
    /// `Map::entries` operation.
    MapEntries,
    /// `Set::empty` operation.
    SetEmpty,
    /// `Set::insert` operation.
    SetInsert,
    /// `Set::contains` operation.
    SetContains,
    /// `List::len` operation.
    ListLen,
    /// `List::push` operation.
    ListPush,
    /// `List::get` operation.
    ListGet,
    /// `List::get_or` operation.
    ListGetOr,
    /// `List::set` operation.
    ListSet,
    /// `List::take` operation.
    ListTake,
    /// `List::drop` operation.
    ListDrop,
    /// `List::reverse` operation.
    ListReverse,
    /// `List::concat` operation.
    ListConcat,
    /// `Str::len` operation.
    StrLen,
    /// `Str::concat` operation.
    StrConcat,
    /// `Str::starts_with` operation.
    StrStartsWith,
    /// `Str::ends_with` operation.
    StrEndsWith,
    /// `Str::strip_prefix` operation.
    StrStripPrefix,
    /// `Str::strip_suffix` operation.
    StrStripSuffix,
    /// `Str::slice` operation.
    StrSlice,
    /// `Str::byte_at` operation.
    StrByteAt,
    /// `Str::unescape_lit` operation.
    StrUnescapeLit,
    /// `Bytes::empty` operation.
    BytesEmpty,
    /// `Bytes::from_u8` operation.
    BytesFromU8,
    /// `Bytes::from_list` operation.
    BytesFromList,
    /// `Bytes::zeros` operation.
    BytesZeros,
    /// `Bytes::len` operation.
    BytesLen,
    /// `Bytes::get` operation.
    BytesGet,
    /// `Bytes::get_or` operation.
    BytesGetOr,
    /// `Bytes::slice` operation.
    BytesSlice,
    /// `Bytes::concat` operation.
    BytesConcat,
    /// `Bytes::to_u256_be` operation.
    BytesToU256Be,
    /// `Bytes::from_u256_be` operation.
    BytesFromU256Be,
    /// `U256::to_hex` operation.
    U256ToHex,
    /// `U256::from_hex` operation.
    U256FromHex,
    /// `Int::wrapping_add` operation.
    IntWrappingAdd(IntWidth),
    /// `Int::wrapping_sub` operation.
    IntWrappingSub(IntWidth),
    /// `Int::wrapping_mul` operation.
    IntWrappingMul(IntWidth),
    /// `Int::checked_add` operation.
    IntCheckedAdd(IntWidth),
    /// `Int::checked_sub` operation.
    IntCheckedSub(IntWidth),
    /// `Int::checked_mul` operation.
    IntCheckedMul(IntWidth),
    /// `Int::checked_div` operation.
    IntCheckedDiv(IntWidth),
    /// `Int::checked_rem` operation.
    IntCheckedRem(IntWidth),
    /// `Int::trunc_div` operation.
    IntTruncDiv(IntWidth),
    /// `Int::trunc_rem` operation.
    IntTruncRem(IntWidth),
    /// `Int::saturating_add` operation.
    IntSaturatingAdd(IntWidth),
    /// `Int::saturating_sub` operation.
    IntSaturatingSub(IntWidth),
    /// `Int::saturating_mul` operation.
    IntSaturatingMul(IntWidth),
    /// `Int::to_str` operation.
    IntToStr(IntWidth),
    /// Convert between two integer widths.
    IntCast(IntWidth, IntWidth),
    /// `F32::from_bits` / `F64::from_bits` (canonicalizes NaN).
    FloatFromBits(FloatWidth),
    /// `F32::to_bits` / `F64::to_bits`.
    FloatToBits(FloatWidth),
    /// `F32::is_nan` / `F64::is_nan`.
    FloatIsNaN(FloatWidth),
    /// `F32::is_infinite` / `F64::is_infinite`.
    FloatIsInfinite(FloatWidth),
    /// `F32::neg` / `F64::neg`.
    FloatNeg(FloatWidth),
    /// `F32::abs` / `F64::abs`.
    FloatAbs(FloatWidth),
    /// `F32::add` / `F64::add`.
    FloatAdd(FloatWidth),
    /// `F32::sub` / `F64::sub`.
    FloatSub(FloatWidth),
    /// `F32::mul` / `F64::mul`.
    FloatMul(FloatWidth),
    /// `F32::div` / `F64::div`.
    FloatDiv(FloatWidth),
    /// `F32::rem` / `F64::rem`.
    FloatRem(FloatWidth),
    /// `F32::sqrt` / `F64::sqrt`.
    FloatSqrt(FloatWidth),
    /// `F32::ieee_eq` / `F64::ieee_eq`.
    FloatIeeeEq(FloatWidth),
    /// `F32::ieee_lt` / `F64::ieee_lt`.
    FloatIeeeLt(FloatWidth),
    /// `F32::ieee_le` / `F64::ieee_le`.
    FloatIeeeLe(FloatWidth),
    /// `F32::ieee_gt` / `F64::ieee_gt`.
    FloatIeeeGt(FloatWidth),
    /// `F32::ieee_ge` / `F64::ieee_ge`.
    FloatIeeeGe(FloatWidth),
    /// `F32::to_f64` / `F64::to_f32`.
    FloatCast(FloatWidth, FloatWidth),
    /// Read the source extent stored in a concrete syntax tree.
    SpanOf,
    /// `SyntaxArena::root` — root node ID in a flat read-only CST arena.
    SyntaxArenaRoot,
    /// `SyntaxArena::node_count` — total node count in a flat read-only CST arena.
    SyntaxArenaNodeCount,
    /// `SyntaxArena::node_kind` — kind name of a node in a flat read-only CST arena.
    SyntaxArenaNodeKind,
    /// `SyntaxArena::node_is_leaf` — whether a node is a leaf token.
    SyntaxArenaNodeIsLeaf,
    /// `SyntaxArena::node_span` — trimmed source `Span` of a node.
    SyntaxArenaNodeSpan,
    /// `SyntaxArena::children` — ordered direct child node IDs of a node.
    SyntaxArenaChildren,
    /// `SyntaxArena::child_count` — direct child count of a node.
    SyntaxArenaChildCount,
    /// `SyntaxArena::child_at` — `O(1)` indexed direct child lookup.
    SyntaxArenaChildAt,
    /// `SyntaxArena::leaf_text` — raw non-trivia text slice of a leaf node.
    SyntaxArenaLeafText,
    /// `SyntaxArena::source` — backing source text of a flat read-only CST arena.
    SyntaxArenaSource,
    /// `W::clz` count of leading zero bits.
    IntClz(IntWidth),
    /// `W::ctz` count of trailing zero bits.
    IntCtz(IntWidth),
    /// `W::popcnt` count of one bits.
    IntPopcnt(IntWidth),
    /// `W::rotl` rotate left by `k mod N`.
    IntRotl(IntWidth),
    /// `W::rotr` rotate right by `k mod N`.
    IntRotr(IntWidth),
    /// `W::lt_s` two's-complement signed less-than.
    IntLtS(IntWidth),
    /// `W::le_s` two's-complement signed less-or-equal.
    IntLeS(IntWidth),
    /// `W::gt_s` two's-complement signed greater-than.
    IntGtS(IntWidth),
    /// `W::ge_s` two's-complement signed greater-or-equal.
    IntGeS(IntWidth),
    /// `W::div_s` truncating signed division (refuses `div-by-zero` and `signed-div-overflow`).
    IntDivS(IntWidth),
    /// `W::rem_s` truncating signed remainder (refuses `div-by-zero`; `rem_s(MIN, -1) = 0`).
    IntRemS(IntWidth),
    /// `W::checked_div_s` signed division returning `Option`.
    IntCheckedDivS(IntWidth),
    /// `W::checked_rem_s` signed remainder returning `Option`.
    IntCheckedRemS(IntWidth),
    /// `W::shr_s_masked` arithmetic shift right by `k mod N`.
    IntShrSMasked(IntWidth),
    /// `W::shr_s_sat` arithmetic shift right by `min(k, N - 1)`.
    IntShrSSat(IntWidth),
    /// `W::sext` sign-extend from the low `n` bits (refuses `sext-zero-width`).
    IntSext(IntWidth),
}
impl BuiltinOp {
    #[expect(clippy::too_many_lines, reason = "exhaustive builtin namespace lookup")]
    pub(crate) fn resolve(ns: &str, op: &str) -> Option<Self> {
        Some(match (ns, op) {
            ("Map", "empty") => Self::MapEmpty,
            ("Map", "insert") => Self::MapInsert,
            ("Map", "get") => Self::MapGet,
            ("Map", "get_or") => Self::MapGetOr,
            ("Map", "contains") => Self::MapContains,
            ("Map", "remove") => Self::MapRemove,
            ("Map", "entries") => Self::MapEntries,
            ("Set", "empty") => Self::SetEmpty,
            ("Set", "insert") => Self::SetInsert,
            ("Set", "contains") => Self::SetContains,
            ("List", "len") => Self::ListLen,
            ("List", "push") => Self::ListPush,
            ("List", "get") => Self::ListGet,
            ("List", "get_or") => Self::ListGetOr,
            ("List", "set") => Self::ListSet,
            ("List", "take") => Self::ListTake,
            ("List", "drop") => Self::ListDrop,
            ("List", "reverse") => Self::ListReverse,
            ("List", "concat") => Self::ListConcat,
            ("Str", "len") => Self::StrLen,
            ("Str", "concat") => Self::StrConcat,
            ("Str", "starts_with") => Self::StrStartsWith,
            ("Str", "ends_with") => Self::StrEndsWith,
            ("Str", "strip_prefix") => Self::StrStripPrefix,
            ("Str", "strip_suffix") => Self::StrStripSuffix,
            ("Str", "slice") => Self::StrSlice,
            ("Str", "byte_at") => Self::StrByteAt,
            ("Str", "unescape_lit") => Self::StrUnescapeLit,
            ("Bytes", "empty") => Self::BytesEmpty,
            ("Bytes", "from_u8") => Self::BytesFromU8,
            ("Bytes", "from_list") => Self::BytesFromList,
            ("Bytes", "zeros") => Self::BytesZeros,
            ("Bytes", "len") => Self::BytesLen,
            ("Bytes", "get") => Self::BytesGet,
            ("Bytes", "get_or") => Self::BytesGetOr,
            ("Bytes", "slice") => Self::BytesSlice,
            ("Bytes", "concat") => Self::BytesConcat,
            ("Bytes", "to_u256_be") => Self::BytesToU256Be,
            ("Bytes", "from_u256_be") => Self::BytesFromU256Be,
            ("U256", "to_hex") => Self::U256ToHex,
            ("U256", "from_hex") => Self::U256FromHex,
            ("SyntaxArena", "root") => Self::SyntaxArenaRoot,
            ("SyntaxArena", "node_count") => Self::SyntaxArenaNodeCount,
            ("SyntaxArena", "node_kind") => Self::SyntaxArenaNodeKind,
            ("SyntaxArena", "node_is_leaf") => Self::SyntaxArenaNodeIsLeaf,
            ("SyntaxArena", "node_span") => Self::SyntaxArenaNodeSpan,
            ("SyntaxArena", "children") => Self::SyntaxArenaChildren,
            ("SyntaxArena", "child_count") => Self::SyntaxArenaChildCount,
            ("SyntaxArena", "child_at") => Self::SyntaxArenaChildAt,
            ("SyntaxArena", "leaf_text") => Self::SyntaxArenaLeafText,
            ("SyntaxArena", "source") => Self::SyntaxArenaSource,

            _ => {
                if let Some(fw) = FloatWidth::from_namespace(ns) {
                    return match (fw, op) {
                        (FloatWidth::F32, "to_f64") => {
                            Some(Self::FloatCast(FloatWidth::F32, FloatWidth::F64))
                        }
                        (FloatWidth::F64, "to_f32") => {
                            Some(Self::FloatCast(FloatWidth::F64, FloatWidth::F32))
                        }
                        (_, "from_bits") => Some(Self::FloatFromBits(fw)),
                        (_, "to_bits") => Some(Self::FloatToBits(fw)),
                        (_, "is_nan") => Some(Self::FloatIsNaN(fw)),
                        (_, "is_infinite") => Some(Self::FloatIsInfinite(fw)),
                        (_, "neg") => Some(Self::FloatNeg(fw)),
                        (_, "abs") => Some(Self::FloatAbs(fw)),
                        (_, "add") => Some(Self::FloatAdd(fw)),
                        (_, "sub") => Some(Self::FloatSub(fw)),
                        (_, "mul") => Some(Self::FloatMul(fw)),
                        (_, "div") => Some(Self::FloatDiv(fw)),
                        (_, "rem") => Some(Self::FloatRem(fw)),
                        (_, "sqrt") => Some(Self::FloatSqrt(fw)),
                        (_, "ieee_eq") => Some(Self::FloatIeeeEq(fw)),
                        (_, "ieee_lt") => Some(Self::FloatIeeeLt(fw)),
                        (_, "ieee_le") => Some(Self::FloatIeeeLe(fw)),
                        (_, "ieee_gt") => Some(Self::FloatIeeeGt(fw)),
                        (_, "ieee_ge") => Some(Self::FloatIeeeGe(fw)),
                        _ => None,
                    };
                }
                if let Some((src, dst)) = IntWidth::conversion(ns, op) {
                    return Some(Self::IntCast(
                        IntWidth::from_type(&src),
                        IntWidth::from_type(&dst),
                    ));
                }
                let w = if ns == "Int" {
                    IntWidth::Int
                } else {
                    IntWidth::from_namespace(ns)?
                };
                match op {
                    "wrapping_add" => Self::IntWrappingAdd(w),
                    "wrapping_sub" => Self::IntWrappingSub(w),
                    "wrapping_mul" => Self::IntWrappingMul(w),
                    "checked_add" => Self::IntCheckedAdd(w),
                    "checked_sub" => Self::IntCheckedSub(w),
                    "checked_mul" => Self::IntCheckedMul(w),
                    "checked_div" => Self::IntCheckedDiv(w),
                    "checked_rem" => Self::IntCheckedRem(w),
                    "trunc_div" => Self::IntTruncDiv(w),
                    "trunc_rem" => Self::IntTruncRem(w),
                    "saturating_add" => Self::IntSaturatingAdd(w),
                    "saturating_sub" => Self::IntSaturatingSub(w),
                    "saturating_mul" => Self::IntSaturatingMul(w),
                    "to_str" => Self::IntToStr(w),
                    _ if w.supports_fixed_width_bits() => match op {
                        "clz" => Self::IntClz(w),
                        "ctz" => Self::IntCtz(w),
                        "popcnt" => Self::IntPopcnt(w),
                        "rotl" => Self::IntRotl(w),
                        "rotr" => Self::IntRotr(w),
                        "lt_s" => Self::IntLtS(w),
                        "le_s" => Self::IntLeS(w),
                        "gt_s" => Self::IntGtS(w),
                        "ge_s" => Self::IntGeS(w),
                        "div_s" => Self::IntDivS(w),
                        "rem_s" => Self::IntRemS(w),
                        "checked_div_s" => Self::IntCheckedDivS(w),
                        "checked_rem_s" => Self::IntCheckedRemS(w),
                        "shr_s_masked" => Self::IntShrSMasked(w),
                        "shr_s_sat" => Self::IntShrSSat(w),
                        "sext" => Self::IntSext(w),
                        _ => return None,
                    },
                    _ => return None,
                }
            }
        })
    }

    /// Whether this builtin is one of the two's-complement fixed-width bit operations.
    #[must_use]
    pub const fn is_fixed_width_bit_op(self) -> bool {
        self.fixed_width_bit_op().is_some()
    }

    /// Width of a two's-complement fixed-width bit operation.
    #[must_use]
    pub const fn fixed_width_bit_op(self) -> Option<IntWidth> {
        match self {
            Self::IntClz(w)
            | Self::IntCtz(w)
            | Self::IntPopcnt(w)
            | Self::IntRotl(w)
            | Self::IntRotr(w)
            | Self::IntLtS(w)
            | Self::IntLeS(w)
            | Self::IntGtS(w)
            | Self::IntGeS(w)
            | Self::IntDivS(w)
            | Self::IntRemS(w)
            | Self::IntCheckedDivS(w)
            | Self::IntCheckedRemS(w)
            | Self::IntShrSMasked(w)
            | Self::IntShrSSat(w)
            | Self::IntSext(w) => Some(w),
            _ => None,
        }
    }

    /// Surface operation name (`clz`, `div_s`, ...) of a fixed-width bit operation.
    #[must_use]
    pub const fn fixed_width_op_name(self) -> Option<&'static str> {
        Some(match self {
            Self::IntClz(_) => "clz",
            Self::IntCtz(_) => "ctz",
            Self::IntPopcnt(_) => "popcnt",
            Self::IntRotl(_) => "rotl",
            Self::IntRotr(_) => "rotr",
            Self::IntLtS(_) => "lt_s",
            Self::IntLeS(_) => "le_s",
            Self::IntGtS(_) => "gt_s",
            Self::IntGeS(_) => "ge_s",
            Self::IntDivS(_) => "div_s",
            Self::IntRemS(_) => "rem_s",
            Self::IntCheckedDivS(_) => "checked_div_s",
            Self::IntCheckedRemS(_) => "checked_rem_s",
            Self::IntShrSMasked(_) => "shr_s_masked",
            Self::IntShrSSat(_) => "shr_s_sat",
            Self::IntSext(_) => "sext",
            _ => return None,
        })
    }
}

/// Surface names of the two's-complement fixed-width bit operations.
pub const FIXED_WIDTH_BIT_OPS: &[&str] = &[
    "clz",
    "ctz",
    "popcnt",
    "rotl",
    "rotr",
    "lt_s",
    "le_s",
    "gt_s",
    "ge_s",
    "div_s",
    "rem_s",
    "checked_div_s",
    "checked_rem_s",
    "shr_s_masked",
    "shr_s_sat",
    "sext",
];

impl IntWidth {
    /// Whether the two's-complement fixed-width bit operations are defined on this width.
    #[must_use]
    pub const fn supports_fixed_width_bits(self) -> bool {
        matches!(self, Self::U8 | Self::U16 | Self::U32 | Self::U64 | Self::U256)
    }
}
impl IntWidth {
    #[doc(hidden)]
    #[must_use]
    pub fn repr(self) -> super::ast::TypeExpr {
        super::typed_ir::Ty::Int(self).surface()
    }
}
impl BuiltinOp {
    #[doc(hidden)]
    #[must_use]
    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive match over BuiltinOp variants"
    )]
    pub const fn width(self) -> Option<IntWidth> {
        match self {
            Self::IntWrappingAdd(w)
            | Self::IntWrappingSub(w)
            | Self::IntWrappingMul(w)
            | Self::IntCheckedAdd(w)
            | Self::IntCheckedSub(w)
            | Self::IntCheckedMul(w)
            | Self::IntCheckedDiv(w)
            | Self::IntCheckedRem(w)
            | Self::IntTruncDiv(w)
            | Self::IntTruncRem(w)
            | Self::IntSaturatingAdd(w)
            | Self::IntSaturatingSub(w)
            | Self::IntSaturatingMul(w)
            | Self::IntToStr(w)
            | Self::IntCast(w, _)
            | Self::IntClz(w)
            | Self::IntCtz(w)
            | Self::IntPopcnt(w)
            | Self::IntRotl(w)
            | Self::IntRotr(w)
            | Self::IntLtS(w)
            | Self::IntLeS(w)
            | Self::IntGtS(w)
            | Self::IntGeS(w)
            | Self::IntDivS(w)
            | Self::IntRemS(w)
            | Self::IntCheckedDivS(w)
            | Self::IntCheckedRemS(w)
            | Self::IntShrSMasked(w)
            | Self::IntShrSSat(w)
            | Self::IntSext(w) => Some(w),
            Self::U256ToHex | Self::U256FromHex => Some(IntWidth::U256),
            Self::MapEmpty
            | Self::MapInsert
            | Self::MapGet
            | Self::MapGetOr
            | Self::MapContains
            | Self::MapRemove
            | Self::MapEntries
            | Self::SetEmpty
            | Self::SetInsert
            | Self::SetContains
            | Self::ListLen
            | Self::ListPush
            | Self::ListGet
            | Self::ListGetOr
            | Self::ListSet
            | Self::ListTake
            | Self::ListDrop
            | Self::ListReverse
            | Self::ListConcat
            | Self::StrLen
            | Self::StrConcat
            | Self::StrStartsWith
            | Self::StrEndsWith
            | Self::StrStripPrefix
            | Self::StrStripSuffix
            | Self::StrSlice
            | Self::StrByteAt
            | Self::StrUnescapeLit
            | Self::BytesEmpty
            | Self::BytesFromU8
            | Self::BytesFromList
            | Self::BytesZeros
            | Self::BytesLen
            | Self::BytesGet
            | Self::BytesGetOr
            | Self::BytesSlice
            | Self::BytesConcat
            | Self::BytesToU256Be
            | Self::BytesFromU256Be
            | Self::FloatFromBits(_)
            | Self::FloatToBits(_)
            | Self::FloatIsNaN(_)
            | Self::FloatIsInfinite(_)
            | Self::FloatNeg(_)
            | Self::FloatAbs(_)
            | Self::FloatAdd(_)
            | Self::FloatSub(_)
            | Self::FloatMul(_)
            | Self::FloatDiv(_)
            | Self::FloatRem(_)
            | Self::FloatSqrt(_)
            | Self::FloatIeeeEq(_)
            | Self::FloatIeeeLt(_)
            | Self::FloatIeeeLe(_)
            | Self::FloatIeeeGt(_)
            | Self::FloatIeeeGe(_)
            | Self::FloatCast(_, _)
            | Self::SpanOf
            | Self::SyntaxArenaRoot
            | Self::SyntaxArenaNodeCount
            | Self::SyntaxArenaNodeKind
            | Self::SyntaxArenaNodeIsLeaf
            | Self::SyntaxArenaNodeSpan
            | Self::SyntaxArenaChildren
            | Self::SyntaxArenaChildCount
            | Self::SyntaxArenaChildAt
            | Self::SyntaxArenaLeafText
            | Self::SyntaxArenaSource => None,
        }
    }
}
