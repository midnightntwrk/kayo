//! Exact integers and deterministic IEEE-754 floats shared by the evaluator and emitted native programs.
#![forbid(unsafe_code)]
#![no_std]
extern crate alloc;

pub mod float;
pub mod u256;
pub use float::{KayoF32, KayoF64};
pub use u256::KayoU256;

use alloc::{boxed::Box, string::String, sync::Arc, vec, vec::Vec};
use core::{
    cmp::Ordering,
    fmt,
    ops::{Add, Mul, Neg, Sub},
    str::FromStr,
};

/// A signed integer in canonical form.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum KayoInt {
    /// Values representable without allocation.
    Small(i128),
    /// Values outside the signed 128-bit range.
    Big(Box<BigInt>),
}

/// Nonzero sign-magnitude integer with little-endian base 2^64 digits.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct BigInt {
    negative: bool,
    digits: Vec<u64>,
}

fn trim(d: &mut Vec<u64>) {
    while d.last() == Some(&0) {
        d.pop();
    }
}

fn compare(a: &[u64], b: &[u64]) -> Ordering {
    a.len()
        .cmp(&b.len())
        .then_with(|| a.iter().rev().cmp(b.iter().rev()))
}

fn subtract(a: &mut Vec<u64>, b: &[u64]) {
    let mut borrow = false;
    for (i, x) in a.iter_mut().enumerate() {
        let (v, first) = x.overflowing_sub(b.get(i).copied().unwrap_or(0));
        (*x, borrow) = v.overflowing_sub(u64::from(borrow));
        borrow |= first;
    }
    debug_assert!(!borrow);
    trim(a);
}

impl KayoInt {
    /// Construct an inline integer.
    #[must_use]
    pub const fn from_i128(v: i128) -> Self {
        Self::Small(v)
    }

    #[expect(
        clippy::cast_possible_wrap,
        reason = "the magnitude is checked against each signed limit"
    )]
    fn new(negative: bool, mut digits: Vec<u64>) -> Self {
        trim(&mut digits);
        if digits.len() <= 2 {
            let n = u128::from(digits.first().copied().unwrap_or(0))
                | (u128::from(digits.get(1).copied().unwrap_or(0)) << 64);
            if n <= i128::MAX as u128 + u128::from(negative) {
                return Self::Small(if negative {
                    (n as i128).wrapping_neg()
                } else {
                    n as i128
                });
            }
        }
        Self::Big(Box::new(BigInt { negative, digits }))
    }

    /// Whether the integer is negative.
    #[must_use]
    pub fn negative(&self) -> bool {
        match self {
            Self::Small(n) => *n < 0,
            Self::Big(n) => n.negative,
        }
    }

    /// Number of 64-bit magnitude limbs (`0` for zero).
    #[must_use]
    pub fn limb_count(&self) -> usize {
        match self {
            Self::Small(0) => 0,
            Self::Small(v) => {
                if v.unsigned_abs() <= u128::from(u64::MAX) {
                    1
                } else {
                    2
                }
            }
            Self::Big(b) => b.digits.len(),
        }
    }

    #[expect(clippy::cast_possible_truncation, reason = "split into two limbs")]
    fn parts(self) -> (bool, Vec<u64>) {
        match self {
            Self::Small(n) => {
                let v = n.unsigned_abs();
                let mut d = vec![v as u64, (v >> 64) as u64];
                trim(&mut d);
                (n < 0, d)
            }
            Self::Big(n) => (n.negative, n.digits),
        }
    }

    /// Construct from a full unsigned 256-bit value.
    #[must_use]
    pub fn from_words(words: [u64; 4]) -> Self {
        Self::new(false, words.to_vec())
    }

    /// Low 256 bits in two's complement for explicit modular casts.
    #[must_use]
    pub fn words(&self) -> [u64; 4] {
        let mut out = [0; 4];
        let (negative, d) = self.clone().parts();
        let count = d.len().min(4);
        out[..count].copy_from_slice(&d[..count]);
        if negative {
            let mut carry = true;
            for x in &mut out {
                (*x, carry) = (!*x).overflowing_add(u64::from(carry));
            }
        }
        out
    }

    /// Exact unsigned 256-bit conversion, rejecting either out-of-range direction.
    #[must_use]
    pub fn checked_words(&self) -> Option<[u64; 4]> {
        (!self.negative() && !matches!(self, Self::Big(b) if b.digits.len() > 4))
            .then(|| self.words())
    }

    /// Low word of a modular cast.
    #[must_use]
    #[expect(
        clippy::cast_possible_truncation,
        clippy::cast_sign_loss,
        reason = "modulo 2^64"
    )]
    pub fn low(&self) -> u64 {
        match self {
            Self::Small(n) => *n as u64,
            Self::Big(b) if b.negative => b.digits[0].wrapping_neg(),
            Self::Big(b) => b.digits[0],
        }
    }

    /// Parse an unsigned digit string in bases 2 through 36.
    ///
    /// Signs are rejected so that callers which strip their own sign cannot accept `--1`,
    /// `-+1`, or `-0x-1`.
    #[must_use]
    pub fn from_str_radix(s: &str, radix: u32) -> Option<Self> {
        if s.is_empty() || !(2..=36).contains(&radix) {
            return None;
        }
        let mut n = Self::Small(0);
        for c in s.chars() {
            n = n * Self::from(radix) + Self::from(c.to_digit(radix)?);
        }
        Some(n)
    }

    /// Parse a decimal integer with at most one leading `-`.
    #[must_use]
    pub fn from_signed_decimal(s: &str) -> Option<Self> {
        match s.strip_prefix('-') {
            Some(digits) => Self::from_str_radix(digits, 10).map(|n| -n),
            None => Self::from_str_radix(s, 10),
        }
    }

    /// Parse a Kayo integer token under the exact 5-leg contract: optional single leading
    /// `'-'` or `'+'`, optional `"0x"`/`"0X"` hex prefix, followed by non-empty unsigned digits
    /// with `'_'` separators permitted only inside the digit body.
    #[must_use]
    pub fn parse_int_token(s: &str) -> Option<Self> {
        let (negative, after_sign) = if let Some(rest) = s.strip_prefix('-') {
            (true, rest)
        } else if let Some(rest) = s.strip_prefix('+') {
            (false, rest)
        } else {
            (false, s)
        };
        let (radix, raw_digits) = if let Some(hex) = after_sign
            .strip_prefix("0x")
            .or_else(|| after_sign.strip_prefix("0X"))
        {
            (16, hex)
        } else {
            (10, after_sign)
        };
        let digits: alloc::string::String = raw_digits.chars().filter(|&c| c != '_').collect();
        let magnitude = Self::from_str_radix(&digits, radix)?;
        Some(if negative { -magnitude } else { magnitude })
    }

    fn divide(self, rhs: Self, euclid: bool) -> Option<(Self, Self)> {
        if rhs == Self::Small(0) {
            return None;
        }
        if let (Self::Small(a), Self::Small(b)) = (&self, &rhs)
            && let Some(q) = if euclid {
                a.checked_div_euclid(*b)
            } else {
                a.checked_div(*b)
            }
        {
            return Some((
                Self::Small(q),
                Self::Small(if euclid { a.rem_euclid(*b) } else { a % b }),
            ));
        }
        let (na, a) = self.parts();
        let (nb, b) = rhs.parts();
        let mut q = vec![0; a.len()];
        let mut r = Vec::new();
        for i in (0..a.len() * 64).rev() {
            let mut carry = (a[i / 64] >> (i % 64)) & 1;
            for x in &mut r {
                let top = *x >> 63;
                *x = (*x << 1) | carry;
                carry = top;
            }
            if carry != 0 {
                r.push(carry);
            }
            if compare(&r, &b) != Ordering::Less {
                subtract(&mut r, &b);
                q[i / 64] |= 1 << (i % 64);
            }
        }
        let q = Self::new(na != nb, q);
        if euclid && na && !r.is_empty() {
            let mut diff = b;
            subtract(&mut diff, &r);
            Some((
                q + Self::Small(if nb { 1 } else { -1 }),
                Self::new(false, diff),
            ))
        } else {
            Some((q, Self::new(na, r)))
        }
    }

    /// Euclidean quotient, undefined only at zero.
    #[must_use]
    pub fn checked_div_euclid(self, rhs: Self) -> Option<Self> {
        self.divide(rhs, true).map(|p| p.0)
    }
    /// Nonnegative remainder, undefined only at zero.
    #[must_use]
    pub fn checked_rem_euclid(self, rhs: Self) -> Option<Self> {
        self.divide(rhs, true).map(|p| p.1)
    }
    /// Quotient rounded toward zero.
    #[must_use]
    pub fn trunc_div(self, rhs: Self) -> Option<Self> {
        self.divide(rhs, false).map(|p| p.0)
    }
    /// Remainder corresponding to truncation toward zero.
    #[must_use]
    pub fn trunc_rem(self, rhs: Self) -> Option<Self> {
        self.divide(rhs, false).map(|p| p.1)
    }
}

impl Default for KayoInt {
    fn default() -> Self {
        Self::Small(0)
    }
}
impl FromStr for KayoInt {
    type Err = ();
    fn from_str(s: &str) -> Result<Self, ()> {
        Self::from_signed_decimal(s).ok_or(())
    }
}
impl Ord for KayoInt {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Small(a), Self::Small(b)) => a.cmp(b),
            (Self::Big(a), Self::Big(b)) => b.negative.cmp(&a.negative).then_with(|| {
                if a.negative {
                    compare(&b.digits, &a.digits)
                } else {
                    compare(&a.digits, &b.digits)
                }
            }),
            (Self::Big(a), _) => {
                if a.negative {
                    Ordering::Less
                } else {
                    Ordering::Greater
                }
            }
            (_, Self::Big(b)) => {
                if b.negative {
                    Ordering::Greater
                } else {
                    Ordering::Less
                }
            }
        }
    }
}
impl PartialOrd for KayoInt {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Neg for KayoInt {
    type Output = Self;
    fn neg(self) -> Self {
        if let Self::Small(a) = self
            && let Some(n) = a.checked_neg()
        {
            return Self::Small(n);
        }
        let (s, d) = self.parts();
        Self::new(!s, d)
    }
}
impl Add for KayoInt {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        if let (Self::Small(a), Self::Small(b)) = (&self, &rhs)
            && let Some(n) = a.checked_add(*b)
        {
            return Self::Small(n);
        }
        let (mut sa, mut a) = self.parts();
        let (mut sb, mut b) = rhs.parts();
        if compare(&a, &b) == Ordering::Less {
            core::mem::swap(&mut a, &mut b);
            core::mem::swap(&mut sa, &mut sb);
        }
        if sa == sb {
            let mut carry = false;
            for (i, x) in a.iter_mut().enumerate() {
                let (v, first) = x.overflowing_add(b.get(i).copied().unwrap_or(0));
                (*x, carry) = v.overflowing_add(u64::from(carry));
                carry |= first;
            }
            if carry {
                a.push(1);
            }
        } else {
            subtract(&mut a, &b);
        }
        Self::new(sa, a)
    }
}
impl Sub for KayoInt {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        self + (-rhs)
    }
}
impl Mul for KayoInt {
    type Output = Self;
    #[expect(
        clippy::cast_possible_truncation,
        reason = "split the product into low digit and carry"
    )]
    fn mul(self, rhs: Self) -> Self {
        if let (Self::Small(a), Self::Small(b)) = (&self, &rhs)
            && let Some(n) = a.checked_mul(*b)
        {
            return Self::Small(n);
        }
        let (sa, a) = self.parts();
        let (sb, b) = rhs.parts();
        let mut d = vec![0; a.len() + b.len()];
        for (i, x) in a.iter().enumerate() {
            let mut carry = 0;
            for (j, y) in b.iter().enumerate() {
                let p = u128::from(*x) * u128::from(*y) + u128::from(d[i + j]) + carry;
                d[i + j] = p as u64;
                carry = p >> 64;
            }
            d[i + b.len()] = carry as u64;
        }
        Self::new(sa != sb, d)
    }
}
impl fmt::Display for KayoInt {
    #[expect(
        clippy::cast_possible_truncation,
        reason = "quotient fits one digit and remainder is below ten"
    )]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Self::Big(n) = self else {
            if let Self::Small(v) = self {
                return v.fmt(f);
            }
            unreachable!()
        };
        let mut d = n.digits.clone();
        let mut buf = Vec::new();
        while !d.is_empty() {
            let mut rem = 0;
            for x in d.iter_mut().rev() {
                let p = (rem << 64) | u128::from(*x);
                *x = (p / 10) as u64;
                rem = p % 10;
            }
            buf.push(b'0' + rem as u8);
            trim(&mut d);
        }
        buf.reverse();
        f.pad_integral(
            !n.negative,
            "",
            core::str::from_utf8(&buf).map_err(|_| fmt::Error)?,
        )
    }
}

/// Exact termination metric.
///
/// Mirrors `CoreEval`: integers and list lengths are measures; every other value maps to the
/// refused measure `-1`, which the emitted guard rejects as `decreases-negative`.
pub trait KayoMeasure {
    /// Numeric measure used to compare recursive calls.
    fn kayo_measure(&self) -> KayoInt;
}

/// The measure assigned to values `CoreEval` does not accept as termination metrics.
pub const REFUSED_MEASURE: KayoInt = KayoInt::Small(-1);

impl KayoMeasure for KayoInt {
    fn kayo_measure(&self) -> Self {
        self.clone()
    }
}
impl KayoMeasure for KayoF32 {
    fn kayo_measure(&self) -> KayoInt {
        REFUSED_MEASURE
    }
}
impl KayoMeasure for KayoF64 {
    fn kayo_measure(&self) -> KayoInt {
        REFUSED_MEASURE
    }
}
impl<T> KayoMeasure for Vec<T> {
    fn kayo_measure(&self) -> KayoInt {
        KayoInt::Small(self.len() as i128)
    }
}
impl<A, B> KayoMeasure for (A, B) {
    fn kayo_measure(&self) -> KayoInt {
        REFUSED_MEASURE
    }
}
macro_rules! conversions {
    ($($t:ty),*) => {$(
        impl From<$t> for KayoInt {
            fn from(n: $t) -> Self {
                Self::Small(i128::from(n))
            }
        }
        impl TryFrom<KayoInt> for $t {
            type Error = ();
            fn try_from(n: KayoInt) -> Result<Self, ()> {
                match n {
                    KayoInt::Small(v) => Self::try_from(v).map_err(|_| ()),
                    KayoInt::Big(_) => Err(()),
                }
            }
        }
        impl KayoMeasure for $t {
            fn kayo_measure(&self) -> KayoInt {
                KayoInt::from(*self)
            }
        }
    )*}
}
conversions!(u8, u16, u32, u64, i32, i64, i128);

impl fmt::LowerHex for KayoInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (negative, d) = self.clone().parts();
        if negative {
            f.write_str("-")?;
        }
        if f.alternate() {
            f.write_str("0x")?;
        }
        let mut limbs = d.iter().rev();
        write!(f, "{:x}", limbs.next().unwrap_or(&0))?;
        for x in limbs {
            write!(f, "{x:016x}")?;
        }
        Ok(())
    }
}

/// Precomputed line-start table for `O(log L)` byte-offset to 1-based `(line, col)` lookup.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LineIndex {
    line_starts: Vec<usize>,
}

impl LineIndex {
    /// Builds a line-start index over `src` in one linear pass.
    #[must_use]
    pub fn new(src: &str) -> Self {
        let mut line_starts = Vec::with_capacity(1 + src.len() / 32);
        line_starts.push(0);
        for (i, &b) in src.as_bytes().iter().enumerate() {
            if b == b'\n' {
                line_starts.push(i + 1);
            }
        }
        Self { line_starts }
    }

    /// Computes 1-based `(line, col)` (Unicode scalar column) for `byte_offset` in `src`.
    #[must_use]
    pub fn line_col(&self, src: &str, byte_offset: usize) -> (u64, u64) {
        let mut clamped = byte_offset.min(src.len());
        while clamped > 0 && !src.is_char_boundary(clamped) {
            clamped -= 1;
        }
        let line_idx = self
            .line_starts
            .partition_point(|&start| start <= clamped)
            .saturating_sub(1);
        let line_start = self.line_starts.get(line_idx).copied().unwrap_or(0);
        let col = src[line_start..clamped].chars().count() + 1;
        ((line_idx + 1) as u64, col as u64)
    }
}

/// Flat read-only syntax node stored in [`SyntaxArena`].
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SyntaxArenaNode {
    /// Node kind label (nonterminal name for interior nodes, token name or `"Lit"` for leaves).
    pub kind: String,
    /// Whether this node is a leaf token (`true`) or an interior reduction (`false`).
    pub is_leaf: bool,
    /// Trimmed start byte offset in [`SyntaxArena::source`] (inclusive).
    pub start: u64,
    /// Trimmed end byte offset in [`SyntaxArena::source`] (exclusive).
    pub end: u64,
    /// 1-based start line of `start`.
    pub line: u64,
    /// 1-based Unicode scalar start column of `start`.
    pub col: u64,
    /// Start index in [`SyntaxArena::children_pool`] for direct children.
    pub child_start: u32,
    /// Number of direct children in [`SyntaxArena::children_pool`].
    pub child_len: u32,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Default, Hash)]
struct SyntaxArenaData {
    src: String,
    root: u64,
    nodes: Vec<SyntaxArenaNode>,
    children: Vec<u64>,
}

/// Flat index-based read-only Concrete Syntax Tree arena shared by `CoreEval`, Native, and Wasm.
///
/// Cloning is `O(1)` (`Arc` handle) and every node/child/span/leaf-text query is `O(1)` indexed
/// with zero `origin_stack` / `span_of` dependency.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Default, Hash)]
pub struct SyntaxArena(Arc<SyntaxArenaData>);

impl SyntaxArena {
    /// Creates an empty [`SyntaxArena`] backed by `src`.
    #[must_use]
    pub fn new(src: impl Into<String>) -> Self {
        let src = src.into();
        let approx = (src.len() / 4).max(16);
        Self(Arc::new(SyntaxArenaData {
            src,
            root: 0,
            nodes: Vec::with_capacity(approx),
            children: Vec::with_capacity(approx),
        }))
    }

    /// Appends a leaf token node and returns its dense `u64` node ID.
    pub fn push_leaf(
        &mut self,
        kind: impl Into<String>,
        start: usize,
        end: usize,
        line: u64,
        col: u64,
    ) -> u64 {
        let data = Arc::make_mut(&mut self.0);
        let id = data.nodes.len() as u64;
        data.nodes.push(SyntaxArenaNode {
            kind: kind.into(),
            is_leaf: true,
            start: start as u64,
            end: end as u64,
            line,
            col,
            child_start: 0,
            child_len: 0,
        });
        id
    }

    /// Appends an interior node with `children` and returns its dense `u64` node ID.
    pub fn push_node(
        &mut self,
        kind: impl Into<String>,
        children: &[u64],
        start: usize,
        end: usize,
        line: u64,
        col: u64,
    ) -> u64 {
        let data = Arc::make_mut(&mut self.0);
        let child_start = u32::try_from(data.children.len()).unwrap_or(u32::MAX);
        data.children.extend_from_slice(children);
        let child_len = u32::try_from(children.len()).unwrap_or(u32::MAX);
        let id = data.nodes.len() as u64;
        data.nodes.push(SyntaxArenaNode {
            kind: kind.into(),
            is_leaf: false,
            start: start as u64,
            end: end as u64,
            line,
            col,
            child_start,
            child_len,
        });
        id
    }

    /// Sets the root node ID of this arena.
    pub fn set_root(&mut self, root: u64) {
        Arc::make_mut(&mut self.0).root = root;
    }

    /// Returns the root node ID.
    #[must_use]
    pub fn root(&self) -> u64 {
        self.0.root
    }

    /// Returns the total number of nodes (interior + leaf tokens) in the arena.
    #[must_use]
    pub fn node_count(&self) -> u64 {
        self.0.nodes.len() as u64
    }

    /// Returns the backing source text.
    #[must_use]
    pub fn source(&self) -> &str {
        &self.0.src
    }

    /// Returns the flat node slice.
    #[must_use]
    pub fn nodes(&self) -> &[SyntaxArenaNode] {
        &self.0.nodes
    }

    /// Returns the flat child-index pool.
    #[must_use]
    pub fn children_pool(&self) -> &[u64] {
        &self.0.children
    }

    /// Returns the [`SyntaxArenaNode`] at `id`, if in bounds.
    #[must_use]
    pub fn node(&self, id: u64) -> Option<&SyntaxArenaNode> {
        usize::try_from(id).ok().and_then(|i| self.0.nodes.get(i))
    }

    /// Returns the kind label of node `id` (or `""` if out of bounds).
    #[must_use]
    pub fn node_kind(&self, id: u64) -> &str {
        self.node(id).map_or("", |n| n.kind.as_str())
    }

    /// Returns `true` iff node `id` exists and is a leaf token.
    #[must_use]
    pub fn node_is_leaf(&self, id: u64) -> bool {
        self.node(id).is_some_and(|n| n.is_leaf)
    }

    /// Returns `(start, end, line, col)` for node `id` (or `(0, 0, 0, 0)` if out of bounds).
    #[must_use]
    pub fn node_span(&self, id: u64) -> (u64, u64, u64, u64) {
        self.node(id)
            .map_or((0, 0, 0, 0), |n| (n.start, n.end, n.line, n.col))
    }

    /// Returns the number of direct children of node `id` (`0` for leaves or out of bounds).
    #[must_use]
    pub fn child_count(&self, id: u64) -> u64 {
        self.node(id).map_or(0, |n| u64::from(n.child_len))
    }

    /// Returns the `idx`-th direct child node ID of node `id` in `O(1)`.
    #[must_use]
    pub fn child_at(&self, id: u64, idx: u64) -> Option<u64> {
        let n = self.node(id)?;
        if idx >= u64::from(n.child_len) {
            return None;
        }
        let pos = usize::try_from(u64::from(n.child_start).checked_add(idx)?).ok()?;
        self.0.children.get(pos).copied()
    }

    /// Returns the ordered direct child node IDs of node `id`.
    #[must_use]
    pub fn children(&self, id: u64) -> Vec<u64> {
        let Some(n) = self.node(id) else {
            return Vec::new();
        };
        let start = n.child_start as usize;
        let Some(end) = start.checked_add(n.child_len as usize) else {
            return Vec::new();
        };
        self.0
            .children
            .get(start..end)
            .map_or_else(Vec::new, <[u64]>::to_vec)
    }

    /// Returns the raw non-trivia text slice of leaf node `id` (or `""` if interior/out of bounds).
    #[must_use]
    pub fn leaf_text(&self, id: u64) -> &str {
        let Some(n) = self.node(id) else {
            return "";
        };
        if !n.is_leaf {
            return "";
        }
        let Ok(s) = usize::try_from(n.start) else {
            return "";
        };
        let Ok(e) = usize::try_from(n.end) else {
            return "";
        };
        self.0.src.get(s..e).unwrap_or("")
    }
}

impl KayoMeasure for SyntaxArena {
    fn kayo_measure(&self) -> KayoInt {
        REFUSED_MEASURE
    }
}

#[cfg(test)]
mod tests {
    use super::KayoInt as Z;
    use alloc::{format, string::ToString};

    #[test]
    fn promotes_and_demotes_at_signed_boundaries() {
        let max = Z::from(i128::MAX);
        let min = Z::from(i128::MIN);
        let positive = max.clone() + Z::from(1);
        assert_eq!(positive, -min.clone());
        assert_eq!(
            min.clone().checked_div_euclid(Z::from(-1)),
            Some(positive.clone())
        );
        assert_eq!(
            min.clone().checked_rem_euclid(Z::from(-1)),
            Some(Z::default())
        );
        assert_eq!(positive.clone() - Z::from(1), max);
        assert_eq!(-positive, min);
        assert_eq!(min.clone() - Z::from(1) + Z::from(1), min);
        assert!(min.checked_div_euclid(Z::default()).is_none());
        assert!(max.trunc_rem(Z::default()).is_none());
    }

    #[test]
    fn full_width_conversion_products_and_parsing() {
        let max = Z::from_words([u64::MAX; 4]);
        let modulus = max.clone() + Z::from(1);
        assert_eq!(max.checked_words(), Some([u64::MAX; 4]));
        assert_eq!(modulus.checked_words(), None);
        assert_eq!(Z::from(-1).words(), max.words());
        assert_eq!(Z::from(-1).checked_words(), None);
        assert_eq!(format!("{max:x}"), "f".repeat(64));
        let square = max.clone() * max.clone();
        assert_eq!(
            square.clone().checked_div_euclid(max.clone()),
            Some(max.clone())
        );
        assert_eq!(square.clone().checked_rem_euclid(modulus), Some(Z::from(1)));
        for n in [square, -max, Z::from(i128::MIN), Z::default()] {
            assert_eq!(n.to_string().parse::<Z>(), Ok(n.clone()));
            assert_eq!(Z::parse_int_token(&format!("{n:#x}")), Some(n.clone()));
            let magnitude = if n.negative() { -n.clone() } else { n.clone() };
            assert_eq!(Z::from_str_radix(&format!("{magnitude:x}"), 16), Some(magnitude));
        }
        for invalid in ["", "-", "+", "1x", "++1", "+1", "--1", "-+1", "+-1"] {
            assert!(invalid.parse::<Z>().is_err(), "{invalid}");
        }
    }

    #[test]
    fn radix_parsing_rejects_every_sign() {
        for invalid in ["-1", "+1", "-", "", "1-"] {
            assert_eq!(Z::from_str_radix(invalid, 10), None, "{invalid}");
            assert_eq!(Z::from_str_radix(invalid, 16), None, "{invalid}");
        }
        assert_eq!(Z::from_str_radix("ff", 16), Some(Z::from(255)));
        assert_eq!(Z::from_str_radix("1", 37), None);
    }

    #[test]
    fn int_token_parsing_refuses_double_signs() {
        for (token, expected) in [
            ("5", 5),
            ("+1", 1),
            ("+42", 42),
            ("+0x1f", 31),
            ("-5", -5),
            ("1_000", 1000),
            ("-0x1f", -31),
            ("0XfF", 255),
            ("-0", 0),
        ] {
            assert_eq!(Z::parse_int_token(token), Some(Z::from(expected)), "{token}");
        }
        for invalid in [
            "--1", "++1", "+-1", "-+1", "-0x-1", "0x-1", "0x+1", "-", "+", "0x", "-0x", "+0x", "",
            "_", "_-1", "_0x10", "0_x10", "1-",
        ] {
            assert_eq!(Z::parse_int_token(invalid), None, "{invalid}");
        }
    }

    #[test]
    fn measures_match_core_eval_refusals() {
        use super::{KayoF32, KayoF64, KayoMeasure, REFUSED_MEASURE};
        use alloc::vec;

        assert_eq!(Z::from(7).kayo_measure(), Z::from(7));
        assert_eq!(7_u64.kayo_measure(), Z::from(7));
        assert_eq!(vec![1, 2, 3].kayo_measure(), Z::from(3));
        assert!(KayoF32::from_bits(0x4000_0000).kayo_measure().negative());
        assert!(KayoF64::from_bits(0x4000_0000_0000_0000).kayo_measure().negative());
        assert_eq!((Z::from(-5), Z::from(10)).kayo_measure(), REFUSED_MEASURE);
        assert_eq!((Z::from(5), Z::from(10)).kayo_measure(), REFUSED_MEASURE);
        assert!(REFUSED_MEASURE.negative());
    }

    #[test]
    fn signed_division_reconstructs_dividend() {
        let wide = Z::from_words([1, 0, 0, u64::MAX]);
        let dividend = wide.clone() * wide.clone() + Z::from(17);
        for a in [dividend.clone(), -dividend] {
            for b in [wide.clone(), -wide.clone(), Z::from(3), Z::from(-3)] {
                for euclid in [false, true] {
                    let (q, r) = a.clone().divide(b.clone(), euclid).expect("nonzero");
        assert_eq!(q * b.clone() + r.clone(), a);
                    assert!(r < b.clone().max(-b.clone()) && r > b.clone().min(-b.clone()));
                    if euclid {
                        assert!(!r.negative());
                    } else if r != Z::default() {
                        assert_eq!(r.negative(), a.negative());
                    }
                }
            }
        }
    }

    #[test]
    fn line_index_and_syntax_arena_o1_queries() {
        use super::{LineIndex, SyntaxArena};
        use alloc::vec;

        let src = "let x = 1;\nlet λ = x;\n";
        let idx = LineIndex::new(src);
        assert_eq!(idx.line_col(src, 0), (1, 1));
        assert_eq!(idx.line_col(src, 4), (1, 5));
        assert_eq!(idx.line_col(src, 11), (2, 1));
        assert_eq!(idx.line_col(src, 15), (2, 5));
        assert_eq!(idx.line_col(src, 17), (2, 6));
        assert_eq!(idx.line_col(src, src.len()), (3, 1));

        let mut arena = SyntaxArena::new(src);
        let id_x = arena.push_leaf("Ident", 4, 5, 1, 5);
        let id_lam = arena.push_leaf("Ident", 15, 17, 2, 5);
        let root = arena.push_node("Prog", &[id_x, id_lam], 4, 17, 1, 5);
        arena.set_root(root);

        assert_eq!(arena.root(), root);
        assert_eq!(arena.node_count(), 3);
        assert_eq!(arena.source(), src);
        assert!(arena.node_is_leaf(id_x));
        assert!(!arena.node_is_leaf(root));
        assert_eq!(arena.node_kind(id_x), "Ident");
        assert_eq!(arena.node_kind(root), "Prog");
        assert_eq!(arena.node_span(id_x), (4, 5, 1, 5));
        assert_eq!(arena.node_span(id_lam), (15, 17, 2, 5));
        assert_eq!(arena.node_span(99), (0, 0, 0, 0));
        assert_eq!(arena.leaf_text(id_x), "x");
        assert_eq!(arena.leaf_text(id_lam), "λ");
        assert_eq!(arena.leaf_text(root), "");
        assert_eq!(arena.child_count(root), 2);
        assert_eq!(arena.child_at(root, 0), Some(id_x));
        assert_eq!(arena.child_at(root, 1), Some(id_lam));
        assert_eq!(arena.child_at(root, 2), None);
        assert_eq!(arena.children(root), vec![id_x, id_lam]);
        assert_eq!(arena.children(id_x), vec![]);
    }

    #[test]
    fn limb_count_reports_exact_64bit_limbs() {
        assert_eq!(Z::from_i128(0).limb_count(), 0);
        assert_eq!(Z::from_i128(1).limb_count(), 1);
        assert_eq!(Z::from_i128(-1).limb_count(), 1);
        assert_eq!(Z::from_i128(i128::from(u64::MAX)).limb_count(), 1);
        assert_eq!(Z::from_i128(-i128::from(u64::MAX)).limb_count(), 1);
        assert_eq!(Z::from_i128(i128::from(u64::MAX) + 1).limb_count(), 2);
        assert_eq!(Z::from_i128(i128::MAX).limb_count(), 2);
        assert_eq!(Z::from_i128(i128::MIN).limb_count(), 2);
        let big2 = Z::from_words([0, 1u64 << 63, 0, 0]);
        assert_eq!(big2.limb_count(), 2);
        assert_eq!((-big2).limb_count(), 2);
        let big3 = Z::from_words([0, 0, 1, 0]);
        assert_eq!(big3.limb_count(), 3);
        let big4 = Z::from_words([0, 0, 0, 1]);
        assert_eq!(big4.limb_count(), 4);
        let big7 = big4.clone() * big4;
        assert_eq!(big7.limb_count(), 7);
    }
}
