#![forbid(unsafe_code)]
//! Types attached to nodes of an immutable, resolved program.

use super::ast::{Expr, Pat, Program, TypeExpr};
use super::core_ir::{FloatWidth, IntWidth};
use super::resolve::{Declarations, NameTable};
use super::usefulness::{EnumSigs, analyze_typed_pats};
use super::{LangError, Span};
use std::collections::{BTreeMap, HashMap};
use std::hash::{BuildHasherDefault, Hasher};

#[derive(Default)]
pub(crate) struct NodeIdHasher(u64);

impl Hasher for NodeIdHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }

    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let mut h = self.0;
        for &b in bytes {
            h = h.rotate_left(5).wrapping_add(u64::from(b)).wrapping_mul(0x517c_c1b7_2722_0a95);
        }
        self.0 = h;
    }

    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.0 = u64::from(i).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
}

pub(crate) type NodeMap<V> = HashMap<NodeId, V, BuildHasherDefault<NodeIdHasher>>;

/// A tuple has exactly one entry per source element, including nested tuples.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ty {
    /// Empty product.
    Unit,
    /// Boolean.
    Bool,
    /// UTF-8 text.
    Str,
    /// Byte sequence.
    Bytes,
    /// Checked or fixed-width integer.
    Int(IntWidth),
    /// Deterministic IEEE-754 floating-point number.
    Float(FloatWidth),
    /// Product.
    Tuple(Vec<Ty>),
    /// Homogeneous sequence.
    List(Box<Ty>),
    /// Optional value.
    Option(Box<Ty>),
    /// Success and error types.
    Result(Box<Ty>, Box<Ty>),
    /// Key and value types.
    Map(Box<Ty>, Box<Ty>),
    /// Distinct elements.
    Set(Box<Ty>),
    /// Record and instantiated parameters.
    Struct(String, Vec<Ty>),
    /// Sum and instantiated parameters.
    Enum(String, Vec<Ty>),
    /// Embedded machine.
    Machine(String),
    /// Effect interface.
    Effect(String),
    /// Execution history.
    Trace(String),
    /// A trace element.
    Step(String),
    /// A snapshot of machine tapes.
    Tapes(String),
    /// Machine pool.
    Pool(Box<Ty>),
    /// Lossless parse tree.
    Cst(Box<Ty>),
    /// Function parameters and return type.
    Fn(Vec<Ty>, Box<Ty>),
    /// Callback result constraint. A bare machine denotes an update with unit output.
    Update(Box<Ty>, Box<Ty>),
    /// An unused join whose alternatives need no common representation.
    Discarded,
    /// Universally quantified source parameter.
    Param(String),
    /// An unconstrained component, e.g. the element of an empty list.
    Var(usize),
}

impl Ty {
    pub(crate) fn children(&mut self, f: &mut impl FnMut(&mut Self)) {
        match self {
            Self::Tuple(ts) | Self::Struct(_, ts) | Self::Enum(_, ts) => ts.iter_mut().for_each(f),
            Self::List(t) | Self::Set(t) | Self::Pool(t) | Self::Option(t) | Self::Cst(t) => f(t),
            Self::Map(k, v) | Self::Result(k, v) | Self::Update(k, v) => {
                f(k);
                f(v);
            }
            Self::Fn(args, ret) => {
                args.iter_mut().for_each(&mut *f);
                f(ret);
            }
            Self::Unit
            | Self::Discarded
            | Self::Bool
            | Self::Str
            | Self::Bytes
            | Self::Int(_)
            | Self::Float(_)
            | Self::Machine(_)
            | Self::Effect(_)
            | Self::Trace(_)
            | Self::Step(_)
            | Self::Tapes(_)
            | Self::Param(_)
            | Self::Var(_) => {}
        }
    }

    pub(crate) fn surface(&self) -> TypeExpr {
        use TypeExpr as T;
        let bx = |t: &Self| Box::new(t.surface());
        let named = |n: &str| T::Named(n.into(), vec![]);
        match self {
            Self::Unit => T::Unit,
            Self::Str => T::Str,
            Self::Bytes => T::Bytes,
            Self::Bool => T::Bool,
            Self::Int(w) => match w {
                IntWidth::U8 => T::U8,
                IntWidth::U16 => T::U16,
                IntWidth::U32 => T::U32,
                IntWidth::U64 => T::U64,
                IntWidth::I64 => T::I64,
                IntWidth::U256 => T::U256,
                IntWidth::Int => T::Int,
            },
            Self::Float(w) => w.to_type_expr(),
            Self::List(t) => T::List(bx(t)),
            Self::Option(t) => T::Option(bx(t)),
            Self::Set(t) => T::Set(bx(t)),
            Self::Pool(t) => T::Pool(bx(t)),
            Self::Cst(t) => T::Named("Cst".into(), vec![t.surface()]),
            Self::Result(a, b) => T::Result(bx(a), bx(b)),
            Self::Update(a, b) => T::pair(bx(a), bx(b)),
            Self::Map(a, b) => T::Map(bx(a), bx(b)),
            Self::Tuple(ts) => {
                let mut it = ts.iter().rev().map(Self::surface);
                let last = it.next().unwrap_or(T::Unit);
                it.enumerate().fold(last, |tail, (i, t)| {
                    T::Tuple(Box::new(t), Box::new(tail), i > 0)
                })
            }
            Self::Struct(n, ts) | Self::Enum(n, ts) => {
                T::Named(n.clone(), ts.iter().map(Self::surface).collect())
            }
            Self::Machine(n) | Self::Effect(n) | Self::Param(n) => named(n),
            Self::Trace(n) => T::Trace(Box::new(named(n))),
            Self::Step(n) => T::Named("#step".into(), vec![named(n)]),
            Self::Tapes(n) => T::Named("#tapes".into(), vec![named(n)]),
            Self::Discarded | Self::Var(_) => named(""),
            Self::Fn(ps, r) => T::Named(
                "#fn".into(),
                ps.iter().chain([r.as_ref()]).map(Self::surface).collect(),
            ),
        }
    }

    pub(crate) fn lowered(&self) -> Option<TypeExpr> {
        let name = |n| TypeExpr::Named(n, vec![]);
        match self {
            Self::Machine(m) => Some(name(format!("{m}__Inst"))),
            Self::Pool(t) => {
                if let Self::Machine(m) = t.as_ref() {
                    Some(name(format!("Pool__{m}")))
                } else {
                    None
                }
            }
            Self::Map(k, v) => Some(TypeExpr::Map(Box::new(k.surface()), Box::new(v.lowered()?))),
            _ => None,
        }
    }
}

/// Stable dense AST node identifier surviving clones and reordering across elaboration.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NodeId(pub u32);

/// Node types indexed by stable [`NodeId`] stamped onto every AST expression and pattern.
#[derive(Default)]
pub struct TypeTable {
    pub(crate) callbacks: NodeMap<Ty>,
    pub(crate) expressions: NodeMap<Ty>,
    pub(crate) patterns: NodeMap<Ty>,
    pub(crate) bindings: HashMap<(NodeId, String), Ty>,
}

pub(crate) const fn expr_id(node: &Expr) -> NodeId {
    NodeId(node.span().node_id())
}

pub(crate) const fn pat_id(node: &Pat) -> NodeId {
    NodeId(node.span().node_id())
}

impl TypeTable {
    /// Type at a source expression.
    #[must_use]
    pub fn expr(&self, e: &Expr) -> Option<&Ty> {
        self.expressions.get(&expr_id(e))
    }
    /// Type at a source pattern.
    #[must_use]
    pub fn pat(&self, p: &Pat) -> Option<&Ty> {
        self.patterns.get(&pat_id(p))
    }
    /// Type of a name introduced by a pattern.
    #[must_use]
    pub fn binding(&self, p: &Pat, n: &str) -> Option<&Ty> {
        self.bindings.get(&(pat_id(p), n.into()))
    }
    /// Callback function type recorded at a `ListFold` expression.
    #[must_use]
    pub(crate) fn callback(&self, e: &Expr) -> Option<&Ty> {
        self.callbacks.get(&expr_id(e))
    }
    pub(crate) fn surface(&self, e: &Expr) -> Option<TypeExpr> {
        self.expr(e).map(Ty::surface)
    }
}

/// Typed view of the input, before desugaring and machine synthesis.
pub struct TypedProgram<'a> {
    /// Immutable source nodes.
    pub program: &'a Program,
    /// Resolved module identities.
    pub names: NameTable<'a>,
    pub(crate) resources: BTreeMap<String, super::ast::Linearity>,
    pub(crate) decls: Declarations<'a>,
    pub(crate) matches: Vec<(Span, &'a Expr, Vec<&'a Pat>)>,
}
impl TypedProgram<'_> {
    /// Expression, pattern and binding types.
    #[must_use]
    pub fn types(&self) -> &TypeTable {
        &self.decls.types
    }
    pub(crate) fn check_coverage(&self, enums: &EnumSigs) -> Result<(), LangError> {
        let types = self.types();
        #[cfg(not(target_arch = "wasm32"))]
        if self.matches.len() >= 32 {
            let chunk_len = self.matches.len().div_ceil(4);
            let results: Vec<Result<(), LangError>> = std::thread::scope(|s| {
                #[expect(
                    clippy::needless_collect,
                    reason = "must spawn all worker threads before joining"
                )]
                let handles: Vec<_> = self
                    .matches
                    .chunks(chunk_len)
                    .map(|chunk| {
                        s.spawn(move || {
                            for (span, subject, pats) in chunk {
                                let cov = analyze_typed_pats(pats, enums, types.expr(subject));
                                if !cov.exhaustive {
                                    return Err(LangError::refusal(
                                        "non-exhaustive-match",
                                        *span,
                                        format!(
                                            "non-exhaustive `match`: pattern `{}` is not covered",
                                            cov.witness.unwrap_or_else(|| "_".to_owned())
                                        ),
                                    ));
                                }
                            }
                            Ok(())
                        })
                    })
                    .collect();
                handles
                    .into_iter()
                    .map(|h| h.join().expect("coverage worker panicked"))
                    .collect()
            });
            for res in results {
                res?;
            }
            return Ok(());
        }
        for (span, subject, pats) in &self.matches {
            let cov = analyze_typed_pats(pats, enums, types.expr(subject));
            if !cov.exhaustive {
                return Err(LangError::refusal(
                    "non-exhaustive-match",
                    *span,
                    format!(
                        "non-exhaustive `match`: pattern `{}` is not covered",
                        cov.witness.unwrap_or_else(|| "_".to_owned())
                    ),
                ));
            }
        }
        Ok(())
    }
}
