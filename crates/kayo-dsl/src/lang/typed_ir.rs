#![forbid(unsafe_code)]
//! Types attached to nodes of an immutable, resolved program.

use super::ast::{Expr, Pat, Program, TypeExpr};
use super::core_ir::IntWidth;
use super::resolve::{Declarations, NameTable};
use super::usefulness::{EnumSigs, analyze_typed_pats};
use super::{LangError, Span};
use std::collections::BTreeMap;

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

/// Closed source types for expressions that survive desugaring. A source span
/// alone is ambiguous across modules. Rewritten nodes and conflicting copies
/// have no entry and require the target representation of the lowered IR.
#[derive(Debug, Default, PartialEq, Eq)]
pub(crate) struct CodegenTypes(BTreeMap<[u8; 32], Option<TypeExpr>>);

impl CodegenTypes {
    fn key(e: &Expr) -> Option<[u8; 32]> {
        if matches!(
            e,
            Expr::Int(..)
                | Expr::BigInt(..)
                | Expr::Str(..)
                | Expr::Bool(..)
                | Expr::Unit(..)
                | Expr::Var(..)
        ) {
            return None;
        }
        Some(*blake3::hash(&serde_json::to_vec(e).ok()?).as_bytes())
    }

    pub(crate) fn insert(&mut self, e: &Expr, ty: Ty) {
        fn represented(t: &mut Ty) -> bool {
            if matches!(
                t,
                Ty::Var(_)
                    | Ty::Discarded
                    | Ty::Machine(_)
                    | Ty::Step(_)
                    | Ty::Tapes(_)
                    | Ty::Update(..)
                    | Ty::Fn(..)
                    | Ty::Pool(_)
            ) {
                return false;
            }
            let mut valid = true;
            t.children(&mut |c| valid &= represented(c));
            valid
        }
        let Some(key) = Self::key(e) else {
            return;
        };
        let mut ty = ty;
        let verified = represented(&mut ty).then(|| ty.surface());
        self.0
            .entry(key)
            .and_modify(|previous| {
                if *previous != verified {
                    *previous = None;
                }
            })
            .or_insert(verified);
    }

    pub(crate) fn get(&self, e: &Expr) -> Option<&TypeExpr> {
        self.0.get(&Self::key(e)?)?.as_ref()
    }
}

/// Node identity is scoped to the borrowed program. Spans can coincide across modules
/// and for distinct nodes produced by the parser.
#[derive(Default)]
pub struct TypeTable {
    pub(crate) codegen: std::sync::Arc<CodegenTypes>,
    pub(crate) callbacks: BTreeMap<usize, Ty>,
    pub(crate) expressions: BTreeMap<usize, Ty>,
    pub(crate) patterns: BTreeMap<usize, Ty>,
    pub(crate) bindings: BTreeMap<(usize, String), Ty>,
}

pub(crate) fn id<T>(node: &T) -> usize {
    std::ptr::from_ref(node).addr()
}

impl TypeTable {
    /// Type at a source expression.
    #[must_use]
    pub fn expr(&self, e: &Expr) -> Option<&Ty> {
        self.expressions.get(&id(e))
    }
    /// Type at a source pattern.
    #[must_use]
    pub fn pat(&self, p: &Pat) -> Option<&Ty> {
        self.patterns.get(&id(p))
    }
    /// Type of a name introduced by a pattern.
    #[must_use]
    pub fn binding(&self, p: &Pat, n: &str) -> Option<&Ty> {
        self.bindings.get(&(id(p), n.into()))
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
        for (span, subject, pats) in &self.matches {
            let cov = analyze_typed_pats(pats, enums, self.types().expr(subject));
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
