#![forbid(unsafe_code)]
//! Verbatim, span-free canonical surface encoder powering the `kayo fmt` preservation
//! oracle and content-addressed surface digests.
//!
//! Every [`CanonEncode`] implementation explicitly destructures every field and denies wildcard
//! enum match arms (`#[deny(clippy::wildcard_enum_match_arm)]`), while [`Span`] deliberately
//! does **not** implement [`CanonEncode`] so source locations can never leak into digests.

use std::borrow::Cow;
use std::collections::BTreeMap;
use std::sync::Arc;

use kayo_cas_core::ContentDigest;

use crate::lang::ast::{
    Assoc, AttrItem, BinOp, BitField, ByteReadKind, DeclKey, DeclNamespace, ElseArm, ElseItem,
    EnumDecl, Expr,
    FieldDecl, FieldPat, FnDecl, FormatDirective, FormatTarget, GrammarDeclBlock, GrammarItem,
    GrammarItemDecl, GrammarRepeat, GrammarRhs, HandleArm, HookBind, HookDecl, HookFnSig, LawBody,
    AbiRuleSig, CrashClause, CrashRuleRef, GenericParam, IfaceKind, LawGroupDecl, RefinementDecl, RelationDecl,
    UseLawGroupDecl, UsingLawGroup,
    LawDecl, Linearity, MachineDecl, MachineItem, MappingArm, MappingDecl, Param, Pat, PrecLevel,
    Program, QueryClause, QueryDecl, RuleDecl, StateExpr, StatePat, StateTrans, StructDecl,
    StuckOptOut, TapeDecl, TapeDiff, TestDecl, TokenDecl, TokenGroupEntry, TopItem, TypeExpr, UnOp, VariantDecl,
    VariantKind, WhereClause,
};
use crate::lang::parser::parse_program;
use crate::lang::span::LangError;

/// Schema version of [`canon_surface`] framing.
///
/// Version 3 adds the machine state-set type.
pub const CANON_SURFACE_VERSION: u32 = 3;

const CANON_SURFACE_DOMAIN: &[u8] = b"kayo-dsl:v1:canon-surface\0";
const CANON_ITEM_DOMAIN: &[u8] = b"kayo-dsl:v1:canon-top-item\0";
const CANON_EXPR_DOMAIN: &[u8] = b"kayo-dsl:v1:canon-expr\0";

/// Spelling of declaration names in digests, applied by [`CanonSink::write_decl`] only.
///
/// The loader may rename a declaration to keep it unique in the merged program. Digests spell a
/// renamed declaration by its source spelling, or by its structured label when two declarations a
/// digest names share that spelling. Literals, field names and other strings are never respelled.
#[derive(Debug, Clone, Default)]
pub(crate) struct DeclSpelling {
    /// Canonical declaration name -> structured label and generated callable suffixes.
    pub(crate) labels: BTreeMap<String, (String, &'static [&'static str])>,
    /// Renamed canonical declaration name -> source spelling and generated callable suffixes.
    pub(crate) renamed: Arc<BTreeMap<String, (String, &'static [&'static str])>>,
}

impl DeclSpelling {
    /// Spelling of the declaration reference `name` (also a generated callable or instance name).
    pub(crate) fn spell<'t>(&self, name: &'t str) -> Cow<'t, str> {
        let entry = |base: &str| self.labels.get(base).or_else(|| self.renamed.get(base));
        if let Some((spelled, _)) = entry(name) {
            return Cow::Owned(spelled.clone());
        }
        for (idx, _) in name.match_indices('_') {
            let (base, rest) = name.split_at(idx);
            if let Some((spelled, suffixes)) = entry(base)
                && (rest.starts_with("__") || suffixes.contains(&rest))
            {
                return Cow::Owned(format!("{spelled}{rest}"));
            }
        }
        Cow::Borrowed(name)
    }
}

/// Streaming, domain-separated `BLAKE3` sink for canonical AST encoding.
///
/// [`Span`] intentionally does not implement [`CanonEncode`], ensuring source byte/line/column
/// positions are excluded at compile time.
#[derive(Debug)]
pub struct CanonSink {
    hasher: blake3::Hasher,
    buf: [u8; 2048],
    pos: usize,
    decls: Option<Arc<DeclSpelling>>,
}

impl CanonSink {
    /// Creates a new [`CanonSink`] seeded with `domain` and [`CANON_SURFACE_VERSION`].
    #[must_use]
    pub fn new(domain: &[u8]) -> Self {
        Self::with_version(domain, CANON_SURFACE_VERSION)
    }

    /// Creates a new [`CanonSink`] seeded with `domain` and an explicit schema `version`.
    #[must_use]
    pub fn with_version(domain: &[u8], version: u32) -> Self {
        let mut sink = Self {
            hasher: blake3::Hasher::new(),
            buf: [0u8; 2048],
            pos: 0,
            decls: None,
        };
        sink.write_raw(domain);
        sink.write_raw(&version.to_le_bytes());
        sink
    }

    #[inline]
    fn write_raw(&mut self, bytes: &[u8]) {
        let len = bytes.len();
        if self.pos + len <= self.buf.len() {
            self.buf[self.pos..self.pos + len].copy_from_slice(bytes);
            self.pos += len;
            return;
        }
        if self.pos > 0 {
            self.hasher.update(&self.buf[..self.pos]);
            self.pos = 0;
        }
        if len >= self.buf.len() {
            self.hasher.update(bytes);
        } else {
            self.buf[..len].copy_from_slice(bytes);
            self.pos = len;
        }
    }

    /// Spells every later declaration name written by [`Self::write_decl`] with `decls`.
    pub(crate) fn spell_decls(&mut self, decls: Arc<DeclSpelling>) {
        self.decls = Some(decls);
    }

    /// Writes raw length-prefixed bytes.
    pub fn write_bytes(&mut self, bytes: &[u8]) {
        let len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
        self.write_raw(&len.to_le_bytes());
        self.write_raw(bytes);
    }

    /// Writes a fixed 32-byte [`ContentDigest`].
    pub fn write_digest(&mut self, digest: &ContentDigest) {
        self.write_raw(digest.as_bytes());
    }

    /// Writes a 1-byte variant/structure tag.
    pub fn write_tag(&mut self, tag: u8) {
        self.write_raw(&[tag]);
    }

    /// Writes a boolean as `0` or `1`.
    pub fn write_bool(&mut self, value: bool) {
        self.write_raw(&[u8::from(value)]);
    }

    /// Writes a little-endian `u32`.
    pub fn write_u32(&mut self, value: u32) {
        self.write_raw(&value.to_le_bytes());
    }

    /// Writes a `usize` framed as little-endian `u64`.
    pub fn write_usize(&mut self, value: usize) {
        let wide = u64::try_from(value).unwrap_or(u64::MAX);
        self.write_raw(&wide.to_le_bytes());
    }

    /// Writes a little-endian `i128`.
    pub fn write_i128(&mut self, value: i128) {
        self.write_raw(&value.to_le_bytes());
    }

    /// Writes a length-prefixed UTF-8 string verbatim.
    pub fn write_str(&mut self, text: &str) {
        self.write_bytes(text.as_bytes());
    }

    /// Writes the name of a declared or referenced declaration in its digest spelling.
    pub fn write_decl(&mut self, name: &str) {
        match self.decls.clone() {
            Some(decls) => self.write_bytes(decls.spell(name).as_bytes()),
            None => self.write_str(name),
        }
    }

    /// Writes a tagged optional declaration name in its digest spelling.
    pub fn write_opt_decl(&mut self, name: Option<&str>) {
        match name {
            Some(s) => {
                self.write_tag(1);
                self.write_decl(s);
            }
            None => self.write_tag(0),
        }
    }

    /// Writes a tagged optional length-prefixed UTF-8 string.
    pub fn write_opt_str(&mut self, text: Option<&str>) {
        match text {
            Some(s) => {
                self.write_tag(1);
                self.write_str(s);
            }
            None => self.write_tag(0),
        }
    }

    /// Writes a tagged optional [`CanonEncode`] value.
    pub fn write_opt<T: CanonEncode>(&mut self, value: Option<&T>) {
        match value {
            Some(inner) => {
                self.write_tag(1);
                inner.canon_encode(self);
            }
            None => self.write_tag(0),
        }
    }

    /// Writes a length-prefixed slice of [`CanonEncode`] elements.
    pub fn write_slice<T: CanonEncode>(&mut self, items: &[T]) {
        self.write_usize(items.len());
        for item in items {
            item.canon_encode(self);
        }
    }

    /// Finalizes the streaming `BLAKE3` digest.
    #[must_use]
    pub fn finish(mut self) -> ContentDigest {
        if self.pos > 0 {
            self.hasher.update(&self.buf[..self.pos]);
        }
        ContentDigest::from_bytes(*self.hasher.finalize().as_bytes())
    }
}

/// Trait for AST nodes with a deterministic, span-free canonical encoding.
pub trait CanonEncode {
    /// Streams this value's canonical representation into `sink`.
    fn canon_encode(&self, sink: &mut CanonSink);
}

impl<T: CanonEncode> CanonEncode for Box<T> {
    fn canon_encode(&self, sink: &mut CanonSink) {
        self.as_ref().canon_encode(sink);
    }
}

impl CanonEncode for String {
    fn canon_encode(&self, sink: &mut CanonSink) {
        sink.write_str(self);
    }
}

impl<A: CanonEncode, B: CanonEncode> CanonEncode for (A, B) {
    fn canon_encode(&self, sink: &mut CanonSink) {
        self.0.canon_encode(sink);
        self.1.canon_encode(sink);
    }
}

/// Computes the span-free verbatim canonical surface digest of a parsed [`Program`].
///
/// Includes `items`, `tests`, and `pub_decls` while omitting module file-path provenance so
/// formatting, comments, and whitespace changes leave the digest invariant.
#[must_use]
pub fn canon_surface(program: &Program) -> ContentDigest {
    let mut sink = CanonSink::new(CANON_SURFACE_DOMAIN);
    program.canon_encode(&mut sink);
    sink.finish()
}

/// Parses `src` and returns its [`canon_surface`] digest.
///
/// # Errors
/// Returns [`LangError`] if `src` fails to lex or parse.
pub fn canon_surface_source(src: &str) -> Result<ContentDigest, LangError> {
    let program = parse_program(src).map_err(|err| err.with_source_text(src))?;
    Ok(canon_surface(&program))
}

/// Computes the span-free canonical digest of a single [`TopItem`].
#[must_use]
pub fn canon_top_item(item: &TopItem) -> ContentDigest {
    let mut sink = CanonSink::new(CANON_ITEM_DOMAIN);
    item.canon_encode(&mut sink);
    sink.finish()
}

/// Computes the span-free canonical digest of a single [`Expr`].
#[must_use]
pub fn canon_expr(expr: &Expr) -> ContentDigest {
    let mut sink = CanonSink::new(CANON_EXPR_DOMAIN);
    expr.canon_encode(&mut sink);
    sink.finish()
}

/// Flattens a parser-synthesized right-nested N-tuple expression `(e1, e2, ..., en)` into its
/// surface elements without collapsing explicit nested pairs `(e1, (e2, e3))`.
#[must_use]
pub(crate) fn flatten_expr_tuple(expr: &Expr) -> Option<Vec<&Expr>> {
    let mut elems = Vec::new();
    let mut cur = expr;
    loop {
        let Expr::Tuple(a, b, more, _) = cur else {
            return None;
        };
        elems.push(a.as_ref());
        if !more {
            elems.push(b.as_ref());
            break;
        }
        cur = b;
    }
    Some(elems)
}

/// Flattens a parser-synthesized right-nested N-tuple pattern `(p1, p2, ..., pn)` into its
/// surface elements without collapsing explicit nested pairs `(p1, (p2, p3))`.
#[must_use]
pub(crate) fn flatten_pat_tuple(pat: &Pat) -> Option<Vec<&Pat>> {
    let mut elems = Vec::new();
    let mut cur = pat;
    loop {
        let Pat::Tuple(a, b, more, _) = cur else {
            return None;
        };
        elems.push(a.as_ref());
        if !more {
            elems.push(b.as_ref());
            break;
        }
        cur = b;
    }
    Some(elems)
}

impl CanonEncode for DeclNamespace {
    #[deny(clippy::wildcard_enum_match_arm)]
    fn canon_encode(&self, sink: &mut CanonSink) {
        let tag = match self {
            Self::Constant => 0,
            Self::Value => 1,
            Self::Query => 2,
            Self::Type => 3,
            Self::Machine => 4,
            Self::Grammar => 5,
            Self::Mapping => 6,
            Self::Law => 7,
            Self::Effect => 8,
            Self::Tapes => 9,
            Self::Tokens => 10,
            Self::Abi => 11,
            Self::Refinement => 12,
            Self::LawGroup => 13,
            Self::Relation => 14,
        };
        sink.write_tag(tag);
    }
}

impl CanonEncode for Program {
    fn canon_encode(&self, sink: &mut CanonSink) {
        let Self {
            items,
            tests,
            modules: _,
            decl_modules: _,
            pub_decls,
        } = self;
        sink.write_slice(items);
        sink.write_slice(tests);
        sink.write_usize(pub_decls.len());
        for key in pub_decls {
            let (ns, name): &DeclKey = key;
            ns.canon_encode(sink);
            sink.write_str(name);
        }
    }
}

impl CanonEncode for TopItem {
    #[deny(clippy::wildcard_enum_match_arm)]
    #[expect(clippy::too_many_lines, reason = "exhaustive TopItem encoding")]
    fn canon_encode(&self, sink: &mut CanonSink) {
        match self {
            Self::Import {
                is_pub,
                package,
                module,
                names,
                span: _,
            } => {
                sink.write_tag(0);
                sink.write_str(module);
                sink.write_slice(names);
                // Appended only when present so package-local imports keep their digests.
                if let Some(package) = package {
                    sink.write_tag(1);
                    sink.write_str(package);
                }
                if *is_pub {
                    sink.write_tag(0xF0);
                }
            }
            Self::Const {
                name,
                ty,
                value,
                span: _,
            } => {
                sink.write_tag(1);
                sink.write_str(name);
                ty.canon_encode(sink);
                value.canon_encode(sink);
            }
            Self::Struct(s) => {
                sink.write_tag(2);
                s.canon_encode(sink);
            }
            Self::Enum(e) => {
                sink.write_tag(3);
                e.canon_encode(sink);
            }
            Self::Fn(f) => {
                sink.write_tag(4);
                f.canon_encode(sink);
            }
            Self::TapesGroup {
                name,
                decls,
                span: _,
            } => {
                sink.write_tag(5);
                sink.write_str(name);
                sink.write_slice(decls);
            }
            Self::Effect(h) => {
                sink.write_tag(6);
                h.canon_encode(sink);
            }
            Self::Law(l) => {
                sink.write_tag(7);
                l.canon_encode(sink);
            }
            Self::Mapping(m) => {
                sink.write_tag(8);
                m.canon_encode(sink);
            }
            Self::TokensGroup {
                name,
                entries,
                span: _,
            } => {
                sink.write_tag(9);
                sink.write_str(name);
                sink.write_slice(entries);
            }
            Self::Grammar(g) => {
                sink.write_tag(10);
                g.canon_encode(sink);
            }
            Self::Machine(m) => {
                sink.write_tag(11);
                m.canon_encode(sink);
            }
            Self::Query(q) => {
                sink.write_tag(12);
                q.canon_encode(sink);
            }
            Self::Abi(h) => {
                sink.write_tag(13);
                h.canon_encode(sink);
            }
            Self::LawGroup(g) => {
                sink.write_tag(14);
                g.canon_encode(sink);
            }
            Self::UseLawGroup(u) => {
                sink.write_tag(15);
                u.canon_encode(sink);
            }
            Self::Relation(r) => {
                sink.write_tag(16);
                r.canon_encode(sink);
            }
            Self::Refinement(r) => {
                sink.write_tag(17);
                r.canon_encode(sink);
            }
        }
    }
}

impl CanonEncode for IfaceKind {
    #[deny(clippy::wildcard_enum_match_arm)]
    fn canon_encode(&self, sink: &mut CanonSink) {
        sink.write_tag(match self {
            Self::Effect => 0,
            Self::Abi => 1,
        });
    }
}

impl CanonEncode for GenericParam {
    #[deny(clippy::wildcard_enum_match_arm)]
    fn canon_encode(&self, sink: &mut CanonSink) {
        match self {
            Self::Type {
                name,
                abi_bound,
                span: _,
            } => {
                sink.write_tag(0);
                sink.write_str(name);
                sink.write_opt(abi_bound.as_ref());
            }
            Self::ConstNat { name, min, span: _ } => {
                sink.write_tag(1);
                sink.write_str(name);
                sink.write_i128(i128::from(*min));
            }
            Self::RefBound {
                name,
                impl_ty,
                spec_ty,
                span: _,
            } => {
                sink.write_tag(2);
                sink.write_str(name);
                impl_ty.canon_encode(sink);
                spec_ty.canon_encode(sink);
            }
        }
    }
}

impl CanonEncode for AbiRuleSig {
    fn canon_encode(&self, sink: &mut CanonSink) {
        let Self {
            name,
            params,
            ret_ty,
            span: _,
        } = self;
        sink.write_str(name);
        sink.write_slice(params);
        sink.write_opt(ret_ty.as_ref());
    }
}

impl CanonEncode for UsingLawGroup {
    fn canon_encode(&self, sink: &mut CanonSink) {
        let Self {
            group,
            version,
            except,
            span: _,
        } = self;
        sink.write_str(group);
        sink.write_str(version);
        sink.write_slice(except);
    }
}

impl CanonEncode for LawGroupDecl {
    fn canon_encode(&self, sink: &mut CanonSink) {
        let Self {
            name,
            version,
            laws,
            span: _,
        } = self;
        sink.write_str(name);
        sink.write_str(version);
        sink.write_slice(laws);
    }
}

impl CanonEncode for UseLawGroupDecl {
    fn canon_encode(&self, sink: &mut CanonSink) {
        let Self {
            package,
            module,
            name,
            version,
            span: _,
        } = self;
        sink.write_opt_str(package.as_deref());
        sink.write_str(module);
        sink.write_str(name);
        sink.write_str(version);
    }
}

impl CanonEncode for RelationDecl {
    fn canon_encode(&self, sink: &mut CanonSink) {
        let Self {
            name,
            params,
            proof_only,
            span: _,
        } = self;
        sink.write_str(name);
        sink.write_slice(params);
        sink.write_bool(*proof_only);
    }
}

impl CanonEncode for CrashRuleRef {
    fn canon_encode(&self, sink: &mut CanonSink) {
        let Self {
            tape,
            rule,
            span: _,
        } = self;
        sink.write_str(tape);
        sink.write_str(rule);
    }
}

impl CanonEncode for CrashClause {
    fn canon_encode(&self, sink: &mut CanonSink) {
        let Self {
            persist,
            faults,
            barrier,
            reboot,
            parse_error: _,
            span: _,
        } = self;
        sink.write_slice(persist);
        sink.write_slice(faults);
        sink.write_slice(barrier);
        sink.write_opt_str(reboot.as_deref());
    }
}

impl CanonEncode for RefinementDecl {
    fn canon_encode(&self, sink: &mut CanonSink) {
        let Self {
            name,
            generic_params,
            impl_ty,
            spec_ty,
            map_expr,
            observes,
            allow_undef,
            crash,
            using_groups,
            span: _,
        } = self;
        sink.write_str(name);
        sink.write_slice(generic_params);
        impl_ty.canon_encode(sink);
        spec_ty.canon_encode(sink);
        sink.write_opt(map_expr.as_ref());
        sink.write_slice(observes);
        sink.write_slice(allow_undef);
        if let Some(crash) = crash {
            // An impossible slice length keeps this distinct from the `using_groups` length prefix.
            sink.write_usize(usize::MAX);
            crash.canon_encode(sink);
        }
        sink.write_slice(using_groups);
    }
}

impl CanonEncode for TypeExpr {
    #[deny(clippy::wildcard_enum_match_arm)]
    fn canon_encode(&self, sink: &mut CanonSink) {
        match self {
            Self::Unit => sink.write_tag(0),
            Self::Bool => sink.write_tag(1),
            Self::U8 => sink.write_tag(2),
            Self::U16 => sink.write_tag(3),
            Self::U32 => sink.write_tag(4),
            Self::U64 => sink.write_tag(5),
            Self::I64 => sink.write_tag(6),
            Self::U256 => sink.write_tag(7),
            Self::F32 => sink.write_tag(20),
            Self::F64 => sink.write_tag(21),
            Self::Int => sink.write_tag(8),
            Self::Str => sink.write_tag(9),
            Self::Bytes => sink.write_tag(10),
            Self::Option(t) => {
                sink.write_tag(11);
                t.canon_encode(sink);
            }
            Self::Result(ok, err) => {
                sink.write_tag(12);
                ok.canon_encode(sink);
                err.canon_encode(sink);
            }
            Self::List(t) => {
                sink.write_tag(13);
                t.canon_encode(sink);
            }
            Self::Trace(t) => {
                sink.write_tag(14);
                t.canon_encode(sink);
            }
            Self::Map(k, v) => {
                sink.write_tag(15);
                k.canon_encode(sink);
                v.canon_encode(sink);
            }
            Self::Set(t) => {
                sink.write_tag(16);
                t.canon_encode(sink);
            }
            Self::Pool(t) => {
                sink.write_tag(17);
                t.canon_encode(sink);
            }
            Self::Tuple(a, b, is_tail) => {
                sink.write_tag(18);
                sink.write_bool(*is_tail);
                a.canon_encode(sink);
                b.canon_encode(sink);
            }
            Self::Named(name, args) => {
                sink.write_tag(19);
                sink.write_str(name);
                sink.write_slice(args);
            }
            Self::ConstNat(expr) => {
                sink.write_tag(22);
                sink.write_i128(i128::from(expr.constant()));
                sink.write_usize(expr.terms().len());
                for (name, coeff) in expr.terms() {
                    sink.write_str(name);
                    sink.write_i128(i128::from(*coeff));
                }
            }
            Self::MachineStates(machine, states) => {
                sink.write_tag(if states.in_args().is_empty() { 23 } else { 24 });
                machine.canon_encode(sink);
                sink.write_usize(states.len());
                for state in states.iter() {
                    sink.write_str(state);
                }
                for (path, states) in states.in_args() {
                    sink.write_usize(path.len());
                    for i in path {
                        sink.write_usize(*i);
                    }
                    sink.write_usize(states.len());
                    for state in states {
                        sink.write_str(state);
                    }
                }
            }
        }
    }
}

impl CanonEncode for FieldDecl {
    fn canon_encode(&self, sink: &mut CanonSink) {
        let Self { name, ty, span: _ } = self;
        sink.write_str(name);
        ty.canon_encode(sink);
    }
}

impl CanonEncode for Linearity {
    #[deny(clippy::wildcard_enum_match_arm)]
    fn canon_encode(&self, sink: &mut CanonSink) {
        let tag = match self {
            Self::Copyable => 0,
            Self::Affine => 1,
            Self::Linear => 2,
        };
        sink.write_tag(tag);
    }
}

impl CanonEncode for StructDecl {
    fn canon_encode(&self, sink: &mut CanonSink) {
        let Self {
            name,
            linearity,
            generic_params,
            fields,
            span: _,
        } = self;
        sink.write_str(name);
        linearity.canon_encode(sink);
        sink.write_slice(generic_params);
        sink.write_slice(fields);
    }
}

impl CanonEncode for VariantKind {
    #[deny(clippy::wildcard_enum_match_arm)]
    fn canon_encode(&self, sink: &mut CanonSink) {
        match self {
            Self::Unit => sink.write_tag(0),
            Self::Tuple(tys) => {
                sink.write_tag(1);
                sink.write_slice(tys);
            }
            Self::Struct(fields) => {
                sink.write_tag(2);
                sink.write_slice(fields);
            }
        }
    }
}

impl CanonEncode for VariantDecl {
    fn canon_encode(&self, sink: &mut CanonSink) {
        let Self {
            name,
            is_terminal,
            kind,
            span: _,
        } = self;
        sink.write_str(name);
        sink.write_bool(*is_terminal);
        kind.canon_encode(sink);
    }
}

impl CanonEncode for EnumDecl {
    fn canon_encode(&self, sink: &mut CanonSink) {
        let Self {
            name,
            generic_params,
            variants,
            span: _,
        } = self;
        sink.write_str(name);
        sink.write_slice(generic_params);
        sink.write_slice(variants);
    }
}

impl CanonEncode for Param {
    fn canon_encode(&self, sink: &mut CanonSink) {
        let Self { name, ty, span: _ } = self;
        sink.write_str(name);
        ty.canon_encode(sink);
    }
}

impl CanonEncode for FnDecl {
    fn canon_encode(&self, sink: &mut CanonSink) {
        let Self {
            name,
            generic_params,
            is_transparent,
            is_partial,
            decreases,
            requires,
            params,
            ret_ty,
            body,
            span: _,
        } = self;
        sink.write_str(name);
        sink.write_slice(generic_params);
        sink.write_bool(*is_partial);
        sink.write_opt(decreases.as_ref());
        sink.write_opt(requires.as_ref());
        sink.write_slice(params);
        ret_ty.canon_encode(sink);
        body.canon_encode(sink);
        // Appended only when set so non-transparent functions keep their digests.
        if *is_transparent {
            sink.write_tag(1);
        }
    }
}

impl CanonEncode for TapeDecl {
    #[deny(clippy::wildcard_enum_match_arm)]
    fn canon_encode(&self, sink: &mut CanonSink) {
        match self {
            Self::Field {
                name,
                readonly,
                ty,
                span: _,
            } => {
                sink.write_tag(0);
                sink.write_str(name);
                sink.write_bool(*readonly);
                ty.canon_encode(sink);
            }
            Self::Spread { group, span: _ } => {
                sink.write_tag(1);
                sink.write_str(group);
            }
        }
    }
}

impl CanonEncode for HookFnSig {
    fn canon_encode(&self, sink: &mut CanonSink) {
        let Self {
            name,
            params,
            ret_ty,
            functional,
            span: _,
        } = self;
        sink.write_str(name);
        sink.write_slice(params);
        ret_ty.canon_encode(sink);
        sink.write_bool(*functional);
    }
}

impl CanonEncode for HookDecl {
    fn canon_encode(&self, sink: &mut CanonSink) {
        let Self {
            name,
            kind,
            generic_params,
            fns,
            rules,
            laws,
            span: _,
        } = self;
        sink.write_str(name);
        sink.write_slice(fns);
        sink.write_slice(laws);
        // Appended only for v2 interfaces so plain `effect` declarations keep their digests.
        if *kind != IfaceKind::Effect || !generic_params.is_empty() || !rules.is_empty() {
            sink.write_tag(1);
            kind.canon_encode(sink);
            sink.write_slice(generic_params);
            sink.write_slice(rules);
        }
    }
}

impl CanonEncode for LawDecl {
    fn canon_encode(&self, sink: &mut CanonSink) {
        let Self {
            name,
            is_premise,
            body,
            using_groups,
            span: _,
        } = self;
        sink.write_str(name);
        body.canon_encode(sink);
        // Appended only for v2 laws so plain `law` declarations keep their digests.
        if *is_premise || !using_groups.is_empty() {
            sink.write_tag(1);
            sink.write_bool(*is_premise);
            sink.write_slice(using_groups);
        }
    }
}

impl CanonEncode for LawBody {
    #[deny(clippy::wildcard_enum_match_arm)]
    fn canon_encode(&self, sink: &mut CanonSink) {
        match self {
            Self::Expr(e) => {
                sink.write_tag(0);
                e.canon_encode(sink);
            }
            Self::ForallVal { params, body } => {
                sink.write_tag(1);
                sink.write_slice(params);
                body.canon_encode(sink);
            }
            Self::Steps {
                s1,
                s2,
                machine,
                explicit_type_args,
                kind,
                body,
            } => {
                sink.write_tag(2);
                sink.write_str(s1);
                sink.write_str(s2);
                sink.write_str(machine);
                sink.write_slice(explicit_type_args);
                sink.write_str(kind);
                body.canon_encode(sink);
            }
            Self::Runs {
                first,
                mid,
                last,
                machine,
                explicit_type_args,
                kind,
                body,
            } => {
                sink.write_tag(3);
                sink.write_str(first);
                sink.write_opt_str(mid.as_deref());
                sink.write_str(last);
                sink.write_str(machine);
                sink.write_slice(explicit_type_args);
                sink.write_str(kind);
                body.canon_encode(sink);
            }
        }
    }
}

impl CanonEncode for BitField {
    #[deny(clippy::wildcard_enum_match_arm)]
    fn canon_encode(&self, sink: &mut CanonSink) {
        match self {
            Self::Lit {
                value,
                width,
                span: _,
            } => {
                sink.write_tag(0);
                sink.write_i128(*value);
                sink.write_u32(*width);
            }
            Self::Var {
                name,
                width,
                span: _,
            } => {
                sink.write_tag(1);
                sink.write_str(name);
                sink.write_u32(*width);
            }
        }
    }
}

impl CanonEncode for MappingArm {
    fn canon_encode(&self, sink: &mut CanonSink) {
        let Self { lhs, rhs, span: _ } = self;
        lhs.canon_encode(sink);
        rhs.canon_encode(sink);
    }
}

impl CanonEncode for MappingDecl {
    fn canon_encode(&self, sink: &mut CanonSink) {
        let Self {
            name,
            src_ty,
            dst_ty,
            arms,
            span: _,
        } = self;
        sink.write_str(name);
        src_ty.canon_encode(sink);
        dst_ty.canon_encode(sink);
        sink.write_slice(arms);
    }
}

impl CanonEncode for AttrItem {
    #[deny(clippy::wildcard_enum_match_arm)]
    fn canon_encode(&self, sink: &mut CanonSink) {
        match self {
            Self::Skip => sink.write_tag(0),
            Self::Highlight(scope) => {
                sink.write_tag(1);
                sink.write_str(scope);
            }
        }
    }
}

impl CanonEncode for TokenDecl {
    fn canon_encode(&self, sink: &mut CanonSink) {
        let Self {
            attrs,
            name,
            ty,
            pattern,
            span: _,
        } = self;
        sink.write_slice(attrs);
        sink.write_str(name);
        sink.write_opt(ty.as_ref());
        sink.write_str(pattern);
    }
}

impl CanonEncode for Assoc {
    #[deny(clippy::wildcard_enum_match_arm)]
    fn canon_encode(&self, sink: &mut CanonSink) {
        let tag = match self {
            Self::Left => 0,
            Self::Right => 1,
            Self::NonAssoc => 2,
        };
        sink.write_tag(tag);
    }
}

impl CanonEncode for PrecLevel {
    fn canon_encode(&self, sink: &mut CanonSink) {
        let Self {
            assoc,
            ctors,
            span: _,
        } = self;
        assoc.canon_encode(sink);
        sink.write_slice(ctors);
    }
}

impl CanonEncode for TokenGroupEntry {
    #[deny(clippy::wildcard_enum_match_arm)]
    fn canon_encode(&self, sink: &mut CanonSink) {
        match self {
            Self::Spread { group, span: _ } => {
                sink.write_tag(0);
                sink.write_str(group);
            }
            Self::Token(decl) => {
                sink.write_tag(1);
                decl.canon_encode(sink);
            }
        }
    }
}

impl CanonEncode for GrammarRepeat {
    #[deny(clippy::wildcard_enum_match_arm)]
    fn canon_encode(&self, sink: &mut CanonSink) {
        match self {
            Self::One => sink.write_tag(0),
            Self::Opt => sink.write_tag(1),
            Self::Many0 => sink.write_tag(2),
            Self::Many1 => sink.write_tag(3),
            Self::Sep0(sep) => {
                sink.write_tag(4);
                sink.write_str(sep);
            }
            Self::Sep1(sep) => {
                sink.write_tag(5);
                sink.write_str(sep);
            }
            Self::Sep0Trailing(sep) => {
                sink.write_tag(6);
                sink.write_str(sep);
            }
            Self::Sep1Trailing(sep) => {
                sink.write_tag(7);
                sink.write_str(sep);
            }
        }
    }
}

impl CanonEncode for ByteReadKind {
    #[deny(clippy::wildcard_enum_match_arm)]
    fn canon_encode(&self, sink: &mut CanonSink) {
        let tag = match self {
            Self::U8 => 0,
            Self::U16Be => 1,
            Self::U16Le => 2,
            Self::U32Be => 3,
            Self::U32Le => 4,
            Self::Take => 5,
        };
        sink.write_tag(tag);
    }
}

impl CanonEncode for GrammarItem {
    #[deny(clippy::wildcard_enum_match_arm)]
    fn canon_encode(&self, sink: &mut CanonSink) {
        match self {
            Self::Lit(s) => {
                sink.write_tag(0);
                sink.write_str(s);
            }
            Self::TokCap { tok_name, var } => {
                sink.write_tag(1);
                sink.write_str(tok_name);
                sink.write_str(var);
            }
            Self::TokVariant {
                enum_name,
                variant,
                vars,
            } => {
                sink.write_tag(2);
                sink.write_str(enum_name);
                sink.write_str(variant);
                sink.write_slice(vars);
            }
            Self::ByteRead {
                var,
                kind,
                len_expr,
            } => {
                sink.write_tag(3);
                sink.write_str(var);
                kind.canon_encode(sink);
                sink.write_opt(len_expr.as_ref());
            }
            Self::NonTerm(var) => {
                sink.write_tag(4);
                sink.write_str(var);
            }
            Self::TypedNonTerm {
                var,
                nonterm,
                args,
                repeat,
            } => {
                sink.write_tag(5);
                sink.write_str(var);
                sink.write_str(nonterm);
                sink.write_slice(args);
                repeat.canon_encode(sink);
            }
        }
    }
}

impl CanonEncode for GrammarRhs {
    #[deny(clippy::wildcard_enum_match_arm)]
    fn canon_encode(&self, sink: &mut CanonSink) {
        match self {
            Self::Ctor {
                enum_name,
                variant,
                args,
            } => {
                sink.write_tag(0);
                sink.write_str(enum_name);
                sink.write_str(variant);
                sink.write_slice(args);
            }
            Self::UnitCtor { enum_name, variant } => {
                sink.write_tag(1);
                sink.write_str(enum_name);
                sink.write_str(variant);
            }
            Self::BracketVar(var) => {
                sink.write_tag(2);
                sink.write_str(var);
            }
        }
    }
}

impl CanonEncode for FormatTarget {
    #[deny(clippy::wildcard_enum_match_arm)]
    fn canon_encode(&self, sink: &mut CanonSink) {
        match self {
            Self::Ctor { enum_name, variant } => {
                sink.write_tag(0);
                sink.write_str(enum_name);
                sink.write_str(variant);
            }
            Self::CtorField {
                enum_name,
                variant,
                field,
            } => {
                sink.write_tag(1);
                sink.write_str(enum_name);
                sink.write_str(variant);
                sink.write_str(field);
            }
            Self::NonTerm(nt) => {
                sink.write_tag(2);
                sink.write_str(nt);
            }
        }
    }
}

impl CanonEncode for FormatDirective {
    #[deny(clippy::wildcard_enum_match_arm)]
    fn canon_encode(&self, sink: &mut CanonSink) {
        match self {
            Self::Tight(v) => {
                sink.write_tag(0);
                sink.write_slice(v);
            }
            Self::TightBefore(v) => {
                sink.write_tag(1);
                sink.write_slice(v);
            }
            Self::TightAfter(v) => {
                sink.write_tag(2);
                sink.write_slice(v);
            }
            Self::TightAround(v) => {
                sink.write_tag(3);
                sink.write_slice(v);
            }
            Self::SpaceBefore(v) => {
                sink.write_tag(4);
                sink.write_slice(v);
            }
            Self::SpaceAfter(v) => {
                sink.write_tag(5);
                sink.write_slice(v);
            }
            Self::TightInside { open, close } => {
                sink.write_tag(6);
                sink.write_str(open);
                sink.write_str(close);
            }
            Self::SpaceInside { open, close } => {
                sink.write_tag(7);
                sink.write_str(open);
                sink.write_str(close);
            }
            Self::Line(v) => {
                sink.write_tag(8);
                sink.write_slice(v);
            }
            Self::BlankLine(v) => {
                sink.write_tag(9);
                sink.write_slice(v);
            }
            Self::Group(v) => {
                sink.write_tag(10);
                sink.write_slice(v);
            }
            Self::Block(v) => {
                sink.write_tag(11);
                sink.write_slice(v);
            }
            Self::Inline(v) => {
                sink.write_tag(12);
                sink.write_slice(v);
            }
            Self::Indent(v) => {
                sink.write_tag(13);
                sink.write_slice(v);
            }
            Self::Steerable {
                no_trailing_sep,
                targets,
            } => {
                sink.write_tag(14);
                sink.write_bool(*no_trailing_sep);
                sink.write_slice(targets);
            }
            Self::Verbatim(v) => {
                sink.write_tag(15);
                sink.write_slice(v);
            }
            Self::Scoped {
                scopes,
                directives,
                span: _,
            } => {
                sink.write_tag(16);
                sink.write_slice(scopes);
                sink.write_slice(directives);
            }
            Self::SoftLine(v) => {
                sink.write_tag(17);
                sink.write_slice(v);
            }
            Self::Chain(v) => {
                sink.write_tag(18);
                sink.write_slice(v);
            }
        }
    }
}

impl CanonEncode for GrammarItemDecl {
    #[deny(clippy::wildcard_enum_match_arm)]
    fn canon_encode(&self, sink: &mut CanonSink) {
        match self {
            Self::InlineToken(tok) => {
                sink.write_tag(0);
                tok.canon_encode(sink);
            }
            Self::Precedence { levels, span: _ } => {
                sink.write_tag(1);
                sink.write_slice(levels);
            }
            Self::Format {
                directives,
                span: _,
            } => {
                sink.write_tag(4);
                sink.write_slice(directives);
            }
            Self::Rule {
                items,
                rhs,
                guard,
                span: _,
            } => {
                sink.write_tag(2);
                sink.write_slice(items);
                rhs.canon_encode(sink);
                sink.write_opt(guard.as_ref());
            }
            Self::NonTermBlock {
                name,
                params,
                ast_ty,
                items,
                span: _,
            } => {
                sink.write_tag(3);
                sink.write_str(name);
                sink.write_slice(params);
                sink.write_str(ast_ty);
                sink.write_slice(items);
            }
        }
    }
}

impl CanonEncode for GrammarDeclBlock {
    fn canon_encode(&self, sink: &mut CanonSink) {
        let Self {
            name,
            source,
            ast_ty,
            items,
            span: _,
        } = self;
        sink.write_str(name);
        sink.write_str(source);
        sink.write_str(ast_ty);
        sink.write_slice(items);
    }
}

impl CanonEncode for StatePat {
    #[deny(clippy::wildcard_enum_match_arm)]
    fn canon_encode(&self, sink: &mut CanonSink) {
        match self {
            Self::Unit(name) => {
                sink.write_tag(0);
                sink.write_str(name);
            }
            Self::Tuple(name, args) => {
                sink.write_tag(1);
                sink.write_str(name);
                sink.write_slice(args);
            }
            Self::Struct(name, fields) => {
                sink.write_tag(2);
                sink.write_str(name);
                sink.write_slice(fields);
            }
        }
    }
}

impl CanonEncode for StateExpr {
    #[deny(clippy::wildcard_enum_match_arm)]
    fn canon_encode(&self, sink: &mut CanonSink) {
        match self {
            Self::Unit(name) => {
                sink.write_tag(0);
                sink.write_str(name);
            }
            Self::Tuple(name, args) => {
                sink.write_tag(1);
                sink.write_str(name);
                sink.write_slice(args);
            }
            Self::Struct(name, fields) => {
                sink.write_tag(2);
                sink.write_str(name);
                sink.write_slice(fields);
            }
            Self::If {
                cond,
                then_st,
                else_st,
            } => {
                sink.write_tag(3);
                cond.canon_encode(sink);
                then_st.canon_encode(sink);
                else_st.canon_encode(sink);
            }
            Self::Match { scrutinee, arms } => {
                sink.write_tag(4);
                scrutinee.canon_encode(sink);
                sink.write_slice(arms);
            }
        }
    }
}

impl CanonEncode for StateTrans {
    fn canon_encode(&self, sink: &mut CanonSink) {
        let Self { from, to, span: _ } = self;
        from.canon_encode(sink);
        to.canon_encode(sink);
    }
}

impl CanonEncode for TapeDiff {
    fn canon_encode(&self, sink: &mut CanonSink) {
        let Self {
            tape,
            pat,
            after,
            span: _,
        } = self;
        sink.write_str(tape);
        pat.canon_encode(sink);
        sink.write_opt(after.as_ref());
    }
}

impl CanonEncode for WhereClause {
    #[deny(clippy::wildcard_enum_match_arm)]
    fn canon_encode(&self, sink: &mut CanonSink) {
        match self {
            Self::Requires(e, _) => {
                sink.write_tag(0);
                e.canon_encode(sink);
            }
            Self::Let(p, e, _) => {
                sink.write_tag(1);
                p.canon_encode(sink);
                e.canon_encode(sink);
            }
            Self::Emit(e, _) => {
                sink.write_tag(2);
                e.canon_encode(sink);
            }
            Self::RequiresElse(e, arm, _) => {
                sink.write_tag(3);
                e.canon_encode(sink);
                arm.canon_encode(sink);
            }
            Self::LetElse(p, e, arm, _) => {
                sink.write_tag(4);
                p.canon_encode(sink);
                e.canon_encode(sink);
                arm.canon_encode(sink);
            }
        }
    }
}

impl CanonEncode for ElseArm {
    fn canon_encode(&self, sink: &mut CanonSink) {
        let Self {
            name,
            items,
            span: _,
        } = self;
        sink.write_opt_str(name.as_deref());
        sink.write_slice(items);
    }
}

impl CanonEncode for ElseItem {
    #[deny(clippy::wildcard_enum_match_arm)]
    fn canon_encode(&self, sink: &mut CanonSink) {
        match self {
            Self::Let(p, e, _) => {
                sink.write_tag(0);
                p.canon_encode(sink);
                e.canon_encode(sink);
            }
            Self::Emit(e, _) => {
                sink.write_tag(1);
                e.canon_encode(sink);
            }
            Self::Update(tape, e, _) => {
                sink.write_tag(2);
                sink.write_str(tape);
                e.canon_encode(sink);
            }
            Self::Goto(st, _) => {
                sink.write_tag(3);
                st.canon_encode(sink);
            }
        }
    }
}

impl CanonEncode for RuleDecl {
    fn canon_encode(&self, sink: &mut CanonSink) {
        let Self {
            name,
            has_input_parens,
            input,
            extra_inputs,
            state_trans,
            ret_ty,
            diffs,
            where_clauses,
            ret_expr,
            delegate,
            infer_ret_ty,
            span: _,
        } = self;
        sink.write_str(name);
        sink.write_bool(*has_input_parens);
        sink.write_opt(input.as_ref());
        sink.write_slice(extra_inputs);
        sink.write_opt(state_trans.as_ref());
        sink.write_opt(ret_ty.as_ref());
        sink.write_slice(diffs);
        sink.write_slice(where_clauses);
        sink.write_opt(ret_expr.as_ref());
        if let Some((target, _)) = delegate {
            sink.write_tag(1);
            sink.write_str(target);
        } else if *infer_ret_ty {
            sink.write_tag(2);
        }
    }
}

impl CanonEncode for MachineItem {
    #[deny(clippy::wildcard_enum_match_arm)]
    fn canon_encode(&self, sink: &mut CanonSink) {
        match self {
            Self::Tapes(decls, _) => {
                sink.write_tag(0);
                sink.write_slice(decls);
            }
            Self::States(variants, _) => {
                sink.write_tag(1);
                sink.write_slice(variants);
            }
            Self::Rule(rule) => {
                sink.write_tag(2);
                rule.canon_encode(sink);
            }
        }
    }
}

impl CanonEncode for MachineDecl {
    fn canon_encode(&self, sink: &mut CanonSink) {
        let Self {
            name,
            generic_params,
            ifaces,
            hooks,
            emits,
            items,
            stuck,
            span: _,
        } = self;
        sink.write_str(name);
        sink.write_slice(hooks);
        sink.write_opt(emits.as_ref());
        sink.write_slice(items);
        // Appended only when present so machines without opt-outs keep their digests.
        if !stuck.is_empty() {
            sink.write_tag(1);
            sink.write_slice(stuck);
        }
        // Appended only for v2 machine headers so existing machines keep their digests.
        if ifaces.len() >= 2 {
            sink.write_tag(3);
            sink.write_slice(generic_params);
            sink.write_slice(ifaces);
        } else if !generic_params.is_empty() || !ifaces.is_empty() {
            sink.write_tag(2);
            sink.write_slice(generic_params);
            sink.write_opt(ifaces.first());
        }
    }
}

impl CanonEncode for StuckOptOut {
    fn canon_encode(&self, sink: &mut CanonSink) {
        let Self {
            enum_name,
            variant,
            reason,
            span: _,
        } = self;
        sink.write_str(enum_name);
        sink.write_str(variant);
        sink.write_str(reason);
    }
}

impl CanonEncode for QueryDecl {
    fn canon_encode(&self, sink: &mut CanonSink) {
        let Self {
            name,
            params,
            ret_ty,
            body,
            span: _,
        } = self;
        sink.write_str(name);
        sink.write_slice(params);
        ret_ty.canon_encode(sink);
        body.canon_encode(sink);
    }
}

impl CanonEncode for HookBind {
    fn canon_encode(&self, sink: &mut CanonSink) {
        let Self {
            hook,
            op,
            args,
            result,
            span: _,
        } = self;
        sink.write_str(hook);
        sink.write_str(op);
        sink.write_slice(args);
        result.canon_encode(sink);
    }
}

impl CanonEncode for TestDecl {
    fn canon_encode(&self, sink: &mut CanonSink) {
        let Self {
            name,
            hook_binds,
            body,
            span: _,
        } = self;
        sink.write_str(name);
        sink.write_slice(hook_binds);
        body.canon_encode(sink);
    }
}

impl CanonEncode for FieldPat {
    #[deny(clippy::wildcard_enum_match_arm)]
    fn canon_encode(&self, sink: &mut CanonSink) {
        match self {
            Self::Named(name, pat) => {
                sink.write_tag(0);
                sink.write_str(name);
                pat.canon_encode(sink);
            }
            Self::Shorthand(name) => {
                sink.write_tag(1);
                sink.write_str(name);
            }
            Self::Rest => sink.write_tag(2),
        }
    }
}

impl CanonEncode for Pat {
    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive span-free canonical encoding over every Pat variant"
    )]
    #[deny(clippy::wildcard_enum_match_arm)]
    fn canon_encode(&self, sink: &mut CanonSink) {
        match self {
            Self::Wild(_) => sink.write_tag(0),
            Self::Int(n, _) => {
                sink.write_tag(1);
                sink.write_i128(*n);
            }
            Self::BigInt(n, _) => {
                sink.write_tag(2);
                sink.write_str(n);
            }
            Self::Float(raw, _) => {
                sink.write_tag(25);
                sink.write_str(raw);
            }
            Self::Bool(b, _) => {
                sink.write_tag(3);
                sink.write_bool(*b);
            }
            Self::Str(s, _) => {
                sink.write_tag(4);
                sink.write_str(s);
            }
            Self::Var(v, _) => {
                sink.write_tag(5);
                sink.write_str(v);
            }
            Self::At(v, inner, _) => {
                sink.write_tag(6);
                sink.write_str(v);
                inner.canon_encode(sink);
            }
            Self::Or(a, b, _) => {
                sink.write_tag(7);
                a.canon_encode(sink);
                b.canon_encode(sink);
            }
            Self::Some(p, _) => {
                sink.write_tag(8);
                p.canon_encode(sink);
            }
            Self::None(_) => sink.write_tag(9),
            Self::Ok(p, _) => {
                sink.write_tag(10);
                p.canon_encode(sink);
            }
            Self::Err(p, _) => {
                sink.write_tag(11);
                p.canon_encode(sink);
            }
            Self::Neg(p, _) => {
                sink.write_tag(30);
                p.canon_encode(sink);
            }
            Self::TupleList(elems, _) => {
                sink.write_tag(12);
                sink.write_usize(elems.len());
                for elem in elems {
                    elem.canon_encode(sink);
                }
            }
            Self::Tuple(..) => {
                sink.write_tag(12);
                if let Some(elems) = flatten_pat_tuple(self) {
                    sink.write_usize(elems.len());
                    for elem in elems {
                        elem.canon_encode(sink);
                    }
                }
            }
            Self::Ctor {
                enum_name,
                variant,
                args,
                span: _,
            } => {
                sink.write_tag(13);
                sink.write_str(enum_name);
                sink.write_str(variant);
                sink.write_slice(args);
            }
            Self::CtorStruct {
                enum_name,
                variant,
                fields,
                span: _,
            } => {
                sink.write_tag(14);
                sink.write_str(enum_name);
                sink.write_str(variant);
                sink.write_slice(fields);
            }
            Self::Struct {
                name,
                fields,
                span: _,
            } => {
                sink.write_tag(15);
                sink.write_opt_str(name.as_deref());
                sink.write_slice(fields);
            }
            Self::Bits(bfs, _) => {
                sink.write_tag(16);
                sink.write_slice(bfs);
            }
            Self::ListEmpty(_) => sink.write_tag(17),
            Self::ListSingle(p, _) => {
                sink.write_tag(18);
                p.canon_encode(sink);
            }
            Self::ListCons {
                head,
                tail,
                span: _,
            } => {
                sink.write_tag(19);
                head.canon_encode(sink);
                tail.canon_encode(sink);
            }
        }
    }
}

impl CanonEncode for QueryClause {
    #[deny(clippy::wildcard_enum_match_arm)]
    fn canon_encode(&self, sink: &mut CanonSink) {
        match self {
            Self::Requires(e, _) => {
                sink.write_tag(0);
                e.canon_encode(sink);
            }
            Self::RequiresForall {
                var,
                list_id,
                pred,
                span: _,
            } => {
                sink.write_tag(1);
                sink.write_str(var);
                sink.write_str(list_id);
                pred.canon_encode(sink);
            }
            Self::Let(p, e, _) => {
                sink.write_tag(2);
                p.canon_encode(sink);
                e.canon_encode(sink);
            }
        }
    }
}

impl CanonEncode for HandleArm {
    fn canon_encode(&self, sink: &mut CanonSink) {
        let Self {
            state_pat,
            rule_name,
            arg,
            span: _,
        } = self;
        state_pat.canon_encode(sink);
        sink.write_str(rule_name);
        arg.canon_encode(sink);
    }
}

impl CanonEncode for UnOp {
    #[deny(clippy::wildcard_enum_match_arm)]
    fn canon_encode(&self, sink: &mut CanonSink) {
        let tag = match self {
            Self::Not => 0,
            Self::Neg => 1,
        };
        sink.write_tag(tag);
    }
}

impl CanonEncode for BinOp {
    #[deny(clippy::wildcard_enum_match_arm)]
    fn canon_encode(&self, sink: &mut CanonSink) {
        let tag = match self {
            Self::Add => 0,
            Self::Sub => 1,
            Self::Mul => 2,
            Self::Div => 3,
            Self::Rem => 4,
            Self::BitAnd => 5,
            Self::BitOr => 6,
            Self::BitXor => 7,
            Self::Shl => 8,
            Self::Shr => 9,
            Self::Concat => 10,
            Self::Eq => 11,
            Self::Ne => 12,
            Self::Lt => 13,
            Self::Le => 14,
            Self::Gt => 15,
            Self::Ge => 16,
            Self::And => 17,
            Self::Or => 18,
            Self::Implies => 19,
        };
        sink.write_tag(tag);
    }
}

impl CanonEncode for Expr {
    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive span-free canonical encoding over every Expr variant"
    )]
    #[deny(clippy::wildcard_enum_match_arm)]
    fn canon_encode(&self, sink: &mut CanonSink) {
        match self {
            Self::Unconstrained(ty, _) => {
                sink.write_tag(36);
                ty.canon_encode(sink);
            }
            Self::Unit(_) => sink.write_tag(0),
            Self::Int(n, _) => {
                sink.write_tag(1);
                sink.write_i128(*n);
            }
            Self::BigInt(n, _) => {
                sink.write_tag(2);
                sink.write_str(n);
            }
            Self::Float(raw, _) => {
                sink.write_tag(45);
                sink.write_str(raw);
            }
            Self::Bool(b, _) => {
                sink.write_tag(3);
                sink.write_bool(*b);
            }
            Self::Str(s, _) => {
                sink.write_tag(4);
                sink.write_str(s);
            }
            Self::Var(v, _) => {
                sink.write_tag(5);
                sink.write_str(v);
            }
            Self::Tuple(..) => {
                sink.write_tag(6);
                if let Some(elems) = flatten_expr_tuple(self) {
                    sink.write_usize(elems.len());
                    for elem in elems {
                        elem.canon_encode(sink);
                    }
                }
            }
            Self::Pipe { lhs, rhs, span: _ } => {
                sink.write_tag(37);
                lhs.canon_encode(sink);
                rhs.canon_encode(sink);
            }
            Self::TupleList(elems, _) => {
                sink.write_tag(6);
                sink.write_usize(elems.len());
                for elem in elems {
                    elem.canon_encode(sink);
                }
            }
            Self::Forall {
                var,
                list_id,
                pred,
                span: _,
            } => {
                sink.write_tag(7);
                sink.write_str(var);
                sink.write_str(list_id);
                pred.canon_encode(sink);
            }
            Self::Exists {
                var,
                list_id,
                pred,
                span: _,
            } => {
                sink.write_tag(8);
                sink.write_str(var);
                sink.write_str(list_id);
                pred.canon_encode(sink);
            }
            Self::Some(e, _) => {
                sink.write_tag(9);
                e.canon_encode(sink);
            }
            Self::None(_) => sink.write_tag(10),
            Self::Ok(e, _) => {
                sink.write_tag(11);
                e.canon_encode(sink);
            }
            Self::Err(e, _) => {
                sink.write_tag(12);
                e.canon_encode(sink);
            }
            Self::MachineInit {
                machine,
                explicit_type_args,
                fields,
                hook_binds,
                span: _,
            } => {
                sink.write_tag(13);
                sink.write_str(machine);
                sink.write_slice(explicit_type_args);
                sink.write_slice(fields);
                sink.write_slice(hook_binds);
            }
            Self::MachineRun {
                machine,
                explicit_type_args,
                fields,
                handle_arms,
                hook_binds,
                span: _,
            } => {
                sink.write_tag(14);
                sink.write_str(machine);
                sink.write_slice(explicit_type_args);
                sink.write_slice(fields);
                sink.write_slice(handle_arms);
                sink.write_slice(hook_binds);
            }
            Self::ListFold {
                list,
                init,
                acc_var,
                acc_span: _,
                elem_var,
                elem_span: _,
                body,
                explicit_type_args,
                span: _,
            } => {
                sink.write_tag(15);
                list.canon_encode(sink);
                init.canon_encode(sink);
                sink.write_str(acc_var);
                sink.write_str(elem_var);
                body.canon_encode(sink);
                sink.write_slice(explicit_type_args);
            }
            Self::QualCall {
                ns,
                op,
                explicit_type_args,
                args,
                span: _,
            } => {
                sink.write_tag(16);
                sink.write_str(ns);
                sink.write_str(op);
                sink.write_slice(explicit_type_args);
                match args {
                    Some(xs) => {
                        sink.write_tag(1);
                        sink.write_slice(xs);
                    }
                    None => sink.write_tag(0),
                }
            }
            Self::CtorStruct {
                enum_name,
                variant,
                explicit_type_args,
                fields,
                span: _,
            } => {
                sink.write_tag(17);
                sink.write_str(enum_name);
                sink.write_str(variant);
                sink.write_slice(explicit_type_args);
                sink.write_slice(fields);
            }
            Self::StructLit {
                name,
                explicit_type_args,
                base,
                fields,
                span: _,
            } => {
                sink.write_tag(18);
                sink.write_str(name);
                sink.write_slice(explicit_type_args);
                sink.write_opt(base.as_ref());
                sink.write_slice(fields);
            }
            Self::List(xs, _) => {
                sink.write_tag(19);
                sink.write_slice(xs);
            }
            Self::ListCons {
                head,
                tail,
                span: _,
            } => {
                sink.write_tag(20);
                head.canon_encode(sink);
                tail.canon_encode(sink);
            }
            Self::Call {
                callee,
                explicit_type_args,
                args,
                span: _,
            } => {
                sink.write_tag(21);
                sink.write_str(callee);
                sink.write_slice(explicit_type_args);
                sink.write_slice(args);
            }
            Self::MethodCall {
                base,
                method,
                args,
                span: _,
            } => {
                sink.write_tag(22);
                base.canon_encode(sink);
                sink.write_str(method);
                sink.write_slice(args);
            }
            Self::Field {
                base,
                field,
                span: _,
            } => {
                sink.write_tag(23);
                base.canon_encode(sink);
                sink.write_str(field);
            }
            Self::Try(e, _) => {
                sink.write_tag(24);
                e.canon_encode(sink);
            }
            Self::Assert {
                cond,
                rest,
                span: _,
            } => {
                sink.write_tag(25);
                cond.canon_encode(sink);
                sink.write_opt(rest.as_ref());
            }
            Self::Let {
                pat,
                ty,
                value,
                body,
                span: _,
            } => {
                sink.write_tag(26);
                pat.canon_encode(sink);
                sink.write_opt(ty.as_ref());
                value.canon_encode(sink);
                body.canon_encode(sink);
            }
            Self::If {
                cond,
                then_br,
                else_br,
                span: _,
            } => {
                sink.write_tag(27);
                cond.canon_encode(sink);
                then_br.canon_encode(sink);
                else_br.canon_encode(sink);
            }
            Self::Match {
                scrutinee,
                arms,
                span: _,
            } => {
                sink.write_tag(28);
                scrutinee.canon_encode(sink);
                sink.write_slice(arms);
            }
            Self::TemporalMatch {
                trace,
                s1,
                mid,
                s2,
                clauses,
                then_br,
                else_br,
                span: _,
            } => {
                sink.write_tag(29);
                trace.canon_encode(sink);
                sink.write_str(s1);
                sink.write_str(mid);
                sink.write_str(s2);
                sink.write_slice(clauses);
                then_br.canon_encode(sink);
                else_br.canon_encode(sink);
            }
            Self::Unary { op, expr, span: _ } => {
                sink.write_tag(30);
                op.canon_encode(sink);
                expr.canon_encode(sink);
            }
            Self::Binary {
                op,
                lhs,
                rhs,
                span: _,
            } => {
                sink.write_tag(31);
                op.canon_encode(sink);
                lhs.canon_encode(sink);
                rhs.canon_encode(sink);
            }
            Self::IsPat { expr, pat, span: _ } => {
                sink.write_tag(32);
                expr.canon_encode(sink);
                pat.canon_encode(sink);
            }
            Self::Discard(e, _) => {
                sink.write_tag(33);
                e.canon_encode(sink);
            }
            Self::Lambda {
                params,
                body,
                span: _,
            } => {
                sink.write_tag(34);
                sink.write_slice(params);
                body.canon_encode(sink);
            }
            Self::HandleEffect {
                expr,
                handlers,
                span: _,
            } => {
                sink.write_tag(35);
                expr.canon_encode(sink);
                sink.write_slice(handlers);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::canon_surface_source;

    #[test]
    fn canon_surface_ignores_comments_and_whitespace_and_detects_mutations() {
        let a = "pub fn add(x: Int, y: Int) -> Int { x + y }\ntest t { add(1, 2) }\n";
        let b = "// leading comment\n\npub   fn   add(\n    x: Int,\n    y: Int,\n) -> Int {\n    /* body */ x + y\n}\n\ntest t {\n    add(1, 2)\n}\n";
        let mut_op = "pub fn add(x: Int, y: Int) -> Int { x - y }\ntest t { add(1, 2) }\n";
        let mut_pub = "fn add(x: Int, y: Int) -> Int { x + y }\ntest t { add(1, 2) }\n";

        assert_eq!(
            canon_surface_source(a).expect("hash a"),
            canon_surface_source(b).expect("hash b"),
            "comments and whitespace must not alter canon_surface"
        );
        assert_ne!(
            canon_surface_source(a).expect("hash a"),
            canon_surface_source(mut_op).expect("hash mut_op"),
            "operator mutation must rotate canon_surface"
        );
        assert_ne!(
            canon_surface_source(a).expect("hash a"),
            canon_surface_source(mut_pub).expect("hash mut_pub"),
            "pub visibility toggle must rotate canon_surface"
        );
    }

    #[test]
    fn canon_surface_covers_explicit_type_args_and_const_minimum() {
        use crate::lang::ast::{Expr, GenericParam, TopItem, TypeExpr};
        let program = super::parse_program("fn f<N>(x: Int) -> Int { g(x) }\n").expect("parses");
        let base = super::canon_surface(&program);
        let edit = |edit: &dyn Fn(&mut crate::lang::ast::FnDecl)| {
            let mut program = program.clone();
            let TopItem::Fn(f) = &mut program.items[0] else {
                panic!("expected a fn");
            };
            edit(f);
            super::canon_surface(&program)
        };
        let nat = |min| {
            edit(&|f| {
                f.generic_params = vec![GenericParam::ConstNat {
                    name: "N".to_owned(),
                    min,
                    span: f.span,
                }];
            })
        };
        let turbofish = edit(&|f| {
            let Expr::Call {
                explicit_type_args, ..
            } = &mut f.body
            else {
                panic!("expected a call");
            };
            explicit_type_args.push(TypeExpr::Int);
        });
        assert_ne!(turbofish, base);
        assert_ne!(nat(0), base);
        assert_ne!(nat(0), nat(1));
    }

    #[test]
    fn canon_surface_distinguishes_flat_triple_from_nested_pair() {
        let flat_expr = "test t { (1, 2, 3) }\n";
        let nested_expr = "test t { (1, (2, 3)) }\n";
        assert_ne!(
            canon_surface_source(flat_expr).expect("flat expr"),
            canon_surface_source(nested_expr).expect("nested expr"),
            "(1, 2, 3) and (1, (2, 3)) must never collide in canon_surface"
        );

        let flat_pat = "fn f(x: (Int, Int, Int)) -> Int { match x { (a, b, c) => a + b + c } }\n";
        let nested_pat =
            "fn f(x: (Int, (Int, Int))) -> Int { match x { (a, (b, c)) => a + b + c } }\n";
        assert_ne!(
            canon_surface_source(flat_pat).expect("flat pat"),
            canon_surface_source(nested_pat).expect("nested pat"),
            "(a, b, c) and (a, (b, c)) patterns must never collide in canon_surface"
        );
    }

    #[test]
    fn canon_surface_hashes_machine_states_as_a_set() {
        let hash = |ty: &str| {
            canon_surface_source(&format!("fn f(c: {ty}) -> Int {{ 1 }}\n")).expect("hashes")
        };
        assert_eq!(hash("Conn::{A, B}"), hash("Conn::{B, A, B,}"));
        assert_eq!(hash("Conn::Open"), hash("Conn::{Open}"));
        for other in ["Conn", "Conn::A", "Conn::{A, C}", "Conn<4>::{A, B}", "Other::{A, B}"] {
            assert_ne!(hash("Conn::{A, B}"), hash(other), "{other}");
        }
    }
}
