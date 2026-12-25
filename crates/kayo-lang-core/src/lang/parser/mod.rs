#![forbid(unsafe_code)]
//! Recursive-descent + Pratt parser for finalized `kayo-lang`.

mod decl;
mod expr;
mod grammar;
mod iface;
mod pat;
#[cfg(test)]
mod tests;

pub use crate::lang::fmt::parse_kayo_cst as parse_cst;

use std::collections::BTreeSet;

use crate::lang::ast::{Program, TopItem, TypeExpr, WideNat};
use crate::lang::span::{LangError, Span};
use crate::lang::token::{Token, TokenKind, lex};
use kayo_native_rt::KayoInt;

/// Parse a `.kayo` source string into a surface [`Program`].
///
/// # Errors
///
/// Returns [`LangError::Parse`] on any lexical or syntax error.
pub fn parse_program(src: &str) -> Result<Program, LangError> {
    let tokens = lex(src)?;
    parse_tokens(tokens)
}

/// Parse an already-lexed [`Token`] stream (terminated by [`TokenKind::Eof`]) into a [`Program`].
///
/// # Errors
///
/// Returns [`LangError::Parse`] on any syntax error.
pub fn parse_tokens(tokens: Vec<Token>) -> Result<Program, LangError> {
    kayo_par::with_worker_stack(|| Parser::new(tokens).parse_program())
}

/// Maximum syntactic nesting depth allowed by [`Parser`] and [`parse_cst`].
///
/// Sequential block statements (`let`, `assert(..);`, `discard(..);`) are not nesting and never
/// consume this budget; they are bounded by [`MAX_STATEMENT_SPINE`].
pub const MAX_PARSE_DEPTH: usize = 256;

/// Maximum number of sequential block statements enclosing any single expression, summed over
/// all enclosing blocks.
///
/// A statement sequence folds into a right-nested `Expr::Let` / `Expr::Assert` spine, so this
/// bound together with [`MAX_PARSE_DEPTH`] bounds the depth of every parsed AST.
pub const MAX_STATEMENT_SPINE: usize = 1024;

pub(super) struct Parser {
    pub(super) tokens: Vec<Token>,
    pub(super) pos: usize,
    /// Disables `Enum::Variant { ... }` brace parsing inside unparenthesized `if`/`match` headers.
    pub(super) no_struct_brace: bool,
    /// Current recursion nesting depth (capped at [`MAX_PARSE_DEPTH`]).
    pub(super) depth: usize,
    /// Sequential statements enclosing the current position (capped at [`MAX_STATEMENT_SPINE`]).
    pub(super) statement_spine: usize,
}

impl Parser {
    const fn new(tokens: Vec<Token>) -> Self {
        Self {
            tokens,
            pos: 0,
            no_struct_brace: false,
            depth: 0,
            statement_spine: 0,
        }
    }

    pub(super) fn with_depth<T>(
        &mut self,
        f: impl FnOnce(&mut Self) -> Result<T, LangError>,
    ) -> Result<T, LangError> {
        if self.depth >= MAX_PARSE_DEPTH {
            return Err(LangError::parse(
                self.span(),
                format!("nesting depth exceeds limit ({MAX_PARSE_DEPTH})"),
            ));
        }
        self.depth += 1;
        let res = f(self);
        self.depth -= 1;
        res
    }

    fn peek(&self) -> &Token {
        self.tokens
            .get(self.pos)
            .unwrap_or_else(|| &self.tokens[self.tokens.len() - 1])
    }

    fn peek_at(&self, offset: usize) -> &Token {
        let idx = self.pos.saturating_add(offset);
        self.tokens
            .get(idx)
            .unwrap_or_else(|| &self.tokens[self.tokens.len() - 1])
    }

    fn peek_kind(&self) -> &TokenKind {
        &self.peek().kind
    }

    fn span(&self) -> Span {
        self.peek().span
    }

    /// Span of the most recently consumed token.
    fn prev_span(&self) -> Span {
        self.tokens[self.pos.saturating_sub(1)].span
    }

    fn bump(&mut self) -> Token {
        let tok = self.peek().clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    fn eat(&mut self, expected: &TokenKind) -> bool {
        if self.peek_kind() == expected {
            self.bump();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, expected: &TokenKind, label: &str) -> Result<Span, LangError> {
        if self.peek_kind() == expected {
            Ok(self.bump().span)
        } else {
            Err(LangError::parse(
                self.span(),
                format!("expected {label}, found `{:?}`", self.peek_kind()),
            ))
        }
    }

    fn expect_gt(&mut self) -> Result<Span, LangError> {
        self.expect(&TokenKind::Gt, "`>`")
    }

    /// `true` when the next token is the contextual keyword identifier `kw`.
    fn at_contextual(&self, kw: &str) -> bool {
        matches!(self.peek_kind(), TokenKind::Ident(s) if s == kw)
    }

    /// `true` when the token at `offset` is the contextual keyword identifier `kw`.
    fn at_contextual_at(&self, offset: usize, kw: &str) -> bool {
        matches!(&self.peek_at(offset).kind, TokenKind::Ident(s) if s == kw)
    }

    fn expect_contextual(&mut self, kw: &str) -> Result<Span, LangError> {
        if self.at_contextual(kw) {
            Ok(self.bump().span)
        } else {
            Err(LangError::parse(
                self.span(),
                format!("expected `{kw}`, found `{:?}`", self.peek_kind()),
            ))
        }
    }

    fn expect_ident(&mut self) -> Result<(String, Span), LangError> {
        match self.peek_kind().clone() {
            TokenKind::Ident(name) => {
                let sp = self.bump().span;
                Ok((name, sp))
            }
            other => Err(LangError::parse(
                self.span(),
                format!("expected identifier, found `{other:?}`"),
            )),
        }
    }

    /// Accept identifiers OR contextual field/projection keywords (like `tapes` in `.tapes`,
    /// `states`, `left`, `right`, `tokens`, `token`, `grammar`, `query`, `rule`, `handle`).
    fn expect_field_or_ident(&mut self) -> Result<(String, Span), LangError> {
        let sp = self.span();
        let name = match self.peek_kind().clone() {
            TokenKind::Ident(s) => s,
            TokenKind::KwTapes => "tapes".to_owned(),
            TokenKind::KwStates => "states".to_owned(),
            TokenKind::KwLeft => "left".to_owned(),
            TokenKind::KwRight => "right".to_owned(),
            TokenKind::KwTokens => "tokens".to_owned(),
            TokenKind::KwToken => "token".to_owned(),
            TokenKind::KwGrammar => "grammar".to_owned(),
            TokenKind::KwQuery => "query".to_owned(),
            TokenKind::KwRule => "rule".to_owned(),
            TokenKind::KwHandle => "handle".to_owned(),
            TokenKind::KwTest => "test".to_owned(),
            TokenKind::KwLaw => "law".to_owned(),
            TokenKind::KwMapping => "mapping".to_owned(),
            TokenKind::KwMachine => "machine".to_owned(),
            other => {
                return Err(LangError::parse(
                    sp,
                    format!("expected field or identifier, found `{other:?}`"),
                ));
            }
        };
        self.bump();
        Ok((name, sp))
    }

    fn expect_str(&mut self) -> Result<(String, Span), LangError> {
        match self.peek_kind().clone() {
            TokenKind::Str(s) => {
                let sp = self.bump().span;
                Ok((s, sp))
            }
            other => Err(LangError::parse(
                self.span(),
                format!("expected string literal, found `{other:?}`"),
            )),
        }
    }

    fn expect_int(&mut self) -> Result<(i128, Span), LangError> {
        if self.eat(&TokenKind::Minus) {
            let sp0 = self.span();
            match self.peek_kind().clone() {
                TokenKind::Int(v) => {
                    let sp = self.bump().span;
                    Ok((-v, sp0.merge(sp)))
                }
                other => Err(LangError::parse(
                    sp0,
                    format!("expected integer after `-`, found `{other:?}`"),
                )),
            }
        } else {
            match self.peek_kind().clone() {
                TokenKind::Int(v) => {
                    let sp = self.bump().span;
                    Ok((v, sp))
                }
                other => Err(LangError::parse(
                    self.span(),
                    format!("expected integer literal, found `{other:?}`"),
                )),
            }
        }
    }

    fn parse_program(&mut self) -> Result<Program, LangError> {
        let mut items = Vec::new();
        let mut tests = Vec::new();
        let mut pub_decls = std::collections::BTreeSet::new();
        while *self.peek_kind() != TokenKind::Eof {
            if *self.peek_kind() == TokenKind::KwTest {
                tests.push(self.parse_test_decl()?);
            } else {
                let pub_sp = self.span();
                let is_pub = self.eat(&TokenKind::KwPub);
                let mut item = self.parse_top_item()?;
                if is_pub {
                    if let TopItem::Import { is_pub, .. } = &mut item {
                        *is_pub = true;
                    } else if let Some(key) = super::resolve::decl_key(&item) {
                        pub_decls.insert(key);
                    } else {
                        return Err(LangError::parse(
                            pub_sp,
                            "`use law_group` cannot be marked `pub`",
                        ));
                    }
                }
                items.push(item);
            }
        }
        let mut prog = Program {
            items,
            tests,
            modules: Vec::new(),
            decl_modules: super::ast::DeclModules::default(),
            pub_decls,
        };
        crate::lang::ast::assign_node_ids(&mut prog);
        Ok(prog)
    }

    fn parse_top_item(&mut self) -> Result<TopItem, LangError> {
        match self.peek_kind() {
            TokenKind::KwImport => self.parse_import(),
            TokenKind::KwConst => self.parse_const(),
            TokenKind::KwStruct | TokenKind::KwLinear | TokenKind::KwAffine => {
                self.parse_struct().map(TopItem::Struct)
            }
            TokenKind::KwEnum => self.parse_enum().map(TopItem::Enum),
            TokenKind::Hash if self.at_stuck_attr() => {
                self.parse_stuck_machine().map(TopItem::Machine)
            }
            TokenKind::Hash if self.at_proof_only_relation() => {
                self.parse_relation().map(TopItem::Relation)
            }
            TokenKind::Hash | TokenKind::KwPartial | TokenKind::KwFn => {
                self.parse_fn().map(|f| TopItem::Fn(Box::new(f)))
            }
            TokenKind::Ident(kw) => match kw.as_str() {
                "transparent" => self.parse_fn().map(|f| TopItem::Fn(Box::new(f))),
                "abi" => self.parse_abi().map(TopItem::Abi),
                "refinement" => self
                    .parse_refinement()
                    .map(|r| TopItem::Refinement(Box::new(r))),
                "law_group" => self.parse_law_group().map(TopItem::LawGroup),
                "use" => self.parse_use_law_group().map(TopItem::UseLawGroup),
                "premise" => self.parse_law().map(TopItem::Law),
                "relation" => self.parse_relation().map(TopItem::Relation),
                other => Err(LangError::parse(
                    self.span(),
                    format!("unexpected top-level identifier `{other}`"),
                )),
            },
            TokenKind::KwTapes => self.parse_tapes_group(),
            TokenKind::KwEffect => self.parse_effect().map(TopItem::Effect),
            TokenKind::KwLaw => self.parse_law().map(TopItem::Law),
            TokenKind::KwMapping => self.parse_mapping().map(TopItem::Mapping),
            TokenKind::KwTokens => self.parse_tokens_group(),
            TokenKind::KwGrammar => self.parse_grammar().map(TopItem::Grammar),
            TokenKind::KwMachine => self.parse_machine().map(TopItem::Machine),
            TokenKind::KwQuery => self.parse_query().map(TopItem::Query),
            other => Err(LangError::parse(
                self.span(),
                format!("unexpected top-level token `{other:?}`"),
            )),
        }
    }

    fn parse_type(&mut self) -> Result<TypeExpr, LangError> {
        self.with_depth(Self::parse_type_inner)
    }

    fn parse_type_inner(&mut self) -> Result<TypeExpr, LangError> {
        if self.eat(&TokenKind::LParen) {
            let mut elems = vec![self.parse_type()?];
            self.expect(&TokenKind::Comma, "`,`")?;
            elems.push(self.parse_type()?);
            while self.eat(&TokenKind::Comma) {
                if *self.peek_kind() == TokenKind::RParen {
                    break;
                }
                elems.push(self.parse_type()?);
            }
            self.expect(&TokenKind::RParen, "`)`")?;
            let mut acc = elems.pop().expect("tuple has at least 2 elements");
            for (i, prev) in elems.into_iter().rev().enumerate() {
                acc = TypeExpr::Tuple(Box::new(prev), Box::new(acc), i != 0);
            }
            return Ok(acc);
        }
        let ty = self.parse_named_type()?;
        let applied = !matches!(
            ty,
            TypeExpr::Unit
                | TypeExpr::Bool
                | TypeExpr::U8
                | TypeExpr::U16
                | TypeExpr::U32
                | TypeExpr::U64
                | TypeExpr::I64
                | TypeExpr::U256
                | TypeExpr::F32
                | TypeExpr::F64
                | TypeExpr::Int
                | TypeExpr::Str
                | TypeExpr::Bytes
        );
        if applied && self.eat(&TokenKind::ColonColon) {
            return Ok(TypeExpr::MachineStates(Box::new(ty), self.parse_state_set()?.into()));
        }
        Ok(ty)
    }

    fn parse_named_type(&mut self) -> Result<TypeExpr, LangError> {
        let (name, _) = self.expect_ident()?;
        match name.as_str() {
            "Unit" => Ok(TypeExpr::Unit),
            "Bool" => Ok(TypeExpr::Bool),
            "U8" => Ok(TypeExpr::U8),
            "U16" => Ok(TypeExpr::U16),
            "U32" => Ok(TypeExpr::U32),
            "U64" => Ok(TypeExpr::U64),
            "I64" => Ok(TypeExpr::I64),
            "U256" => Ok(TypeExpr::U256),
            "F32" => Ok(TypeExpr::F32),
            "F64" => Ok(TypeExpr::F64),
            "Int" => Ok(TypeExpr::Int),
            "Str" => Ok(TypeExpr::Str),
            "Bytes" => Ok(TypeExpr::Bytes),
            "Option" => {
                self.expect(&TokenKind::Lt, "`<`")?;
                let t = self.parse_type_arg()?;
                self.expect_gt()?;
                Ok(TypeExpr::Option(Box::new(t)))
            }
            "Result" => {
                self.expect(&TokenKind::Lt, "`<`")?;
                let t = self.parse_type_arg()?;
                self.expect(&TokenKind::Comma, "`,`")?;
                let e = self.parse_type_arg()?;
                self.expect_gt()?;
                Ok(TypeExpr::Result(Box::new(t), Box::new(e)))
            }
            "List" => {
                self.expect(&TokenKind::Lt, "`<`")?;
                let t = self.parse_type_arg()?;
                self.expect_gt()?;
                Ok(TypeExpr::List(Box::new(t)))
            }
            "Trace" => {
                self.expect(&TokenKind::Lt, "`<`")?;
                let m = self.parse_type_arg()?;
                self.expect_gt()?;
                Ok(TypeExpr::Trace(Box::new(m)))
            }
            "Map" => {
                self.expect(&TokenKind::Lt, "`<`")?;
                let k = self.parse_type_arg()?;
                self.expect(&TokenKind::Comma, "`,`")?;
                let v = self.parse_type_arg()?;
                self.expect_gt()?;
                Ok(TypeExpr::Map(Box::new(k), Box::new(v)))
            }
            "Set" => {
                self.expect(&TokenKind::Lt, "`<`")?;
                let t = self.parse_type_arg()?;
                self.expect_gt()?;
                Ok(TypeExpr::Set(Box::new(t)))
            }
            "Pool" => {
                self.expect(&TokenKind::Lt, "`<`")?;
                let m = self.parse_type_arg()?;
                self.expect_gt()?;
                Ok(TypeExpr::Pool(Box::new(m)))
            }
            _ => {
                let mut args = Vec::new();
                if self.eat(&TokenKind::Lt) {
                    while *self.peek_kind() != TokenKind::Gt {
                        args.push(self.parse_type_arg()?);
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    self.expect_gt()?;
                }
                Ok(TypeExpr::Named(name, args))
            }
        }
    }

    /// State set of a machine type after `::`: `Open` or `{Open, Closed}`; never empty.
    fn parse_state_set(&mut self) -> Result<BTreeSet<String>, LangError> {
        if !self.eat(&TokenKind::LBrace) {
            return Ok(BTreeSet::from([self.expect_ident()?.0]));
        }
        let mut states = BTreeSet::from([self.expect_ident()?.0]);
        while self.eat(&TokenKind::Comma) && *self.peek_kind() != TokenKind::RBrace {
            states.insert(self.expect_ident()?.0);
        }
        self.expect(&TokenKind::RBrace, "`}`")?;
        Ok(states)
    }

    /// Optional explicit generic arguments `::<T, 3, N + 1>` (empty when absent).
    fn parse_opt_turbofish(&mut self) -> Result<Vec<TypeExpr>, LangError> {
        let mut args = Vec::new();
        if *self.peek_kind() != TokenKind::ColonColon || self.peek_at(1).kind != TokenKind::Lt {
            return Ok(args);
        }
        self.bump();
        self.bump();
        while *self.peek_kind() != TokenKind::Gt {
            args.push(self.parse_type_arg()?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        let end = self.expect_gt()?;
        if args.is_empty() {
            return Err(LangError::parse(end, "empty generic argument list `::<>`"));
        }
        Ok(args)
    }

    /// Generic type argument: a type, or linear const-`Nat` arithmetic over integer literals and
    /// `const` parameters (`32`, `N + 1`, `2 * N - 1`).
    ///
    /// A bare identifier stays [`TypeExpr::Named`]; resolution decides whether it names a type or a
    /// `const` parameter.
    fn parse_type_arg(&mut self) -> Result<TypeExpr, LangError> {
        Ok(match self.with_depth(|p| p.parse_type_arg_bp(0))? {
            TypeArg::Type(ty) => ty,
            TypeArg::Nat(e) => TypeExpr::ConstNat(e.into_expr()),
        })
    }

    fn parse_type_arg_bp(&mut self, min_bp: u8) -> Result<TypeArg, LangError> {
        let mut lhs = self.parse_type_arg_atom()?;
        loop {
            let (l_bp, r_bp) = match self.peek_kind() {
                TokenKind::Plus | TokenKind::Minus => (1, 2),
                TokenKind::Star => (3, 4),
                _ => break,
            };
            if l_bp < min_bp {
                break;
            }
            let op_tok = self.bump();
            let rhs = self.with_depth(|p| p.parse_type_arg_bp(r_bp))?;
            let a = const_nat_operand(lhs, op_tok.span)?;
            let b = const_nat_operand(rhs, op_tok.span)?;
            lhs = TypeArg::Nat(match op_tok.kind {
                TokenKind::Plus => a.add(b),
                TokenKind::Minus => a.sub(b),
                _ => a.mul(b).ok_or_else(|| {
                    LangError::parse(
                        op_tok.span,
                        "const-generic multiplication must have a literal factor",
                    )
                })?,
            });
        }
        Ok(lhs)
    }

    /// Refuses a hexadecimal literal where the grammar takes a `DecLit`.
    fn expect_decimal(&self) -> Result<(), LangError> {
        if self.peek().hex {
            return Err(LangError::parse(
                self.span(),
                "a const `Nat` literal must be decimal, found a hexadecimal literal",
            ));
        }
        Ok(())
    }

    fn parse_type_arg_atom(&mut self) -> Result<TypeArg, LangError> {
        self.expect_decimal()?;
        let literal = match self.peek_kind() {
            TokenKind::Int(v) => Some(KayoInt::from_i128(*v)),
            TokenKind::BigInt(v) => v.parse().ok(),
            _ => None,
        };
        if let Some(n) = literal {
            self.bump();
            return Ok(TypeArg::Nat(WideNat::lit(n)));
        }
        self.parse_type().map(TypeArg::Type)
    }
}

/// Generic type argument under construction.
enum TypeArg {
    Type(TypeExpr),
    Nat(WideNat),
}

/// Converts a const-generic arithmetic operand into its linear form.
fn const_nat_operand(arg: TypeArg, op_span: Span) -> Result<WideNat, LangError> {
    match arg {
        TypeArg::Nat(e) => Ok(e),
        TypeArg::Type(TypeExpr::Named(name, args)) if args.is_empty() => Ok(WideNat::var(name)),
        TypeArg::Type(other) => Err(LangError::parse(
            op_span,
            format!(
                "const-generic arithmetic operand must be an integer literal or a `const` parameter, found `{other:?}`"
            ),
        )),
    }
}
