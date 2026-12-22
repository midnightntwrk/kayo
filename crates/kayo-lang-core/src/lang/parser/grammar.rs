#![forbid(unsafe_code)]
//! `tokens` and `grammar` declaration block parsers.

use super::Parser;
use crate::lang::ast::{
    Assoc, BinOp, ByteReadKind, Expr, FormatDirective, FormatTarget, GrammarDeclBlock,
    GrammarItem, GrammarItemDecl, GrammarRepeat, GrammarRhs, Param, PrecLevel, TokenDecl,
    TokenGroupEntry, TopItem,
};
use crate::lang::span::{LangError, Span};
use crate::lang::token::TokenKind;

impl Parser {
    pub(super) fn parse_tokens_group(&mut self) -> Result<TopItem, LangError> {
        let start = self.expect(&TokenKind::KwTokens, "`tokens`")?;
        let (name, _) = self.expect_ident()?;
        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut entries = Vec::new();
        while *self.peek_kind() != TokenKind::RBrace && *self.peek_kind() != TokenKind::Eof {
            let sp = self.span();
            if self.eat(&TokenKind::DotDot) {
                let (group, gsp) = self.expect_ident()?;
                entries.push(TokenGroupEntry::Spread {
                    group,
                    span: sp.merge(gsp),
                });
            } else {
                let attrs = self.parse_attrs()?;
                let (tname, _) = self.expect_ident()?;
                let ty = if self.eat(&TokenKind::Colon) {
                    Some(self.parse_type()?)
                } else {
                    None
                };
                self.expect(&TokenKind::Eq, "`=`")?;
                let (pattern, _) = self.expect_str()?;
                entries.push(TokenGroupEntry::Token(TokenDecl {
                    attrs,
                    name: tname,
                    ty,
                    pattern,
                    span: sp,
                }));
            }
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        let end = self.expect(&TokenKind::RBrace, "`}`")?;
        Ok(TopItem::TokensGroup {
            name,
            entries,
            span: start.merge(end),
        })
    }

    pub(super) fn parse_grammar(&mut self) -> Result<GrammarDeclBlock, LangError> {
        let start = self.expect(&TokenKind::KwGrammar, "`grammar`")?;
        let (name, _) = self.expect_ident()?;
        self.expect(&TokenKind::Colon, "`:`")?;
        let (source, _) = self.expect_ident()?;
        self.expect(&TokenKind::BiArrow, "`<->`")?;
        let (ast_ty, _) = self.expect_ident()?;
        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut items = Vec::new();
        while *self.peek_kind() != TokenKind::RBrace && *self.peek_kind() != TokenKind::Eof {
            let sp = self.span();
            let item = if *self.peek_kind() == TokenKind::Hash
                || *self.peek_kind() == TokenKind::KwToken
            {
                self.parse_grammar_inline_token(sp)?
            } else if self.eat(&TokenKind::KwPrecedence) {
                self.parse_precedence_block(sp)?
            } else if matches!(self.peek_kind(), TokenKind::Ident(s) if s == "format")
                && self.peek_at(1).kind == TokenKind::LBrace
            {
                self.bump();
                self.parse_format_block(sp)?
            } else if matches!(self.peek_kind(), TokenKind::Ident(_))
                && (matches!(
                    self.peek_at(1).kind,
                    TokenKind::ThinArrow | TokenKind::LBrace
                ) || self.is_param_nonterm_header())
            {
                self.parse_grammar_nonterm_block(sp)?
            } else {
                self.parse_grammar_rule(sp)?
            };
            items.push(item);
        }
        let end = self.expect(&TokenKind::RBrace, "`}`")?;
        Ok(GrammarDeclBlock {
            name,
            source,
            ast_ty,
            items,
            span: start.merge(end),
        })
    }

    pub(super) fn parse_grammar_inline_token(&mut self, sp: Span) -> Result<GrammarItemDecl, LangError> {
        let attrs = self.parse_attrs()?;
        self.expect(&TokenKind::KwToken, "`token`")?;
        let (tname, _) = self.expect_ident()?;
        let ty = if self.eat(&TokenKind::Colon) {
            Some(self.parse_type()?)
        } else {
            None
        };
        self.expect(&TokenKind::Eq, "`=`")?;
        let (pattern, _) = self.expect_str()?;
        let end = self.expect(&TokenKind::Semi, "`;`")?;
        Ok(GrammarItemDecl::InlineToken(TokenDecl {
            attrs,
            name: tname,
            ty,
            pattern,
            span: sp.merge(end),
        }))
    }

    pub(super) fn parse_precedence_block(&mut self, sp: Span) -> Result<GrammarItemDecl, LangError> {
        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut levels = Vec::new();
        while *self.peek_kind() != TokenKind::RBrace && *self.peek_kind() != TokenKind::Eof {
            let lsp = self.span();
            let assoc = if self.eat(&TokenKind::KwLeft) {
                Assoc::Left
            } else if self.eat(&TokenKind::KwRight) {
                Assoc::Right
            } else if self.eat(&TokenKind::KwNonAssoc) {
                Assoc::NonAssoc
            } else {
                Assoc::Right
            };
            let mut ctors = Vec::new();
            loop {
                let (en, _) = self.expect_ident()?;
                self.expect(&TokenKind::ColonColon, "`::`")?;
                let (vn, _) = self.expect_ident()?;
                ctors.push((en, vn));
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            let lend = self.expect(&TokenKind::Semi, "`;`")?;
            levels.push(PrecLevel {
                assoc,
                ctors,
                span: lsp.merge(lend),
            });
        }
        let end = self.expect(&TokenKind::RBrace, "`}`")?;
        Ok(GrammarItemDecl::Precedence {
            levels,
            span: sp.merge(end),
        })
    }

    /// Parses a co-located World-2 `format { ... }` block inside `grammar G { ... }` (`FMT-1`).
    pub(super) fn parse_format_block(&mut self, sp: Span) -> Result<GrammarItemDecl, LangError> {
        self.expect(&TokenKind::LBrace, "`{`")?;
        let directives = self.parse_format_directives()?;
        let end = self.expect(&TokenKind::RBrace, "`}`")?;
        Ok(GrammarItemDecl::Format {
            directives,
            span: sp.merge(end),
        })
    }

    fn parse_format_directives(&mut self) -> Result<Vec<FormatDirective>, LangError> {
        let mut directives = Vec::new();
        while *self.peek_kind() != TokenKind::RBrace && *self.peek_kind() != TokenKind::Eof {
            directives.push(self.parse_single_format_directive()?);
        }
        Ok(directives)
    }

    fn parse_single_format_directive(&mut self) -> Result<FormatDirective, LangError> {
        let dsp = self.span();
        if self.eat(&TokenKind::KwIn) {
            let scopes = self.parse_format_targets()?;
            self.expect(&TokenKind::LBrace, "`{`")?;
            let inner = self.parse_format_directives()?;
            let end = self.expect(&TokenKind::RBrace, "`}`")?;
            return Ok(FormatDirective::Scoped {
                scopes,
                directives: inner,
                span: dsp.merge(end),
            });
        }
        let (verb, vsp) = self.expect_ident()?;
        self.parse_format_verb_directive(&verb, vsp)
    }

    fn parse_format_verb_directive(
        &mut self,
        verb: &str,
        vsp: Span,
    ) -> Result<FormatDirective, LangError> {
        if let Some(dir) = self.try_parse_format_spacing_directive(verb)? {
            return Ok(dir);
        }
        let dir = match verb {
            "tight" => {
                let targets = self.parse_format_targets()?;
                self.expect(&TokenKind::Semi, "`;`")?;
                FormatDirective::Tight(targets)
            }
            "line" => {
                let targets = self.parse_format_targets()?;
                self.expect(&TokenKind::Semi, "`;`")?;
                FormatDirective::Line(targets)
            }
            "soft_line" => {
                let targets = self.parse_format_targets()?;
                self.expect(&TokenKind::Semi, "`;`")?;
                FormatDirective::SoftLine(targets)
            }
            "blank_line" => {
                let targets = self.parse_format_targets()?;
                self.expect(&TokenKind::Semi, "`;`")?;
                FormatDirective::BlankLine(targets)
            }
            "chain" => {
                let targets = self.parse_format_targets()?;
                self.expect(&TokenKind::Semi, "`;`")?;
                FormatDirective::Chain(targets)
            }
            "group" => {
                let targets = self.parse_format_targets()?;
                self.expect(&TokenKind::Semi, "`;`")?;
                FormatDirective::Group(targets)
            }
            "block" => {
                let targets = self.parse_format_targets()?;
                self.expect(&TokenKind::Semi, "`;`")?;
                FormatDirective::Block(targets)
            }
            "inline" => {
                let targets = self.parse_format_targets()?;
                self.expect(&TokenKind::Semi, "`;`")?;
                FormatDirective::Inline(targets)
            }
            "indent" => {
                let targets = self.parse_format_targets()?;
                self.expect(&TokenKind::Semi, "`;`")?;
                FormatDirective::Indent(targets)
            }
            "steerable" => {
                let mut no_trailing_sep = false;
                if self.eat(&TokenKind::LParen) {
                    let (opt, opt_sp) = self.expect_ident()?;
                    if opt != "no_trailing_sep" {
                        return Err(LangError::parse(
                            opt_sp,
                            format!(
                                "unknown `steerable(...)` option `{opt}`; expected `no_trailing_sep`"
                            ),
                        ));
                    }
                    no_trailing_sep = true;
                    self.expect(&TokenKind::RParen, "`)`")?;
                }
                let targets = self.parse_format_targets()?;
                self.expect(&TokenKind::Semi, "`;`")?;
                FormatDirective::Steerable {
                    no_trailing_sep,
                    targets,
                }
            }
            "verbatim" => {
                let targets = self.parse_format_targets()?;
                self.expect(&TokenKind::Semi, "`;`")?;
                FormatDirective::Verbatim(targets)
            }
            other => {
                return Err(LangError::parse(
                    vsp,
                    format!(
                        "unknown `format` directive `{other}`; expected one of `tight`, `tight_before`, `tight_after`, `tight_around`, `space_before`, `space_after`, `tight_inside`, `space_inside`, `line`, `soft_line`, `blank_line`, `chain`, `group`, `block`, `inline`, `indent`, `steerable`, `verbatim`, or `in`"
                    ),
                ));
            }
        };
        Ok(dir)
    }

    fn try_parse_format_spacing_directive(
        &mut self,
        verb: &str,
    ) -> Result<Option<FormatDirective>, LangError> {
        let dir = match verb {
            "tight_before" => {
                let lits = self.parse_format_str_list()?;
                self.expect(&TokenKind::Semi, "`;`")?;
                FormatDirective::TightBefore(lits)
            }
            "tight_after" => {
                let lits = self.parse_format_str_list()?;
                self.expect(&TokenKind::Semi, "`;`")?;
                FormatDirective::TightAfter(lits)
            }
            "tight_around" => {
                let lits = self.parse_format_str_list()?;
                self.expect(&TokenKind::Semi, "`;`")?;
                FormatDirective::TightAround(lits)
            }
            "space_before" => {
                let lits = self.parse_format_str_list()?;
                self.expect(&TokenKind::Semi, "`;`")?;
                FormatDirective::SpaceBefore(lits)
            }
            "space_after" => {
                let lits = self.parse_format_str_list()?;
                self.expect(&TokenKind::Semi, "`;`")?;
                FormatDirective::SpaceAfter(lits)
            }
            "tight_inside" => {
                let (open, _) = self.expect_str()?;
                let (close, _) = self.expect_str()?;
                self.expect(&TokenKind::Semi, "`;`")?;
                FormatDirective::TightInside { open, close }
            }
            "space_inside" => {
                let (open, _) = self.expect_str()?;
                let (close, _) = self.expect_str()?;
                self.expect(&TokenKind::Semi, "`;`")?;
                FormatDirective::SpaceInside { open, close }
            }
            _ => return Ok(None),
        };
        Ok(Some(dir))
    }

    fn parse_format_str_list(&mut self) -> Result<Vec<String>, LangError> {
        let mut lits = Vec::new();
        loop {
            let (s, _) = self.expect_str()?;
            lits.push(s);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        Ok(lits)
    }

    fn parse_format_targets(&mut self) -> Result<Vec<FormatTarget>, LangError> {
        let mut targets = Vec::new();
        loop {
            let (first, _) = self.expect_ident()?;
            let target = if self.eat(&TokenKind::ColonColon) {
                let (variant, _) = self.expect_ident()?;
                if self.eat(&TokenKind::Dot) {
                    let (field, _) = self.expect_ident()?;
                    FormatTarget::CtorField {
                        enum_name: first,
                        variant,
                        field,
                    }
                } else {
                    FormatTarget::Ctor {
                        enum_name: first,
                        variant,
                    }
                }
            } else {
                FormatTarget::NonTerm(first)
            };
            targets.push(target);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        Ok(targets)
    }

    /// Look ahead to distinguish a parameterized nonterminal header `Nt(n: Int) [-> Ast] {`
    /// from a top-level token-capture rule `Tok(v) ... <-> rhs;`.
    fn is_param_nonterm_header(&self) -> bool {
        if self.peek_at(1).kind != TokenKind::LParen {
            return false;
        }
        let mut depth = 0usize;
        let mut i = self.pos + 1;
        while i < self.tokens.len() {
            match self.tokens[i].kind {
                TokenKind::LParen => depth += 1,
                TokenKind::RParen => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        return self.tokens.get(i + 1).is_some_and(|t| {
                            matches!(t.kind, TokenKind::LBrace | TokenKind::ThinArrow)
                        });
                    }
                }
                TokenKind::Eof => return false,
                _ => {}
            }
            i += 1;
        }
        false
    }

    pub(super) fn parse_grammar_nonterm_block(&mut self, sp: Span) -> Result<GrammarItemDecl, LangError> {
        let (name, _) = self.expect_ident()?;
        let mut params = Vec::new();
        if self.eat(&TokenKind::LParen) {
            while *self.peek_kind() != TokenKind::RParen && *self.peek_kind() != TokenKind::Eof {
                let psp = self.span();
                let (pname, _) = self.expect_ident()?;
                self.expect(&TokenKind::Colon, "`:`")?;
                let pty = self.parse_type()?;
                params.push(Param {
                    name: pname,
                    ty: pty,
                    span: psp,
                });
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RParen, "`)`")?;
        }
        let ast_ty = if self.eat(&TokenKind::ThinArrow) {
            let (ty, _) = self.expect_ident()?;
            ty
        } else {
            name.clone()
        };
        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut items = Vec::new();
        while *self.peek_kind() != TokenKind::RBrace && *self.peek_kind() != TokenKind::Eof {
            let isp = self.span();
            let item = if self.eat(&TokenKind::KwPrecedence) {
                self.parse_precedence_block(isp)?
            } else {
                self.parse_grammar_rule(isp)?
            };
            items.push(item);
        }
        let end = self.expect(&TokenKind::RBrace, "`}`")?;
        Ok(GrammarItemDecl::NonTermBlock {
            name,
            params,
            ast_ty,
            items,
            span: sp.merge(end),
        })
    }

    #[expect(clippy::too_many_lines, reason = "parses Tier A/B/C grammar rule LHS, RHS, and trailing where-guard")]
    pub(super) fn parse_grammar_rule(&mut self, sp: Span) -> Result<GrammarItemDecl, LangError> {
        let mut g_items = Vec::new();
        while *self.peek_kind() != TokenKind::BiArrow && *self.peek_kind() != TokenKind::Eof {
            match self.peek_kind().clone() {
                TokenKind::Str(lit) => {
                    self.bump();
                    g_items.push(GrammarItem::Lit(lit));
                }
                TokenKind::Ident(id) => {
                    self.bump();
                    if self.eat(&TokenKind::ColonColon) {
                        // Tier B enum-variant terminal: `PyTok::Indent` or `PyTok::Ident(x)`
                        let (variant, _) = self.expect_ident()?;
                        let mut vars = Vec::new();
                        if self.eat(&TokenKind::LParen) {
                            while *self.peek_kind() != TokenKind::RParen
                                && *self.peek_kind() != TokenKind::Eof
                            {
                                let (v, _) = self.expect_ident()?;
                                vars.push(v);
                                if !self.eat(&TokenKind::Comma) {
                                    break;
                                }
                            }
                            self.expect(&TokenKind::RParen, "`)`")?;
                        }
                        g_items.push(GrammarItem::TokVariant {
                            enum_name: id,
                            variant,
                            vars,
                        });
                    } else if self.eat(&TokenKind::LParen) {
                        let (var, _) = self.expect_ident()?;
                        self.expect(&TokenKind::RParen, "`)`")?;
                        g_items.push(GrammarItem::TokCap { tok_name: id, var });
                    } else if self.eat(&TokenKind::Colon) {
                        if self.eat(&TokenKind::LBrace) {
                            // Rascal/SDF3 separated list: `var:{NonTerm "sep"}+` or `var:{NonTerm "sep"}*`,
                            // with `"sep"?` allowing one optional trailing separator.
                            let (nonterm, _) = self.expect_ident()?;
                            let (sep, _) = self.expect_str()?;
                            let trailing = self.eat(&TokenKind::Question);
                            self.expect(&TokenKind::RBrace, "`}`")?;
                            let repeat = match (self.eat(&TokenKind::Star), trailing) {
                                (true, false) => GrammarRepeat::Sep0(sep),
                                (true, true) => GrammarRepeat::Sep0Trailing(sep),
                                (false, _) => {
                                    self.expect(
                                        &TokenKind::Plus,
                                        "`*` or `+` after `{NonTerm \"sep\"}`",
                                    )?;
                                    if trailing {
                                        GrammarRepeat::Sep1Trailing(sep)
                                    } else {
                                        GrammarRepeat::Sep1(sep)
                                    }
                                }
                            };
                            g_items.push(GrammarItem::TypedNonTerm {
                                var: id,
                                nonterm,
                                args: Vec::new(),
                                repeat,
                            });
                        } else {
                            let (nonterm, nt_sp) = self.expect_ident()?;
                            if nonterm == "Bytes" && self.eat(&TokenKind::ColonColon) {
                                // Tier C built-in binary read primitive: `Bytes::u8`, `Bytes::u16_be`, `Bytes::take(n)`
                                let (prim, psp) = self.expect_ident()?;
                                let (kind, len_expr) = match prim.as_str() {
                                    "u8" => (ByteReadKind::U8, None),
                                    "u16_be" => (ByteReadKind::U16Be, None),
                                    "u16_le" => (ByteReadKind::U16Le, None),
                                    "u32_be" => (ByteReadKind::U32Be, None),
                                    "u32_le" => (ByteReadKind::U32Le, None),
                                    "take" => {
                                        self.expect(&TokenKind::LParen, "`(`")?;
                                        let expr = self.parse_expr()?;
                                        self.eat(&TokenKind::Comma);
                                        self.expect(&TokenKind::RParen, "`)`")?;
                                        (ByteReadKind::Take, Some(Box::new(expr)))
                                    }
                                    other => {
                                        return Err(LangError::parse(
                                            nt_sp.merge(psp),
                                            format!(
                                                "unknown `Bytes::` grammar primitive `{other}` (expected `u8`, `u16_be`, `u16_le`, `u32_be`, `u32_le`, or `take(n)`)"
                                            ),
                                        ));
                                    }
                                };
                                g_items.push(GrammarItem::ByteRead {
                                    var: id,
                                    kind,
                                    len_expr,
                                });
                            } else {
                                let mut args = Vec::new();
                                let had_args = self.eat(&TokenKind::LParen);
                                if had_args {
                                    while *self.peek_kind() != TokenKind::RParen
                                        && *self.peek_kind() != TokenKind::Eof
                                    {
                                        args.push(self.parse_expr()?);
                                        if !self.eat(&TokenKind::Comma) {
                                            break;
                                        }
                                    }
                                    self.expect(&TokenKind::RParen, "`)`")?;
                                }
                                let repeat = if had_args {
                                    GrammarRepeat::One
                                } else if self.eat(&TokenKind::Question) {
                                    GrammarRepeat::Opt
                                } else if self.eat(&TokenKind::Star) {
                                    GrammarRepeat::Many0
                                } else if self.eat(&TokenKind::Plus) {
                                    GrammarRepeat::Many1
                                } else {
                                    GrammarRepeat::One
                                };
                                g_items.push(GrammarItem::TypedNonTerm {
                                    var: id,
                                    nonterm,
                                    args,
                                    repeat,
                                });
                            }
                        }
                    } else {
                        g_items.push(GrammarItem::NonTerm(id));
                    }
                }
                other => {
                    return Err(LangError::parse(
                        self.span(),
                        format!("unexpected token `{other:?}` in grammar rule LHS"),
                    ));
                }
            }
        }
        self.expect(&TokenKind::BiArrow, "`<->`")?;
        let (first, _) = self.expect_ident()?;
        let rhs = if self.eat(&TokenKind::ColonColon) {
            let (variant, _) = self.expect_ident()?;
            if self.eat(&TokenKind::LParen) {
                let mut args = Vec::new();
                while *self.peek_kind() != TokenKind::RParen {
                    let (a, _) = self.expect_ident()?;
                    args.push(a);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(&TokenKind::RParen, "`)`")?;
                GrammarRhs::Ctor {
                    enum_name: first,
                    variant,
                    args,
                }
            } else {
                GrammarRhs::UnitCtor {
                    enum_name: first,
                    variant,
                }
            }
        } else {
            GrammarRhs::BracketVar(first)
        };
        // Optional unified trailing `where { [let ...;]* requires ...; }` guard (Tier C).
        // An empty `where { }` has no guard statements and behaves identically to no guard
        // (matching `eval_base.kayo::extract_rhs_guard` returning `[]`).
        let guard = if self.eat(&TokenKind::KwWhere) {
            self.parse_grammar_where_guard(sp)?.map(Box::new)
        } else {
            None
        };
        let end = self.expect(&TokenKind::Semi, "`;`")?;
        Ok(GrammarItemDecl::Rule {
            items: g_items,
            rhs,
            guard,
            span: sp.merge(end),
        })
    }

    fn parse_grammar_where_guard(&mut self, sp: Span) -> Result<Option<Expr>, LangError> {
        enum GuardStmt {
            Let(
                super::super::ast::Pat,
                Option<super::super::ast::TypeExpr>,
                Box<Expr>,
            ),
            Requires(Expr),
        }

        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut stmts = Vec::new();
        while *self.peek_kind() != TokenKind::RBrace && *self.peek_kind() != TokenKind::Eof {
            if self.eat(&TokenKind::KwLet) {
                let pat = self.parse_pat()?;
                let ty = if self.eat(&TokenKind::Colon) {
                    Some(self.parse_type()?)
                } else {
                    None
                };
                self.expect(&TokenKind::Eq, "`=`")?;
                let val = self.parse_expr()?;
                self.expect(&TokenKind::Semi, "`;`")?;
                stmts.push(GuardStmt::Let(pat, ty, Box::new(val)));
            } else {
                self.expect(&TokenKind::KwRequires, "`requires`")?;
                let cond = self.parse_expr()?;
                self.expect(&TokenKind::Semi, "`;`")?;
                stmts.push(GuardStmt::Requires(cond));
            }
        }
        self.expect(&TokenKind::RBrace, "`}`")?;
        let mut body: Option<Expr> = None;
        for stmt in stmts.into_iter().rev() {
            match stmt {
                GuardStmt::Requires(cond) => {
                    body = Some(match body {
                        None => cond,
                        Some(rest) => {
                            let bsp = cond.span().merge(rest.span());
                            Expr::Binary {
                                op: BinOp::And,
                                lhs: Box::new(cond),
                                rhs: Box::new(rest),
                                span: bsp,
                            }
                        }
                    });
                }
                GuardStmt::Let(pat, ty, val) => {
                    let rest = body.unwrap_or(Expr::Bool(true, sp));
                    let lsp = val.span().merge(rest.span());
                    body = Some(Expr::Let {
                        pat,
                        ty: ty.map(Box::new),
                        value: val,
                        body: Box::new(rest),
                        span: lsp,
                    });
                }
            }
        }
        Ok(body)
    }
}
