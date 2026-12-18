#![forbid(unsafe_code)]
//! `tokens` and `grammar` declaration block parsers.

use super::Parser;
use crate::lang::ast::{
    Assoc, BinOp, ByteReadKind, Expr, GrammarDeclBlock, GrammarItem, GrammarItemDecl,
    GrammarRepeat, GrammarRhs, Param, PrecLevel, TokenDecl, TokenGroupEntry, TopItem,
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
                            // Rascal/SDF3 separated list: `var:{NonTerm "sep"}+` or `var:{NonTerm "sep"}*`
                            let (nonterm, _) = self.expect_ident()?;
                            let (sep, _) = self.expect_str()?;
                            self.expect(&TokenKind::RBrace, "`}`")?;
                            let repeat = if self.eat(&TokenKind::Star) {
                                GrammarRepeat::Sep0(sep)
                            } else {
                                self.expect(
                                    &TokenKind::Plus,
                                    "`*` or `+` after `{NonTerm \"sep\"}`",
                                )?;
                                GrammarRepeat::Sep1(sep)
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
                                if self.eat(&TokenKind::LParen) {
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
                                let repeat = if self.eat(&TokenKind::Question) {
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
        // Optional unified trailing `where { [let ...;]* requires ...; }` guard (Tier C)
        let guard = if self.eat(&TokenKind::KwWhere) {
            Some(Box::new(self.parse_grammar_where_guard(sp)?))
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

    fn parse_grammar_where_guard(&mut self, sp: Span) -> Result<Expr, LangError> {
        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut lets = Vec::new();
        let mut reqs = Vec::new();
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
                lets.push((pat, ty, val));
            } else {
                self.expect(&TokenKind::KwRequires, "`requires`")?;
                let cond = self.parse_expr()?;
                self.expect(&TokenKind::Semi, "`;`")?;
                reqs.push(cond);
            }
        }
        self.expect(&TokenKind::RBrace, "`}`")?;
        let mut body = reqs
            .into_iter()
            .reduce(|a, b| {
                let bsp = a.span().merge(b.span());
                Expr::Binary {
                    op: BinOp::And,
                    lhs: Box::new(a),
                    rhs: Box::new(b),
                    span: bsp,
                }
            })
            .unwrap_or(Expr::Bool(true, sp));
        for (pat, ty, val) in lets.into_iter().rev() {
            let lsp = val.span().merge(body.span());
            body = Expr::Let {
                pat,
                ty: ty.map(Box::new),
                value: Box::new(val),
                body: Box::new(body),
                span: lsp,
            };
        }
        Ok(body)
    }
}
