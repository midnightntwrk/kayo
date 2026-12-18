#![forbid(unsafe_code)]
//! `tokens` and `grammar` declaration block parsers.

use super::Parser;
use crate::lang::ast::{
    Assoc, GrammarDeclBlock, GrammarItem, GrammarItemDecl, GrammarRepeat, GrammarRhs, PrecLevel,
    TokenDecl, TokenGroupEntry, TopItem,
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
                && matches!(
                    self.peek_at(1).kind,
                    TokenKind::ThinArrow | TokenKind::LBrace
                )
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

    pub(super) fn parse_grammar_nonterm_block(&mut self, sp: Span) -> Result<GrammarItemDecl, LangError> {
        let (name, _) = self.expect_ident()?;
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
            ast_ty,
            items,
            span: sp.merge(end),
        })
    }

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
                    if self.eat(&TokenKind::LParen) {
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
                                self.expect(&TokenKind::Plus, "`*` or `+` after `{NonTerm \"sep\"}`")?;
                                GrammarRepeat::Sep1(sep)
                            };
                            g_items.push(GrammarItem::TypedNonTerm {
                                var: id,
                                nonterm,
                                repeat,
                            });
                        } else {
                            let (nonterm, _) = self.expect_ident()?;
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
                                repeat,
                            });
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
        let end = self.expect(&TokenKind::Semi, "`;`")?;
        Ok(GrammarItemDecl::Rule {
            items: g_items,
            rhs,
            span: sp.merge(end),
        })
    }
}
