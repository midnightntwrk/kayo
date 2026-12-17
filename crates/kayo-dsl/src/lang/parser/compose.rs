#![forbid(unsafe_code)]
//! `compose` declaration, imperative step/run statement, and handle-arm parsers.

use super::Parser;
use crate::lang::ast::{
    ComposeDecl, ComposeHandleArm, ComposeItem, ComposeStepDecl, ComposeStmt,
};
use crate::lang::span::{LangError, Span};
use crate::lang::token::TokenKind;

impl Parser {
    pub(super) fn parse_compose(&mut self) -> Result<ComposeDecl, LangError> {
        let start = self.expect(&TokenKind::KwCompose, "`compose`")?;
        let (name, _) = self.expect_ident()?;
        let mut hooks = Vec::new();
        if self.eat(&TokenKind::LBracket) {
            while *self.peek_kind() != TokenKind::RBracket {
                let (h, _) = self.expect_ident()?;
                hooks.push(h);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RBracket, "`]`")?;
        }
        let refines = if self.eat(&TokenKind::KwRefines) {
            let (base, _) = self.expect_ident()?;
            self.expect(&TokenKind::KwVia, "`via`")?;
            let (proj, _) = self.expect_ident()?;
            Some((base, proj))
        } else {
            None
        };
        let emits = if self.eat(&TokenKind::KwEmits) {
            Some(self.parse_type()?)
        } else {
            None
        };
        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut items = Vec::new();
        while *self.peek_kind() != TokenKind::RBrace && *self.peek_kind() != TokenKind::Eof {
            let sp = self.span();
            let item = if self.eat(&TokenKind::KwTapes) {
                self.expect(&TokenKind::LBrace, "`{`")?;
                let decls = self.parse_tape_decls()?;
                let end = self.expect(&TokenKind::RBrace, "`}`")?;
                ComposeItem::Tapes(decls, sp.merge(end))
            } else if self.eat(&TokenKind::KwRemove) {
                let (kw, kw_sp) = self.expect_ident()?;
                if kw != "step" {
                    return Err(LangError::parse(kw_sp, "expected `step` after `remove`"));
                }
                let (sname, _) = self.expect_ident()?;
                let end = self.expect(&TokenKind::Semi, "`;`")?;
                ComposeItem::RemoveStep(sname, sp.merge(end))
            } else if matches!(self.peek_kind(), TokenKind::Ident(s) if s == "run")
                && self.peek_at(1).kind == TokenKind::LBrace
            {
                self.bump(); // `run`
                let (stmts, end) = self.parse_compose_block()?;
                ComposeItem::Run(stmts, sp.merge(end))
            } else {
                ComposeItem::Step(Box::new(self.parse_compose_step(sp)?))
            };
            items.push(item);
        }
        let end = self.expect(&TokenKind::RBrace, "`}`")?;
        Ok(ComposeDecl {
            name,
            hooks,
            refines,
            emits,
            items,
            span: start.merge(end),
        })
    }

    pub(super) fn parse_compose_step(&mut self, sp: Span) -> Result<ComposeStepDecl, LangError> {
        let is_override = self.eat(&TokenKind::KwOverride);
        let (kw, kw_sp) = self.expect_ident()?;
        if kw != "step" {
            return Err(LangError::parse(
                kw_sp,
                format!("expected `step` or `run` inside `compose`, found `{kw}`"),
            ));
        }
        let (name, _) = self.expect_ident()?;
        let params = if self.eat(&TokenKind::LParen) {
            let ps = self.parse_params()?;
            self.expect(&TokenKind::RParen, "`)`")?;
            ps
        } else {
            Vec::new()
        };
        let (body, end) = self.parse_compose_block()?;
        Ok(ComposeStepDecl {
            name,
            is_override,
            params,
            body,
            span: sp.merge(end),
        })
    }

    pub(super) fn parse_compose_block(&mut self) -> Result<(Vec<ComposeStmt>, Span), LangError> {
        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut stmts = Vec::new();
        while *self.peek_kind() != TokenKind::RBrace && *self.peek_kind() != TokenKind::Eof {
            stmts.push(self.parse_compose_stmt()?);
        }
        let end = self.expect(&TokenKind::RBrace, "`}`")?;
        Ok((stmts, end))
    }

    #[expect(clippy::too_many_lines, clippy::large_stack_frames, reason = "compose statement parser dispatch")]
    pub(super) fn parse_compose_stmt(&mut self) -> Result<ComposeStmt, LangError> {
        let sp = self.span();
        if self.eat(&TokenKind::KwLet) {
            let pat = self.parse_pat()?;
            let ty = if self.eat(&TokenKind::Colon) {
                Some(self.parse_type()?)
            } else {
                None
            };
            self.expect(&TokenKind::Eq, "`=`")?;
            let value = self.parse_expr()?;
            let end = self.expect(&TokenKind::Semi, "`;`")?;
            return Ok(ComposeStmt::Let {
                pat,
                ty,
                value,
                span: sp.merge(end),
            });
        }
        if self.eat(&TokenKind::KwDiscard) {
            self.expect(&TokenKind::LParen, "`(`")?;
            let expr = self.parse_expr()?;
            let rp = self.expect(&TokenKind::RParen, "`)`")?;
            let end = if self.eat(&TokenKind::Semi) {
                self.span()
            } else {
                rp
            };
            return Ok(ComposeStmt::Discard {
                expr,
                span: sp.merge(end),
            });
        }
        if self.eat(&TokenKind::KwEmit) {
            let expr = self.parse_expr()?;
            let end = if self.eat(&TokenKind::Semi) {
                self.span()
            } else {
                expr.span()
            };
            return Ok(ComposeStmt::Emit {
                expr,
                span: sp.merge(end),
            });
        }
        if self.eat(&TokenKind::KwIf) {
            let prev_nsb = self.no_struct_brace;
            self.no_struct_brace = true;
            let cond = self.parse_expr()?;
            self.no_struct_brace = prev_nsb;
            let (then_body, mut end) = self.parse_compose_block()?;
            let else_body = if self.eat(&TokenKind::KwElse) {
                if *self.peek_kind() == TokenKind::KwIf {
                    let elif = self.parse_compose_stmt()?;
                    end = sp;
                    vec![elif]
                } else {
                    let (eb, else_end) = self.parse_compose_block()?;
                    end = else_end;
                    eb
                }
            } else {
                Vec::new()
            };
            self.eat(&TokenKind::Semi);
            return Ok(ComposeStmt::If {
                cond,
                then_body,
                else_body,
                span: sp.merge(end),
            });
        }
        if self.eat(&TokenKind::KwMatch) {
            let prev_nsb = self.no_struct_brace;
            self.no_struct_brace = true;
            let scrutinee = self.parse_expr()?;
            self.no_struct_brace = prev_nsb;
            self.expect(&TokenKind::LBrace, "`{`")?;
            let mut arms = Vec::new();
            while *self.peek_kind() != TokenKind::RBrace && *self.peek_kind() != TokenKind::Eof {
                let pat = self.parse_pat()?;
                self.expect(&TokenKind::FatArrow, "`=>`")?;
                let body = if *self.peek_kind() == TokenKind::LBrace {
                    self.parse_compose_block()?.0
                } else {
                    vec![self.parse_compose_arm_stmt()?]
                };
                arms.push((pat, body));
                self.eat(&TokenKind::Comma);
            }
            let end = self.expect(&TokenKind::RBrace, "`}`")?;
            self.eat(&TokenKind::Semi);
            return Ok(ComposeStmt::Match {
                scrutinee,
                arms,
                span: sp.merge(end),
            });
        }
        if self.eat(&TokenKind::KwFor) {
            let pat = self.parse_pat()?;
            self.expect(&TokenKind::KwIn, "`in`")?;
            let prev_nsb = self.no_struct_brace;
            self.no_struct_brace = true;
            let iter = self.parse_expr()?;
            self.no_struct_brace = prev_nsb;
            let (body, end) = self.parse_compose_block()?;
            self.eat(&TokenKind::Semi);
            return Ok(ComposeStmt::For {
                pat,
                iter,
                body,
                span: sp.merge(end),
            });
        }
        if self.eat(&TokenKind::KwWhile) {
            let prev_nsb = self.no_struct_brace;
            self.no_struct_brace = true;
            let cond = self.parse_expr()?;
            self.no_struct_brace = prev_nsb;
            let (body, end) = self.parse_compose_block()?;
            self.eat(&TokenKind::Semi);
            return Ok(ComposeStmt::While {
                cond,
                body,
                span: sp.merge(end),
            });
        }
        if matches!(self.peek_kind(), TokenKind::Ident(_))
            && self.peek_at(1).kind == TokenKind::Eq
        {
            let (target, _) = self.expect_ident()?;
            self.bump(); // `=`
            let value = self.parse_expr()?;
            let end = self.expect(&TokenKind::Semi, "`;`")?;
            return Ok(ComposeStmt::Assign {
                target,
                value,
                span: sp.merge(end),
            });
        }
        let expr = self.parse_expr()?;
        let end = if self.eat(&TokenKind::Semi) {
            self.span()
        } else {
            expr.span()
        };
        Ok(ComposeStmt::Expr {
            expr,
            span: sp.merge(end),
        })
    }

    pub(super) fn parse_compose_arm_stmt(&mut self) -> Result<ComposeStmt, LangError> {
        let sp = self.span();
        if self.eat(&TokenKind::KwDiscard) {
            self.expect(&TokenKind::LParen, "`(`")?;
            let expr = self.parse_expr()?;
            let end = self.expect(&TokenKind::RParen, "`)`")?;
            return Ok(ComposeStmt::Discard {
                expr,
                span: sp.merge(end),
            });
        }
        if self.eat(&TokenKind::KwEmit) {
            let expr = self.parse_expr()?;
            let end = expr.span();
            return Ok(ComposeStmt::Emit {
                expr,
                span: sp.merge(end),
            });
        }
        if matches!(self.peek_kind(), TokenKind::KwIf | TokenKind::KwMatch | TokenKind::KwFor | TokenKind::KwWhile) {
            return self.parse_compose_stmt();
        }
        if matches!(self.peek_kind(), TokenKind::Ident(_))
            && self.peek_at(1).kind == TokenKind::Eq
        {
            let (target, _) = self.expect_ident()?;
            self.bump(); // `=`
            let value = self.parse_expr()?;
            let end = value.span();
            return Ok(ComposeStmt::Assign {
                target,
                value,
                span: sp.merge(end),
            });
        }
        let expr = self.parse_expr()?;
        let end = expr.span();
        Ok(ComposeStmt::Expr {
            expr,
            span: sp.merge(end),
        })
    }

    pub(super) fn parse_compose_handle_arms(&mut self) -> Result<(Vec<ComposeHandleArm>, Span), LangError> {
        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut arms = Vec::new();
        while *self.peek_kind() != TokenKind::RBrace && *self.peek_kind() != TokenKind::Eof {
            let asp = self.span();
            let state_pat = self.parse_state_pat()?;
            self.expect(&TokenKind::FatArrow, "`=>`")?;
            let (body, aend) = if *self.peek_kind() == TokenKind::LBrace {
                self.parse_compose_block()?
            } else {
                let st = self.parse_compose_arm_stmt()?;
                let end = match &st {
                    ComposeStmt::Let { span, .. }
                    | ComposeStmt::Assign { span, .. }
                    | ComposeStmt::Expr { span, .. }
                    | ComposeStmt::If { span, .. }
                    | ComposeStmt::Match { span, .. }
                    | ComposeStmt::For { span, .. }
                    | ComposeStmt::While { span, .. }
                    | ComposeStmt::Discard { span, .. }
                    | ComposeStmt::Emit { span, .. } => *span,
                };
                (vec![st], end)
            };
            arms.push(ComposeHandleArm {
                state_pat,
                body,
                span: asp.merge(aend),
            });
            self.eat(&TokenKind::Comma);
        }
        let end = self.expect(&TokenKind::RBrace, "`}`")?;
        Ok((arms, end))
    }
}
