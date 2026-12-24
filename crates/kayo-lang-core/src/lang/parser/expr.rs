#![forbid(unsafe_code)]
//! Expression, Pratt operator-precedence, temporal query, and pipe (`|>`) parsers.

use super::Parser;
use super::pat::lhs_pat_span;
use crate::lang::ast::{BinOp, Expr, HandleArm, Pat, QueryClause, TypeExpr, UnOp};
use crate::lang::span::{LangError, Span};
use crate::lang::token::TokenKind;

/// A parsed statement awaiting the rest of its block, folded right once the tail is known.
struct StmtFrame {
    sp: Span,
    /// Pattern and annotation of `let pat: ty = value;` (`discard(e);` binds `_`); `None` for
    /// `assert(value);`.
    binding: Option<(Pat, Option<TypeExpr>)>,
    value: Expr,
}

impl Parser {
    pub(super) fn parse_field_inits(&mut self) -> Result<Vec<(String, Expr)>, LangError> {
        let mut fields = Vec::new();
        while *self.peek_kind() != TokenKind::RBrace && *self.peek_kind() != TokenKind::Eof {
            let (fname, fsp) = self.expect_field_or_ident()?;
            let val = if self.eat(&TokenKind::Colon) {
                self.parse_expr()?
            } else {
                Expr::Var(fname.clone(), fsp)
            };
            fields.push((fname, val));
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        Ok(fields)
    }

    /// Account for one AST nesting level that the parser builds iteratively instead of by
    /// recursion, so that iterative chains are bounded by [`super::MAX_PARSE_DEPTH`] exactly like
    /// recursive nesting. The caller restores `self.depth` once the chain is complete.
    fn charge(&mut self) -> Result<(), LangError> {
        if self.depth >= super::MAX_PARSE_DEPTH {
            return Err(LangError::parse(
                self.span(),
                format!(
                    "nesting depth exceeds limit ({})",
                    super::MAX_PARSE_DEPTH
                ),
            ));
        }
        self.depth += 1;
        Ok(())
    }

    /// Parses a statement sequence `s1; ...; sN; tail` and folds it right into the nested
    /// `Expr::Let` / `Expr::Assert` spine.
    ///
    /// Sequential `let`, `assert(..);` and `discard(..);` statements are collected iteratively and
    /// do not consume [`super::MAX_PARSE_DEPTH`]; each one is charged against
    /// [`super::MAX_STATEMENT_SPINE`] instead. Statement values and the tail are nested
    /// expressions and are depth-charged like any other nesting.
    pub(super) fn parse_expr(&mut self) -> Result<Expr, LangError> {
        let base = self.statement_spine;
        let res = self.parse_statements();
        self.statement_spine = base;
        res
    }

    fn charge_statement(&mut self) -> Result<(), LangError> {
        if self.statement_spine >= super::MAX_STATEMENT_SPINE {
            return Err(LangError::parse(
                self.span(),
                format!(
                    "sequential statement count exceeds limit ({})",
                    super::MAX_STATEMENT_SPINE
                ),
            ));
        }
        self.statement_spine += 1;
        Ok(())
    }

    /// `assert::<...>` is a call that the checker refuses, not an `assert(..)` statement.
    fn at_assert_turbofish(&self) -> bool {
        self.peek_at(1).kind == TokenKind::ColonColon && self.peek_at(2).kind == TokenKind::Lt
    }

    fn parse_statements(&mut self) -> Result<Expr, LangError> {
        let mut frames = Vec::new();
        let tail = loop {
            let sp = self.span();
            match self.peek_kind() {
                TokenKind::KwLet => {
                    self.charge_statement()?;
                    self.bump();
                    let pat = self.parse_pat()?;
                    let ty = if self.eat(&TokenKind::Colon) {
                        Some(self.parse_type()?)
                    } else {
                        None
                    };
                    self.expect(&TokenKind::Eq, "`=`")?;
                    let value = self.with_depth(Self::parse_expr)?;
                    self.expect(&TokenKind::Semi, "`;`")?;
                    frames.push(StmtFrame {
                        sp,
                        binding: Some((pat, ty)),
                        value,
                    });
                }
                TokenKind::KwAssert if !self.at_assert_turbofish() => {
                    self.bump();
                    self.expect(&TokenKind::LParen, "`(`")?;
                    let cond = self.with_depth(Self::parse_expr)?;
                    self.eat(&TokenKind::Comma);
                    let rp = self.expect(&TokenKind::RParen, "`)`")?;
                    if !self.eat(&TokenKind::Semi) {
                        break Expr::Assert {
                            cond: Box::new(cond),
                            rest: None,
                            span: sp.merge(rp),
                        };
                    }
                    self.charge_statement()?;
                    frames.push(StmtFrame {
                        sp,
                        binding: None,
                        value: cond,
                    });
                }
                TokenKind::KwDiscard => {
                    self.bump();
                    self.expect(&TokenKind::LParen, "`(`")?;
                    let inner = self.with_depth(Self::parse_expr)?;
                    let disc_span = sp.merge(self.expect(&TokenKind::RParen, "`)`")?);
                    let disc = Expr::Discard(Box::new(inner), disc_span);
                    if !self.eat(&TokenKind::Semi) {
                        break disc;
                    }
                    self.charge_statement()?;
                    frames.push(StmtFrame {
                        sp,
                        binding: Some((Pat::Wild(disc_span), None)),
                        value: disc,
                    });
                }
                TokenKind::KwAssert => {
                    let call = self.parse_bp(1)?;
                    if !self.eat(&TokenKind::Semi) {
                        break call;
                    }
                    self.charge_statement()?;
                    frames.push(StmtFrame {
                        sp,
                        binding: Some((Pat::Wild(call.span()), None)),
                        value: call,
                    });
                }
                _ => break self.parse_bp(1)?,
            }
        };
        Ok(frames.into_iter().rev().fold(tail, |body, frame| {
            let span = frame.sp.merge(body.span());
            match frame.binding {
                Some((pat, ty)) => Expr::Let {
                    pat,
                    ty: ty.map(Box::new),
                    value: Box::new(frame.value),
                    body: Box::new(body),
                    span,
                },
                None => Expr::Assert {
                    cond: Box::new(frame.value),
                    rest: Some(Box::new(body)),
                    span,
                },
            }
        }))
    }

    pub(super) fn parse_bp(&mut self, min_bp: u8) -> Result<Expr, LangError> {
        self.with_depth(|this| this.parse_bp_inner(min_bp))
    }

    fn parse_bp_inner(&mut self, min_bp: u8) -> Result<Expr, LangError> {
        let base = self.depth;
        let res = self.parse_bp_loop(min_bp);
        self.depth = base;
        res
    }

    /// Pratt loop. Every iteration that wraps `lhs` charges one nesting level, so left-nested
    /// chains (`a + b + ...`, `x.f().g()...`, `x |> f |> g ...`) are depth-bounded.
    #[expect(clippy::too_many_lines, reason = "Pratt expression parser loop handling postfix, binary, and pipe operators")]
    fn parse_bp_loop(&mut self, min_bp: u8) -> Result<Expr, LangError> {
        let mut lhs = self.parse_prefix()?;
        let mut lhs_is_cmp = false;

        loop {
            // Postfix `.field`, `.method(args)`, `?`
            if self.eat(&TokenKind::Question) {
                self.charge()?;
                let sp = lhs.span().merge(self.span());
                lhs = Expr::Try(Box::new(lhs), sp);
                continue;
            }
            if self.eat(&TokenKind::Dot) {
                self.charge()?;
                let (field, fsp) = if let TokenKind::Int(i) = self.peek_kind()
                    && *i >= 0
                {
                    (i.to_string(), self.bump().span)
                } else {
                    self.expect_field_or_ident()?
                };
                if self.eat(&TokenKind::LParen) {
                    let mut args = Vec::new();
                    while *self.peek_kind() != TokenKind::RParen {
                        args.push(self.parse_expr()?);
                        if !self.eat(&TokenKind::Comma) {
                            break;
                        }
                    }
                    let end = self.expect(&TokenKind::RParen, "`)`")?;
                    let sp = lhs.span().merge(end);
                    lhs = Expr::MethodCall {
                        base: Box::new(lhs),
                        method: field,
                        args,
                        span: sp,
                    };
                } else {
                    let sp = lhs.span().merge(fsp);
                    lhs = Expr::Field {
                        base: Box::new(lhs),
                        field,
                        span: sp,
                    };
                }
                continue;
            }

            // `expr is Pat` at comparison precedence (bp 7; non-associative after a comparison)
            if *self.peek_kind() == TokenKind::KwIs {
                if 7 < min_bp {
                    break;
                }
                if lhs_is_cmp {
                    return Err(LangError::parse(
                        self.span(),
                        "comparison operators are non-associative; use parentheses",
                    ));
                }
                self.bump();
                self.charge()?;
                let pat = self.parse_pat()?;
                let sp = lhs.span().merge(lhs_pat_span(&pat));
                lhs = Expr::IsPat {
                    expr: Box::new(lhs),
                    pat,
                    span: sp,
                };
                continue;
            }

            // Pipe operator `lhs |> rhs` (left-assoc, tighter than `==`, looser than `+`; desugared in lowering).
            if *self.peek_kind() == TokenKind::PipeGt {
                if 9 < min_bp {
                    break;
                }
                self.bump();
                self.charge()?;
                let rhs = self.parse_bp(10)?;
                let sp = lhs.span().merge(rhs.span());
                lhs = Expr::Pipe {
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                    span: sp,
                };
                continue;
            }

            let is_shr = *self.peek_kind() == TokenKind::Gt
                && self.peek_at(1).kind == TokenKind::Gt
                && self.peek().span.end == self.peek_at(1).span.start;
            let Some((op, l_bp, r_bp)) = (if is_shr {
                Some((BinOp::Shr, 15, 16))
            } else {
                infix_bp(self.peek_kind())
            }) else {
                break;
            };
            if l_bp < min_bp {
                break;
            }
            if l_bp == 7 && lhs_is_cmp {
                return Err(LangError::parse(
                    self.span(),
                    "comparison operators are non-associative; use parentheses",
                ));
            }
            self.bump();
            if is_shr {
                self.bump();
            }
            self.charge()?;
            let rhs = self.parse_bp(r_bp)?;
            let sp = lhs.span().merge(rhs.span());
            lhs = Expr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span: sp,
            };
            lhs_is_cmp = l_bp == 7;
        }

        Ok(lhs)
    }

    pub(super) fn parse_prefix(&mut self) -> Result<Expr, LangError> {
        let sp = self.span();
        match self.peek_kind().clone() {
            TokenKind::Bang => {
                self.bump();
                let e = self.parse_bp(21)?;
                let end = e.span();
                Ok(Expr::Unary {
                    op: UnOp::Not,
                    expr: Box::new(e),
                    span: sp.merge(end),
                })
            }
            TokenKind::Minus => {
                self.bump();
                let e = self.parse_bp(21)?;
                let end = e.span();
                Ok(Expr::Unary {
                    op: UnOp::Neg,
                    expr: Box::new(e),
                    span: sp.merge(end),
                })
            }
            TokenKind::Int(v) => {
                self.bump();
                Ok(Expr::Int(v, sp))
            }
            TokenKind::BigInt(v) => {
                self.bump();
                Ok(Expr::BigInt(v, sp))
            }
            TokenKind::Float(v) => {
                self.bump();
                Ok(Expr::Float(v, sp))
            }
            TokenKind::Bool(b) => {
                self.bump();
                Ok(Expr::Bool(b, sp))
            }
            TokenKind::Str(s) => {
                self.bump();
                Ok(Expr::Str(s, sp))
            }
            TokenKind::LParen => self.parse_paren_expr(sp),
            TokenKind::LBrace => {
                self.bump();
                let inner = self.parse_expr()?;
                self.expect(&TokenKind::RBrace, "`}`")?;
                Ok(inner)
            }
            TokenKind::KwNew => self.parse_struct_lit_expr(sp),
            TokenKind::LBracket => self.parse_list_expr(sp),
            TokenKind::KwIf => self.parse_if_expr(sp),
            TokenKind::KwMatch => self.parse_match_expr(sp),
            TokenKind::KwHandle => self.parse_handle_effect_expr(sp),
            TokenKind::KwDiscard => {
                self.bump();
                self.expect(&TokenKind::LParen, "`(`")?;
                let inner = self.parse_expr()?;
                let end = self.expect(&TokenKind::RParen, "`)`")?;
                Ok(Expr::Discard(Box::new(inner), sp.merge(end)))
            }
            TokenKind::Pipe => self.parse_lambda_expr(sp),
            TokenKind::KwAssert if self.at_assert_turbofish() => {
                self.bump();
                self.parse_ident_expr("assert".to_owned(), sp)
            }
            TokenKind::Ident(name) => {
                self.bump();
                self.parse_ident_expr(name, sp)
            }
            other => Err(LangError::parse(
                sp,
                format!("unexpected token `{other:?}` in expression"),
            )),
        }
    }

    pub(super) fn parse_paren_expr(&mut self, sp: Span) -> Result<Expr, LangError> {
        self.bump();
        if self.eat(&TokenKind::RParen) {
            return Ok(Expr::Unit(sp));
        }
        if self.eat(&TokenKind::KwForall) {
            return self.parse_quantifier_expr(true, sp);
        }
        if self.eat(&TokenKind::KwExists) {
            return self.parse_quantifier_expr(false, sp);
        }
        let prev_nsb = self.no_struct_brace;
        self.no_struct_brace = false;
        let first = self.parse_expr()?;
        if self.eat(&TokenKind::Comma) {
            let mut elems = vec![first, self.parse_expr()?];
            while self.eat(&TokenKind::Comma) {
                if *self.peek_kind() == TokenKind::RParen {
                    break;
                }
                elems.push(self.parse_expr()?);
            }
            self.no_struct_brace = prev_nsb;
            let end = self.expect(&TokenKind::RParen, "`)`")?;
            Ok(Expr::TupleList(elems, sp.merge(end)))
        } else {
            self.no_struct_brace = prev_nsb;
            self.expect(&TokenKind::RParen, "`)`")?;
            Ok(first)
        }
    }

    pub(super) fn parse_quantifier_expr(&mut self, is_forall: bool, sp: Span) -> Result<Expr, LangError> {
        let (var, _) = self.expect_ident()?;
        self.expect(&TokenKind::KwIn, "`in`")?;
        let (list_id, _) = self.expect_ident()?;
        self.expect(&TokenKind::Dot, "`.`")?;
        let pred = self.parse_expr()?;
        let end = self.expect(&TokenKind::RParen, "`)`")?;
        if is_forall {
            Ok(Expr::Forall {
                var,
                list_id,
                pred: Box::new(pred),
                span: sp.merge(end),
            })
        } else {
            Ok(Expr::Exists {
                var,
                list_id,
                pred: Box::new(pred),
                span: sp.merge(end),
            })
        }
    }

    pub(super) fn parse_struct_lit_expr(&mut self, sp: Span) -> Result<Expr, LangError> {
        self.bump();
        let (name, _) = self.expect_ident()?;
        let explicit_type_args = self.parse_opt_turbofish()?;
        self.expect(&TokenKind::LBrace, "`{`")?;
        let base = if self.eat(&TokenKind::DotDot) {
            let b = self.parse_expr()?;
            self.eat(&TokenKind::Comma);
            Some(Box::new(b))
        } else {
            None
        };
        let fields = self.parse_field_inits()?;
        let end = self.expect(&TokenKind::RBrace, "`}`")?;
        Ok(Expr::StructLit {
            explicit_type_args,
            name,
            base,
            fields,
            span: sp.merge(end),
        })
    }

    pub(super) fn parse_list_expr(&mut self, sp: Span) -> Result<Expr, LangError> {
        self.bump();
        if self.eat(&TokenKind::RBracket) {
            return Ok(Expr::List(Vec::new(), sp));
        }
        let mut elems = Vec::new();
        let mut tail_expr: Option<Expr> = None;
        loop {
            if *self.peek_kind() == TokenKind::RBracket {
                break;
            }
            let e = self.parse_expr()?;
            if self.eat(&TokenKind::At) {
                self.expect(&TokenKind::DotDot, "`..`")?;
                tail_expr = Some(e);
                self.eat(&TokenKind::Comma);
                break;
            }
            elems.push(e);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        let end = self.expect(&TokenKind::RBracket, "`]`")?;
        let full = sp.merge(end);
        if let Some(mut acc) = tail_expr {
            while let Some(hd) = elems.pop() {
                acc = Expr::ListCons {
                    head: Box::new(hd),
                    tail: Box::new(acc),
                    span: full,
                };
            }
            Ok(acc)
        } else {
            Ok(Expr::List(elems, full))
        }
    }

    pub(super) fn parse_if_expr(&mut self, sp: Span) -> Result<Expr, LangError> {
        self.bump();
        let prev_nsb = self.no_struct_brace;
        self.no_struct_brace = true;
        let cond = self.parse_expr()?;
        self.no_struct_brace = prev_nsb;
        self.expect(&TokenKind::LBrace, "`{`")?;
        let then_br = self.parse_expr()?;
        self.expect(&TokenKind::RBrace, "`}`")?;
        self.expect(&TokenKind::KwElse, "`else`")?;
        let (else_br, end) = if *self.peek_kind() == TokenKind::KwIf {
            let elif_sp = self.span();
            let elif = self.parse_if_expr(elif_sp)?;
            let end = elif.span();
            (elif, end)
        } else {
            self.expect(&TokenKind::LBrace, "`{`")?;
            let eb = self.parse_expr()?;
            let end = self.expect(&TokenKind::RBrace, "`}`")?;
            (eb, end)
        };
        Ok(Expr::If {
            cond: Box::new(cond),
            then_br: Box::new(then_br),
            else_br: Box::new(else_br),
            span: sp.merge(end),
        })
    }

    pub(super) fn parse_match_expr(&mut self, sp: Span) -> Result<Expr, LangError> {
        self.bump();
        let prev_nsb = self.no_struct_brace;
        self.no_struct_brace = true;
        let scrutinee = self.parse_expr()?;
        self.no_struct_brace = prev_nsb;
        self.expect(&TokenKind::LBrace, "`{`")?;
        if *self.peek_kind() == TokenKind::LBracket && self.peek_at(1).kind == TokenKind::DotDot {
            return self.parse_temporal_match(scrutinee, sp);
        }
        let mut arms = Vec::new();
        while *self.peek_kind() != TokenKind::RBrace && *self.peek_kind() != TokenKind::Eof {
            let pat = self.parse_pat()?;
            self.expect(&TokenKind::FatArrow, "`=>`")?;
            let body = self.parse_expr()?;
            arms.push((pat, body));
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        let end = self.expect(&TokenKind::RBrace, "`}`")?;
        Ok(Expr::Match {
            scrutinee: Box::new(scrutinee),
            arms,
            span: sp.merge(end),
        })
    }

    pub(super) fn parse_temporal_match(&mut self, scrutinee: Expr, sp: Span) -> Result<Expr, LangError> {
        self.bump(); // `[`
        self.bump(); // `..`
        self.expect(&TokenKind::Comma, "`,`")?;
        let (s1, _) = self.expect_ident()?;
        self.expect(&TokenKind::Comma, "`,`")?;
        let (mid, _) = self.expect_ident()?;
        self.expect(&TokenKind::At, "`@`")?;
        self.expect(&TokenKind::DotDot, "`..`")?;
        self.expect(&TokenKind::Comma, "`,`")?;
        let (s2, _) = self.expect_ident()?;
        self.expect(&TokenKind::Comma, "`,`")?;
        self.expect(&TokenKind::DotDot, "`..`")?;
        self.eat(&TokenKind::Comma);
        self.expect(&TokenKind::RBracket, "`]`")?;
        let clauses = self.parse_query_clauses()?;
        self.expect(&TokenKind::FatArrow, "`=>`")?;
        let then_br = self.parse_expr()?;
        self.expect(&TokenKind::Comma, "`,`")?;
        self.expect(&TokenKind::Underscore, "`_`")?;
        self.expect(&TokenKind::FatArrow, "`=>`")?;
        let else_br = self.parse_expr()?;
        self.eat(&TokenKind::Comma);
        let end = self.expect(&TokenKind::RBrace, "`}`")?;
        Ok(Expr::TemporalMatch {
            trace: Box::new(scrutinee),
            s1,
            mid,
            s2,
            clauses,
            then_br: Box::new(then_br),
            else_br: Box::new(else_br),
            span: sp.merge(end),
        })
    }

    pub(super) fn parse_query_clauses(&mut self) -> Result<Vec<QueryClause>, LangError> {
        self.expect(&TokenKind::KwWhere, "`where`")?;
        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut clauses = Vec::new();
        while *self.peek_kind() != TokenKind::RBrace && *self.peek_kind() != TokenKind::Eof {
            let csp = self.span();
            if self.eat(&TokenKind::KwRequires) {
                if self.eat(&TokenKind::KwForall) {
                    let (var, _) = self.expect_ident()?;
                    self.expect(&TokenKind::KwIn, "`in`")?;
                    let (list_id, _) = self.expect_ident()?;
                    self.expect(&TokenKind::Dot, "`.`")?;
                    let pred = self.parse_expr()?;
                    let ce = self.expect(&TokenKind::Semi, "`;`")?;
                    clauses.push(QueryClause::RequiresForall {
                        var,
                        list_id,
                        pred,
                        span: csp.merge(ce),
                    });
                } else {
                    let e = self.parse_expr()?;
                    let ce = self.expect(&TokenKind::Semi, "`;`")?;
                    clauses.push(QueryClause::Requires(e, csp.merge(ce)));
                }
            } else if self.eat(&TokenKind::KwLet) {
                let p = self.parse_pat()?;
                self.expect(&TokenKind::Eq, "`=`")?;
                let e = self.parse_expr()?;
                let ce = self.expect(&TokenKind::Semi, "`;`")?;
                clauses.push(QueryClause::Let(p, e, csp.merge(ce)));
            } else {
                return Err(LangError::parse(
                    csp,
                    "expected `requires` or `let` inside temporal `where`",
                ));
            }
        }
        self.expect(&TokenKind::RBrace, "`}`")?;
        Ok(clauses)
    }

    pub(super) fn parse_ident_expr(&mut self, name: String, sp: Span) -> Result<Expr, LangError> {
        if name == "unconstrained" && matches!(self.peek_kind(), TokenKind::Lt) {
            let saved = self.pos;
            self.bump();
            if let Ok(ty) = self.parse_type()
                && self.expect_gt().is_ok()
                && self.eat(&TokenKind::LParen)
                && let Ok(end) = self.expect(&TokenKind::RParen, "`)`")
            {
                return Ok(Expr::Unconstrained(ty, sp.merge(end)));
            }
            self.pos = saved;
        }
        let explicit_type_args = self.parse_opt_turbofish()?;
        if self.eat(&TokenKind::ColonColon) {
            return self.parse_qual_expr(name, explicit_type_args, sp);
        }
        if self.eat(&TokenKind::LParen) {
            let (args, end) = self.parse_call_args()?;
            return Ok(Expr::Call {
                explicit_type_args,
                callee: name,
                args,
                span: sp.merge(end),
            });
        }
        if !explicit_type_args.is_empty() {
            return Err(LangError::parse(
                self.span(),
                format!(
                    "expected `(` or `::` after explicit generic arguments, found `{:?}`",
                    self.peek_kind()
                ),
            ));
        }
        Ok(Expr::Var(name, sp))
    }

    /// `name[::<args>]::op...` after the second `::`.
    ///
    /// `Option` and `Result` constructors with explicit arguments stay [`Expr::QualCall`]: the
    /// dedicated nodes cannot carry the arguments.
    fn parse_qual_expr(
        &mut self,
        name: String,
        explicit_type_args: Vec<TypeExpr>,
        sp: Span,
    ) -> Result<Expr, LangError> {
        let (op, osp) = self.expect_field_or_ident()?;
        let inferred = explicit_type_args.is_empty();
        if inferred
            && name == "Option"
            && op == "None"
            && *self.peek_kind() != TokenKind::LParen {
            return Ok(Expr::None(sp.merge(osp)));
        }
        if inferred
            && ((name == "Option" && op == "Some")
            || (name == "Result" && (op == "Ok" || op == "Err")))
            && *self.peek_kind() == TokenKind::LParen
        {
            self.expect(&TokenKind::LParen, "`(`")?;
            let (mut args, end) = self.parse_call_args()?;
            if args.len() == 1 {
                let inner = args.pop().expect("single arg");
                return Ok(match (name.as_str(), op.as_str()) {
                    ("Option", "Some") => Expr::Some(Box::new(inner), sp.merge(end)),
                    ("Result", "Ok") => Expr::Ok(Box::new(inner), sp.merge(end)),
                    _ => Expr::Err(Box::new(inner), sp.merge(end)),
                });
            }
            return Ok(Expr::QualCall {
                explicit_type_args,
                ns: name,
                op,
                args: Some(args),
                span: sp.merge(end),
            });
        }
        if op == "init"
            && *self.peek_kind() == TokenKind::LParen
            && self.peek_at(1).kind == TokenKind::LBrace
        {
            return self.parse_machine_init_expr(name, explicit_type_args, sp);
        }
        if op == "run"
            && *self.peek_kind() == TokenKind::LParen
            && self.peek_at(1).kind == TokenKind::LBrace
        {
            return self.parse_machine_run_expr(name, explicit_type_args, sp);
        }
        if !self.no_struct_brace && *self.peek_kind() == TokenKind::LBrace {
            self.bump();
            let fields = self.parse_field_inits()?;
            let end = self.expect(&TokenKind::RBrace, "`}`")?;
            return Ok(Expr::CtorStruct {
                enum_name: name,
                variant: op,
                explicit_type_args,
                fields,
                span: sp.merge(end),
            });
        }
        if self.eat(&TokenKind::LParen) {
            let (args, end) = self.parse_call_args()?;
            return Ok(Expr::QualCall {
                explicit_type_args,
                ns: name,
                op,
                args: Some(args),
                span: sp.merge(end),
            });
        }
        Ok(Expr::QualCall {
            explicit_type_args,
            ns: name,
            op,
            args: None,
            span: sp.merge(osp),
        })
    }

    pub(super) fn parse_call_args(&mut self) -> Result<(Vec<Expr>, Span), LangError> {
        let mut args = Vec::new();
        while *self.peek_kind() != TokenKind::RParen {
            args.push(self.parse_expr()?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        let end = self.expect(&TokenKind::RParen, "`)`")?;
        Ok((args, end))
    }

    pub(super) fn parse_lambda_expr(&mut self, sp: Span) -> Result<Expr, LangError> {
        self.expect(&TokenKind::Pipe, "`|`")?;
        let mut params = Vec::new();
        while *self.peek_kind() != TokenKind::Pipe && *self.peek_kind() != TokenKind::Eof {
            params.push(self.parse_pat_atom()?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(&TokenKind::Pipe, "`|`")?;
        let body = self.parse_expr()?;
        let end = body.span();
        Ok(Expr::Lambda {
            params,
            body: Box::new(body),
            span: sp.merge(end),
        })
    }

    pub(super) fn parse_handle_effect_expr(&mut self, sp: Span) -> Result<Expr, LangError> {
        self.bump(); // `handle`
        let expr = self.parse_bp(0)?;
        self.expect(&TokenKind::KwWith, "`with` after `handle <expr>`")?;
        let (handlers, end) = if self.eat(&TokenKind::LBrace) {
            let mut hs = Vec::new();
            while *self.peek_kind() != TokenKind::RBrace && *self.peek_kind() != TokenKind::Eof {
                let (eff, _) = self.expect_ident()?;
                self.expect(&TokenKind::FatArrow, "`=>`")?;
                let h = self.parse_expr()?;
                hs.push((eff, h));
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            let end = self.expect(&TokenKind::RBrace, "`}`")?;
            (hs, end)
        } else {
            let (eff, _) = self.expect_ident()?;
            self.expect(&TokenKind::FatArrow, "`=>`")?;
            let h = self.parse_expr()?;
            let end = h.span();
            (vec![(eff, h)], end)
        };
        Ok(Expr::HandleEffect {
            expr: Box::new(expr),
            handlers,
            span: sp.merge(end),
        })
    }

    pub(super) fn parse_machine_init_expr(
        &mut self,
        machine: String,
        explicit_type_args: Vec<TypeExpr>,
        sp: Span,
    ) -> Result<Expr, LangError> {
        self.bump(); // `(`
        self.bump(); // `{`
        let fields = self.parse_field_inits()?;
        self.expect(&TokenKind::RBrace, "`}`")?;
        let rp = self.expect(&TokenKind::RParen, "`)`")?;
        let hook_binds = self.parse_opt_hook_binds()?;
        Ok(Expr::MachineInit {
            explicit_type_args,
            machine,
            fields,
            hook_binds,
            span: sp.merge(rp),
        })
    }

    pub(super) fn parse_machine_run_expr(
        &mut self,
        machine: String,
        explicit_type_args: Vec<TypeExpr>,
        sp: Span,
    ) -> Result<Expr, LangError> {
        self.bump(); // `(`
        self.bump(); // `{`
        let fields = self.parse_field_inits()?;
        self.expect(&TokenKind::RBrace, "`}`")?;
        let mut end = self.expect(&TokenKind::RParen, "`)`")?;
        let mut handle_arms = Vec::new();
        if self.eat(&TokenKind::KwHandle) {
            let (arms, hend) = self.parse_handle_arms()?;
            handle_arms = arms;
            end = hend;
        }
        let hook_binds = self.parse_opt_hook_binds()?;
        Ok(Expr::MachineRun {
            explicit_type_args,
            machine,
            fields,
            handle_arms,
            hook_binds,
            span: sp.merge(end),
        })
    }

    pub(super) fn parse_handle_arms(&mut self) -> Result<(Vec<HandleArm>, Span), LangError> {
        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut handle_arms = Vec::new();
        while *self.peek_kind() != TokenKind::RBrace && *self.peek_kind() != TokenKind::Eof {
            let asp = self.span();
            let state_pat = self.parse_state_pat()?;
            self.expect(&TokenKind::FatArrow, "`=>`")?;
            let (rule_name, _) = self.expect_ident()?;
            self.expect(&TokenKind::LParen, "`(`")?;
            let arg = self.parse_expr()?;
            self.eat(&TokenKind::Comma);
            let aend = self.expect(&TokenKind::RParen, "`)`")?;
            handle_arms.push(HandleArm {
                state_pat,
                rule_name,
                arg,
                span: asp.merge(aend),
            });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        let end = self.expect(&TokenKind::RBrace, "`}`")?;
        Ok((handle_arms, end))
    }
}

const fn infix_bp(kind: &TokenKind) -> Option<(BinOp, u8, u8)> {
    match kind {
        TokenKind::Implies => Some((BinOp::Implies, 2, 1)), // right-assoc
        TokenKind::OrOr => Some((BinOp::Or, 3, 4)),
        TokenKind::AndAnd => Some((BinOp::And, 5, 6)),
        TokenKind::EqEq => Some((BinOp::Eq, 7, 8)),
        TokenKind::NotEq => Some((BinOp::Ne, 7, 8)),
        TokenKind::Lt => Some((BinOp::Lt, 7, 8)),
        TokenKind::Le => Some((BinOp::Le, 7, 8)),
        TokenKind::Gt => Some((BinOp::Gt, 7, 8)),
        TokenKind::Ge => Some((BinOp::Ge, 7, 8)),
        TokenKind::Pipe => Some((BinOp::BitOr, 9, 10)),
        TokenKind::Caret => Some((BinOp::BitXor, 11, 12)),
        TokenKind::Amp => Some((BinOp::BitAnd, 13, 14)),
        TokenKind::Shl => Some((BinOp::Shl, 15, 16)),
        TokenKind::Plus => Some((BinOp::Add, 17, 18)),
        TokenKind::Minus => Some((BinOp::Sub, 17, 18)),
        TokenKind::PlusPlus => Some((BinOp::Concat, 17, 18)),
        TokenKind::Star => Some((BinOp::Mul, 19, 20)),
        TokenKind::Slash => Some((BinOp::Div, 19, 20)),
        TokenKind::Percent => Some((BinOp::Rem, 19, 20)),
        _ => None,
    }
}

#[cfg(test)]
mod parser_depth {
    use super::super::{MAX_STATEMENT_SPINE, parse_program};
    use crate::lang::ast::{Expr, TopItem};

    const STACK_BYTES: usize = 1 << 20;

    fn parse_on_small_stack(src: String) -> Result<(), String> {
        std::thread::Builder::new()
            .stack_size(STACK_BYTES)
            .spawn(move || {
                parse_program(&src)
                    .map(drop)
                    .map_err(|e| e.to_string())
            })
            .expect("spawn parser thread")
            .join()
            .expect("parser thread overflowed or panicked")
    }

    const DEPTH_LIMIT: &str = "nesting depth exceeds limit";
    const STATEMENT_LIMIT: &str = "sequential statement count exceeds limit";

    fn in_fn(body: &str) -> String {
        format!("fn f(x: U8) -> U8 {{ {body} }}")
    }

    fn assert_refused(body: &str, limit: &str) {
        let err = parse_on_small_stack(in_fn(body)).expect_err("chain must exceed a parser limit");
        assert!(err.contains(limit), "{err}");
    }

    #[test]
    fn binary_chain_refused() {
        assert_refused(&format!("{}1", "1 + ".repeat(10_000)), DEPTH_LIMIT);
    }

    #[test]
    fn method_chain_refused() {
        assert_refused(&format!("x{}", ".f()".repeat(10_000)), DEPTH_LIMIT);
    }

    #[test]
    fn pipe_chain_refused() {
        assert_refused(&format!("x{}", " |> g".repeat(10_000)), DEPTH_LIMIT);
    }

    #[test]
    fn let_chain_refused() {
        assert_refused(&format!("{}x", "let x = 1; ".repeat(10_000)), STATEMENT_LIMIT);
    }

    #[test]
    fn assert_chain_refused() {
        assert_refused(&format!("{}x", "assert(true); ".repeat(10_000)), STATEMENT_LIMIT);
    }

    #[test]
    fn discard_chain_refused() {
        assert_refused(&format!("{}x", "discard(x); ".repeat(10_000)), STATEMENT_LIMIT);
    }

    #[test]
    fn moderate_chains_parse() {
        for body in [
            format!("{}1", "1 + ".repeat(199)),
            format!("{}x", "let x = 1; ".repeat(200)),
            format!("x{}", ".f()".repeat(200)),
        ] {
            parse_on_small_stack(in_fn(&body)).expect("chain under the depth limit parses");
        }
    }

    #[test]
    fn three_hundred_sequential_lets_parse_flat_without_consuming_depth() {
        let lets = "let x = 1; ".repeat(300);
        let program = parse_program(&in_fn(&format!("{lets}x"))).expect("300 sequential lets parse");
        let TopItem::Fn(f) = &program.items[0] else {
            panic!("expected a fn item, got {:?}", program.items);
        };
        let mut body = &f.body;
        let mut spine = 0;
        while let Expr::Let { body: rest, .. } = body {
            spine += 1;
            body = rest.as_ref();
        }
        assert_eq!(spine, 300);
        assert!(matches!(body, Expr::Var(name, _) if name == "x"), "{body:?}");

        let parens = format!("{lets}{}x{}", "(".repeat(200), ")".repeat(200));
        parse_on_small_stack(in_fn(&parens)).expect("flat statements leave the depth budget untouched");
        let mixed = "let x = 1; assert(true); discard(x); ".repeat(100);
        parse_on_small_stack(in_fn(&format!("{mixed}x"))).expect("300 mixed statements parse");
    }

    #[test]
    fn nested_blocks_and_parens_still_charge_depth() {
        assert_refused(&format!("{}x{}", "{ ".repeat(300), " }".repeat(300)), DEPTH_LIMIT);
        assert_refused(&format!("{}x{}", "(".repeat(300), ")".repeat(300)), DEPTH_LIMIT);
        assert_refused(
            &format!("let y = {}x{}; y", "(".repeat(300), ")".repeat(300)),
            DEPTH_LIMIT,
        );
    }

    #[test]
    fn statement_spine_is_bounded_across_nested_blocks() {
        let nested = |blocks: usize| {
            let open = format!("{}{{ ", "let x = 1; ".repeat(300)).repeat(blocks);
            format!("{open}x{}", " }".repeat(blocks))
        };
        let within = MAX_STATEMENT_SPINE / 300;
        parse_on_small_stack(in_fn(&nested(within))).expect("statements within the spine budget parse");
        assert_refused(&nested(within + 1), STATEMENT_LIMIT);
    }
}
