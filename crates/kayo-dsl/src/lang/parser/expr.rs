#![forbid(unsafe_code)]
//! Expression, Pratt operator-precedence, temporal query, and pipe (`|>`) parsers.

use super::Parser;
use super::pat::lhs_pat_span;
use crate::lang::ast::{
    BinOp, Expr, HandleArm, Pat, QueryClause, UnOp,
};
use crate::lang::span::{LangError, Span};
use crate::lang::token::TokenKind;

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

    #[expect(clippy::large_stack_frames, reason = "recursive-descent expression parser")]
    pub(super) fn parse_expr(&mut self) -> Result<Expr, LangError> {
        if self.peek().kind == TokenKind::KwLet {
            let mut bindings = Vec::new();
            while self.peek().kind == TokenKind::KwLet {
                let sp = self.span();
                self.bump();
                let pat = self.parse_pat()?;
                let ty = if self.eat(&TokenKind::Colon) {
                    Some(self.parse_type()?)
                } else {
                    None
                };
                self.expect(&TokenKind::Eq, "`=`")?;
                let value = self.parse_expr()?;
                self.expect(&TokenKind::Semi, "`;`")?;
                bindings.push((sp, pat, ty, value));
            }
            let mut body = self.parse_expr()?;
            for (sp, pat, ty, value) in bindings.into_iter().rev() {
                let end = body.span();
                body = Expr::Let {
                    pat,
                    ty: ty.map(Box::new),
                    value: Box::new(value),
                    body: Box::new(body),
                    span: sp.merge(end),
                };
            }
            return Ok(body);
        }
        if self.peek().kind == TokenKind::KwDiscard {
            let sp = self.span();
            self.bump();
            self.expect(&TokenKind::LParen, "`(`")?;
            let inner = self.parse_expr()?;
            let rp = self.expect(&TokenKind::RParen, "`)`")?;
            let disc = Expr::Discard(Box::new(inner), sp.merge(rp));
            if self.eat(&TokenKind::Semi) {
                let rest = self.parse_expr()?;
                let end = rest.span();
                return Ok(Expr::Let {
                    pat: Pat::Wild(sp.merge(rp)),
                    ty: None,
                    value: Box::new(disc),
                    body: Box::new(rest),
                    span: sp.merge(end),
                });
            }
            return Ok(disc);
        }
        let sp = self.span();
        if self.eat(&TokenKind::KwAssert) {
            self.expect(&TokenKind::LParen, "`(`")?;
            let cond = self.parse_expr()?;
            let rp = self.expect(&TokenKind::RParen, "`)`")?;
            if self.eat(&TokenKind::Semi) {
                let rest = self.parse_expr()?;
                let end = rest.span();
                return Ok(Expr::Assert {
                    cond: Box::new(cond),
                    rest: Some(Box::new(rest)),
                    span: sp.merge(end),
                });
            }
            return Ok(Expr::Assert {
                cond: Box::new(cond),
                rest: None,
                span: sp.merge(rp),
            });
        }
        if self.eat(&TokenKind::KwDiscard) {
            self.expect(&TokenKind::LParen, "`(`")?;
            let inner = self.parse_expr()?;
            let rp = self.expect(&TokenKind::RParen, "`)`")?;
            let disc = Expr::Discard(Box::new(inner), sp.merge(rp));
            if self.eat(&TokenKind::Semi) {
                let rest = self.parse_expr()?;
                let end = rest.span();
                return Ok(Expr::Let {
                    pat: Pat::Wild(sp.merge(rp)),
                    ty: None,
                    value: Box::new(disc),
                    body: Box::new(rest),
                    span: sp.merge(end),
                });
            }
            return Ok(disc);
        }
        self.parse_bp(1)
    }

    pub(super) fn parse_bp(&mut self, min_bp: u8) -> Result<Expr, LangError> {
        let mut lhs = self.parse_prefix()?;

        loop {
            // Postfix `.field`, `.method(args)`, `?`
            if self.eat(&TokenKind::Question) {
                let sp = lhs.span().merge(self.span());
                lhs = Expr::Try(Box::new(lhs), sp);
                continue;
            }
            if self.eat(&TokenKind::Dot) {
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

            // `expr is Pat` at comparison precedence (bp 7)
            if *self.peek_kind() == TokenKind::KwIs {
                if 7 < min_bp {
                    break;
                }
                self.bump();
                let pat = self.parse_pat()?;
                let sp = lhs.span().merge(lhs_pat_span(&pat));
                lhs = Expr::IsPat {
                    expr: Box::new(lhs),
                    pat,
                    span: sp,
                };
                continue;
            }

            // Pipe operator `lhs |> f(a, b)` -> `f(lhs, a, b)` (left-assoc, tighter than `==`, looser than `+`).
            if *self.peek_kind() == TokenKind::PipeGt {
                if 9 < min_bp {
                    break;
                }
                self.bump();
                let rhs = self.parse_bp(10)?;
                lhs = apply_pipe(lhs, rhs)?;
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
            self.bump();
            if is_shr {
                self.bump();
            }
            let rhs = self.parse_bp(r_bp)?;
            let sp = lhs.span().merge(rhs.span());
            lhs = Expr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                span: sp,
            };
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
                if let Expr::Int(n, _) = e
                    && n >= 0
                {
                    return Ok(Expr::Int(-n, sp.merge(end)));
                }
                if let Expr::BigInt(ref n, _) = e
                    && *n == i128::MIN.unsigned_abs().to_string()
                {
                    return Ok(Expr::Int(i128::MIN, sp.merge(end)));
                }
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
            let mut acc = elems.pop().expect("tuple expr has at least 2 elements");
            for (i, prev) in elems.into_iter().rev().enumerate() {
                let tsp = prev.span().merge(end);
                acc = Expr::Tuple(Box::new(prev), Box::new(acc), i != 0, tsp);
            }
            Ok(acc)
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
        if self.eat(&TokenKind::ColonColon) {
            return self.parse_qual_expr(name, sp);
        }
        if self.eat(&TokenKind::LParen) {
            let (args, end) = self.parse_call_args()?;
            return Ok(Expr::Call {
                callee: name,
                args,
                span: sp.merge(end),
            });
        }
        Ok(Expr::Var(name, sp))
    }

    pub(super) fn parse_qual_expr(&mut self, name: String, sp: Span) -> Result<Expr, LangError> {
        let (op, osp) = self.expect_field_or_ident()?;
        if name == "Option" && op == "Some" {
            let (inner, end) = self.parse_paren_single_expr()?;
            return Ok(Expr::Some(Box::new(inner), sp.merge(end)));
        }
        if name == "Option" && op == "None" {
            return Ok(Expr::None(sp.merge(osp)));
        }
        if name == "Result" && op == "Ok" {
            let (inner, end) = self.parse_paren_single_expr()?;
            return Ok(Expr::Ok(Box::new(inner), sp.merge(end)));
        }
        if name == "Result" && op == "Err" {
            let (inner, end) = self.parse_paren_single_expr()?;
            return Ok(Expr::Err(Box::new(inner), sp.merge(end)));
        }
        if name == "List" && op == "fold" {
            self.expect(&TokenKind::LParen, "`(`")?;
            let (args, end) = self.parse_call_args()?;
            if args.len() == 3 {
                let mut it = args.into_iter();
                let list = it.next().expect("arg 0");
                let init = it.next().expect("arg 1");
                let lam = it.next().expect("arg 2");
                if let Expr::Lambda { params, body, .. } = lam
                    && params.len() == 2
                {
                    let mut pit = params.into_iter();
                    let p0 = pit.next().expect("p0");
                    let p1 = pit.next().expect("p1");
                    let acc_var = pat_as_ident_or_tmp(&p0, "__fold_acc");
                    let elem_var = pat_as_ident_or_tmp(&p1, "__fold_elem");
                    let body = wrap_pat_let(p0, &acc_var, wrap_pat_let(p1, &elem_var, *body));
                    return Ok(Expr::ListFold {
                        list: Box::new(list),
                        init: Box::new(init),
                        acc_var,
                        elem_var,
                        body: Box::new(body),
                        span: sp.merge(end),
                    });
                }
                return Err(LangError::parse(
                    sp.merge(end),
                    "`List::fold` 3rd argument must be a 2-parameter lambda `|acc, elem| body`",
                ));
            }
            return Ok(Expr::QualCall {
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
            return self.parse_machine_init_expr(name, sp);
        }
        if op == "run"
            && *self.peek_kind() == TokenKind::LParen
            && self.peek_at(1).kind == TokenKind::LBrace
        {
            return self.parse_machine_run_expr(name, sp);
        }
        if !self.no_struct_brace && self.eat(&TokenKind::LBrace) {
            let fields = self.parse_field_inits()?;
            let end = self.expect(&TokenKind::RBrace, "`}`")?;
            return Ok(Expr::CtorStruct {
                enum_name: name,
                variant: op,
                fields,
                span: sp.merge(end),
            });
        }
        if self.eat(&TokenKind::LParen) {
            let (args, end) = self.parse_call_args()?;
            return Ok(Expr::QualCall {
                ns: name,
                op,
                args: Some(args),
                span: sp.merge(end),
            });
        }
        Ok(Expr::QualCall {
            ns: name,
            op,
            args: None,
            span: sp.merge(osp),
        })
    }

    pub(super) fn parse_paren_single_expr(&mut self) -> Result<(Expr, Span), LangError> {
        self.expect(&TokenKind::LParen, "`(`")?;
        let inner = self.parse_expr()?;
        let end = self.expect(&TokenKind::RParen, "`)`")?;
        Ok((inner, end))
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

    pub(super) fn parse_machine_init_expr(&mut self, machine: String, sp: Span) -> Result<Expr, LangError> {
        self.bump(); // `(`
        self.bump(); // `{`
        let fields = self.parse_field_inits()?;
        self.expect(&TokenKind::RBrace, "`}`")?;
        let rp = self.expect(&TokenKind::RParen, "`)`")?;
        let hook_binds = self.parse_opt_hook_binds()?;
        Ok(Expr::MachineInit {
            machine,
            fields,
            hook_binds,
            span: sp.merge(rp),
        })
    }

    pub(super) fn parse_machine_run_expr(&mut self, machine: String, sp: Span) -> Result<Expr, LangError> {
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

fn pat_as_ident_or_tmp(pat: &Pat, fallback: &str) -> String {
    match pat {
        Pat::Var(name, _) => name.clone(),
        _ => fallback.to_owned(),
    }
}

fn wrap_pat_let(pat: Pat, var_name: &str, body: Expr) -> Expr {
    if matches!(&pat, Pat::Var(name, _) if name == var_name) {
        return body;
    }
    let sp = body.span();
    Expr::Let {
        pat,
        ty: None,
        value: Box::new(Expr::Var(var_name.to_owned(), sp)),
        body: Box::new(body),
        span: sp,
    }
}

fn apply_pipe(lhs: Expr, rhs: Expr) -> Result<Expr, LangError> {
    let sp = lhs.span().merge(rhs.span());
    match rhs {
        Expr::Call {
            callee, mut args, ..
        } => {
            args.insert(0, lhs);
            Ok(Expr::Call {
                callee,
                args,
                span: sp,
            })
        }
        Expr::QualCall {
            ns,
            op,
            args: Some(mut args),
            ..
        } => {
            args.insert(0, lhs);
            if ns == "List"
                && op == "fold"
                && args.len() == 3
                && matches!(&args[2], Expr::Lambda { params, .. } if params.len() == 2)
            {
                let mut it = args.into_iter();
                let list = it.next().expect("arg 0");
                let init = it.next().expect("arg 1");
                let Expr::Lambda { params, body, .. } = it.next().expect("arg 2") else {
                    unreachable!("checked above");
                };
                let mut pit = params.into_iter();
                let p0 = pit.next().expect("p0");
                let p1 = pit.next().expect("p1");
                let acc_var = pat_as_ident_or_tmp(&p0, "__fold_acc");
                let elem_var = pat_as_ident_or_tmp(&p1, "__fold_elem");
                let body = wrap_pat_let(p0, &acc_var, wrap_pat_let(p1, &elem_var, *body));
                return Ok(Expr::ListFold {
                    list: Box::new(list),
                    init: Box::new(init),
                    acc_var,
                    elem_var,
                    body: Box::new(body),
                    span: sp,
                });
            }
            Ok(Expr::QualCall {
                ns,
                op,
                args: Some(args),
                span: sp,
            })
        }
        Expr::Var(callee, _) => Ok(Expr::Call {
            callee,
            args: vec![lhs],
            span: sp,
        }),
        Expr::QualCall {
            ns, op, args: None, ..
        } => Ok(Expr::QualCall {
            ns,
            op,
            args: Some(vec![lhs]),
            span: sp,
        }),
        other => Err(LangError::parse(
            other.span(),
            "right-hand side of `|>` must be a function or qualified call",
        )),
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
