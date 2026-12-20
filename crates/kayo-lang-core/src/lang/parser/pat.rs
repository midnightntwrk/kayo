#![forbid(unsafe_code)]
//! Pattern parsers (literals, constructors, structs, bit-fields, lists, OR-patterns).

use super::Parser;
use crate::lang::ast::{BitField, FieldPat, Pat};
use crate::lang::span::{LangError, Span};
use crate::lang::token::TokenKind;

impl Parser {
    pub(super) fn parse_pat(&mut self) -> Result<Pat, LangError> {
        let mut lhs = self.parse_pat_atom()?;
        while self.eat(&TokenKind::Pipe) {
            let sp = lhs_pat_span(&lhs);
            let rhs = self.parse_pat_atom()?;
            let end = lhs_pat_span(&rhs);
            lhs = Pat::Or(Box::new(lhs), Box::new(rhs), sp.merge(end));
        }
        Ok(lhs)
    }

    pub(super) fn parse_pat_atom(&mut self) -> Result<Pat, LangError> {
        self.with_depth(Self::parse_pat_atom_inner)
    }

    fn parse_pat_atom_inner(&mut self) -> Result<Pat, LangError> {
        let sp = self.span();
        match self.peek_kind().clone() {
            TokenKind::Underscore => {
                self.bump();
                Ok(Pat::Wild(sp))
            }
            TokenKind::Minus if matches!(self.peek_at(1).kind, TokenKind::Float(_)) => {
                self.bump();
                let token = self.bump();
                let TokenKind::Float(v) = token.kind else {
                    unreachable!()
                };
                let span = sp.merge(token.span);
                Ok(Pat::Neg(Box::new(Pat::Float(v, token.span)), span))
            }
            TokenKind::Minus if matches!(self.peek_at(1).kind, TokenKind::BigInt(_)) => {
                self.bump();
                let token = self.bump();
                let TokenKind::BigInt(n) = token.kind else {
                    unreachable!()
                };
                let span = sp.merge(token.span);
                Ok(Pat::Neg(Box::new(Pat::BigInt(n, token.span)), span))
            }
            TokenKind::Minus if matches!(self.peek_at(1).kind, TokenKind::Int(_)) => {
                self.bump();
                let token = self.bump();
                let TokenKind::Int(v) = token.kind else {
                    unreachable!()
                };
                let span = sp.merge(token.span);
                Ok(Pat::Neg(Box::new(Pat::Int(v, token.span)), span))
            }
            TokenKind::Int(_) | TokenKind::Minus => {
                let (v, isp) = self.expect_int()?;
                Ok(Pat::Int(v, isp))
            }
            TokenKind::BigInt(v) => {
                self.bump();
                Ok(Pat::BigInt(v, sp))
            }
            TokenKind::Float(v) => {
                self.bump();
                Ok(Pat::Float(v, sp))
            }
            TokenKind::Bool(b) => {
                self.bump();
                Ok(Pat::Bool(b, sp))
            }
            TokenKind::Str(s) => {
                self.bump();
                Ok(Pat::Str(s, sp))
            }
            TokenKind::KwBitsBang => self.parse_bits_pat(sp),
            TokenKind::LBrace => {
                self.bump();
                let fields = self.parse_field_pats()?;
                let end = self.expect(&TokenKind::RBrace, "`}`")?;
                Ok(Pat::Struct {
                    name: None,
                    fields,
                    span: sp.merge(end),
                })
            }
            TokenKind::LBracket => self.parse_list_pat(sp),
            TokenKind::LParen => {
                self.bump();
                let p1 = self.parse_pat()?;
                if self.eat(&TokenKind::Comma) {
                    let mut elems = vec![p1, self.parse_pat()?];
                    while self.eat(&TokenKind::Comma) {
                        if *self.peek_kind() == TokenKind::RParen {
                            break;
                        }
                        elems.push(self.parse_pat()?);
                    }
                    let end = self.expect(&TokenKind::RParen, "`)`")?;
                    Ok(Pat::TupleList(elems, sp.merge(end)))
                } else {
                    self.expect(&TokenKind::RParen, "`)`")?;
                    Ok(p1)
                }
            }
            TokenKind::Ident(name) => {
                self.bump();
                self.parse_ident_pat(name, sp)
            }
            other => Err(LangError::parse(
                sp,
                format!("unexpected token `{other:?}` in pattern"),
            )),
        }
    }

    pub(super) fn parse_bits_pat(&mut self, sp: Span) -> Result<Pat, LangError> {
        self.bump();
        self.expect(&TokenKind::LBracket, "`[`")?;
        let mut fields = Vec::new();
        while *self.peek_kind() != TokenKind::RBracket && *self.peek_kind() != TokenKind::Eof {
            let fsp = self.span();
            match self.peek_kind().clone() {
                TokenKind::Int(v) => {
                    self.bump();
                    self.expect(&TokenKind::Colon, "`:`")?;
                    let (w, wsp) = self.expect_int()?;
                    let width = u32::try_from(w).map_err(|_| {
                        LangError::parse(wsp, "bit-field width must be a positive integer")
                    })?;
                    fields.push(BitField::Lit {
                        value: v,
                        width,
                        span: fsp.merge(wsp),
                    });
                }
                TokenKind::Ident(vname) => {
                    self.bump();
                    self.expect(&TokenKind::Colon, "`:`")?;
                    let (w, wsp) = self.expect_int()?;
                    let width = u32::try_from(w).map_err(|_| {
                        LangError::parse(wsp, "bit-field width must be a positive integer")
                    })?;
                    fields.push(BitField::Var {
                        name: vname,
                        width,
                        span: fsp.merge(wsp),
                    });
                }
                other => {
                    return Err(LangError::parse(
                        fsp,
                        format!("unexpected `{other:?}` in `bits![...]`"),
                    ));
                }
            }
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        let end = self.expect(&TokenKind::RBracket, "`]`")?;
        Ok(Pat::Bits(fields, sp.merge(end)))
    }

    pub(super) fn parse_list_pat(&mut self, sp: Span) -> Result<Pat, LangError> {
        self.bump();
        if self.eat(&TokenKind::RBracket) {
            return Ok(Pat::ListEmpty(sp));
        }
        let mut heads = Vec::new();
        let mut tail_pat: Option<Pat> = None;
        loop {
            if *self.peek_kind() == TokenKind::RBracket {
                break;
            }
            if *self.peek_kind() == TokenKind::DotDot {
                let tsp = self.bump().span;
                tail_pat = Some(Pat::Wild(tsp));
                self.eat(&TokenKind::Comma);
                break;
            }
            if matches!(self.peek_kind(), TokenKind::Ident(_))
                && self.peek_at(1).kind == TokenKind::At
                && self.peek_at(2).kind == TokenKind::DotDot
            {
                let (tl, tl_sp) = self.expect_ident()?;
                self.bump(); // `@`
                let dd_sp = self.bump().span; // `..`
                tail_pat = Some(Pat::Var(tl, tl_sp.merge(dd_sp)));
                self.eat(&TokenKind::Comma);
                break;
            }
            heads.push(self.parse_pat()?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        let end = self.expect(&TokenKind::RBracket, "`]`")?;
        let full = sp.merge(end);
        if heads.is_empty() {
            return Ok(tail_pat.unwrap_or(Pat::ListEmpty(full)));
        }
        if let Some(tail) = tail_pat {
            let mut acc = tail;
            while let Some(h) = heads.pop() {
                acc = Pat::ListCons {
                    head: Box::new(h),
                    tail: Box::new(acc),
                    span: full,
                };
            }
            Ok(acc)
        } else if heads.len() == 1 {
            Ok(Pat::ListSingle(Box::new(heads.remove(0)), full))
        } else {
            let last = heads.pop().expect("len >= 2");
            let mut acc = Pat::ListSingle(Box::new(last), full);
            while let Some(h) = heads.pop() {
                acc = Pat::ListCons {
                    head: Box::new(h),
                    tail: Box::new(acc),
                    span: full,
                };
            }
            Ok(acc)
        }
    }

    pub(super) fn parse_ident_pat(&mut self, name: String, sp: Span) -> Result<Pat, LangError> {
        if self.eat(&TokenKind::At) {
            let inner = self.parse_pat_atom()?;
            let end = lhs_pat_span(&inner);
            return Ok(Pat::At(name, Box::new(inner), sp.merge(end)));
        }
        if self.eat(&TokenKind::ColonColon) {
            let (variant, vsp) = self.expect_ident()?;
            if name == "Option" && variant == "Some" {
                let (inner, end) = self.parse_paren_single_pat()?;
                return Ok(Pat::Some(Box::new(inner), sp.merge(end)));
            }
            if name == "Option" && variant == "None" {
                return Ok(Pat::None(sp.merge(vsp)));
            }
            if name == "Result" && variant == "Ok" {
                let (inner, end) = self.parse_paren_single_pat()?;
                return Ok(Pat::Ok(Box::new(inner), sp.merge(end)));
            }
            if name == "Result" && variant == "Err" {
                let (inner, end) = self.parse_paren_single_pat()?;
                return Ok(Pat::Err(Box::new(inner), sp.merge(end)));
            }
            if self.eat(&TokenKind::LParen) {
                let mut args = Vec::new();
                while *self.peek_kind() != TokenKind::RParen {
                    args.push(self.parse_pat()?);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                let end = self.expect(&TokenKind::RParen, "`)`")?;
                return Ok(Pat::Ctor {
                    enum_name: name,
                    variant,
                    args,
                    span: sp.merge(end),
                });
            }
            if !self.no_struct_brace && self.eat(&TokenKind::LBrace) {
                let fields = self.parse_field_pats()?;
                let end = self.expect(&TokenKind::RBrace, "`}`")?;
                return Ok(Pat::CtorStruct {
                    enum_name: name,
                    variant,
                    fields,
                    span: sp.merge(end),
                });
            }
            return Ok(Pat::Ctor {
                enum_name: name,
                variant,
                args: Vec::new(),
                span: sp.merge(vsp),
            });
        }
        if !self.no_struct_brace && self.eat(&TokenKind::LBrace) {
            let fields = self.parse_field_pats()?;
            let end = self.expect(&TokenKind::RBrace, "`}`")?;
            return Ok(Pat::Struct {
                name: Some(name),
                fields,
                span: sp.merge(end),
            });
        }
        Ok(Pat::Var(name, sp))
    }

    pub(super) fn parse_paren_single_pat(&mut self) -> Result<(Pat, Span), LangError> {
        self.expect(&TokenKind::LParen, "`(`")?;
        let inner = self.parse_pat()?;
        self.eat(&TokenKind::Comma);
        let end = self.expect(&TokenKind::RParen, "`)`")?;
        Ok((inner, end))
    }

    pub(super) fn parse_field_pats(&mut self) -> Result<Vec<FieldPat>, LangError> {
        let mut fields = Vec::new();
        while *self.peek_kind() != TokenKind::RBrace && *self.peek_kind() != TokenKind::Eof {
            if self.eat(&TokenKind::DotDot) {
                fields.push(FieldPat::Rest);
            } else {
                let (fname, _) = self.expect_field_or_ident()?;
                if self.eat(&TokenKind::Colon) {
                    let p = self.parse_pat()?;
                    fields.push(FieldPat::Named(fname, p));
                } else {
                    fields.push(FieldPat::Shorthand(fname));
                }
            }
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        Ok(fields)
    }
}

pub(super) const fn lhs_pat_span(pat: &Pat) -> Span {
    match pat {
        Pat::Wild(s)
        | Pat::Int(_, s)
        | Pat::BigInt(_, s)
        | Pat::Float(_, s)
        | Pat::Bool(_, s)
        | Pat::Str(_, s)
        | Pat::Var(_, s)
        | Pat::At(_, _, s)
        | Pat::Or(_, _, s)
        | Pat::Some(_, s)
        | Pat::None(s)
        | Pat::Ok(_, s)
        | Pat::Err(_, s)
        | Pat::Neg(_, s)
        | Pat::TupleList(_, s)
        | Pat::Tuple(_, _, _, s)
        | Pat::Ctor { span: s, .. }
        | Pat::CtorStruct { span: s, .. }
        | Pat::Struct { span: s, .. }
        | Pat::Bits(_, s)
        | Pat::ListEmpty(s)
        | Pat::ListSingle(_, s)
        | Pat::ListCons { span: s, .. } => *s,
    }
}
