#![forbid(unsafe_code)]
//! Top-level declaration, machine, rule, law, mapping, query, and test parsers.

use super::Parser;
use crate::lang::ast::{
    AttrItem, ElseArm, ElseItem, EnumDecl, Expr, FieldDecl, FnDecl, HookBind, HookDecl,
    HookFnSig,
    IfaceKind, LawBody, LawDecl,
    Linearity, MachineDecl, MachineItem, MappingArm, MappingDecl, Param, Pat, QueryDecl, RuleDecl,
    StateExpr, StatePat, StateTrans, StructDecl, StuckOptOut, TapeDecl, TapeDiff, TestDecl, TopItem,
    TypeExpr, VariantDecl, VariantKind, WhereClause,
};
use crate::lang::span::{LangError, Span};
use crate::lang::token::TokenKind;

/// `value` checked against `ty`, as the block `{ let __typed: ty = value; __typed }`.
fn annotated(value: Expr, ty: TypeExpr) -> Expr {
    let span = value.span();
    Expr::Let {
        pat: Pat::Var("__typed".into(), span),
        ty: Some(Box::new(ty)),
        value: Box::new(value),
        body: Box::new(Expr::Var("__typed".into(), span)),
        span,
    }
}

impl Parser {
    pub(super) fn parse_import(&mut self) -> Result<TopItem, LangError> {
        let start = self.expect(&TokenKind::KwImport, "`import`")?;
        let (first, _) = self.expect_ident()?;
        let (package, module) = if *self.peek_kind() == TokenKind::ColonColon
            && matches!(self.peek_at(1).kind, TokenKind::Ident(_))
        {
            self.bump();
            let (module, _) = self.expect_ident()?;
            (Some(first), module)
        } else {
            (None, first)
        };
        let mut names = Vec::new();
        if self.eat(&TokenKind::ColonColon) {
            self.expect(&TokenKind::LBrace, "`{`")?;
            while *self.peek_kind() != TokenKind::RBrace {
                let (name, _) = self.expect_ident()?;
                names.push(name);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RBrace, "`}`")?;
        }
        let end = self.expect(&TokenKind::Semi, "`;`")?;
        Ok(TopItem::Import {
            is_pub: false,
            package,
            module,
            names,
            span: start.merge(end),
        })
    }

    pub(super) fn parse_const(&mut self) -> Result<TopItem, LangError> {
        let start = self.expect(&TokenKind::KwConst, "`const`")?;
        let (name, _) = self.expect_ident()?;
        self.expect(&TokenKind::Colon, "`:`")?;
        let ty = self.parse_type()?;
        self.expect(&TokenKind::Eq, "`=`")?;
        let value = self.parse_expr()?;
        let end = self.expect(&TokenKind::Semi, "`;`")?;
        Ok(TopItem::Const {
            name,
            ty,
            value,
            span: start.merge(end),
        })
    }

    pub(super) fn parse_struct(&mut self) -> Result<StructDecl, LangError> {
        let start = self.span();
        let linearity = if self.eat(&TokenKind::KwLinear) {
            Linearity::Linear
        } else if self.eat(&TokenKind::KwAffine) {
            Linearity::Affine
        } else {
            Linearity::Copyable
        };
        self.expect(&TokenKind::KwStruct, "`struct`")?;
        let (name, _) = self.expect_ident()?;
        let generic_params = self.parse_generic_params()?;
        self.expect(&TokenKind::LBrace, "`{`")?;
        let fields = self.parse_field_decls()?;
        let end = self.expect(&TokenKind::RBrace, "`}`")?;
        Ok(StructDecl {
            name,
            linearity,
            generic_params,
            fields,
            span: start.merge(end),
        })
    }

    pub(super) fn parse_field_decls(&mut self) -> Result<Vec<FieldDecl>, LangError> {
        let mut fields = Vec::new();
        while *self.peek_kind() != TokenKind::RBrace && *self.peek_kind() != TokenKind::Eof {
            let (name, sp) = self.expect_field_or_ident()?;
            self.expect(&TokenKind::Colon, "`:`")?;
            let ty = self.parse_type()?;
            fields.push(FieldDecl { name, ty, span: sp });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        Ok(fields)
    }

    pub(super) fn parse_enum(&mut self) -> Result<EnumDecl, LangError> {
        let start = self.expect(&TokenKind::KwEnum, "`enum`")?;
        let (name, _) = self.expect_ident()?;
        let generic_params = self.parse_generic_params()?;
        self.expect(&TokenKind::LBrace, "`{`")?;
        let variants = self.parse_variant_decls(false)?;
        let end = self.expect(&TokenKind::RBrace, "`}`")?;
        Ok(EnumDecl {
            name,
            generic_params,
            variants,
            span: start.merge(end),
        })
    }

    pub(super) fn parse_variant_decls(&mut self, allow_terminal: bool) -> Result<Vec<VariantDecl>, LangError> {
        let mut variants = Vec::new();
        while *self.peek_kind() != TokenKind::RBrace && *self.peek_kind() != TokenKind::Eof {
            let is_terminal = allow_terminal
                && matches!(self.peek_kind(), TokenKind::Ident(s) if s == "terminal")
                && matches!(self.peek_at(1).kind, TokenKind::Ident(_));
            if is_terminal {
                self.bump();
            }
            let (name, sp) = self.expect_ident()?;
            let (kind, end_sp) = if self.eat(&TokenKind::LParen) {
                let mut tys = Vec::new();
                while *self.peek_kind() != TokenKind::RParen {
                    tys.push(self.parse_type()?);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                let rp = self.expect(&TokenKind::RParen, "`)`")?;
                (VariantKind::Tuple(tys), rp)
            } else if self.eat(&TokenKind::LBrace) {
                let fields = self.parse_field_decls()?;
                let rb = self.expect(&TokenKind::RBrace, "`}`")?;
                (VariantKind::Struct(fields), rb)
            } else {
                (VariantKind::Unit, sp)
            };
            variants.push(VariantDecl {
                name,
                is_terminal,
                kind,
                span: sp.merge(end_sp),
            });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        Ok(variants)
    }

    pub(super) fn parse_fn(&mut self) -> Result<FnDecl, LangError> {
        let start = self.span();
        let mut decreases = None;
        if self.eat(&TokenKind::Hash) {
            self.expect(&TokenKind::LBracket, "`[`")?;
            let (attr_name, attr_sp) = self.expect_ident()?;
            if attr_name != "decreases" {
                return Err(LangError::parse(
                    attr_sp,
                    format!("unknown function attribute `#[{attr_name}]`; expected `#[decreases(expr)]`"),
                ));
            }
            self.expect(&TokenKind::LParen, "`(`")?;
            decreases = Some(self.parse_expr()?);
            self.expect(&TokenKind::RParen, "`)`")?;
            self.expect(&TokenKind::RBracket, "`]`")?;
        }
        let is_transparent = self.at_contextual("transparent")
            && matches!(self.peek_at(1).kind, TokenKind::KwPartial | TokenKind::KwFn);
        if is_transparent {
            self.bump();
        }
        let is_partial = self.eat(&TokenKind::KwPartial);
        self.expect(&TokenKind::KwFn, "`fn`")?;
        let (name, _) = self.expect_ident()?;
        let generic_params = self.parse_generic_params()?;
        self.expect(&TokenKind::LParen, "`(`")?;
        let params = self.parse_params()?;
        self.expect(&TokenKind::RParen, "`)`")?;
        self.expect(&TokenKind::ThinArrow, "`->`")?;
        let ret_ty = self.parse_type()?;
        let requires = if self.eat(&TokenKind::KwRequires) {
            Some(self.parse_expr()?)
        } else {
            None
        };
        self.expect(&TokenKind::LBrace, "`{`")?;
        let body = self.parse_expr()?;
        let end = self.expect(&TokenKind::RBrace, "`}`")?;
        Ok(FnDecl {
            name,
            generic_params,
            is_transparent,
            is_partial,
            decreases,
            requires,
            params,
            ret_ty,
            body,
            span: start.merge(end),
        })
    }

    pub(super) fn parse_params(&mut self) -> Result<Vec<Param>, LangError> {
        let mut params = Vec::new();
        while *self.peek_kind() != TokenKind::RParen && *self.peek_kind() != TokenKind::Eof {
            let (name, sp) = self.expect_ident()?;
            self.expect(&TokenKind::Colon, "`:`")?;
            let ty = self.parse_type()?;
            params.push(Param { name, ty, span: sp });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        Ok(params)
    }

    pub(super) fn parse_tapes_group(&mut self) -> Result<TopItem, LangError> {
        let start = self.expect(&TokenKind::KwTapes, "`tapes`")?;
        let (name, _) = self.expect_ident()?;
        self.expect(&TokenKind::LBrace, "`{`")?;
        let decls = self.parse_tape_decls()?;
        let end = self.expect(&TokenKind::RBrace, "`}`")?;
        Ok(TopItem::TapesGroup {
            name,
            decls,
            span: start.merge(end),
        })
    }

    pub(super) fn parse_tape_decls(&mut self) -> Result<Vec<TapeDecl>, LangError> {
        let mut decls = Vec::new();
        while *self.peek_kind() != TokenKind::RBrace && *self.peek_kind() != TokenKind::Eof {
            if let Ok(sp0) = self.expect_if_dotdot() {
                let (group, sp1) = self.expect_ident()?;
                decls.push(TapeDecl::Spread {
                    group,
                    span: sp0.merge(sp1),
                });
            } else {
                let sp0 = self.span();
                let readonly = self.eat(&TokenKind::KwReadonly);
                let (name, _) = self.expect_field_or_ident()?;
                self.expect(&TokenKind::Colon, "`:`")?;
                let ty = self.parse_type()?;
                decls.push(TapeDecl::Field {
                    name,
                    readonly,
                    ty,
                    span: sp0,
                });
            }
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        Ok(decls)
    }

    pub(super) fn expect_if_dotdot(&mut self) -> Result<Span, ()> {
        if *self.peek_kind() == TokenKind::DotDot {
            Ok(self.bump().span)
        } else {
            Err(())
        }
    }

    pub(super) fn parse_effect(&mut self) -> Result<HookDecl, LangError> {
        let start = self.expect(&TokenKind::KwEffect, "`effect`")?;
        let (name, _) = self.expect_ident()?;
        let generic_params = self.parse_generic_params()?;
        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut fns = Vec::new();
        let mut laws = Vec::new();
        while *self.peek_kind() != TokenKind::RBrace && *self.peek_kind() != TokenKind::Eof {
            let functional = self.parse_functional_attr()?;
            if functional && *self.peek_kind() != TokenKind::KwFn {
                return Err(LangError::parse(
                    self.span(),
                    "`#[functional]` must annotate an effect `fn`",
                ));
            }
            if *self.peek_kind() == TokenKind::KwFn {
                let fsp = self.bump().span;
                let (fname, _) = self.expect_ident()?;
                self.expect(&TokenKind::LParen, "`(`")?;
                let params = self.parse_params()?;
                self.expect(&TokenKind::RParen, "`)`")?;
                self.expect(&TokenKind::ThinArrow, "`->`")?;
                let ret_ty = self.parse_type()?;
                let end = self.expect(&TokenKind::Semi, "`;`")?;
                fns.push(HookFnSig {
                    name: fname,
                    params,
                    ret_ty,
                    functional,
                    span: fsp.merge(end),
                });
            } else if *self.peek_kind() == TokenKind::KwLaw || self.at_contextual("premise") {
                laws.push(self.parse_law()?);
            } else {
                return Err(LangError::parse(
                    self.span(),
                    "expected `fn`, `law`, or `premise` inside `effect`",
                ));
            }
        }
        let end = self.expect(&TokenKind::RBrace, "`}`")?;
        Ok(HookDecl {
            name,
            kind: IfaceKind::Effect,
            generic_params,
            fns,
            rules: Vec::new(),
            laws,
            span: start.merge(end),
        })
    }

    /// Optional `#[functional]` prefix on an effect operation.
    fn parse_functional_attr(&mut self) -> Result<bool, LangError> {
        if *self.peek_kind() != TokenKind::Hash {
            return Ok(false);
        }
        self.bump();
        self.expect(&TokenKind::LBracket, "`[`")?;
        let (name, sp) = self.expect_ident()?;
        if name != "functional" {
            return Err(LangError::parse(
                sp,
                format!("unknown effect operation attribute `#[{name}]`"),
            ));
        }
        self.expect(&TokenKind::RBracket, "`]`")?;
        Ok(true)
    }

    /// `law name: LawBody [using ...];` or `premise name: LawBody [using ...];`
    pub(super) fn parse_law(&mut self) -> Result<LawDecl, LangError> {
        let is_premise = self.at_contextual("premise");
        let start = if is_premise {
            self.bump().span
        } else {
            self.expect(&TokenKind::KwLaw, "`law` or `premise`")?
        };
        let (name, _) = self.expect_ident()?;
        self.expect(&TokenKind::Colon, "`:`")?;
        let body = if self.eat(&TokenKind::KwForall) {
            if self.eat(&TokenKind::LBracket) {
                self.parse_law_forall_slice()?
            } else {
                self.parse_law_forall_vals()?
            }
        } else {
            LawBody::Expr(self.parse_expr()?)
        };
        let using_groups = self.parse_opt_using()?;
        let end = self.expect(&TokenKind::Semi, "`;`")?;
        Ok(LawDecl {
            name,
            is_premise,
            body,
            using_groups,
            span: start.merge(end),
        })
    }

    pub(super) fn parse_law_forall_slice(&mut self) -> Result<LawBody, LangError> {
        let (first, _) = self.expect_ident()?;
        self.expect(&TokenKind::Comma, "`,`")?;
        if self.eat(&TokenKind::DotDot) {
            self.expect(&TokenKind::Comma, "`,`")?;
            let (last, _) = self.expect_ident()?;
            self.eat(&TokenKind::Comma);
            self.expect(&TokenKind::RBracket, "`]`")?;
            let (machine, explicit_type_args, kind, pred) = self.parse_law_domain_and_pred()?;
            return Ok(LawBody::Runs {
                explicit_type_args,
                first,
                mid: None,
                last,
                machine,
                kind,
                body: pred,
            });
        }
        let (second, _) = self.expect_ident()?;
        if self.eat(&TokenKind::At) {
            self.expect(&TokenKind::DotDot, "`..`")?;
            self.expect(&TokenKind::Comma, "`,`")?;
            let (last, _) = self.expect_ident()?;
            self.eat(&TokenKind::Comma);
            self.expect(&TokenKind::RBracket, "`]`")?;
            let (machine, explicit_type_args, kind, pred) = self.parse_law_domain_and_pred()?;
            Ok(LawBody::Runs {
                explicit_type_args,
                first,
                mid: Some(second),
                last,
                machine,
                kind,
                body: pred,
            })
        } else {
            self.eat(&TokenKind::Comma);
            self.expect(&TokenKind::RBracket, "`]`")?;
            let (machine, explicit_type_args, kind, pred) = self.parse_law_domain_and_pred()?;
            Ok(LawBody::Steps {
                explicit_type_args,
                s1: first,
                s2: second,
                machine,
                kind,
                body: pred,
            })
        }
    }

    pub(super) fn parse_law_domain_and_pred(&mut self) -> Result<(String, Vec<TypeExpr>, String, Expr), LangError> {
        self.expect(&TokenKind::KwIn, "`in`")?;
        let (machine, _) = self.expect_ident()?;
        let type_args = self.parse_opt_turbofish()?;
        self.expect(&TokenKind::ColonColon, "`::`")?;
        let (kind, _) = self.expect_ident()?;
        self.expect(&TokenKind::Dot, "`.`")?;
        let pred = self.parse_expr()?;
        Ok((machine, type_args, kind, pred))
    }

    pub(super) fn parse_law_forall_vals(&mut self) -> Result<LawBody, LangError> {
        let mut params = Vec::new();
        loop {
            let (pname, psp) = self.expect_ident()?;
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
        self.expect(&TokenKind::Dot, "`.`")?;
        let pred = self.parse_expr()?;
        Ok(LawBody::ForallVal { params, body: pred })
    }

    pub(super) fn parse_mapping(&mut self) -> Result<MappingDecl, LangError> {
        let start = self.expect(&TokenKind::KwMapping, "`mapping`")?;
        let (name, _) = self.expect_ident()?;
        self.expect(&TokenKind::Colon, "`:`")?;
        let src_ty = self.parse_type()?;
        self.expect(&TokenKind::BiArrow, "`<->`")?;
        let dst_ty = self.parse_type()?;
        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut arms = Vec::new();
        while *self.peek_kind() != TokenKind::RBrace && *self.peek_kind() != TokenKind::Eof {
            let sp = self.span();
            let lhs = self.parse_pat()?;
            self.expect(&TokenKind::BiArrow, "`<->`")?;
            let rhs = self.parse_pat()?;
            arms.push(MappingArm { lhs, rhs, span: sp });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        let end = self.expect(&TokenKind::RBrace, "`}`")?;
        Ok(MappingDecl {
            name,
            src_ty,
            dst_ty,
            arms,
            span: start.merge(end),
        })
    }

    pub(super) fn parse_attrs(&mut self) -> Result<Vec<AttrItem>, LangError> {
        let mut attrs = Vec::new();
        while self.eat(&TokenKind::Hash) {
            self.expect(&TokenKind::LBracket, "`[`")?;
            while *self.peek_kind() != TokenKind::RBracket && *self.peek_kind() != TokenKind::Eof {
                let (name, sp) = self.expect_ident()?;
                match name.as_str() {
                    "skip" => attrs.push(AttrItem::Skip),
                    "highlight" => {
                        self.expect(&TokenKind::LParen, "`(`")?;
                        let (scope, _) = self.expect_ident()?;
                        self.expect(&TokenKind::RParen, "`)`")?;
                        attrs.push(AttrItem::Highlight(scope));
                    }
                    other => {
                        return Err(LangError::parse(
                            sp,
                            format!("unknown attribute `#[{other}]`"),
                        ));
                    }
                }
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RBracket, "`]`")?;
        }
        Ok(attrs)
    }

    pub(super) fn parse_machine(&mut self) -> Result<MachineDecl, LangError> {
        let start = self.expect(&TokenKind::KwMachine, "`machine`")?;
        let (name, _) = self.expect_ident()?;
        let generic_params = self.parse_generic_params()?;
        let mut ifaces = Vec::new();
        if self.eat(&TokenKind::Colon) {
            loop {
                if matches!(
                    self.peek_kind(),
                    TokenKind::LBrace | TokenKind::LBracket | TokenKind::KwEmits
                ) {
                    break;
                }
                ifaces.push(self.parse_type()?);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            if ifaces.is_empty() {
                return Err(LangError::parse(
                    self.span(),
                    "expected at least one interface after `:` in `machine` header",
                ));
            }
        }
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
        self.refuse_retired_v1_refines("refines")?;
        let emits = if self.eat(&TokenKind::KwEmits) {
            Some(self.parse_type()?)
        } else {
            None
        };
        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut items = Vec::new();
        while *self.peek_kind() != TokenKind::RBrace && *self.peek_kind() != TokenKind::Eof {
            self.refuse_retired_v1_refines("override")?;
            self.refuse_retired_v1_refines("remove")?;
            let sp = self.span();
            let item = if self.eat(&TokenKind::KwTapes) {
                self.expect(&TokenKind::LBrace, "`{`")?;
                let decls = self.parse_tape_decls()?;
                let end = self.expect(&TokenKind::RBrace, "`}`")?;
                MachineItem::Tapes(decls, sp.merge(end))
            } else if self.eat(&TokenKind::KwStates) {
                self.expect(&TokenKind::LBrace, "`{`")?;
                let variants = self.parse_variant_decls(true)?;
                let end = self.expect(&TokenKind::RBrace, "`}`")?;
                MachineItem::States(variants, sp.merge(end))
            } else {
                MachineItem::Rule(Box::new(self.parse_rule_decl(sp)?))
            };
            items.push(item);
        }
        let end = self.expect(&TokenKind::RBrace, "`}`")?;
        Ok(MachineDecl {
            name,
            generic_params,
            ifaces,
            hooks,
            emits,
            items,
            stuck: Vec::new(),
            span: start.merge(end),
        })
    }

    /// Refuses the Kayo v1 inheritance keyword `word` (`refines`, `override`, or `remove`) with
    /// the `retired-v1-refines` migration hint.
    fn refuse_retired_v1_refines(&self, word: &str) -> Result<(), LangError> {
        if matches!(self.peek_kind(), TokenKind::Ident(n) if n == word) {
            return Err(LangError::refusal(
                "retired-v1-refines",
                self.span(),
                format!(
                    "`{word}`: `refines`/`override`/`remove` were retired in Kayo v2; extract a \
                     shared `abi` and write a standalone `refinement Name : Impl => Spec {{ ... }}`"
                ),
            ));
        }
        Ok(())
    }

    /// `true` when the next tokens are `# [ stuck`.
    pub(super) fn at_stuck_attr(&self) -> bool {
        *self.peek_kind() == TokenKind::Hash
            && self.peek_at(1).kind == TokenKind::LBracket
            && matches!(&self.peek_at(2).kind, TokenKind::Ident(n) if n == "stuck")
    }

    /// `(#[stuck(E::c, reason = "…")])+ machine …`.
    pub(super) fn parse_stuck_machine(&mut self) -> Result<MachineDecl, LangError> {
        let mut stuck = Vec::new();
        while self.at_stuck_attr() {
            let start = self.span();
            self.bump();
            self.expect(&TokenKind::LBracket, "`[`")?;
            self.expect_ident()?;
            self.expect(&TokenKind::LParen, "`(`")?;
            let (enum_name, _) = self.expect_ident()?;
            self.expect(&TokenKind::ColonColon, "`::`")?;
            let (variant, _) = self.expect_ident()?;
            self.expect(&TokenKind::Comma, "`,`")?;
            let (key, key_sp) = self.expect_ident()?;
            if key != "reason" {
                return Err(LangError::parse(
                    key_sp,
                    format!("expected `reason = \"…\"` in `#[stuck(..)]`, found `{key}`"),
                ));
            }
            self.expect(&TokenKind::Eq, "`=`")?;
            let reason = match self.peek_kind().clone() {
                TokenKind::Str(s) => {
                    self.bump();
                    s
                }
                _ => {
                    return Err(LangError::parse(
                        self.span(),
                        "`#[stuck(..)]` needs a string `reason`",
                    ));
                }
            };
            self.expect(&TokenKind::RParen, "`)`")?;
            let end = self.expect(&TokenKind::RBracket, "`]`")?;
            stuck.push(StuckOptOut {
                enum_name,
                variant,
                reason,
                span: start.merge(end),
            });
        }
        let mut m = self.parse_machine()?;
        m.stuck = stuck;
        Ok(m)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "parses regular tape-diff rules and pure `rule =` sugar in one grammar production"
    )]
    pub(super) fn parse_rule_decl(&mut self, sp: Span) -> Result<RuleDecl, LangError> {
        self.expect(&TokenKind::KwRule, "`rule`")?;
        let (rname, _) = self.expect_ident()?;
        let mut has_input_parens = false;
        let mut input = None;
        let mut extra_inputs = Vec::new();
        if self.eat(&TokenKind::LParen) {
            has_input_parens = true;
            let ps = self.parse_params()?;
            self.expect(&TokenKind::RParen, "`)`")?;
            let mut iter = ps.into_iter();
            if let Some(first) = iter.next() {
                input = Some((first.name, first.ty));
                for rest in iter {
                    extra_inputs.push((rest.name, rest.ty));
                }
            }
        }
        let mut ret_ty = if self.eat(&TokenKind::ThinArrow) {
            Some(self.parse_type()?)
        } else {
            None
        };
        let state_trans = if self.eat(&TokenKind::Colon) {
            let tsp = self.span();
            let from = self.parse_state_pat()?;
            self.expect(&TokenKind::ThinArrow, "`->`")?;
            let to = self.parse_state_expr()?;
            Some(StateTrans {
                from,
                to,
                span: tsp,
            })
        } else {
            None
        };
        if ret_ty.is_none() && self.eat(&TokenKind::ThinArrow) {
            ret_ty = Some(self.parse_type()?);
        }
        if state_trans.is_none() && self.eat(&TokenKind::Eq) {
            if !has_input_parens && ret_ty.is_none() {
                let (target, target_sp) = self.expect_ident()?;
                let end = self.expect(&TokenKind::Semi, "`;`")?;
                return Ok(RuleDecl {
                    name: rname,
                    has_input_parens: false,
                    input: None,
                    extra_inputs: Vec::new(),
                    state_trans: None,
                    ret_ty: None,
                    diffs: Vec::new(),
                    where_clauses: Vec::new(),
                    ret_expr: None,
                    delegate: Some((target, target_sp)),
                    infer_ret_ty: false,
                    span: sp.merge(end),
                });
            }
            if has_input_parens {
                let expr = self.parse_expr()?;
                let end = self.expect(&TokenKind::Semi, "`;`")?;
                let infer_ret_ty = ret_ty.is_none();
                return Ok(RuleDecl {
                    name: rname,
                    has_input_parens: true,
                    input,
                    extra_inputs,
                    state_trans: None,
                    ret_ty,
                    diffs: Vec::new(),
                    where_clauses: Vec::new(),
                    ret_expr: Some(expr),
                    delegate: None,
                    infer_ret_ty,
                    span: sp.merge(end),
                });
            }
            return Err(LangError::parse(
                self.span(),
                "pure rule with `-> Ret` must declare parameter list `(...)` before `=`",
            ));
        }
        let (diffs, mut end) = self.parse_tape_diffs()?;
        let mut where_clauses = Vec::new();
        let mut ret_expr = None;
        if self.eat(&TokenKind::KwWhere) {
            let (wcs, re, we) = self.parse_where_clauses()?;
            where_clauses = wcs;
            ret_expr = re;
            end = we;
        }
        Ok(RuleDecl {
            name: rname,
            has_input_parens,
            input,
            extra_inputs,
            state_trans,
            ret_ty,
            diffs,
            where_clauses,
            ret_expr,
            delegate: None,
            infer_ret_ty: false,
            span: sp.merge(end),
        })
    }

    pub(super) fn parse_tape_diffs(&mut self) -> Result<(Vec<TapeDiff>, Span), LangError> {
        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut diffs = Vec::new();
        while *self.peek_kind() != TokenKind::RBrace && *self.peek_kind() != TokenKind::Eof {
            let dsp = self.span();
            let (tape, _) = self.expect_field_or_ident()?;
            self.expect(&TokenKind::Colon, "`:`")?;
            let pat = self.parse_pat()?;
            let after = if self.eat(&TokenKind::FatArrow) {
                Some(self.parse_expr()?)
            } else {
                None
            };
            diffs.push(TapeDiff {
                tape,
                pat,
                after,
                span: dsp,
            });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        let end = self.expect(&TokenKind::RBrace, "`}`")?;
        Ok((diffs, end))
    }

    pub(super) fn parse_where_clauses(
        &mut self,
    ) -> Result<(Vec<WhereClause>, Option<Expr>, Span), LangError> {
        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut where_clauses = Vec::new();
        let mut ret_expr = None;
        while *self.peek_kind() != TokenKind::RBrace && *self.peek_kind() != TokenKind::Eof {
            if self.try_parse_where_clause(&mut where_clauses)? {
                continue;
            }
            if ret_expr.is_none() {
                ret_expr = Some(self.parse_where_return()?);
                if *self.peek_kind() != TokenKind::RBrace {
                    self.expect(&TokenKind::Semi, "`;`")?;
                }
            } else {
                let wsp = self.span();
                return Err(LangError::parse(
                    wsp,
                    format!("unexpected token `{:?}` in `where` block", self.peek_kind()),
                ));
            }
        }
        let end = self.expect(&TokenKind::RBrace, "`}`")?;
        Ok((where_clauses, ret_expr, end))
    }

    /// The return expression of a rule. `assert(cond);` starts no statement sequence here, so an
    /// expression after it is a second return expression.
    fn parse_where_return(&mut self) -> Result<Expr, LangError> {
        let start = self.span();
        if !self.eat(&TokenKind::KwAssert) {
            return self.parse_expr();
        }
        self.expect(&TokenKind::LParen, "`(`")?;
        let cond = self.parse_expr()?;
        self.eat(&TokenKind::Comma);
        let end = self.expect(&TokenKind::RParen, "`)`")?;
        Ok(Expr::Assert {
            cond: Box::new(cond),
            rest: None,
            span: start.merge(end),
        })
    }

    #[inline(never)]
    fn try_parse_where_clause(
        &mut self,
        where_clauses: &mut Vec<WhereClause>,
    ) -> Result<bool, LangError> {
        let wsp = self.span();
        if self.eat(&TokenKind::KwRequires) {
            let e = self.parse_expr()?;
            if self.eat(&TokenKind::KwElse) {
                let arm = self.parse_else_arm()?;
                let we = self.expect(&TokenKind::Semi, "`;`")?;
                where_clauses.push(WhereClause::RequiresElse(e, arm, wsp.merge(we)));
            } else {
                let we = self.expect(&TokenKind::Semi, "`;`")?;
                where_clauses.push(WhereClause::Requires(e, wsp.merge(we)));
            }
            return Ok(true);
        }
        if self.eat(&TokenKind::KwLet) {
            let p = self.parse_pat()?;
            let ty = if self.eat(&TokenKind::Colon) {
                Some(self.parse_type()?)
            } else {
                None
            };
            self.expect(&TokenKind::Eq, "`=`")?;
            let mut e = self.parse_expr()?;
            if let Some(ty) = ty {
                e = annotated(e, ty);
            } else if self.eat(&TokenKind::KwElse) {
                let arm = self.parse_else_arm()?;
                let we = self.expect(&TokenKind::Semi, "`;`")?;
                where_clauses.push(WhereClause::LetElse(p, e, arm, wsp.merge(we)));
                return Ok(true);
            }
            let we = self.expect(&TokenKind::Semi, "`;`")?;
            where_clauses.push(WhereClause::Let(p, e, wsp.merge(we)));
            return Ok(true);
        }
        if self.eat(&TokenKind::KwEmit) {
            let e = self.parse_expr()?;
            let we = self.expect(&TokenKind::Semi, "`;`")?;
            where_clauses.push(WhereClause::Emit(e, wsp.merge(we)));
            return Ok(true);
        }
        if self.eat(&TokenKind::KwDiscard) {
            self.expect(&TokenKind::LParen, "`(`")?;
            let e = self.parse_expr()?;
            self.expect(&TokenKind::RParen, "`)`")?;
            let we = self.expect(&TokenKind::Semi, "`;`")?;
            let full = wsp.merge(we);
            where_clauses.push(WhereClause::Let(
                crate::lang::ast::Pat::Wild(full),
                Expr::Discard(Box::new(e), full),
                full,
            ));
            return Ok(true);
        }
        Ok(false)
    }

    /// `else_arm ::= ident? "{" else_item* "}"` after a rule-local `requires … else` / `let … else`.
    fn parse_else_arm(&mut self) -> Result<ElseArm, LangError> {
        let start = self.span();
        let name = if matches!(self.peek_kind(), TokenKind::Ident(_)) {
            Some(self.expect_ident()?.0)
        } else {
            None
        };
        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut items = Vec::new();
        while *self.peek_kind() != TokenKind::RBrace && *self.peek_kind() != TokenKind::Eof {
            let isp = self.span();
            if self.eat(&TokenKind::KwLet) {
                let p = self.parse_pat()?;
                self.expect(&TokenKind::Eq, "`=`")?;
                let e = self.parse_expr()?;
                if *self.peek_kind() == TokenKind::KwElse {
                    return Err(LangError::refusal(
                        "nested-else",
                        self.span(),
                        "`let … else` cannot appear inside another else arm",
                    ));
                }
                let ie = self.expect(&TokenKind::Semi, "`;`")?;
                items.push(ElseItem::Let(p, e, isp.merge(ie)));
            } else if self.eat(&TokenKind::KwEmit) {
                let e = self.parse_expr()?;
                let ie = self.expect(&TokenKind::Semi, "`;`")?;
                items.push(ElseItem::Emit(e, isp.merge(ie)));
            } else if self.eat(&TokenKind::ThinArrow) {
                let st = self.parse_state_expr()?;
                let ie = self.expect(&TokenKind::Semi, "`;`")?;
                items.push(ElseItem::Goto(st, isp.merge(ie)));
            } else if self.eat(&TokenKind::KwRequires) {
                let _ = self.parse_expr()?;
                if *self.peek_kind() == TokenKind::KwElse {
                    return Err(LangError::refusal(
                        "nested-else",
                        isp,
                        "`requires … else` cannot appear inside another else arm",
                    ));
                }
                return Err(LangError::refusal(
                    "else-arm-not-total",
                    isp,
                    "an else arm must always fire; `requires` would make it partial",
                ));
            } else {
                let (tape, _) = self.expect_field_or_ident()?;
                self.expect(&TokenKind::FatArrow, "`=>`")?;
                let e = self.parse_expr()?;
                let ie = self.expect(&TokenKind::Semi, "`;`")?;
                items.push(ElseItem::Update(tape, e, isp.merge(ie)));
            }
        }
        let end = self.expect(&TokenKind::RBrace, "`}`")?;
        Ok(ElseArm {
            name,
            items,
            span: start.merge(end),
        })
    }

    pub(super) fn parse_state_pat(&mut self) -> Result<StatePat, LangError> {
        let (name, _) = self.expect_ident()?;
        if self.eat(&TokenKind::LParen) {
            let mut ps = Vec::new();
            while *self.peek_kind() != TokenKind::RParen {
                ps.push(self.parse_pat()?);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RParen, "`)`")?;
            Ok(StatePat::Tuple(name, ps))
        } else if self.eat(&TokenKind::LBrace) {
            let fps = self.parse_field_pats()?;
            self.expect(&TokenKind::RBrace, "`}`")?;
            Ok(StatePat::Struct(name, fps))
        } else {
            Ok(StatePat::Unit(name))
        }
    }

    pub(super) fn parse_state_expr(&mut self) -> Result<StateExpr, LangError> {
        self.parse_state_expr_in(false)
    }

    fn parse_state_expr_in(&mut self, inside_branch: bool) -> Result<StateExpr, LangError> {
        if self.eat(&TokenKind::KwIf) {
            let prev_nsb = self.no_struct_brace;
            self.no_struct_brace = true;
            let cond = self.parse_expr()?;
            self.no_struct_brace = prev_nsb;
            self.expect(&TokenKind::LBrace, "`{`")?;
            let then_st = self.parse_state_expr_in(true)?;
            self.expect(&TokenKind::RBrace, "`}`")?;
            self.expect(&TokenKind::KwElse, "`else`")?;
            let else_st = if *self.peek_kind() == TokenKind::KwIf {
                self.parse_state_expr_in(true)?
            } else {
                self.expect(&TokenKind::LBrace, "`{`")?;
                let st = self.parse_state_expr_in(true)?;
                self.expect(&TokenKind::RBrace, "`}`")?;
                st
            };
            return Ok(StateExpr::If {
                cond: Box::new(cond),
                then_st: Box::new(then_st),
                else_st: Box::new(else_st),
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
                let st = self.parse_state_expr_in(true)?;
                arms.push((pat, st));
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RBrace, "`}`")?;
            return Ok(StateExpr::Match {
                scrutinee: Box::new(scrutinee),
                arms,
            });
        }
        let (name, _) = self.expect_ident()?;
        if self.eat(&TokenKind::LParen) {
            let mut es = Vec::new();
            while *self.peek_kind() != TokenKind::RParen {
                es.push(self.parse_expr()?);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RParen, "`)`")?;
            Ok(StateExpr::Tuple(name, es))
        } else if *self.peek_kind() == TokenKind::LBrace
            && (inside_branch || self.has_two_brace_blocks_ahead())
        {
            self.expect(&TokenKind::LBrace, "`{`")?;
            let fields = self.parse_field_inits()?;
            self.expect(&TokenKind::RBrace, "`}`")?;
            Ok(StateExpr::Struct(name, fields))
        } else {
            Ok(StateExpr::Unit(name))
        }
    }

    /// Look ahead to distinguish `-> Running { tape: diff }` (1 brace pair) from
    /// `-> WaitingJoypad { dst_reg: r } { tape: diff }` (2 consecutive brace pairs).
    pub(super) fn has_two_brace_blocks_ahead(&self) -> bool {
        if *self.peek_kind() != TokenKind::LBrace {
            return false;
        }
        let mut depth = 0usize;
        let mut i = self.pos;
        while i < self.tokens.len() {
            match self.tokens[i].kind {
                TokenKind::LBrace => depth += 1,
                TokenKind::RBrace => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        return self
                            .tokens
                            .get(i + 1)
                            .is_some_and(|t| t.kind == TokenKind::LBrace);
                    }
                }
                TokenKind::Eof => return false,
                _ => {}
            }
            i += 1;
        }
        false
    }

    pub(super) fn parse_query(&mut self) -> Result<QueryDecl, LangError> {
        let start = self.expect(&TokenKind::KwQuery, "`query`")?;
        let (name, _) = self.expect_ident()?;
        self.expect(&TokenKind::LParen, "`(`")?;
        let params = self.parse_params()?;
        self.expect(&TokenKind::RParen, "`)`")?;
        self.expect(&TokenKind::ThinArrow, "`->`")?;
        let ret_ty = self.parse_type()?;
        self.expect(&TokenKind::LBrace, "`{`")?;
        let body = self.parse_expr()?;
        let end = self.expect(&TokenKind::RBrace, "`}`")?;
        Ok(QueryDecl {
            name,
            params,
            ret_ty,
            body,
            span: start.merge(end),
        })
    }

    pub(super) fn parse_test_decl(&mut self) -> Result<TestDecl, LangError> {
        let start = self.expect(&TokenKind::KwTest, "`test`")?;
        let (name, _) = self.expect_ident()?;
        let hook_binds = self.parse_opt_hook_binds()?;
        self.expect(&TokenKind::LBrace, "`{`")?;
        let body = self.parse_expr()?;
        let end = self.expect(&TokenKind::RBrace, "`}`")?;
        Ok(TestDecl {
            name,
            hook_binds,
            body,
            span: start.merge(end),
        })
    }

    pub(super) fn parse_opt_hook_binds(&mut self) -> Result<Vec<HookBind>, LangError> {
        let mut binds = Vec::new();
        if self.eat(&TokenKind::KwWith) {
            self.expect(&TokenKind::LBrace, "`{`")?;
            while *self.peek_kind() != TokenKind::RBrace && *self.peek_kind() != TokenKind::Eof {
                let sp = self.span();
                let (hook, _) = self.expect_ident()?;
                self.expect(&TokenKind::ColonColon, "`::`")?;
                let (op, _) = self.expect_ident()?;
                self.expect(&TokenKind::LParen, "`(`")?;
                let (args, _) = self.parse_call_args()?;
                self.expect(&TokenKind::FatArrow, "`=>`")?;
                let result = self.parse_expr()?;
                binds.push(HookBind {
                    hook,
                    op,
                    args,
                    result,
                    span: sp,
                });
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RBrace, "`}`")?;
        }
        Ok(binds)
    }
}
