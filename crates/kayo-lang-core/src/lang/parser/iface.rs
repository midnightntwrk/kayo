#![forbid(unsafe_code)]
//! `abi`, standalone `refinement`, `law_group`, `use law_group`, `using` clauses, `relation`,
//! and declaration generic parameter parsers.
//!
//! `abi`, `refinement`, `law_group`, `premise`, `relation`, `transparent`, and `use` are matched
//! as identifiers in declaration position; `map`, `observes`, `allow_undef`, and `crash` are
//! matched as identifiers inside a `refinement { ... }` body only, and `persist`, `faults`,
//! `barrier`, and `reboot` inside its `crash = { ... }` clause only.

use super::Parser;
use crate::lang::ast::{
    AbiRuleSig, CrashClause, CrashRuleRef, GenericParam, HookDecl, HookFnSig, IfaceKind,
    LawGroupDecl, ObservationSelection, RefinementDecl, RelationDecl, UseLawGroupDecl,
    UsingLawGroup,
};
use crate::lang::span::{LangError, Span};
use crate::lang::token::TokenKind;

impl Parser {
    /// Optional `<P, ...>` generic parameter list on a declaration header.
    pub(super) fn parse_generic_params(&mut self) -> Result<Vec<GenericParam>, LangError> {
        let mut params = Vec::new();
        if !self.eat(&TokenKind::Lt) {
            return Ok(params);
        }
        while *self.peek_kind() != TokenKind::Gt {
            params.push(self.parse_generic_param()?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        let end = self.expect_gt()?;
        if params.is_empty() {
            return Err(LangError::parse(end, "empty generic parameter list `<>`"));
        }
        Ok(params)
    }

    /// `T` | `S: Abi` | `R: Impl => Spec` | `const N: Nat [>= literal]`
    fn parse_generic_param(&mut self) -> Result<GenericParam, LangError> {
        if *self.peek_kind() == TokenKind::KwConst {
            let start = self.bump().span;
            let (name, _) = self.expect_ident()?;
            self.expect(&TokenKind::Colon, "`:`")?;
            let mut end = self.expect_contextual("Nat")?;
            let mut min = 0;
            if self.eat(&TokenKind::Ge) {
                (min, end) = self.parse_const_nat_min()?;
            }
            return Ok(GenericParam::ConstNat {
                name,
                min,
                span: start.merge(end),
            });
        }
        let (name, start) = self.expect_ident()?;
        if !self.eat(&TokenKind::Colon) {
            return Ok(GenericParam::Type {
                name,
                abi_bound: None,
                span: start,
            });
        }
        let bound = self.parse_type()?;
        if self.eat(&TokenKind::FatArrow) {
            let spec_ty = self.parse_type()?;
            let end = self.prev_span();
            return Ok(GenericParam::RefBound {
                name,
                impl_ty: bound,
                spec_ty,
                span: start.merge(end),
            });
        }
        let end = self.prev_span();
        Ok(GenericParam::Type {
            name,
            abi_bound: Some(bound),
            span: start.merge(end),
        })
    }

    /// Lower bound of a `const` parameter: a decimal literal (range-checked against `i64::MAX` in `check.rs`
    /// so `parse_program` stays 100% bidirectionally equivalent to `syntax.kayo`).
    fn parse_const_nat_min(&mut self) -> Result<(u64, Span), LangError> {
        let sp = self.span();
        self.expect_decimal()?;
        let min = match self.peek_kind() {
            TokenKind::Int(v) => u64::try_from(*v).unwrap_or(u64::MAX),
            TokenKind::BigInt(_) => u64::MAX,
            other => {
                return Err(LangError::parse(
                    sp,
                    format!(
                        "lower bound of a `const` parameter must be a decimal literal, found `{other:?}`"
                    ),
                ));
            }
        };
        self.bump();
        Ok((min, sp))
    }

    /// `abi Name[<Generics>] { fn ...; rule name(...) [-> T]; law ...; premise ...; }`
    ///
    /// `abi` rows carry no attributes: confidentiality is expressed through a separate
    /// `transparent fn` disclosure projection, never on the interface itself.
    pub(super) fn parse_abi(&mut self) -> Result<HookDecl, LangError> {
        let start = self.expect_contextual("abi")?;
        let (name, _) = self.expect_ident()?;
        let generic_params = self.parse_generic_params()?;
        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut fns = Vec::new();
        let mut rules = Vec::new();
        let mut laws = Vec::new();
        while *self.peek_kind() != TokenKind::RBrace && *self.peek_kind() != TokenKind::Eof {
            match self.peek_kind() {
                TokenKind::KwFn => {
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
                        functional: false,
                        span: fsp.merge(end),
                    });
                }
                TokenKind::KwRule => {
                    let rsp = self.bump().span;
                    let (rname, _) = self.expect_ident()?;
                    self.expect(&TokenKind::LParen, "`(`")?;
                    let params = self.parse_params()?;
                    self.expect(&TokenKind::RParen, "`)`")?;
                    let ret_ty = if self.eat(&TokenKind::ThinArrow) {
                        Some(self.parse_type()?)
                    } else {
                        None
                    };
                    let end = self.expect(&TokenKind::Semi, "`;`")?;
                    rules.push(AbiRuleSig {
                        name: rname,
                        params,
                        ret_ty,
                        span: rsp.merge(end),
                    });
                }
                TokenKind::KwLaw => laws.push(self.parse_law()?),
                TokenKind::Ident(kw) if kw == "premise" => laws.push(self.parse_law()?),
                TokenKind::Hash => {
                    return Err(LangError::parse(
                        self.span(),
                        "`abi` items take no attributes (`abi` rows are security-agnostic)",
                    ));
                }
                other => {
                    return Err(LangError::parse(
                        self.span(),
                        format!(
                            "expected `fn`, `rule`, `law`, or `premise` inside `abi`, found `{other:?}`"
                        ),
                    ));
                }
            }
        }
        let end = self.expect(&TokenKind::RBrace, "`}`")?;
        Ok(HookDecl {
            name,
            kind: IfaceKind::Abi,
            generic_params,
            fns,
            rules,
            laws,
            span: start.merge(end),
        })
    }

    /// Optional `using G@"ver" [except { L, ... }], ...` clause.
    pub(super) fn parse_opt_using(&mut self) -> Result<Vec<UsingLawGroup>, LangError> {
        let mut groups = Vec::new();
        if !self.at_contextual("using") {
            return Ok(groups);
        }
        self.bump();
        loop {
            groups.push(self.parse_using_group()?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        Ok(groups)
    }

    fn parse_using_group(&mut self) -> Result<UsingLawGroup, LangError> {
        let (group, start) = self.expect_ident()?;
        self.expect(&TokenKind::At, "`@`")?;
        let (version, mut end) = self.expect_str()?;
        let mut except = Vec::new();
        if self.at_contextual("except") {
            self.bump();
            self.expect(&TokenKind::LBrace, "`{`")?;
            except = self.parse_ident_list_until_rbrace()?;
            end = self.expect(&TokenKind::RBrace, "`}`")?;
        }
        Ok(UsingLawGroup {
            group,
            version,
            except,
            span: start.merge(end),
        })
    }

    /// `a, b, c` (optional trailing comma) up to, but not including, `}`.
    fn parse_ident_list_until_rbrace(&mut self) -> Result<Vec<String>, LangError> {
        let mut names = Vec::new();
        while *self.peek_kind() != TokenKind::RBrace {
            let (name, _) = self.expect_ident()?;
            names.push(name);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        Ok(names)
    }

    /// `law_group name@"ver" { law ...; premise ...; }`
    pub(super) fn parse_law_group(&mut self) -> Result<LawGroupDecl, LangError> {
        let start = self.expect_contextual("law_group")?;
        let (name, _) = self.expect_ident()?;
        self.expect(&TokenKind::At, "`@`")?;
        let (version, _) = self.expect_str()?;
        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut laws = Vec::new();
        while *self.peek_kind() == TokenKind::KwLaw || self.at_contextual("premise") {
            laws.push(self.parse_law()?);
        }
        let end = self.expect(&TokenKind::RBrace, "`}`")?;
        Ok(LawGroupDecl {
            name,
            version,
            laws,
            span: start.merge(end),
        })
    }

    /// `use law_group [pkg::]mod::name@"ver";`
    pub(super) fn parse_use_law_group(&mut self) -> Result<UseLawGroupDecl, LangError> {
        let start = self.expect_contextual("use")?;
        self.expect_contextual("law_group")?;
        let (first, first_sp) = self.expect_ident()?;
        let mut segments = vec![first];
        let mut path_sp = first_sp;
        while self.eat(&TokenKind::ColonColon) {
            let (seg, sp) = self.expect_ident()?;
            segments.push(seg);
            path_sp = path_sp.merge(sp);
        }
        let (package, module, name) = match <[String; 2]>::try_from(segments) {
            Ok([module, name]) => (None, module, name),
            Err(segments) => match <[String; 3]>::try_from(segments) {
                Ok([package, module, name]) => (Some(package), module, name),
                Err(_) => {
                    return Err(LangError::parse(
                        path_sp,
                        "expected `use law_group [pkg::]module::group@\"version\";`",
                    ));
                }
            },
        };
        self.expect(&TokenKind::At, "`@`")?;
        let (version, _) = self.expect_str()?;
        let end = self.expect(&TokenKind::Semi, "`;`")?;
        Ok(UseLawGroupDecl {
            package,
            module,
            name,
            version,
            span: start.merge(end),
        })
    }

    /// `true` when the next tokens are `# [ proof_only ] relation`.
    pub(super) fn at_proof_only_relation(&self) -> bool {
        *self.peek_kind() == TokenKind::Hash
            && self.peek_at(1).kind == TokenKind::LBracket
            && self.at_contextual_at(2, "proof_only")
            && self.peek_at(3).kind == TokenKind::RBracket
            && self.at_contextual_at(4, "relation")
    }

    /// `[#[proof_only]] relation name(params);`
    pub(super) fn parse_relation(&mut self) -> Result<RelationDecl, LangError> {
        let start = self.span();
        let proof_only = self.at_proof_only_relation();
        if proof_only {
            for _ in 0..4 {
                self.bump();
            }
        }
        self.expect_contextual("relation")?;
        let (name, _) = self.expect_ident()?;
        self.expect(&TokenKind::LParen, "`(`")?;
        let params = self.parse_params()?;
        self.expect(&TokenKind::RParen, "`)`")?;
        let end = self.expect(&TokenKind::Semi, "`;`")?;
        Ok(RelationDecl {
            name,
            params,
            proof_only,
            span: start.merge(end),
        })
    }

    /// `refinement Name[<Generics>] : Impl => Spec { [map = e;] [observes = { .. };]
    /// [allow_undef = { .. };] [crash = { .. };] } [using ...;]` (the trailing `;` is optional without `using`).
    pub(super) fn parse_refinement(&mut self) -> Result<RefinementDecl, LangError> {
        let start = self.expect_contextual("refinement")?;
        let (name, _) = self.expect_ident()?;
        let generic_params = self.parse_generic_params()?;
        self.expect(&TokenKind::Colon, "`:`")?;
        let impl_ty = self.parse_type()?;
        self.expect(&TokenKind::FatArrow, "`=>`")?;
        let spec_ty = self.parse_type()?;
        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut map_expr = None;
        let mut observes = None;
        let mut allow_undef = None;
        let mut crash = None;
        while *self.peek_kind() != TokenKind::RBrace && *self.peek_kind() != TokenKind::Eof {
            let (field, fsp) = self.expect_ident()?;
            self.expect(&TokenKind::Eq, "`=`")?;
            let dup = match field.as_str() {
                "map" => map_expr.replace(self.parse_expr()?).is_some(),
                "observes" => observes.replace(self.parse_ident_set()?).is_some(),
                "allow_undef" => allow_undef.replace(self.parse_ident_set()?).is_some(),
                "crash" => crash.replace(self.parse_crash_clause(fsp)?).is_some(),
                other => {
                    return Err(LangError::parse(
                        fsp,
                        format!(
                            "unknown refinement field `{other}`; expected `map`, `observes`, `allow_undef`, or `crash`"
                        ),
                    ));
                }
            };
            if dup {
                return Err(LangError::parse(
                    fsp,
                    format!("duplicate refinement field `{field}`"),
                ));
            }
            self.expect(&TokenKind::Semi, "`;`")?;
        }
        let mut end = self.expect(&TokenKind::RBrace, "`}`")?;
        let using_groups = self.parse_opt_using()?;
        if using_groups.is_empty() {
            if *self.peek_kind() == TokenKind::Semi {
                end = self.bump().span;
            }
        } else {
            end = self.expect(&TokenKind::Semi, "`;`")?;
        }
        Ok(RefinementDecl {
            name,
            generic_params,
            impl_ty,
            spec_ty,
            map_expr,
            observes: observes.map_or(
                ObservationSelection::Default,
                ObservationSelection::Explicit,
            ),
            allow_undef: allow_undef.unwrap_or_default(),
            crash,
            using_groups,
            span: start.merge(end),
        })
    }

    /// `{ persist = refs; [faults = refs;] [barrier = refs;] [reboot = State;] }` in any order,
    /// where the last `;` is optional.
    fn parse_crash_clause(&mut self, start: Span) -> Result<CrashClause, LangError> {
        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut persist = None;
        let mut faults = None;
        let mut barrier = None;
        let mut reboot = None;
        let mut parse_error: Option<(Span, String)> = None;
        while *self.peek_kind() != TokenKind::RBrace {
            let (field, fsp) = self.expect_ident()?;
            self.expect(&TokenKind::Eq, "`=`")?;
            let dup = match field.as_str() {
                "persist" => persist.replace(self.parse_crash_rule_refs()?).is_some(),
                "faults" => faults.replace(self.parse_crash_rule_refs()?).is_some(),
                "barrier" => barrier.replace(self.parse_crash_rule_refs()?).is_some(),
                "reboot" => reboot.replace(self.expect_ident()?.0).is_some(),
                other => {
                    return Err(LangError::parse(
                        fsp,
                        format!(
                            "unknown crash field `{other}`; expected `persist`, `faults`, `barrier`, or `reboot`"
                        ),
                    ));
                }
            };
            if dup {
                parse_error.get_or_insert_with(|| (fsp, format!("duplicate crash field `{field}`")));
            }
            if !self.eat(&TokenKind::Semi) {
                break;
            }
        }
        let span = start.merge(self.expect(&TokenKind::RBrace, "`}`")?);
        if persist.is_none() {
            parse_error.get_or_insert_with(|| {
                (
                    span,
                    "missing crash field `persist`; expected `persist = tape.rule;`".to_owned(),
                )
            });
        }
        Ok(CrashClause {
            persist: persist.unwrap_or_default(),
            faults: faults.unwrap_or_default(),
            barrier: barrier.unwrap_or_default(),
            reboot,
            parse_error,
            span,
        })
    }

    /// `tape.rule` | `{ tape.rule, ... }`
    fn parse_crash_rule_refs(&mut self) -> Result<Vec<CrashRuleRef>, LangError> {
        if !self.eat(&TokenKind::LBrace) {
            return Ok(vec![self.parse_crash_rule_ref()?]);
        }
        let mut refs = Vec::new();
        while *self.peek_kind() != TokenKind::RBrace {
            refs.push(self.parse_crash_rule_ref()?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(&TokenKind::RBrace, "`}`")?;
        Ok(refs)
    }

    fn parse_crash_rule_ref(&mut self) -> Result<CrashRuleRef, LangError> {
        let (tape, start) = self.expect_field_or_ident()?;
        self.expect(&TokenKind::Dot, "`.`")?;
        let (rule, end) = self.expect_ident()?;
        Ok(CrashRuleRef {
            tape,
            rule,
            span: start.merge(end),
        })
    }

    /// `{ a, b, ... }`
    fn parse_ident_set(&mut self) -> Result<Vec<String>, LangError> {
        self.expect(&TokenKind::LBrace, "`{`")?;
        let names = self.parse_ident_list_until_rbrace()?;
        self.expect(&TokenKind::RBrace, "`}`")?;
        Ok(names)
    }
}
