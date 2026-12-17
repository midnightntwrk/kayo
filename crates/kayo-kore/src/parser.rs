//! Recursive-descent KORE 7.1.337 parser backed by the 2-token streaming lexer.

use crate::ast::{
    Attributes, Definition, Identifier, KoreError, Module, Pattern, Sentence, Sort, Span, Variable,
    VariableKind,
};
use crate::lexer::{Lexer, Token, TokenKind};
use crate::string::unquote_strict;

/// Byte spans of attribute lists within a single parsed [`Module`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModuleAttributeSpans {
    /// Span covering the module's trailing `[...]` attribute list after `endmodule`.
    pub module: Span,
    /// Spans covering each sentence's trailing `[...]` attribute list, indexed by sentence position.
    pub sentences: Vec<Span>,
}

/// Byte spans of every attribute list within a parsed [`Definition`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DefinitionAttributeSpans {
    /// Span covering the definition's leading `[...]` attribute list.
    pub definition: Span,
    /// Per-module attribute spans in module order.
    pub modules: Vec<ModuleAttributeSpans>,
}

/// Parses a complete KORE definition (attributes followed by one or more modules).
///
/// # Errors
/// Returns [`KoreError::Syntax`] with an exact source [`Span`] on malformed input or trailing tokens.
pub fn parse_definition(input: &str) -> Result<Definition, KoreError> {
    let mut parser = Parser::new(input);
    let definition = parser.definition(None)?;
    parser.expect_eof()?;
    Ok(definition)
}

/// Parses a complete KORE definition and records exact byte [`Span`]s of every bracketed `[...]`
/// attribute list for byte-preserving attribute splicing.
///
/// # Errors
/// Returns [`KoreError::Syntax`] with an exact source [`Span`] on malformed input or trailing tokens.
pub fn parse_definition_with_attribute_spans(
    input: &str,
) -> Result<(Definition, DefinitionAttributeSpans), KoreError> {
    let mut parser = Parser::new(input);
    let mut spans = DefinitionAttributeSpans {
        definition: Span::default(),
        modules: Vec::new(),
    };
    let definition = parser.definition(Some(&mut spans))?;
    parser.expect_eof()?;
    Ok((definition, spans))
}

/// Parses a single KORE module (`module Name ... endmodule [...]`).
///
/// # Errors
/// Returns [`KoreError::Syntax`] with an exact source [`Span`] on malformed input or trailing tokens.
pub fn parse_module(input: &str) -> Result<Module, KoreError> {
    let mut parser = Parser::new(input);
    let module = parser.module(None)?;
    parser.expect_eof()?;
    Ok(module)
}

/// Parses a single KORE sentence.
///
/// # Errors
/// Returns [`KoreError::Syntax`] with an exact source [`Span`] on malformed input or trailing tokens.
pub fn parse_sentence(input: &str) -> Result<Sentence, KoreError> {
    let mut parser = Parser::new(input);
    let sentence = parser.sentence()?;
    parser.expect_eof()?;
    Ok(sentence)
}

/// Parses a single KORE pattern expression.
///
/// # Errors
/// Returns [`KoreError::Syntax`] with an exact source [`Span`] on malformed input or trailing tokens.
pub fn parse_pattern(input: &str) -> Result<Pattern, KoreError> {
    let mut parser = Parser::new(input);
    let pattern = parser.pattern()?;
    parser.expect_eof()?;
    Ok(pattern)
}

/// Parses a single KORE sort expression.
///
/// # Errors
/// Returns [`KoreError::Syntax`] with an exact source [`Span`] on malformed input or trailing tokens.
pub fn parse_sort(input: &str) -> Result<Sort, KoreError> {
    let mut parser = Parser::new(input);
    let sort = parser.sort()?;
    parser.expect_eof()?;
    Ok(sort)
}

struct SortFrame {
    name: Identifier,
    args: SmallArgs<Sort>,
}

enum SmallArgs<T> {
    Empty,
    One(T),
    Two(T, T),
    Many(Vec<T>),
}

impl<T> SmallArgs<T> {
    #[inline]
    fn push(&mut self, value: T) {
        let taken = std::mem::replace(self, Self::Empty);
        *self = match taken {
            Self::Empty => Self::One(value),
            Self::One(a) => Self::Two(a, value),
            Self::Two(a, b) => Self::Many(vec![a, b, value]),
            Self::Many(mut v) => {
                v.push(value);
                Self::Many(v)
            }
        };
    }

    #[inline]
    fn len(&self) -> usize {
        match self {
            Self::Empty => 0,
            Self::One(_) => 1,
            Self::Two(_, _) => 2,
            Self::Many(v) => v.len(),
        }
    }

    #[inline]
    fn into_boxed_slice(self) -> Box<[T]> {
        match self {
            Self::Empty => Box::new([]),
            Self::One(a) => Box::new([a]),
            Self::Two(a, b) => Box::new([a, b]),
            Self::Many(v) => v.into_boxed_slice(),
        }
    }

    #[inline]
    fn into_vec(self) -> Vec<T> {
        match self {
            Self::Empty => Vec::new(),
            Self::One(a) => vec![a],
            Self::Two(a, b) => vec![a, b],
            Self::Many(v) => v,
        }
    }
}

struct Parser<'a> {
    lexer: Lexer<'a>,
    sort_stack: Vec<SortFrame>,
    pattern_stack: Vec<PatternFrame>,
    last_attr_span: Span,
}

impl<'a> Parser<'a> {
    const fn new(input: &'a str) -> Self {
        Self {
            lexer: Lexer::new(input),
            sort_stack: Vec::new(),
            pattern_stack: Vec::new(),
            last_attr_span: Span::new(0, 0),
        }
    }

    fn expect_eof(&mut self) -> Result<(), KoreError> {
        if let Some(tok) = self.lexer.peek()? {
            return Err(KoreError::Syntax {
                span: tok.span,
                message: format!("unexpected trailing token {}", tok.kind),
            });
        }
        Ok(())
    }

    #[inline]
    fn at(&mut self, kind: TokenKind) -> Result<bool, KoreError> {
        Ok(self.lexer.peek()?.is_some_and(|tok| tok.kind == kind))
    }

    #[inline]
    fn consume(&mut self, kind: TokenKind) -> Result<Option<Token<'a>>, KoreError> {
        if self.at(kind)? {
            self.lexer.next_token()
        } else {
            Ok(None)
        }
    }

    #[inline]
    fn expect(&mut self, kind: TokenKind) -> Result<Token<'a>, KoreError> {
        match self.lexer.next_token()? {
            Some(tok) if tok.kind == kind => Ok(tok),
            Some(actual) => Err(KoreError::Syntax {
                span: actual.span,
                message: format!("expected {kind}, found {}", actual.kind),
            }),
            None => Err(KoreError::Syntax {
                span: self.lexer.eof_span(),
                message: format!("expected {kind}, found end of input"),
            }),
        }
    }

    #[inline]
    fn expect_symbol_id(&mut self) -> Result<Identifier, KoreError> {
        match self.lexer.next_token()? {
            Some(tok) if matches!(tok.kind, TokenKind::Id | TokenKind::SlashId) => {
                Ok(Identifier::new(tok.text))
            }
            Some(actual) => Err(KoreError::Syntax {
                span: actual.span,
                message: format!("expected symbol identifier, found {}", actual.kind),
            }),
            None => Err(KoreError::Syntax {
                span: self.lexer.eof_span(),
                message: "expected symbol identifier, found end of input".to_owned(),
            }),
        }
    }

    fn delimited<T>(
        &mut self,
        open: TokenKind,
        close: TokenKind,
        mut item: impl FnMut(&mut Self) -> Result<T, KoreError>,
    ) -> Result<Vec<T>, KoreError> {
        self.expect(open)?;
        let mut items = Vec::new();
        if self.consume(close)?.is_some() {
            return Ok(items);
        }
        loop {
            items.push(item(self)?);
            if self.consume(TokenKind::Comma)?.is_none() {
                self.expect(close)?;
                return Ok(items);
            }
        }
    }

    fn delimited_boxed<T>(
        &mut self,
        open: TokenKind,
        close: TokenKind,
        mut item: impl FnMut(&mut Self) -> Result<T, KoreError>,
    ) -> Result<Box<[T]>, KoreError> {
        self.expect(open)?;
        if self.consume(close)?.is_some() {
            return Ok(Box::new([]));
        }
        let mut items = SmallArgs::Empty;
        loop {
            items.push(item(self)?);
            if self.consume(TokenKind::Comma)?.is_none() {
                self.expect(close)?;
                return Ok(items.into_boxed_slice());
            }
        }
    }

    fn definition(
        &mut self,
        mut spans: Option<&mut DefinitionAttributeSpans>,
    ) -> Result<Definition, KoreError> {
        let attributes = self.attributes()?;
        if let Some(record) = spans.as_deref_mut() {
            record.definition = self.last_attr_span;
        }
        let mut modules = Vec::new();
        loop {
            let mut mod_spans = spans.as_ref().map(|_| ModuleAttributeSpans {
                module: Span::default(),
                sentences: Vec::new(),
            });
            let module = self.module(mod_spans.as_mut())?;
            modules.push(module);
            if let (Some(record), Some(ms)) = (spans.as_deref_mut(), mod_spans) {
                record.modules.push(ms);
            }
            if self.lexer.peek()?.is_none() {
                break;
            }
        }
        Ok(Definition {
            attributes,
            modules,
        })
    }

    fn module(
        &mut self,
        mut spans: Option<&mut ModuleAttributeSpans>,
    ) -> Result<Module, KoreError> {
        self.expect(TokenKind::Module)?;
        let name = Identifier::new(self.expect(TokenKind::Id)?.text);
        let mut sentences = Vec::new();
        while !self.at(TokenKind::EndModule)? {
            if self.lexer.peek()?.is_none() {
                return Err(KoreError::Syntax {
                    span: self.lexer.eof_span(),
                    message: format!("expected {}, found end of input", TokenKind::EndModule),
                });
            }
            sentences.push(self.sentence()?);
            if let Some(record) = spans.as_deref_mut() {
                record.sentences.push(self.last_attr_span);
            }
        }
        self.expect(TokenKind::EndModule)?;
        let attributes = self.attributes()?;
        if let Some(record) = spans {
            record.module = self.last_attr_span;
        }
        Ok(Module {
            name,
            sentences,
            attributes,
        })
    }

    fn sentence(&mut self) -> Result<Sentence, KoreError> {
        let Some(tok) = self.lexer.peek()? else {
            return Err(KoreError::Syntax {
                span: self.lexer.eof_span(),
                message: "expected sentence, found end of input".to_owned(),
            });
        };
        match tok.kind {
            TokenKind::Import => self.import_sentence(),
            TokenKind::Sort => self.sort_decl(false),
            TokenKind::HookedSort => self.sort_decl(true),
            TokenKind::Symbol => self.symbol_decl(false),
            TokenKind::HookedSymbol => self.symbol_decl(true),
            TokenKind::Alias => self.alias_decl(),
            TokenKind::Axiom => self.axiom_or_claim(false),
            TokenKind::Claim => self.axiom_or_claim(true),
            actual => Err(KoreError::Syntax {
                span: tok.span,
                message: format!("expected sentence, found {actual}"),
            }),
        }
    }

    fn attributes(&mut self) -> Result<Attributes, KoreError> {
        let open = self.expect(TokenKind::LBracket)?;
        let mut patterns = Vec::new();
        let close = if let Some(tok) = self.consume(TokenKind::RBracket)? {
            tok
        } else {
            loop {
                patterns.push(self.pattern()?);
                if self.consume(TokenKind::Comma)?.is_none() {
                    break self.expect(TokenKind::RBracket)?;
                }
            }
        };
        self.last_attr_span = Span::new(open.span.start, close.span.end);
        Ok(Attributes(patterns))
    }

    fn import_sentence(&mut self) -> Result<Sentence, KoreError> {
        self.expect(TokenKind::Import)?;
        let module = Identifier::new(self.expect(TokenKind::Id)?.text);
        let attributes = self.attributes()?;
        Ok(Sentence::Import { module, attributes })
    }

    fn sort_decl(&mut self, hooked: bool) -> Result<Sentence, KoreError> {
        self.expect(if hooked {
            TokenKind::HookedSort
        } else {
            TokenKind::Sort
        })?;
        let name = Identifier::new(self.expect(TokenKind::Id)?.text);
        let sort_vars = self.sort_vars()?;
        let attributes = self.attributes()?;
        Ok(if hooked {
            Sentence::HookedSortDecl {
                name,
                sort_vars,
                attributes,
            }
        } else {
            Sentence::SortDecl {
                name,
                sort_vars,
                attributes,
            }
        })
    }

    fn symbol_decl(&mut self, hooked: bool) -> Result<Sentence, KoreError> {
        self.expect(if hooked {
            TokenKind::HookedSymbol
        } else {
            TokenKind::Symbol
        })?;
        let symbol = self.expect_symbol_id()?;
        let sort_vars = self.sort_vars()?;
        let arg_sorts = self.delimited_boxed(TokenKind::LParen, TokenKind::RParen, Self::sort)?;
        self.expect(TokenKind::Colon)?;
        let result_sort = self.sort()?;
        let attributes = self.attributes()?;
        Ok(if hooked {
            Sentence::HookedSymbolDecl {
                symbol,
                sort_vars,
                arg_sorts,
                result_sort,
                attributes,
            }
        } else {
            Sentence::SymbolDecl {
                symbol,
                sort_vars,
                arg_sorts,
                result_sort,
                attributes,
            }
        })
    }

    fn alias_decl(&mut self) -> Result<Sentence, KoreError> {
        self.expect(TokenKind::Alias)?;
        let alias = self.expect_symbol_id()?;
        let sort_vars = self.sort_vars()?;
        let arg_sorts = self.delimited_boxed(TokenKind::LParen, TokenKind::RParen, Self::sort)?;
        self.expect(TokenKind::Colon)?;
        let result_sort = self.sort()?;
        self.expect(TokenKind::Where)?;
        let left_symbol = self.expect_symbol_id()?;
        let left_sort_args =
            self.delimited_boxed(TokenKind::LBrace, TokenKind::RBrace, Self::sort)?;
        let left_args =
            self.delimited_boxed(TokenKind::LParen, TokenKind::RParen, Self::pattern)?;
        let left = Box::new(Pattern::Application {
            symbol: left_symbol,
            sort_args: left_sort_args,
            args: left_args,
        });
        self.expect(TokenKind::Walrus)?;
        let right = Box::new(self.pattern()?);
        let attributes = self.attributes()?;
        Ok(Sentence::AliasDecl {
            alias,
            sort_vars,
            arg_sorts,
            result_sort,
            left,
            right,
            attributes,
        })
    }

    fn axiom_or_claim(&mut self, is_claim: bool) -> Result<Sentence, KoreError> {
        self.expect(if is_claim {
            TokenKind::Claim
        } else {
            TokenKind::Axiom
        })?;
        let sort_vars = self.sort_vars()?;
        let pattern = Box::new(self.pattern()?);
        let attributes = self.attributes()?;
        Ok(if is_claim {
            Sentence::Claim {
                sort_vars,
                pattern,
                attributes,
            }
        } else {
            Sentence::Axiom {
                sort_vars,
                pattern,
                attributes,
            }
        })
    }

    fn sort_vars(&mut self) -> Result<Box<[Identifier]>, KoreError> {
        self.delimited_boxed(TokenKind::LBrace, TokenKind::RBrace, |p| {
            Ok(Identifier::new(p.expect(TokenKind::Id)?.text))
        })
    }

    fn sort(&mut self) -> Result<Sort, KoreError> {
        let base_depth = self.sort_stack.len();
        let mut current: Option<Sort> = None;
        loop {
            let sort = if let Some(ready) = current.take() {
                ready
            } else {
                let name = Identifier::new(self.expect(TokenKind::Id)?.text);
                if self.consume(TokenKind::LBrace)?.is_none() {
                    Sort::Variable(name)
                } else if self.consume(TokenKind::RBrace)?.is_some() {
                    Sort::Actual {
                        name,
                        args: Box::new([]),
                    }
                } else {
                    self.sort_stack.push(SortFrame {
                        name,
                        args: SmallArgs::Empty,
                    });
                    continue;
                }
            };

            if self.sort_stack.len() == base_depth {
                return Ok(sort);
            }
            if let Some(frame) = self.sort_stack.last_mut() {
                frame.args.push(sort);
            }
            if self.consume(TokenKind::Comma)?.is_some() {
                continue;
            }
            self.expect(TokenKind::RBrace)?;
            if let Some(done) = self.sort_stack.pop() {
                current = Some(Sort::Actual {
                    name: done.name,
                    args: done.args.into_boxed_slice(),
                });
            }
        }
    }

    fn one_sort(&mut self) -> Result<Sort, KoreError> {
        self.expect(TokenKind::LBrace)?;
        let sort = self.sort()?;
        self.expect(TokenKind::RBrace)?;
        Ok(sort)
    }

    fn two_sorts(&mut self) -> Result<(Sort, Sort), KoreError> {
        self.expect(TokenKind::LBrace)?;
        let first = self.sort()?;
        self.expect(TokenKind::Comma)?;
        let second = self.sort()?;
        self.expect(TokenKind::RBrace)?;
        Ok((first, second))
    }

    fn variable(&mut self, kind: VariableKind) -> Result<Variable, KoreError> {
        let expected = match kind {
            VariableKind::Element => TokenKind::Id,
            VariableKind::Set => TokenKind::SetVarId,
        };
        let name = Identifier::new(self.expect(expected)?.text);
        self.expect(TokenKind::Colon)?;
        let sort = self.sort()?;
        Ok(Variable { kind, name, sort })
    }

    fn pattern(&mut self) -> Result<Pattern, KoreError> {
        let base_depth = self.pattern_stack.len();
        let mut current: Option<Pattern> = None;
        loop {
            let pat = if let Some(ready) = current.take() {
                ready
            } else {
                match self.start_pattern()? {
                    Started::Complete(pat) => pat,
                    Started::Pushed => continue,
                }
            };

            if self.pattern_stack.len() == base_depth {
                return Ok(pat);
            }
            let finished = {
                let frame = self.pattern_stack.last_mut().expect("stack above base_depth");
                frame.args.push(pat);
                match frame.arity {
                    Arity::Variadic => self.consume(TokenKind::Comma)?.is_none(),
                    Arity::Exact(n) if frame.args.len() < n => {
                        self.expect(TokenKind::Comma)?;
                        false
                    }
                    Arity::Exact(_) => true,
                }
            };
            if !finished {
                continue;
            }

            let close_tok = self.expect(TokenKind::RParen)?;
            let Some(done) = self.pattern_stack.pop() else {
                continue;
            };
            if done.outer_rparen {
                self.expect(TokenKind::RParen)?;
            }
            current = Some(done.head.finish(done.args, close_tok.span)?);
        }
    }

    fn start_pattern(&mut self) -> Result<Started, KoreError> {
        let Some(tok) = self.lexer.peek()? else {
            return Err(KoreError::Syntax {
                span: self.lexer.eof_span(),
                message: "expected pattern, found end of input".to_owned(),
            });
        };
        match tok.kind {
            TokenKind::String => {
                let _ = self.lexer.next_token()?;
                let decoded = unquote_strict(tok.text, tok.span.start)?;
                Ok(Started::Complete(Pattern::StringLiteral(decoded)))
            }
            TokenKind::Id if self.colon_follows()? => {
                let _ = self.lexer.next_token()?;
                self.expect(TokenKind::Colon)?;
                let sort = self.sort()?;
                Ok(Started::Complete(Pattern::ElementVariable {
                    name: Identifier::new(tok.text),
                    sort,
                }))
            }
            TokenKind::Id | TokenKind::SlashId => {
                let _ = self.lexer.next_token()?;
                let symbol = Identifier::new(tok.text);
                let sort_args =
                    self.delimited_boxed(TokenKind::LBrace, TokenKind::RBrace, Self::sort)?;
                self.start_variadic(PatternHead::Application(symbol, sort_args), false)
            }
            TokenKind::SetVarId => {
                let _ = self.lexer.next_token()?;
                self.expect(TokenKind::Colon)?;
                let sort = self.sort()?;
                Ok(Started::Complete(Pattern::SetVariable {
                    name: Identifier::new(tok.text),
                    sort,
                }))
            }
            _ => self.start_ml_pattern(tok),
        }
    }

    #[inline]
    fn colon_follows(&mut self) -> Result<bool, KoreError> {
        Ok(self
            .lexer
            .peek_second()?
            .is_some_and(|tok| tok.kind == TokenKind::Colon))
    }

    fn start_ml_pattern(&mut self, tok: Token<'a>) -> Result<Started, KoreError> {
        match tok.kind {
            TokenKind::MlTop | TokenKind::MlBottom => {
                self.expect(tok.kind)?;
                let sort = self.one_sort()?;
                self.expect(TokenKind::LParen)?;
                self.expect(TokenKind::RParen)?;
                Ok(Started::Complete(if tok.kind == TokenKind::MlTop {
                    Pattern::Top { sort }
                } else {
                    Pattern::Bottom { sort }
                }))
            }
            TokenKind::MlAnd | TokenKind::MlOr => {
                self.expect(tok.kind)?;
                let sort = self.one_sort()?;
                let head = if tok.kind == TokenKind::MlAnd {
                    PatternHead::And(sort)
                } else {
                    PatternHead::Or(sort)
                };
                self.start_variadic(head, false)
            }
            TokenKind::MlNot | TokenKind::MlNext => {
                self.expect(tok.kind)?;
                let sort = self.one_sort()?;
                self.start_fixed(PatternHead::Unary(tok.kind, sort), 1)
            }
            TokenKind::MlImplies | TokenKind::MlIff | TokenKind::MlRewrites => {
                self.expect(tok.kind)?;
                let sort = self.one_sort()?;
                self.start_fixed(PatternHead::Binary(tok.kind, sort), 2)
            }
            TokenKind::MlExists | TokenKind::MlForall => self.start_quantifier(tok.kind),
            TokenKind::MlMu | TokenKind::MlNu => self.start_fixpoint(tok.kind),
            TokenKind::MlCeil | TokenKind::MlFloor => {
                self.expect(tok.kind)?;
                let (operand_sort, result_sort) = self.two_sorts()?;
                self.start_fixed(
                    PatternHead::UnaryPredicate(tok.kind, operand_sort, result_sort),
                    1,
                )
            }
            TokenKind::MlEquals | TokenKind::MlIn => {
                self.expect(tok.kind)?;
                let (operand_sort, result_sort) = self.two_sorts()?;
                self.start_fixed(
                    PatternHead::BinaryPredicate(tok.kind, operand_sort, result_sort),
                    2,
                )
            }
            TokenKind::MlDv => self.domain_value().map(Started::Complete),
            TokenKind::MlLeftAssoc => self.start_associative(true),
            TokenKind::MlRightAssoc => self.start_associative(false),
            actual => Err(KoreError::Syntax {
                span: tok.span,
                message: format!("expected pattern, found {actual}"),
            }),
        }
    }

    fn start_quantifier(&mut self, kind: TokenKind) -> Result<Started, KoreError> {
        self.expect(kind)?;
        let sort = self.one_sort()?;
        self.expect(TokenKind::LParen)?;
        let var = self.variable(VariableKind::Element)?;
        self.expect(TokenKind::Comma)?;
        self.pattern_stack.push(PatternFrame::exact(
            PatternHead::Quantifier(kind, sort, var),
            1,
        ));
        Ok(Started::Pushed)
    }

    fn start_fixpoint(&mut self, kind: TokenKind) -> Result<Started, KoreError> {
        self.expect(kind)?;
        self.expect(TokenKind::LBrace)?;
        self.expect(TokenKind::RBrace)?;
        self.expect(TokenKind::LParen)?;
        let var = self.variable(VariableKind::Set)?;
        self.expect(TokenKind::Comma)?;
        self.pattern_stack
            .push(PatternFrame::exact(PatternHead::Fixpoint(kind, var), 1));
        Ok(Started::Pushed)
    }

    fn domain_value(&mut self) -> Result<Pattern, KoreError> {
        self.expect(TokenKind::MlDv)?;
        let sort = self.one_sort()?;
        self.expect(TokenKind::LParen)?;
        let lit_tok = self.expect(TokenKind::String)?;
        let value = unquote_strict(lit_tok.text, lit_tok.span.start)?;
        self.expect(TokenKind::RParen)?;
        Ok(Pattern::DomainValue { sort, value })
    }

    fn start_associative(&mut self, is_left: bool) -> Result<Started, KoreError> {
        self.expect(if is_left {
            TokenKind::MlLeftAssoc
        } else {
            TokenKind::MlRightAssoc
        })?;
        self.expect(TokenKind::LBrace)?;
        self.expect(TokenKind::RBrace)?;
        self.expect(TokenKind::LParen)?;
        if let Some(or_tok) = self.consume(TokenKind::MlOr)? {
            let mut sorts = self.delimited(TokenKind::LBrace, TokenKind::RBrace, Self::sort)?;
            if sorts.len() != 1 {
                return Err(KoreError::Syntax {
                    span: or_tok.span,
                    message: "\\or under associative sugar requires exactly one sort argument"
                        .to_owned(),
                });
            }
            if let Some(sort) = sorts.pop() {
                return self.start_variadic(PatternHead::AssocOr(is_left, sort), true);
            }
        }
        let symbol = self.expect_symbol_id()?;
        let sort_args =
            self.delimited_boxed(TokenKind::LBrace, TokenKind::RBrace, Self::sort)?;
        let head = if is_left {
            PatternHead::LeftAssoc(symbol, sort_args)
        } else {
            PatternHead::RightAssoc(symbol, sort_args)
        };
        self.start_variadic(head, true)
    }

    fn start_fixed(&mut self, head: PatternHead, arity: usize) -> Result<Started, KoreError> {
        self.expect(TokenKind::LParen)?;
        self.pattern_stack.push(PatternFrame::exact(head, arity));
        Ok(Started::Pushed)
    }

    fn start_variadic(
        &mut self,
        head: PatternHead,
        outer_rparen: bool,
    ) -> Result<Started, KoreError> {
        self.expect(TokenKind::LParen)?;
        if let Some(close_tok) = self.consume(TokenKind::RParen)? {
            if outer_rparen {
                self.expect(TokenKind::RParen)?;
            }
            return head
                .finish(SmallArgs::Empty, close_tok.span)
                .map(Started::Complete);
        }
        self.pattern_stack.push(PatternFrame {
            head,
            args: SmallArgs::Empty,
            arity: Arity::Variadic,
            outer_rparen,
        });
        Ok(Started::Pushed)
    }
}

enum Started {
    Complete(Pattern),
    Pushed,
}

enum Arity {
    Variadic,
    Exact(usize),
}

struct PatternFrame {
    head: PatternHead,
    args: SmallArgs<Pattern>,
    arity: Arity,
    outer_rparen: bool,
}

impl PatternFrame {
    const fn exact(head: PatternHead, arity: usize) -> Self {
        Self {
            head,
            args: SmallArgs::Empty,
            arity: Arity::Exact(arity),
            outer_rparen: false,
        }
    }
}

enum PatternHead {
    Application(Identifier, Box<[Sort]>),
    And(Sort),
    Or(Sort),
    Unary(TokenKind, Sort),
    Binary(TokenKind, Sort),
    Quantifier(TokenKind, Sort, Variable),
    Fixpoint(TokenKind, Variable),
    UnaryPredicate(TokenKind, Sort, Sort),
    BinaryPredicate(TokenKind, Sort, Sort),
    LeftAssoc(Identifier, Box<[Sort]>),
    RightAssoc(Identifier, Box<[Sort]>),
    AssocOr(bool, Sort),
}

impl PatternHead {
    fn finish(self, args: SmallArgs<Pattern>, span: Span) -> Result<Pattern, KoreError> {
        match self {
            Self::Application(symbol, sort_args) => Ok(Pattern::Application {
                symbol,
                sort_args,
                args: args.into_boxed_slice(),
            }),
            Self::And(sort) => Ok(Pattern::And {
                sort,
                args: args.into_boxed_slice(),
            }),
            Self::Or(sort) => Ok(Pattern::Or {
                sort,
                args: args.into_boxed_slice(),
            }),
            Self::LeftAssoc(symbol, sort_args) => Ok(Pattern::LeftAssoc {
                symbol,
                sort_args,
                args: args.into_boxed_slice(),
            }),
            Self::RightAssoc(symbol, sort_args) => Ok(Pattern::RightAssoc {
                symbol,
                sort_args,
                args: args.into_boxed_slice(),
            }),
            Self::AssocOr(is_left, sort) => fold_assoc_or(is_left, &sort, args.into_vec(), span),
            other => other.finish_fixed(args, span),
        }
    }

    fn finish_fixed(self, args: SmallArgs<Pattern>, span: Span) -> Result<Pattern, KoreError> {
        Ok(match self {
            Self::Unary(TokenKind::MlNot, sort) => Pattern::Not {
                sort,
                arg: take_one_arg(args, span)?,
            },
            Self::Unary(TokenKind::MlNext, sort) => Pattern::Next {
                sort,
                arg: take_one_arg(args, span)?,
            },
            Self::Binary(TokenKind::MlImplies, sort) => {
                let (left, right) = take_two_args(args, span)?;
                Pattern::Implies { sort, left, right }
            }
            Self::Binary(TokenKind::MlIff, sort) => {
                let (left, right) = take_two_args(args, span)?;
                Pattern::Iff { sort, left, right }
            }
            Self::Binary(TokenKind::MlRewrites, sort) => {
                let (left, right) = take_two_args(args, span)?;
                Pattern::Rewrites { sort, left, right }
            }
            Self::Quantifier(TokenKind::MlExists, sort, var) => Pattern::Exists {
                sort,
                variable: Box::new(var),
                body: take_one_arg(args, span)?,
            },
            Self::Quantifier(TokenKind::MlForall, sort, var) => Pattern::Forall {
                sort,
                variable: Box::new(var),
                body: take_one_arg(args, span)?,
            },
            Self::Fixpoint(TokenKind::MlMu, var) => Pattern::Mu {
                variable: Box::new(var),
                body: take_one_arg(args, span)?,
            },
            Self::Fixpoint(TokenKind::MlNu, var) => Pattern::Nu {
                variable: Box::new(var),
                body: take_one_arg(args, span)?,
            },
            Self::UnaryPredicate(TokenKind::MlCeil, operand_sort, result_sort) => Pattern::Ceil {
                operand_sort: Box::new(operand_sort),
                result_sort,
                arg: take_one_arg(args, span)?,
            },
            Self::UnaryPredicate(TokenKind::MlFloor, operand_sort, result_sort) => Pattern::Floor {
                operand_sort: Box::new(operand_sort),
                result_sort,
                arg: take_one_arg(args, span)?,
            },
            Self::BinaryPredicate(TokenKind::MlEquals, operand_sort, result_sort) => {
                let (left, right) = take_two_args(args, span)?;
                Pattern::Equals {
                    operand_sort: Box::new(operand_sort),
                    result_sort,
                    left,
                    right,
                }
            }
            Self::BinaryPredicate(TokenKind::MlIn, operand_sort, result_sort) => {
                let (left, right) = take_two_args(args, span)?;
                Pattern::In {
                    operand_sort: Box::new(operand_sort),
                    result_sort,
                    left,
                    right,
                }
            }
            _ => {
                return Err(KoreError::Syntax {
                    span,
                    message: "internal parser head mismatch".to_owned(),
                });
            }
        })
    }
}

fn take_one_arg(args: SmallArgs<Pattern>, span: Span) -> Result<Box<Pattern>, KoreError> {
    match args {
        SmallArgs::One(a) | SmallArgs::Two(a, _) => Ok(Box::new(a)),
        SmallArgs::Many(mut v) if !v.is_empty() => Ok(Box::new(v.remove(0))),
        _ => Err(KoreError::Syntax {
            span,
            message: "missing operand in pattern".to_owned(),
        }),
    }
}

fn take_two_args(
    args: SmallArgs<Pattern>,
    span: Span,
) -> Result<(Box<Pattern>, Box<Pattern>), KoreError> {
    match args {
        SmallArgs::Two(a, b) => Ok((Box::new(a), Box::new(b))),
        SmallArgs::Many(v) => {
            let mut iter = v.into_iter();
            let a = iter.next().ok_or_else(|| KoreError::Syntax {
                span,
                message: "missing operand in pattern".to_owned(),
            })?;
            let b = iter.next().ok_or_else(|| KoreError::Syntax {
                span,
                message: "missing operand in pattern".to_owned(),
            })?;
            Ok((Box::new(a), Box::new(b)))
        }
        _ => Err(KoreError::Syntax {
            span,
            message: "missing operand in pattern".to_owned(),
        }),
    }
}

fn fold_assoc_or(
    is_left: bool,
    sort: &Sort,
    args: Vec<Pattern>,
    span: Span,
) -> Result<Pattern, KoreError> {
    let make_or = |left: Pattern, right: Pattern| Pattern::Or {
        sort: sort.clone(),
        args: Box::new([left, right]),
    };
    if is_left {
        let mut iter = args.into_iter();
        let Some(first) = iter.next() else {
            return Err(KoreError::Syntax {
                span,
                message: "associative \\or requires at least one operand".to_owned(),
            });
        };
        Ok(iter.fold(first, make_or))
    } else {
        let mut iter = args.into_iter().rev();
        let Some(last) = iter.next() else {
            return Err(KoreError::Syntax {
                span,
                message: "associative \\or requires at least one operand".to_owned(),
            });
        };
        Ok(iter.fold(last, |right, left| make_or(left, right)))
    }
}
