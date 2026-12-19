#![forbid(unsafe_code)]
//! `kayo-lang` token-boundary spacing tables, delimiter steering analysis, and block classifiers.

use super::metrics::{FastCoverage, FmtTokenPair};
use super::trivia_emit::{first_token_of_element, last_token_of_element};
use crate::lang::parser::cst::KayoSyntaxKind;
use crate::lang::syntax_tree::{GreenElement, GreenNode, GreenToken};
use crate::lang::trivia::TriviaKind;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum SpaceCtx {
    Normal,
    Bits,
    GrammarRule { after_token_kw: bool },
    Angle,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum PrevTok {
    None,
    Token {
        kind: KayoSyntaxKind,
        word_class: PrevWordClass,
        was_unary_op: bool,
        closed_lambda_pipe: bool,
        opened_lambda_pipe: bool,
        had_trailing_trivia: bool,
    },
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum PrevWordClass {
    Normal,
    NoParenSpaceKw, // `assert`, `discard`
    BlockKw,        // `if`, `else`, `match`, `where`, `handle`, `with`, `requires`, `let`, `emit`, `in`, `forall`, `exists`
    Ident,
    UpperIdent,
    AngleClose,     // `>` closing a generic `AngleGroup` (`foo<T>(x)`, NOT comparison `b > (-1)`)
}

/// Special token-boundary transition flags grouped into a single enum so `record_token_pair`
/// never takes excessive boolean parameters.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum TokenEdge {
    Plain,
    AdjacentGt,
    QuantifierDot,
    LambdaOpen,
    LambdaClose,
}

/// Complete description of an adjacent token boundary for coverage tallying.
#[derive(Clone, Copy)]
pub(crate) struct TokenTransition {
    pub(crate) prev: PrevTok,
    pub(crate) next: KayoSyntaxKind,
    pub(crate) ctx: SpaceCtx,
    pub(crate) edge: TokenEdge,
}

pub(crate) fn classify_word(kind: KayoSyntaxKind, text: &str) -> PrevWordClass {
    match kind {
        KayoSyntaxKind::TokKeyword => match text {
            "assert" | "discard" => PrevWordClass::NoParenSpaceKw,
            "if" | "else" | "match" | "where" | "handle" | "with" | "requires" | "let"
            | "emit" | "in" | "forall" | "exists" => PrevWordClass::BlockKw,
            _ => PrevWordClass::Normal,
        },
        KayoSyntaxKind::TokIdent => {
            if text.chars().next().is_some_and(char::is_uppercase) {
                PrevWordClass::UpperIdent
            } else {
                PrevWordClass::Ident
            }
        }
        _ => PrevWordClass::Normal,
    }
}

pub(crate) const fn prev_opens_lambda(prev: PrevTok) -> bool {
    match prev {
        PrevTok::None => true,
        PrevTok::Token { kind, .. } => matches!(
            kind,
            KayoSyntaxKind::TokLParen
                | KayoSyntaxKind::TokComma
                | KayoSyntaxKind::TokEq
                | KayoSyntaxKind::TokFatArrow
                | KayoSyntaxKind::TokLBrace
                | KayoSyntaxKind::TokLBracket
                | KayoSyntaxKind::TokPipeGt
        ),
    }
}

pub(crate) const fn prev_makes_minus_unary(prev: PrevTok) -> bool {
    match prev {
        PrevTok::None => true,
        PrevTok::Token {
            kind, word_class, ..
        } => {
            if matches!(word_class, PrevWordClass::BlockKw) {
                return true;
            }
            matches!(
                kind,
                KayoSyntaxKind::TokLParen
                    | KayoSyntaxKind::TokLBracket
                    | KayoSyntaxKind::TokLBrace
                    | KayoSyntaxKind::TokComma
                    | KayoSyntaxKind::TokSemi
                    | KayoSyntaxKind::TokColon
                    | KayoSyntaxKind::TokEq
                    | KayoSyntaxKind::TokFatArrow
                    | KayoSyntaxKind::TokThinArrow
                    | KayoSyntaxKind::TokBiArrow
                    | KayoSyntaxKind::TokImplies
                    | KayoSyntaxKind::TokPipeGt
                    | KayoSyntaxKind::TokPlus
                    | KayoSyntaxKind::TokMinus
                    | KayoSyntaxKind::TokStar
                    | KayoSyntaxKind::TokSlash
                    | KayoSyntaxKind::TokPercent
                    | KayoSyntaxKind::TokEqEq
                    | KayoSyntaxKind::TokNotEq
                    | KayoSyntaxKind::TokLt
                    | KayoSyntaxKind::TokLe
                    | KayoSyntaxKind::TokGt
                    | KayoSyntaxKind::TokGe
                    | KayoSyntaxKind::TokAndAnd
                    | KayoSyntaxKind::TokOrOr
                    | KayoSyntaxKind::TokAmp
                    | KayoSyntaxKind::TokPipe
                    | KayoSyntaxKind::TokCaret
                    | KayoSyntaxKind::TokShl
                    | KayoSyntaxKind::TokPlusPlus
                    | KayoSyntaxKind::TokBang
            )
        }
    }
}

pub(crate) fn needs_space(
    prev: PrevTok,
    next: KayoSyntaxKind,
    ctx: SpaceCtx,
    next_closes_lambda_pipe: bool,
) -> bool {
    let PrevTok::Token {
        kind: pk,
        word_class: pclass,
        was_unary_op,
        closed_lambda_pipe,
        opened_lambda_pipe,
        ..
    } = prev
    else {
        return false;
    };

    if opened_lambda_pipe || next_closes_lambda_pipe {
        return false;
    }
    if closed_lambda_pipe {
        return !matches!(
            next,
            KayoSyntaxKind::TokComma
                | KayoSyntaxKind::TokRParen
                | KayoSyntaxKind::TokRBracket
                | KayoSyntaxKind::TokSemi
        );
    }
    if was_unary_op {
        return false;
    }

    // Punctuation that NEVER takes a leading space:
    if matches!(
        next,
        KayoSyntaxKind::TokComma
            | KayoSyntaxKind::TokSemi
            | KayoSyntaxKind::TokColon
            | KayoSyntaxKind::TokColonColon
            | KayoSyntaxKind::TokDot
            | KayoSyntaxKind::TokRParen
            | KayoSyntaxKind::TokRBracket
            | KayoSyntaxKind::TokQuestion
    ) {
        return false;
    }

    // Punctuation that NEVER takes a trailing space:
    if matches!(
        pk,
        KayoSyntaxKind::TokLParen
            | KayoSyntaxKind::TokLBracket
            | KayoSyntaxKind::TokColonColon
            | KayoSyntaxKind::TokHash
            | KayoSyntaxKind::TokBitsBang
            | KayoSyntaxKind::TokDot
    ) {
        return false;
    }

    if pk == KayoSyntaxKind::TokDotDot {
        return matches!(next, KayoSyntaxKind::TokAt);
    }

    if ctx == SpaceCtx::Angle
        && (pk == KayoSyntaxKind::TokLt
            || next == KayoSyntaxKind::TokGt
            || next == KayoSyntaxKind::TokLt)
    {
        return false;
    }

    if ctx == SpaceCtx::Bits && pk == KayoSyntaxKind::TokColon {
        return false;
    }

    if let SpaceCtx::GrammarRule { after_token_kw } = ctx {
        if !after_token_kw && pk == KayoSyntaxKind::TokColon {
            return false;
        }
        if matches!(
            next,
            KayoSyntaxKind::TokPlus | KayoSyntaxKind::TokStar | KayoSyntaxKind::TokQuestion
        ) && matches!(
            pk,
            KayoSyntaxKind::TokIdent | KayoSyntaxKind::TokRParen | KayoSyntaxKind::TokRBrace
        ) {
            return false;
        }
    }

    if next == KayoSyntaxKind::TokLParen {
        return !matches!(
            (pk, pclass),
            (
                KayoSyntaxKind::TokIdent
                    | KayoSyntaxKind::TokRParen
                    | KayoSyntaxKind::TokRBracket,
                _
            ) | (KayoSyntaxKind::TokGt, PrevWordClass::AngleClose)
                | (KayoSyntaxKind::TokKeyword, PrevWordClass::NoParenSpaceKw)
        );
    }

    if next == KayoSyntaxKind::TokLBracket && pk == KayoSyntaxKind::TokHash {
        return false;
    }

    if pk == KayoSyntaxKind::TokRBrace && next == KayoSyntaxKind::TokRBrace {
        return false;
    }

    true
}

pub(crate) fn record_token_pair(coverage: &mut FastCoverage, tr: TokenTransition) {
    match tr.edge {
        TokenEdge::QuantifierDot => coverage.hit_pair(FmtTokenPair::QuantifierDot),
        TokenEdge::LambdaOpen | TokenEdge::LambdaClose => {
            coverage.hit_pair(FmtTokenPair::LambdaPipe);
        }
        TokenEdge::AdjacentGt => {
            if tr.ctx == SpaceCtx::Angle {
                coverage.hit_pair(FmtTokenPair::NestedGenericClose);
            } else {
                coverage.hit_pair(FmtTokenPair::ShrAdjacentGt);
            }
        }
        TokenEdge::Plain => {}
    }

    let PrevTok::Token {
        kind: pk,
        was_unary_op,
        ..
    } = tr.prev
    else {
        return;
    };

    if was_unary_op {
        coverage.hit_pair(FmtTokenPair::UnaryOp);
    }
    if tr.next == KayoSyntaxKind::TokDot && tr.edge != TokenEdge::QuantifierDot {
        coverage.hit_pair(FmtTokenPair::MemberDot);
    }
    if pk == KayoSyntaxKind::TokColonColon || tr.next == KayoSyntaxKind::TokColonColon {
        coverage.hit_pair(FmtTokenPair::PathSep);
    }
    if tr.next == KayoSyntaxKind::TokQuestion && !matches!(tr.ctx, SpaceCtx::GrammarRule { .. }) {
        coverage.hit_pair(FmtTokenPair::TryQuestion);
    }
    if pk == KayoSyntaxKind::TokDotDot {
        coverage.hit_pair(FmtTokenPair::SpreadDotDot);
    }
    if pk == KayoSyntaxKind::TokHash && tr.next == KayoSyntaxKind::TokLBracket {
        coverage.hit_pair(FmtTokenPair::AttrHashBracket);
    }
    if tr.next == KayoSyntaxKind::TokComma {
        coverage.hit_pair(FmtTokenPair::CommaSpacing);
    }
    if tr.next == KayoSyntaxKind::TokSemi {
        coverage.hit_pair(FmtTokenPair::SemiTightBefore);
    }
    if pk == KayoSyntaxKind::TokColon {
        match tr.ctx {
            SpaceCtx::Bits => coverage.hit_pair(FmtTokenPair::BitsColon),
            SpaceCtx::GrammarRule {
                after_token_kw: false,
            } => coverage.hit_pair(FmtTokenPair::GrammarBindColon),
            _ => coverage.hit_pair(FmtTokenPair::TypeColon),
        }
    }
    if tr.ctx == SpaceCtx::Angle {
        if pk == KayoSyntaxKind::TokLt {
            coverage.hit_pair(FmtTokenPair::GenericOpen);
        }
        if tr.next == KayoSyntaxKind::TokGt {
            coverage.hit_pair(FmtTokenPair::GenericClose);
        }
    }
    if matches!(tr.ctx, SpaceCtx::GrammarRule { .. })
        && matches!(
            tr.next,
            KayoSyntaxKind::TokPlus | KayoSyntaxKind::TokStar | KayoSyntaxKind::TokQuestion
        )
    {
        coverage.hit_pair(FmtTokenPair::PostfixRepeat);
    }
    if tr.next == KayoSyntaxKind::TokLParen {
        if matches!(
            pk,
            KayoSyntaxKind::TokIdent
                | KayoSyntaxKind::TokRParen
                | KayoSyntaxKind::TokRBracket
                | KayoSyntaxKind::TokGt
        ) {
            coverage.hit_pair(FmtTokenPair::IdentLParen);
        } else {
            coverage.hit_pair(FmtTokenPair::SpacedLParen);
        }
    }
    if matches!(
        tr.next,
        KayoSyntaxKind::TokPlus
            | KayoSyntaxKind::TokStar
            | KayoSyntaxKind::TokSlash
            | KayoSyntaxKind::TokEqEq
            | KayoSyntaxKind::TokNotEq
            | KayoSyntaxKind::TokAndAnd
            | KayoSyntaxKind::TokOrOr
    ) {
        coverage.hit_pair(FmtTokenPair::BinaryOp);
    }
}

/// Comma presence inside a delimited container.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub(crate) enum CommaState {
    #[default]
    None,
    Internal,
    Trailing,
}

/// Steering signals for a delimited container (`BraceLit`, `ParenGroup`, `BracketGroup`, `ImportList`).
#[derive(Clone, Copy, Default)]
pub(crate) struct DelimSignals {
    pub(crate) commas: CommaState,
    pub(crate) has_newline: bool,
    pub(crate) has_line_comment: bool,
}

impl DelimSignals {
    pub(crate) const fn has_trailing_comma(self) -> bool {
        matches!(self.commas, CommaState::Trailing)
    }

    pub(crate) const fn has_any_comma(self) -> bool {
        !matches!(self.commas, CommaState::None)
    }
}

pub(crate) fn analyze_delim_group(node: &GreenNode) -> DelimSignals {
    let len = node.children.len();
    if len <= 2 {
        return DelimSignals::default();
    }
    let inner = &node.children[1..len - 1];
    let has_any_comma = inner.iter().any(|el| match el {
        GreenElement::Token(t) => {
            KayoSyntaxKind::from_syntax_kind(t.kind) == Some(KayoSyntaxKind::TokComma)
        }
        GreenElement::Node(_) => false,
    });
    let has_trailing_comma = inner.last().is_some_and(|el| match el {
        GreenElement::Token(t) => {
            KayoSyntaxKind::from_syntax_kind(t.kind) == Some(KayoSyntaxKind::TokComma)
        }
        GreenElement::Node(_) => false,
    });

    let mut has_newline = false;
    let mut has_line_comment = false;

    if let Some(GreenElement::Token(open)) = node.children.first() {
        if open.has_trailing_newline() {
            has_newline = true;
        }
        if open
            .trailing
            .iter()
            .any(|t| t.kind == TriviaKind::LineComment)
        {
            has_line_comment = true;
        }
    }
    // Only inspect open/close delimiters and separator `,` tokens (plus any direct `//` line
    // comments) so a multi-line lambda body `|x|\n match ...` inside `List::fold(a, b, |x|\n ...)`
    // does not falsely explode `List::fold(...)` onto multiple lines.
    for el in inner {
        if let GreenElement::Token(t) = el {
            let is_sep = matches!(
                KayoSyntaxKind::from_syntax_kind(t.kind),
                Some(KayoSyntaxKind::TokComma | KayoSyntaxKind::TokSemi)
            );
            if is_sep && (t.has_leading_newline() || t.has_trailing_newline()) {
                has_newline = true;
            }
            if t.has_line_comment() {
                has_line_comment = true;
            }
        }
    }
    if let Some(GreenElement::Token(close)) = node.children.last() {
        if close.has_leading_newline() {
            has_newline = true;
        }
        if close
            .leading
            .iter()
            .any(|t| t.kind == TriviaKind::LineComment)
        {
            has_line_comment = true;
        }
    }

    let commas = if has_trailing_comma {
        CommaState::Trailing
    } else if has_any_comma {
        CommaState::Internal
    } else {
        CommaState::None
    };

    DelimSignals {
        commas,
        has_newline,
        has_line_comment,
    }
}

pub(crate) fn token_preceded_by_newline(siblings: &[GreenElement], idx: usize) -> bool {
    if let Some(GreenElement::Token(t)) = siblings.get(idx)
        && t.has_leading_newline()
    {
        return true;
    }
    idx.checked_sub(1)
        .and_then(|pi| siblings.get(pi))
        .and_then(last_token_of_element)
        .is_some_and(GreenToken::has_trailing_newline)
}

pub(crate) fn next_continues_after_block(next_el: Option<&GreenElement>) -> bool {
    let Some(el) = next_el else {
        return false;
    };
    let Some(tok) = first_token_of_element(el) else {
        return false;
    };
    let k = KayoSyntaxKind::from_syntax_kind(tok.kind);
    matches!(
        k,
        Some(
            KayoSyntaxKind::TokComma
                | KayoSyntaxKind::TokSemi
                | KayoSyntaxKind::TokDot
                | KayoSyntaxKind::TokQuestion
                | KayoSyntaxKind::TokFatArrow
                | KayoSyntaxKind::TokPipeGt
                | KayoSyntaxKind::TokAndAnd
                | KayoSyntaxKind::TokOrOr
                | KayoSyntaxKind::TokEqEq
                | KayoSyntaxKind::TokNotEq
                | KayoSyntaxKind::TokPlus
                | KayoSyntaxKind::TokMinus
                | KayoSyntaxKind::TokStar
                | KayoSyntaxKind::TokSlash
                | KayoSyntaxKind::TokPlusPlus
                | KayoSyntaxKind::TokRParen
                | KayoSyntaxKind::TokRBracket
        )
    ) || matches!(&*tok.text, "else" | "where" | "handle" | "with" | "is")
}

pub(crate) fn block_is_comma_list(node: &GreenNode) -> bool {
    let len = node.children.len();
    if len <= 2 {
        return false;
    }
    let inner = &node.children[1..len - 1];
    let mut has_comma_or_arm = false;
    for el in inner {
        if let GreenElement::Token(t) = el {
            match KayoSyntaxKind::from_syntax_kind(t.kind) {
                Some(KayoSyntaxKind::TokSemi) => return false,
                Some(KayoSyntaxKind::TokKeyword)
                    if matches!(
                        &*t.text,
                        "let"
                            | "emit"
                            | "discard"
                            | "assert"
                            | "fn"
                            | "law"
                            | "rule"
                            | "tapes"
                            | "states"
                            | "remove"
                            | "override"
                            | "precedence"
                            | "format"
                    ) =>
                {
                    return false;
                }
                Some(KayoSyntaxKind::TokFatArrow | KayoSyntaxKind::TokComma) => {
                    has_comma_or_arm = true;
                }
                _ => {}
            }
        }
    }
    has_comma_or_arm
}

pub(crate) fn contains_error_node(node: &GreenNode) -> bool {
    if KayoSyntaxKind::from_syntax_kind(node.kind) == Some(KayoSyntaxKind::Error) {
        return true;
    }
    node.children.iter().any(|el| match el {
        GreenElement::Node(n) => contains_error_node(n),
        GreenElement::Token(t) => {
            KayoSyntaxKind::from_syntax_kind(t.kind) == Some(KayoSyntaxKind::TokError)
        }
    })
}

pub(crate) fn count_error_nodes(node: &GreenNode) -> usize {
    let self_err = usize::from(
        KayoSyntaxKind::from_syntax_kind(node.kind) == Some(KayoSyntaxKind::Error),
    );
    self_err
        + node
            .children
            .iter()
            .map(|el| match el {
                GreenElement::Node(n) => count_error_nodes(n),
                GreenElement::Token(t) => usize::from(
                    KayoSyntaxKind::from_syntax_kind(t.kind) == Some(KayoSyntaxKind::TokError),
                ),
            })
            .sum::<usize>()
}
