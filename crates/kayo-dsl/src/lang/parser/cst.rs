#![forbid(unsafe_code)]
//! Resilient lossless Green/Red CST builder for `kayo-lang`.
//!
//! Single-lexes `.kayo` source via [`crate::lang::token::lex_lossless`], attaches trivia using the
//! exact Roslyn / Biome ownership rule ([`attach_trivia_roslyn`]), structures every top-level
//! declaration, block, steerable delimited list, generic angle group, grammar rule, and error span
//! into the unified [`GreenNode`] / [`RedNode`] tree, and pairs it with either the full [`Program`]
//! (on valid files) or a resilient [`Program`] containing every healthy declaration (for `kayo lsp`).

use std::collections::BTreeSet;
use std::sync::Arc;

use crate::lang::ast::Program;
use crate::lang::parser::{Parser, parse_tokens_recoverable};
use crate::lang::span::{LangError, Span};
use crate::lang::syntax_tree::{
    GreenNode, GreenToken, RawTokenSpan, RedNode, SyntaxKind, TreeBuilder, attach_trivia_roslyn,
};
use crate::lang::token::{Token, TokenKind, lex_lossless};

/// Syntax node and token kinds for `kayo-lang` in the unified [`SyntaxKind`] space.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u16)]
pub enum KayoSyntaxKind {
    // --- Interior Nodes (0..63) ---
    /// Root file node.
    Root = 0,
    /// Resilient error-recovery node wrapping unparseable / unexpected tokens.
    Error = 1,
    /// `import mod::{a, b};`
    ImportDecl = 2,
    /// `[pub] const X: T = e;`
    ConstDecl = 3,
    /// `[pub] [linear|affine] struct S { ... }`
    StructDecl = 4,
    /// `[pub] enum E { ... }`
    EnumDecl = 5,
    /// `[#[decreases(...)]] [pub] [partial] fn f(...) -> T { ... }`
    FnDecl = 6,
    /// `[pub] tapes T { ... }`
    TapesDecl = 7,
    /// `[pub] effect E { ... }`
    EffectDecl = 8,
    /// `[pub] law name: ...;`
    LawDecl = 9,
    /// `[pub] mapping m: A <-> B { ... }`
    MappingDecl = 10,
    /// `[pub] tokens T { ... }`
    TokensDecl = 11,
    /// `[pub] grammar G: S <-> A { ... }`
    GrammarDecl = 12,
    /// `[pub] machine M ... { ... }`
    MachineDecl = 13,
    /// `[pub] query q(...) -> T { ... }`
    QueryDecl = 14,
    /// `test name ... { ... }`
    TestDecl = 15,
    /// `#[decreases(...)]`, `#[skip]`, `#[highlight(...)]`
    Attr = 16,
    /// Indented declaration/statement brace block (`struct`, `enum`, `machine`, `fn`, `if`, `match`, `where`, ...).
    Block = 17,
    /// Steerable brace literal/pattern (`new S { ... }`, `E::V { ... }`, `M::init({ ... })`, `{ f, .. }`).
    BraceLit = 18,
    /// Import item list (`import m::{a, b}`).
    ImportList = 19,
    /// Steerable parenthesized group (`(...)`).
    ParenGroup = 20,
    /// Steerable bracketed group (`[...]`).
    BracketGroup = 21,
    /// Bitfield pattern macro (`bits![1:2, dst:3, src:3]`).
    BitsGroup = 22,
    /// Generic type parameter / argument list (`<T, U>`).
    AngleGroup = 23,
    /// Grammar production rule (`... <-> ... [where { ... }];`).
    GrammarRule = 24,
    /// Grammar separated list (`{Ty ","}+` / `{Ty ","}*`).
    GrammarSepList = 25,
    /// Grammar nested nonterminal block (`Expr { ... }` / `Nt(p: T) -> Ast { ... }`).
    GrammarNonTerm = 26,
    /// Grammar `precedence { ... }` block.
    GrammarPrec = 27,
    /// Machine `rule ...` item.
    MachineRule = 28,
    /// Machine `tapes { ... }` item.
    MachineTapes = 29,
    /// Machine `states { ... }` item.
    MachineStates = 30,
    /// Machine `remove rule ...;` item.
    MachineRemoveRule = 31,
    /// Grammar `format { ... }` block (`FMT-1`).
    GrammarFormat = 32,

    // --- Leaf Tokens (64..) ---
    /// Identifier.
    TokIdent = 64,
    /// Integer literal (decimal or `0x...` hex).
    TokInt = 65,
    /// Big integer literal.
    TokBigInt = 66,
    /// String literal.
    TokStr = 67,
    /// Boolean literal.
    TokBool = 68,
    /// Keyword token (`pub`, `fn`, `machine`, ...).
    TokKeyword = 69,
    /// `bits!`
    TokBitsBang = 70,
    /// `_`
    TokUnderscore = 71,
    /// `==>`
    TokImplies = 72,
    /// `<->`
    TokBiArrow = 73,
    /// `=>`
    TokFatArrow = 74,
    /// `->`
    TokThinArrow = 75,
    /// `..`
    TokDotDot = 76,
    /// `::`
    TokColonColon = 77,
    /// `++`
    TokPlusPlus = 78,
    /// `&&`
    TokAndAnd = 79,
    /// `||`
    TokOrOr = 80,
    /// `|>`
    TokPipeGt = 81,
    /// `<<`
    TokShl = 82,
    /// `<=`
    TokLe = 83,
    /// `>=`
    TokGe = 84,
    /// `==`
    TokEqEq = 85,
    /// `!=`
    TokNotEq = 86,
    /// `(`
    TokLParen = 87,
    /// `)`
    TokRParen = 88,
    /// `{`
    TokLBrace = 89,
    /// `}`
    TokRBrace = 90,
    /// `[`
    TokLBracket = 91,
    /// `]`
    TokRBracket = 92,
    /// `,`
    TokComma = 93,
    /// `;`
    TokSemi = 94,
    /// `:`
    TokColon = 95,
    /// `.`
    TokDot = 96,
    /// `=`
    TokEq = 97,
    /// `<`
    TokLt = 98,
    /// `>`
    TokGt = 99,
    /// `+`
    TokPlus = 100,
    /// `-`
    TokMinus = 101,
    /// `*`
    TokStar = 102,
    /// `/`
    TokSlash = 103,
    /// `%`
    TokPercent = 104,
    /// `&`
    TokAmp = 105,
    /// `|`
    TokPipe = 106,
    /// `^`
    TokCaret = 107,
    /// `!`
    TokBang = 108,
    /// `?`
    TokQuestion = 109,
    /// `@`
    TokAt = 110,
    /// `#`
    TokHash = 111,
    /// Lexical error token.
    TokError = 112,
    /// Synthetic EOF token (carries trailing file comments/newlines in `leading` trivia).
    TokEof = 113,
    /// Floating-point literal (`1.5`, `1.5f32`, `1.0e-3f64`).
    TokFloat = 114,
}

impl From<KayoSyntaxKind> for SyntaxKind {
    fn from(k: KayoSyntaxKind) -> Self {
        Self(k as u16)
    }
}

impl KayoSyntaxKind {
    /// Exhaustive list of all valid (non-`Error`) interior CST node kinds in `kayo-lang`,
    /// used by `kayo hillclimb` to enforce 100% formatter construct completeness.
    pub const ALL_INTERIOR: &'static [Self] = &[
        Self::Root,
        Self::ImportDecl,
        Self::ConstDecl,
        Self::StructDecl,
        Self::EnumDecl,
        Self::FnDecl,
        Self::TapesDecl,
        Self::EffectDecl,
        Self::LawDecl,
        Self::MappingDecl,
        Self::TokensDecl,
        Self::GrammarDecl,
        Self::MachineDecl,
        Self::QueryDecl,
        Self::TestDecl,
        Self::Attr,
        Self::Block,
        Self::BraceLit,
        Self::ImportList,
        Self::ParenGroup,
        Self::BracketGroup,
        Self::BitsGroup,
        Self::AngleGroup,
        Self::GrammarRule,
        Self::GrammarSepList,
        Self::GrammarNonTerm,
        Self::GrammarPrec,
        Self::MachineRule,
        Self::MachineTapes,
        Self::MachineStates,
        Self::MachineRemoveRule,
        Self::GrammarFormat,
    ];

    /// Converts a raw [`SyntaxKind`] back into a [`KayoSyntaxKind`], if in range.
    #[must_use]
    pub const fn from_syntax_kind(kind: SyntaxKind) -> Option<Self> {
        match kind.0 {
            0 => Some(Self::Root),
            1 => Some(Self::Error),
            2 => Some(Self::ImportDecl),
            3 => Some(Self::ConstDecl),
            4 => Some(Self::StructDecl),
            5 => Some(Self::EnumDecl),
            6 => Some(Self::FnDecl),
            7 => Some(Self::TapesDecl),
            8 => Some(Self::EffectDecl),
            9 => Some(Self::LawDecl),
            10 => Some(Self::MappingDecl),
            11 => Some(Self::TokensDecl),
            12 => Some(Self::GrammarDecl),
            13 => Some(Self::MachineDecl),
            14 => Some(Self::QueryDecl),
            15 => Some(Self::TestDecl),
            16 => Some(Self::Attr),
            17 => Some(Self::Block),
            18 => Some(Self::BraceLit),
            19 => Some(Self::ImportList),
            20 => Some(Self::ParenGroup),
            21 => Some(Self::BracketGroup),
            22 => Some(Self::BitsGroup),
            23 => Some(Self::AngleGroup),
            24 => Some(Self::GrammarRule),
            25 => Some(Self::GrammarSepList),
            26 => Some(Self::GrammarNonTerm),
            27 => Some(Self::GrammarPrec),
            28 => Some(Self::MachineRule),
            29 => Some(Self::MachineTapes),
            30 => Some(Self::MachineStates),
            31 => Some(Self::MachineRemoveRule),
            32 => Some(Self::GrammarFormat),
            64 => Some(Self::TokIdent),
            65 => Some(Self::TokInt),
            66 => Some(Self::TokBigInt),
            67 => Some(Self::TokStr),
            68 => Some(Self::TokBool),
            69 => Some(Self::TokKeyword),
            70 => Some(Self::TokBitsBang),
            71 => Some(Self::TokUnderscore),
            72 => Some(Self::TokImplies),
            73 => Some(Self::TokBiArrow),
            74 => Some(Self::TokFatArrow),
            75 => Some(Self::TokThinArrow),
            76 => Some(Self::TokDotDot),
            77 => Some(Self::TokColonColon),
            78 => Some(Self::TokPlusPlus),
            79 => Some(Self::TokAndAnd),
            80 => Some(Self::TokOrOr),
            81 => Some(Self::TokPipeGt),
            82 => Some(Self::TokShl),
            83 => Some(Self::TokLe),
            84 => Some(Self::TokGe),
            85 => Some(Self::TokEqEq),
            86 => Some(Self::TokNotEq),
            87 => Some(Self::TokLParen),
            88 => Some(Self::TokRParen),
            89 => Some(Self::TokLBrace),
            90 => Some(Self::TokRBrace),
            91 => Some(Self::TokLBracket),
            92 => Some(Self::TokRBracket),
            93 => Some(Self::TokComma),
            94 => Some(Self::TokSemi),
            95 => Some(Self::TokColon),
            96 => Some(Self::TokDot),
            97 => Some(Self::TokEq),
            98 => Some(Self::TokLt),
            99 => Some(Self::TokGt),
            100 => Some(Self::TokPlus),
            101 => Some(Self::TokMinus),
            102 => Some(Self::TokStar),
            103 => Some(Self::TokSlash),
            104 => Some(Self::TokPercent),
            105 => Some(Self::TokAmp),
            106 => Some(Self::TokPipe),
            107 => Some(Self::TokCaret),
            108 => Some(Self::TokBang),
            109 => Some(Self::TokQuestion),
            110 => Some(Self::TokAt),
            111 => Some(Self::TokHash),
            112 => Some(Self::TokError),
            113 => Some(Self::TokEof),
            114 => Some(Self::TokFloat),
            _ => None,
        }
    }

    /// Maps a [`TokenKind`] to its leaf [`KayoSyntaxKind`].
    #[must_use]
    pub const fn from_token_kind(kind: &TokenKind) -> Self {
        match kind {
            TokenKind::Ident(_) => Self::TokIdent,
            TokenKind::Int(_) => Self::TokInt,
            TokenKind::BigInt(_) => Self::TokBigInt,
            TokenKind::Float(_) => Self::TokFloat,
            TokenKind::Str(_) => Self::TokStr,
            TokenKind::Bool(_) => Self::TokBool,
            TokenKind::KwPub
            | TokenKind::KwImport
            | TokenKind::KwConst
            | TokenKind::KwStruct
            | TokenKind::KwLinear
            | TokenKind::KwAffine
            | TokenKind::KwEnum
            | TokenKind::KwFn
            | TokenKind::KwPartial
            | TokenKind::KwTapes
            | TokenKind::KwStates
            | TokenKind::KwReadonly
            | TokenKind::KwMachine
            | TokenKind::KwEffect
            | TokenKind::KwRefines
            | TokenKind::KwEmits
            | TokenKind::KwRule
            | TokenKind::KwOverride
            | TokenKind::KwRemove
            | TokenKind::KwWhere
            | TokenKind::KwRequires
            | TokenKind::KwLet
            | TokenKind::KwEmit
            | TokenKind::KwLaw
            | TokenKind::KwForall
            | TokenKind::KwExists
            | TokenKind::KwIn
            | TokenKind::KwMapping
            | TokenKind::KwTokens
            | TokenKind::KwToken
            | TokenKind::KwGrammar
            | TokenKind::KwPrecedence
            | TokenKind::KwLeft
            | TokenKind::KwRight
            | TokenKind::KwNonAssoc
            | TokenKind::KwQuery
            | TokenKind::KwMatch
            | TokenKind::KwIf
            | TokenKind::KwElse
            | TokenKind::KwDiscard
            | TokenKind::KwNew
            | TokenKind::KwIs
            | TokenKind::KwTest
            | TokenKind::KwAssert
            | TokenKind::KwHandle
            | TokenKind::KwWith => Self::TokKeyword,
            TokenKind::KwBitsBang => Self::TokBitsBang,
            TokenKind::Underscore => Self::TokUnderscore,
            TokenKind::Implies => Self::TokImplies,
            TokenKind::BiArrow => Self::TokBiArrow,
            TokenKind::FatArrow => Self::TokFatArrow,
            TokenKind::ThinArrow => Self::TokThinArrow,
            TokenKind::DotDot => Self::TokDotDot,
            TokenKind::ColonColon => Self::TokColonColon,
            TokenKind::PlusPlus => Self::TokPlusPlus,
            TokenKind::AndAnd => Self::TokAndAnd,
            TokenKind::OrOr => Self::TokOrOr,
            TokenKind::PipeGt => Self::TokPipeGt,
            TokenKind::Shl => Self::TokShl,
            TokenKind::Le => Self::TokLe,
            TokenKind::Ge => Self::TokGe,
            TokenKind::EqEq => Self::TokEqEq,
            TokenKind::NotEq => Self::TokNotEq,
            TokenKind::LParen => Self::TokLParen,
            TokenKind::RParen => Self::TokRParen,
            TokenKind::LBrace => Self::TokLBrace,
            TokenKind::RBrace => Self::TokRBrace,
            TokenKind::LBracket => Self::TokLBracket,
            TokenKind::RBracket => Self::TokRBracket,
            TokenKind::Comma => Self::TokComma,
            TokenKind::Semi => Self::TokSemi,
            TokenKind::Colon => Self::TokColon,
            TokenKind::Dot => Self::TokDot,
            TokenKind::Eq => Self::TokEq,
            TokenKind::Lt => Self::TokLt,
            TokenKind::Gt => Self::TokGt,
            TokenKind::Plus => Self::TokPlus,
            TokenKind::Minus => Self::TokMinus,
            TokenKind::Star => Self::TokStar,
            TokenKind::Slash => Self::TokSlash,
            TokenKind::Percent => Self::TokPercent,
            TokenKind::Amp => Self::TokAmp,
            TokenKind::Pipe => Self::TokPipe,
            TokenKind::Caret => Self::TokCaret,
            TokenKind::Bang => Self::TokBang,
            TokenKind::Question => Self::TokQuestion,
            TokenKind::At => Self::TokAt,
            TokenKind::Hash => Self::TokHash,
            TokenKind::Error(_) => Self::TokError,
            TokenKind::Eof => Self::TokEof,
        }
    }

    /// Stable human-readable name for debug dumps and `hillclimb` CST coverage keys.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Root => "Root",
            Self::Error => "Error",
            Self::ImportDecl => "ImportDecl",
            Self::ConstDecl => "ConstDecl",
            Self::StructDecl => "StructDecl",
            Self::EnumDecl => "EnumDecl",
            Self::FnDecl => "FnDecl",
            Self::TapesDecl => "TapesDecl",
            Self::EffectDecl => "EffectDecl",
            Self::LawDecl => "LawDecl",
            Self::MappingDecl => "MappingDecl",
            Self::TokensDecl => "TokensDecl",
            Self::GrammarDecl => "GrammarDecl",
            Self::MachineDecl => "MachineDecl",
            Self::QueryDecl => "QueryDecl",
            Self::TestDecl => "TestDecl",
            Self::Attr => "Attr",
            Self::Block => "Block",
            Self::BraceLit => "BraceLit",
            Self::ImportList => "ImportList",
            Self::ParenGroup => "ParenGroup",
            Self::BracketGroup => "BracketGroup",
            Self::BitsGroup => "BitsGroup",
            Self::AngleGroup => "AngleGroup",
            Self::GrammarRule => "GrammarRule",
            Self::GrammarSepList => "GrammarSepList",
            Self::GrammarNonTerm => "GrammarNonTerm",
            Self::GrammarPrec => "GrammarPrec",
            Self::MachineRule => "MachineRule",
            Self::MachineTapes => "MachineTapes",
            Self::MachineStates => "MachineStates",
            Self::MachineRemoveRule => "MachineRemoveRule",
            Self::GrammarFormat => "GrammarFormat",
            Self::TokIdent => "Ident",
            Self::TokInt => "Int",
            Self::TokBigInt => "BigInt",
            Self::TokFloat => "Float",
            Self::TokStr => "Str",
            Self::TokBool => "Bool",
            Self::TokKeyword => "Keyword",
            Self::TokBitsBang => "BitsBang",
            Self::TokUnderscore => "Underscore",
            Self::TokImplies => "Implies",
            Self::TokBiArrow => "BiArrow",
            Self::TokFatArrow => "FatArrow",
            Self::TokThinArrow => "ThinArrow",
            Self::TokDotDot => "DotDot",
            Self::TokColonColon => "ColonColon",
            Self::TokPlusPlus => "PlusPlus",
            Self::TokAndAnd => "AndAnd",
            Self::TokOrOr => "OrOr",
            Self::TokPipeGt => "PipeGt",
            Self::TokShl => "Shl",
            Self::TokLe => "Le",
            Self::TokGe => "Ge",
            Self::TokEqEq => "EqEq",
            Self::TokNotEq => "NotEq",
            Self::TokLParen => "LParen",
            Self::TokRParen => "RParen",
            Self::TokLBrace => "LBrace",
            Self::TokRBrace => "RBrace",
            Self::TokLBracket => "LBracket",
            Self::TokRBracket => "RBracket",
            Self::TokComma => "Comma",
            Self::TokSemi => "Semi",
            Self::TokColon => "Colon",
            Self::TokDot => "Dot",
            Self::TokEq => "Eq",
            Self::TokLt => "Lt",
            Self::TokGt => "Gt",
            Self::TokPlus => "Plus",
            Self::TokMinus => "Minus",
            Self::TokStar => "Star",
            Self::TokSlash => "Slash",
            Self::TokPercent => "Percent",
            Self::TokAmp => "Amp",
            Self::TokPipe => "Pipe",
            Self::TokCaret => "Caret",
            Self::TokBang => "Bang",
            Self::TokQuestion => "Question",
            Self::TokAt => "At",
            Self::TokHash => "Hash",
            Self::TokError => "TokError",
            Self::TokEof => "Eof",
        }
    }

    /// Returns `true` when this kind represents a top-level declaration or `test`.
    #[must_use]
    pub const fn is_top_decl(self) -> bool {
        matches!(
            self,
            Self::ImportDecl
                | Self::ConstDecl
                | Self::StructDecl
                | Self::EnumDecl
                | Self::FnDecl
                | Self::TapesDecl
                | Self::EffectDecl
                | Self::LawDecl
                | Self::MappingDecl
                | Self::TokensDecl
                | Self::GrammarDecl
                | Self::MachineDecl
                | Self::QueryDecl
                | Self::TestDecl
        )
    }
}

/// Complete result of resilient lossless CST parsing ([`parse_cst`]).
#[derive(Debug, Clone)]
pub struct CstParseResult {
    /// Lossless green CST root (`root.full_text() == src` unconditionally).
    pub root: Arc<GreenNode>,
    /// Full or resiliently recovered surface AST (complete iff [`Self::is_ok`] is `true`).
    pub partial_program: Program,
    /// `true` iff `partial_program` is a complete, error-free surface AST.
    has_full_program: bool,
    /// All lexical and syntax errors discovered across the file.
    pub errors: Vec<LangError>,
    /// Source spans of recovered error ranges (for suppressing cascade diagnostics in `kayo lsp`).
    pub error_spans: Vec<Span>,
}

impl CstParseResult {
    /// Returns a [`RedNode`] root facade over `self.root`.
    #[must_use]
    pub fn red_root(&self) -> Arc<RedNode> {
        RedNode::new_root(Arc::clone(&self.root))
    }

    /// Returns `true` when parsing succeeded with zero errors.
    #[must_use]
    pub const fn is_ok(&self) -> bool {
        self.errors.is_empty() && self.has_full_program
    }

    /// Returns the complete surface [`Program`] when parsing succeeded with zero errors.
    #[must_use]
    pub const fn program(&self) -> Option<&Program> {
        if self.is_ok() {
            Some(&self.partial_program)
        } else {
            None
        }
    }
}

/// Parses `.kayo` source in a single lex pass into a lossless Green/Red CST plus full or
/// resiliently recovered [`Program`].
#[must_use]
pub fn parse_cst(src: &str) -> CstParseResult {
    let lexed = lex_lossless(src);
    let non_eof_len = lexed
        .tokens
        .iter()
        .take_while(|t| !matches!(t.kind, TokenKind::Eof))
        .count();

    let raw_spans: Vec<RawTokenSpan> = lexed.tokens[..non_eof_len]
        .iter()
        .map(|t| RawTokenSpan {
            kind: SyntaxKind::from(KayoSyntaxKind::from_token_kind(&t.kind)),
            start: t.span.start,
            end: t.span.end,
        })
        .collect();

    let green_tokens = attach_trivia_roslyn(
        src,
        &raw_spans,
        &lexed.trivia,
        Some(SyntaxKind::from(KayoSyntaxKind::TokEof)),
    );

    let mut cst_builder = KayoCstBuilder::new(&lexed.tokens[..non_eof_len], &green_tokens);
    let (root, top_ranges) = cst_builder.build();

    // Fast path: when there are no lex errors, move `lexed.tokens` into the parser without cloning
    // `Vec<Token>` or `Program` on the common valid path.
    let recovered_tokens = if lexed.errors.is_empty() {
        match parse_tokens_recoverable(lexed.tokens) {
            Ok(prog) => {
                return CstParseResult {
                    root,
                    partial_program: prog,
                    has_full_program: true,
                    errors: Vec::new(),
                    error_spans: Vec::new(),
                };
            }
            Err((_, toks)) => toks,
        }
    } else {
        lexed.tokens
    };

    recover_top_level_decls(src, root, &recovered_tokens, lexed.errors, &top_ranges)
}

fn recover_top_level_decls(
    src: &str,
    root: Arc<GreenNode>,
    recovered_tokens: &[Token],
    lex_errors: Vec<LangError>,
    top_ranges: &[(usize, usize, bool)],
) -> CstParseResult {
    let mut errors: Vec<LangError> = lex_errors
        .into_iter()
        .map(|e| e.with_source_text(src))
        .collect();
    let mut error_spans: Vec<Span> = errors.iter().filter_map(LangError::span).collect();
    let mut items = Vec::new();
    let mut tests = Vec::new();
    let mut pub_decls = BTreeSet::new();

    for &(start_idx, end_idx, is_err_chunk) in top_ranges {
        if start_idx >= end_idx {
            continue;
        }
        let slice = &recovered_tokens[start_idx..end_idx];
        let chunk_span = slice[0].span.merge(slice[slice.len() - 1].span);
        if is_err_chunk {
            if !slice.iter().any(|t| matches!(t.kind, TokenKind::Error(_))) {
                errors.push(
                    LangError::parse(
                        slice[0].span,
                        format!("unexpected top-level token `{:?}`", slice[0].kind),
                    )
                    .with_source_text(src),
                );
            }
            error_spans.push(chunk_span);
            continue;
        }
        if slice.iter().any(|t| matches!(t.kind, TokenKind::Error(_))) {
            error_spans.push(chunk_span);
            continue;
        }
        let mut sub_tokens = slice.to_vec();
        let eof_sp = slice[slice.len() - 1].span;
        sub_tokens.push(Token {
            kind: TokenKind::Eof,
            span: Span::new(eof_sp.end, eof_sp.end, eof_sp.line, eof_sp.col),
        });
        let mut parser = Parser::new(sub_tokens);
        match parser.parse_program() {
            Ok(mut sub_prog) => {
                items.append(&mut sub_prog.items);
                tests.append(&mut sub_prog.tests);
                pub_decls.extend(sub_prog.pub_decls);
            }
            Err(err) => {
                if let Some(sp) = err.span() {
                    error_spans.push(sp);
                } else {
                    error_spans.push(chunk_span);
                }
                errors.push(err.with_source_text(src));
            }
        }
    }

    let partial_program = Program {
        items,
        tests,
        modules: Vec::new(),
        decl_modules: crate::lang::ast::DeclModules::default(),
        pub_decls,
    };

    CstParseResult {
        root,
        partial_program,
        has_full_program: false,
        errors,
        error_spans,
    }
}

struct KayoCstBuilder<'a> {
    tokens: &'a [Token],
    green: &'a [Arc<GreenToken>],
    pos: usize,
    depth: usize,
    builder: TreeBuilder,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BraceCtx {
    General,
    GrammarBody,
    MachineBody,
    EnumOrStatesBody,
}

impl<'a> KayoCstBuilder<'a> {
    const fn new(tokens: &'a [Token], green: &'a [Arc<GreenToken>]) -> Self {
        Self {
            tokens,
            green,
            pos: 0,
            depth: 0,
            builder: TreeBuilder::new(),
        }
    }

    fn at_eof(&self) -> bool {
        self.pos >= self.tokens.len()
    }

    fn peek(&self) -> Option<&TokenKind> {
        self.tokens.get(self.pos).map(|t| &t.kind)
    }

    fn peek_at(&self, off: usize) -> Option<&TokenKind> {
        self.tokens.get(self.pos + off).map(|t| &t.kind)
    }

    fn bump(&mut self) {
        if self.pos < self.tokens.len() {
            self.builder.token(Arc::clone(&self.green[self.pos]));
            self.pos += 1;
        }
    }

    fn build(&mut self) -> (Arc<GreenNode>, Vec<(usize, usize, bool)>) {
        self.builder.start_node(SyntaxKind::from(KayoSyntaxKind::Root));
        let mut ranges = Vec::new();
        while !self.at_eof() {
            let start = self.pos;
            if let Some(decl_kind) = self.classify_top_decl() {
                self.parse_top_decl(decl_kind);
                ranges.push((start, self.pos, false));
            } else {
                // Resilient error node: consume until next top-level starter keyword.
                self.builder.start_node(SyntaxKind::from(KayoSyntaxKind::Error));
                self.bump();
                while !self.at_eof() && self.classify_top_decl().is_none() {
                    self.bump();
                }
                self.builder.finish_node();
                ranges.push((start, self.pos, true));
            }
        }
        // Attach EOF green token carrying any trailing comments/newlines.
        if let Some(eof_tok) = self.green.get(self.tokens.len()) {
            self.builder.token(Arc::clone(eof_tok));
        }
        self.builder.finish_node();
        let root = std::mem::take(&mut self.builder)
            .finish(SyntaxKind::from(KayoSyntaxKind::Root));
        (root, ranges)
    }

    fn classify_top_decl(&self) -> Option<KayoSyntaxKind> {
        if self.pos > 0
            && matches!(
                self.tokens[self.pos - 1].kind,
                TokenKind::Dot | TokenKind::ColonColon
            )
        {
            return None;
        }
        let mut idx = self.pos;
        // Leading attributes `#[...]` before `fn`
        while matches!(self.tokens.get(idx).map(|t| &t.kind), Some(TokenKind::Hash)) {
            idx += 1;
            if matches!(
                self.tokens.get(idx).map(|t| &t.kind),
                Some(TokenKind::LBracket)
            ) {
                let mut depth = 0usize;
                while idx < self.tokens.len() {
                    match self.tokens[idx].kind {
                        TokenKind::LBracket => depth += 1,
                        TokenKind::RBracket => {
                            depth = depth.saturating_sub(1);
                            idx += 1;
                            if depth == 0 {
                                break;
                            }
                            continue;
                        }
                        _ => {}
                    }
                    idx += 1;
                }
            }
        }
        if matches!(self.tokens.get(idx).map(|t| &t.kind), Some(TokenKind::KwPub)) {
            idx += 1;
        }
        match self.tokens.get(idx).map(|t| &t.kind)? {
            TokenKind::KwImport => Some(KayoSyntaxKind::ImportDecl),
            TokenKind::KwConst => Some(KayoSyntaxKind::ConstDecl),
            TokenKind::KwStruct | TokenKind::KwLinear | TokenKind::KwAffine => {
                Some(KayoSyntaxKind::StructDecl)
            }
            TokenKind::KwEnum => Some(KayoSyntaxKind::EnumDecl),
            TokenKind::KwFn | TokenKind::KwPartial => Some(KayoSyntaxKind::FnDecl),
            TokenKind::KwTapes => Some(KayoSyntaxKind::TapesDecl),
            TokenKind::KwEffect => Some(KayoSyntaxKind::EffectDecl),
            TokenKind::KwLaw => Some(KayoSyntaxKind::LawDecl),
            TokenKind::KwMapping => Some(KayoSyntaxKind::MappingDecl),
            TokenKind::KwTokens => Some(KayoSyntaxKind::TokensDecl),
            TokenKind::KwGrammar => Some(KayoSyntaxKind::GrammarDecl),
            TokenKind::KwMachine => Some(KayoSyntaxKind::MachineDecl),
            TokenKind::KwQuery => Some(KayoSyntaxKind::QueryDecl),
            TokenKind::KwTest => Some(KayoSyntaxKind::TestDecl),
            _ => None,
        }
    }

    fn parse_top_decl(&mut self, kind: KayoSyntaxKind) {
        self.builder.start_node(SyntaxKind::from(kind));
        // Consume any leading `#[...]` attributes, `pub`, and declaration-leading modifiers/keyword
        // before scanning the body so `pub fn ...` or `pub linear struct ...` stays one node!
        while matches!(self.peek(), Some(TokenKind::Hash)) {
            self.parse_attr();
        }
        if matches!(self.peek(), Some(TokenKind::KwPub)) {
            self.bump();
        }
        while matches!(
            self.peek(),
            Some(TokenKind::KwLinear | TokenKind::KwAffine | TokenKind::KwPartial)
        ) {
            self.bump();
        }
        // Consume the primary declaration keyword itself (`fn`, `struct`, `const`, ...).
        if !self.at_eof() {
            self.bump();
        }
        match kind {
            KayoSyntaxKind::ImportDecl => {
                while !self.at_eof() {
                    if matches!(self.peek(), Some(TokenKind::LBrace)) {
                        self.parse_delim_group(
                            KayoSyntaxKind::ImportList,
                            &TokenKind::RBrace,
                            BraceCtx::General,
                        );
                    } else if matches!(self.peek(), Some(TokenKind::Semi)) {
                        self.bump();
                        break;
                    } else if self.classify_top_decl().is_some() {
                        break;
                    } else {
                        self.bump();
                    }
                }
            }
            KayoSyntaxKind::ConstDecl => {
                self.parse_until_semi();
            }
            KayoSyntaxKind::LawDecl => {
                self.parse_law_until_semi();
            }
            KayoSyntaxKind::EnumDecl => {
                self.parse_header_then_block(BraceCtx::EnumOrStatesBody);
            }
            KayoSyntaxKind::GrammarDecl => {
                self.parse_header_then_block(BraceCtx::GrammarBody);
            }
            KayoSyntaxKind::MachineDecl => {
                self.parse_header_then_block(BraceCtx::MachineBody);
            }
            KayoSyntaxKind::StructDecl
            | KayoSyntaxKind::FnDecl
            | KayoSyntaxKind::TapesDecl
            | KayoSyntaxKind::EffectDecl
            | KayoSyntaxKind::MappingDecl
            | KayoSyntaxKind::TokensDecl
            | KayoSyntaxKind::QueryDecl => {
                self.parse_header_then_block(BraceCtx::General);
            }
            KayoSyntaxKind::TestDecl => {
                // `test name [with { ... }] { ... }`
                while !self.at_eof() {
                    if matches!(self.peek(), Some(TokenKind::KwWith)) {
                        self.bump();
                        if matches!(self.peek(), Some(TokenKind::LBrace)) {
                            self.parse_brace_block(BraceCtx::General);
                        }
                    } else if matches!(self.peek(), Some(TokenKind::LBrace)) {
                        self.parse_brace_block(BraceCtx::General);
                        break;
                    } else {
                        self.parse_atom_in(BraceCtx::General);
                    }
                }
            }
            _ => {
                self.bump();
            }
        }
        self.builder.finish_node();
    }

    fn parse_attr(&mut self) {
        self.builder.start_node(SyntaxKind::from(KayoSyntaxKind::Attr));
        self.bump(); // `#`
        if matches!(self.peek(), Some(TokenKind::LBracket)) {
            self.parse_delim_group(KayoSyntaxKind::BracketGroup, &TokenKind::RBracket, BraceCtx::General);
        }
        self.builder.finish_node();
    }

    fn parse_until_semi(&mut self) {
        let mut consumed_any = false;
        while !self.at_eof() {
            if consumed_any && self.classify_top_decl().is_some() {
                break;
            }
            consumed_any = true;
            if matches!(self.peek(), Some(TokenKind::Semi)) {
                self.bump();
                break;
            }
            self.parse_atom_in(BraceCtx::General);
        }
    }

    /// Consumes a `law` body up to its terminating `;`, continuing past internal `let pat = val;`
    /// bindings inside the `KArmExpr` predicate.
    fn parse_law_until_semi(&mut self) {
        let mut consumed_any = false;
        let mut in_let_binding = false;
        while !self.at_eof() {
            if consumed_any && self.classify_top_decl().is_some() {
                break;
            }
            consumed_any = true;
            if matches!(self.peek(), Some(TokenKind::KwLet)) {
                in_let_binding = true;
            }
            if matches!(self.peek(), Some(TokenKind::Semi)) {
                self.bump();
                if in_let_binding {
                    in_let_binding = false;
                    continue;
                }
                break;
            }
            self.parse_atom_in(BraceCtx::General);
        }
    }

    fn parse_header_then_block(&mut self, body_ctx: BraceCtx) {
        let mut consumed_any = false;
        while !self.at_eof() {
            if consumed_any && self.classify_top_decl().is_some() {
                break;
            }
            consumed_any = true;
            if matches!(self.peek(), Some(TokenKind::LBrace)) {
                self.parse_brace_block(body_ctx);
                break;
            }
            self.parse_atom_in(BraceCtx::General);
        }
    }

    fn parse_brace_block(&mut self, ctx: BraceCtx) {
        if self.depth >= super::MAX_PARSE_DEPTH {
            self.bump();
            return;
        }
        self.depth += 1;
        self.builder.start_node(SyntaxKind::from(KayoSyntaxKind::Block));
        self.bump(); // `{`
        match ctx {
            BraceCtx::GrammarBody => self.parse_grammar_items(),
            BraceCtx::MachineBody => self.parse_machine_items(),
            BraceCtx::General | BraceCtx::EnumOrStatesBody => {
                while !self.at_eof() && !matches!(self.peek(), Some(TokenKind::RBrace)) {
                    self.parse_atom_in(ctx);
                }
            }
        }
        if matches!(self.peek(), Some(TokenKind::RBrace)) {
            self.bump();
        }
        self.builder.finish_node();
        self.depth -= 1;
    }

    fn parse_grammar_items(&mut self) {
        while !self.at_eof() && !matches!(self.peek(), Some(TokenKind::RBrace)) {
            if matches!(self.peek(), Some(TokenKind::KwPrecedence)) {
                self.builder.start_node(SyntaxKind::from(KayoSyntaxKind::GrammarPrec));
                self.bump();
                if matches!(self.peek(), Some(TokenKind::LBrace)) {
                    self.parse_brace_block(BraceCtx::General);
                }
                self.builder.finish_node();
            } else if matches!(self.peek(), Some(TokenKind::Ident(s)) if s == "format")
                && matches!(self.peek_at(1), Some(TokenKind::LBrace))
            {
                self.builder.start_node(SyntaxKind::from(KayoSyntaxKind::GrammarFormat));
                self.bump();
                self.parse_brace_block(BraceCtx::General);
                self.builder.finish_node();
            } else if matches!(self.peek(), Some(TokenKind::Hash | TokenKind::KwToken)) {
                // Inline token declaration: `[#[...]] token Name ...;`
                self.builder.start_node(SyntaxKind::from(KayoSyntaxKind::GrammarRule));
                while matches!(self.peek(), Some(TokenKind::Hash)) {
                    self.parse_attr();
                }
                while !self.at_eof() && !matches!(self.peek(), Some(TokenKind::Semi | TokenKind::RBrace)) {
                    self.parse_atom_in(BraceCtx::General);
                }
                if matches!(self.peek(), Some(TokenKind::Semi)) {
                    self.bump();
                }
                self.builder.finish_node();
            } else if self.looks_like_grammar_nonterm_block() {
                self.builder.start_node(SyntaxKind::from(KayoSyntaxKind::GrammarNonTerm));
                while !self.at_eof() && !matches!(self.peek(), Some(TokenKind::LBrace | TokenKind::RBrace)) {
                    self.parse_atom_in(BraceCtx::General);
                }
                if matches!(self.peek(), Some(TokenKind::LBrace)) {
                    self.parse_brace_block(BraceCtx::GrammarBody);
                }
                self.builder.finish_node();
            } else {
                // Grammar rule: `items <-> rhs [where { ... }];`
                self.builder.start_node(SyntaxKind::from(KayoSyntaxKind::GrammarRule));
                while !self.at_eof() && !matches!(self.peek(), Some(TokenKind::Semi | TokenKind::RBrace)) {
                    if matches!(self.peek(), Some(TokenKind::KwWhere)) {
                        self.bump();
                        if matches!(self.peek(), Some(TokenKind::LBrace)) {
                            self.parse_delim_group(
                                KayoSyntaxKind::BraceLit,
                                &TokenKind::RBrace,
                                BraceCtx::General,
                            );
                        }
                    } else if matches!(self.peek(), Some(TokenKind::LBrace)) {
                        // Separated list `{Ty ","}+` / `{Ty ","}*`
                        self.parse_delim_group(
                            KayoSyntaxKind::GrammarSepList,
                            &TokenKind::RBrace,
                            BraceCtx::General,
                        );
                    } else {
                        self.parse_atom_in(BraceCtx::General);
                    }
                }
                if matches!(self.peek(), Some(TokenKind::Semi)) {
                    self.bump();
                }
                self.builder.finish_node();
            }
        }
    }

    fn looks_like_grammar_nonterm_block(&self) -> bool {
        // `Ident [(params)] [-> AstTy] { ... }` — scan ahead until `;`, `<->`, `{`, or `}`.
        if !matches!(self.peek(), Some(TokenKind::Ident(_))) {
            return false;
        }
        let mut i = self.pos + 1;
        let mut paren_depth = 0usize;
        while i < self.tokens.len() {
            match self.tokens[i].kind {
                TokenKind::LParen => paren_depth += 1,
                TokenKind::RParen => paren_depth = paren_depth.saturating_sub(1),
                TokenKind::LBrace if paren_depth == 0 => {
                    // Distinguish `Nt { ... }` from `a:{Ty ","}+` (which has `:` before `{`).
                    return !matches!(
                        self.tokens.get(i.saturating_sub(1)).map(|t| &t.kind),
                        Some(TokenKind::Colon)
                    );
                }
                TokenKind::BiArrow | TokenKind::Semi | TokenKind::RBrace if paren_depth == 0 => {
                    return false;
                }
                _ => {}
            }
            i += 1;
        }
        false
    }

    fn parse_machine_items(&mut self) {
        while !self.at_eof() && !matches!(self.peek(), Some(TokenKind::RBrace)) {
            match self.peek() {
                Some(TokenKind::KwTapes) => {
                    self.builder.start_node(SyntaxKind::from(KayoSyntaxKind::MachineTapes));
                    self.bump();
                    if matches!(self.peek(), Some(TokenKind::LBrace)) {
                        self.parse_brace_block(BraceCtx::General);
                    }
                    self.builder.finish_node();
                }
                Some(TokenKind::KwStates) => {
                    self.builder.start_node(SyntaxKind::from(KayoSyntaxKind::MachineStates));
                    self.bump();
                    if matches!(self.peek(), Some(TokenKind::LBrace)) {
                        self.parse_brace_block(BraceCtx::EnumOrStatesBody);
                    }
                    self.builder.finish_node();
                }
                Some(TokenKind::KwRemove) => {
                    self.builder
                        .start_node(SyntaxKind::from(KayoSyntaxKind::MachineRemoveRule));
                    while !self.at_eof()
                        && !matches!(self.peek(), Some(TokenKind::Semi | TokenKind::RBrace))
                    {
                        self.bump();
                    }
                    if matches!(self.peek(), Some(TokenKind::Semi)) {
                        self.bump();
                    }
                    self.builder.finish_node();
                }
                Some(TokenKind::KwOverride | TokenKind::KwRule) => {
                    self.builder.start_node(SyntaxKind::from(KayoSyntaxKind::MachineRule));
                    // Consume rule header up to diffs `{ ... }`
                    let mut saw_transition_colon = false;
                    while !self.at_eof() && !matches!(self.peek(), Some(TokenKind::RBrace)) {
                        if matches!(self.peek(), Some(TokenKind::Colon)) {
                            saw_transition_colon = true;
                        }
                        if matches!(self.peek(), Some(TokenKind::LBrace)) {
                            if saw_transition_colon
                                && self.looks_like_rule_state_struct_brace(self.pos)
                            {
                                self.parse_delim_group(
                                    KayoSyntaxKind::BraceLit,
                                    &TokenKind::RBrace,
                                    BraceCtx::General,
                                );
                                continue;
                            }
                            break;
                        }
                        // State pattern/expr structs inside `: From { ... } -> To { ... }`
                        if saw_transition_colon
                            && matches!(self.peek(), Some(TokenKind::Ident(_)))
                            && matches!(self.peek_at(1), Some(TokenKind::LBrace))
                            && self.looks_like_rule_state_struct_brace(self.pos + 1)
                        {
                            self.bump(); // state variant name
                            self.parse_delim_group(
                                KayoSyntaxKind::BraceLit,
                                &TokenKind::RBrace,
                                BraceCtx::General,
                            );
                        } else {
                            self.parse_atom_in(BraceCtx::General);
                        }
                    }
                    if matches!(self.peek(), Some(TokenKind::LBrace)) {
                        self.parse_brace_block(BraceCtx::General);
                    }
                    if matches!(self.peek(), Some(TokenKind::KwWhere)) {
                        self.bump();
                        if matches!(self.peek(), Some(TokenKind::LBrace)) {
                            self.parse_brace_block(BraceCtx::General);
                        }
                    }
                    self.builder.finish_node();
                }
                _ => self.parse_atom_in(BraceCtx::General),
            }
        }
    }

    /// Distinguishes `StateVariant { field }` or `if c { StateA } else { StateB }` inside a
    /// rule's `: From -> To` transition from the rule's own diffs block `{ tape: pat => expr, }`.
    fn looks_like_rule_state_struct_brace(&self, lbrace_idx: usize) -> bool {
        // After the matching `}` of a state struct / branch, we see `->`, `else`, or `{` (the
        // rule diffs block) — and a state struct never contains `=>` at depth 1 (unless `match`).
        let mut depth = 0usize;
        let mut i = lbrace_idx;
        let mut has_top_fat_arrow = false;
        while i < self.tokens.len() {
            match self.tokens[i].kind {
                TokenKind::LBrace => depth += 1,
                TokenKind::FatArrow if depth == 1 => has_top_fat_arrow = true,
                TokenKind::RBrace => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        let next = self.tokens.get(i + 1).map(|t| &t.kind);
                        if matches!(
                            next,
                            Some(
                                TokenKind::ThinArrow
                                    | TokenKind::LBrace
                                    | TokenKind::KwElse
                                    | TokenKind::Comma
                            )
                        ) {
                            return true;
                        }
                        return !has_top_fat_arrow && matches!(next, Some(TokenKind::RBrace));
                    }
                }
                _ => {}
            }
            i += 1;
        }
        false
    }

    fn parse_atom_in(&mut self, ctx: BraceCtx) {
        let Some(kind) = self.peek().cloned() else {
            return;
        };
        match kind {
            TokenKind::Hash => self.parse_attr(),
            TokenKind::KwBitsBang => {
                self.builder.start_node(SyntaxKind::from(KayoSyntaxKind::BitsGroup));
                self.bump();
                if matches!(self.peek(), Some(TokenKind::LBracket)) {
                    self.parse_delim_group(
                        KayoSyntaxKind::BracketGroup,
                        &TokenKind::RBracket,
                        BraceCtx::General,
                    );
                }
                self.builder.finish_node();
            }
            TokenKind::LParen => {
                self.parse_delim_group(KayoSyntaxKind::ParenGroup, &TokenKind::RParen, BraceCtx::General);
            }
            TokenKind::LBracket => {
                self.parse_delim_group(
                    KayoSyntaxKind::BracketGroup,
                    &TokenKind::RBracket,
                    BraceCtx::General,
                );
            }
            TokenKind::LBrace => {
                if self.is_brace_lit_here(ctx) {
                    self.parse_delim_group(
                        KayoSyntaxKind::BraceLit,
                        &TokenKind::RBrace,
                        BraceCtx::General,
                    );
                } else {
                    self.parse_brace_block(BraceCtx::General);
                }
            }
            TokenKind::Lt if self.looks_like_generic_angle_group() => {
                self.parse_angle_group();
            }
            _ => self.bump(),
        }
    }

    fn parse_delim_group(
        &mut self,
        node_kind: KayoSyntaxKind,
        close_tok: &TokenKind,
        ctx: BraceCtx,
    ) {
        if self.depth >= super::MAX_PARSE_DEPTH {
            self.bump();
            return;
        }
        self.depth += 1;
        self.builder.start_node(SyntaxKind::from(node_kind));
        self.bump(); // opening delimiter
        let stop_on_rbrace = *close_tok != TokenKind::RBrace;
        while !self.at_eof() && self.peek() != Some(close_tok) {
            // Resilient recovery: never let an unclosed `(` or `[` swallow an enclosing `}`.
            if stop_on_rbrace && matches!(self.peek(), Some(TokenKind::RBrace)) {
                break;
            }
            self.parse_atom_in(ctx);
        }
        if self.peek() == Some(close_tok) {
            self.bump();
        }
        self.builder.finish_node();
        self.depth -= 1;
    }

    fn parse_angle_group(&mut self) {
        if self.depth >= super::MAX_PARSE_DEPTH {
            self.bump();
            return;
        }
        self.depth += 1;
        self.builder.start_node(SyntaxKind::from(KayoSyntaxKind::AngleGroup));
        self.bump(); // `<`
        while !self.at_eof() && !matches!(self.peek(), Some(TokenKind::Gt)) {
            if matches!(self.peek(), Some(TokenKind::Lt)) && self.looks_like_generic_angle_group() {
                self.parse_angle_group();
            } else if matches!(self.peek(), Some(TokenKind::LParen)) {
                self.parse_delim_group(KayoSyntaxKind::ParenGroup, &TokenKind::RParen, BraceCtx::General);
            } else {
                self.bump();
            }
        }
        if matches!(self.peek(), Some(TokenKind::Gt)) {
            self.bump();
        }
        self.builder.finish_node();
        self.depth -= 1;
    }

    /// Distinguishes `<T, U>` generic type parameter/argument lists from `<` comparison operators.
    fn looks_like_generic_angle_group(&self) -> bool {
        let Some(prev) = self.pos.checked_sub(1).and_then(|i| self.tokens.get(i)) else {
            return false;
        };
        let prev_ok = match &prev.kind {
            TokenKind::Ident(name) => {
                // `fn foo<T>`, `struct Foo<T>`, `enum Bar<T>`, `List<T>`, `unconstrained<T>`
                let starts_upper = name.chars().next().is_some_and(char::is_uppercase);
                let is_decl_name = self
                    .pos
                    .checked_sub(2)
                    .and_then(|i| self.tokens.get(i))
                    .is_some_and(|t| {
                        matches!(
                            t.kind,
                            TokenKind::KwFn | TokenKind::KwStruct | TokenKind::KwEnum
                        )
                    });
                starts_upper || is_decl_name || name == "unconstrained"
            }
            _ => false,
        };
        if !prev_ok {
            return false;
        }
        // Verify balanced `< ... >` contains only type-grammar tokens (never `+`, `==`, `;`, `{`).
        let mut depth = 0usize;
        let mut i = self.pos;
        let mut saw_inner = false;
        while i < self.tokens.len() {
            match &self.tokens[i].kind {
                TokenKind::Lt => depth += 1,
                TokenKind::Gt => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        return saw_inner;
                    }
                }
                TokenKind::Ident(_) | TokenKind::Comma | TokenKind::LParen | TokenKind::RParen => {
                    saw_inner = true;
                }
                _ => return false,
            }
            i += 1;
        }
        false
    }

    /// Determines whether `{` at `self.pos` opens a steerable struct/pattern/variant brace literal
    /// (`BraceLit`) vs. an indented statement/declaration block (`Block`).
    fn is_brace_lit_here(&self, ctx: BraceCtx) -> bool {
        if ctx == BraceCtx::EnumOrStatesBody {
            // Inside `enum { Variant { field: Ty } }` or `states { Waiting { dst: Reg } }`
            return true;
        }
        let Some(prev) = self.pos.checked_sub(1).and_then(|i| self.tokens.get(i)) else {
            return false;
        };
        match &prev.kind {
            // `M::init({ ... })`, `M::run({ ... })`, `f({ ... })`, `is { ... }`, `let { ... }`
            TokenKind::LParen | TokenKind::KwIs | TokenKind::KwLet => true,
            // `new StructName { ... }` or `Enum::Variant { ... }` or `StructPat { ... }`
            TokenKind::Ident(name) => {
                // Reject `match x { ... }`, `if x { ... }`, `for ...` — check token before `name`.
                let prev2 = self.pos.checked_sub(2).and_then(|i| self.tokens.get(i));
                if let Some(p2) = prev2 {
                    match p2.kind {
                        TokenKind::KwNew => return true,
                        TokenKind::ColonColon => return self.brace_looks_like_field_list(),
                        TokenKind::KwStruct
                        | TokenKind::KwEnum
                        | TokenKind::KwTapes
                        | TokenKind::KwEffect
                        | TokenKind::KwTokens
                        | TokenKind::KwMachine
                        | TokenKind::KwRule
                        | TokenKind::KwTest
                        | TokenKind::KwMatch
                        | TokenKind::KwIf
                        | TokenKind::KwElse
                        | TokenKind::KwWhere
                        | TokenKind::KwHandle
                        | TokenKind::KwWith => return false,
                        _ => {}
                    }
                }
                // Capitalized `StructName { field: pat, .. }` in pattern position (before `=>`, `=`, `,`, `)`)
                name.chars().next().is_some_and(char::is_uppercase)
                    && self.brace_looks_like_field_list()
            }
            _ => false,
        }
    }

    fn brace_looks_like_field_list(&self) -> bool {
        // Peek inside `{ ... }`: empty `{}` or `..` or `ident :` / `ident ,` / `ident }`
        let next = self.tokens.get(self.pos + 1).map(|t| &t.kind);
        match next {
            Some(TokenKind::RBrace | TokenKind::DotDot) => true,
            Some(TokenKind::Ident(_)) => matches!(
                self.tokens.get(self.pos + 2).map(|t| &t.kind),
                Some(TokenKind::Colon | TokenKind::Comma | TokenKind::RBrace)
            ),
            _ => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cst_is_lossless_and_recovers_remaining_functions_on_mid_edit_error() {
        let broken = concat!(
            "// header\n",
            "pub fn ok_before(x: Int) -> Int {\n",
            "    x + 1 // trailing\n",
            "}\n\n",
            "pub fn broken_mid_typing(n: Int) -> Result<Int, Str> {\n",
            "    Result::Err(\n",
            "}\n\n",
            "pub fn ok_after(y: U8) -> U8 {\n",
            "    y + 0x01\n",
            "}\n",
        );
        let res = parse_cst(broken);
        assert_eq!(res.root.full_text(), broken, "CST must be 100% lossless even on syntax errors");
        assert!(!res.is_ok(), "broken file must report errors");
        assert!(!res.errors.is_empty());
        // Both healthy sibling functions must survive in partial_program!
        assert_eq!(res.partial_program.items.len(), 2);
    }

    #[test]
    fn cst_distinguishes_nested_unconstrained_calls_from_comparisons() {
        let src = concat!(
            "fn choose() -> List<Option<Int>> { unconstrained<List<Option<Int>>>() }\n",
            "fn below(unconstrained: Int, limit: Int) -> Bool { unconstrained < limit }\n",
        );
        let res = parse_cst(src);
        assert!(res.is_ok(), "errors: {:?}", res.errors);
        assert_eq!(res.root.full_text(), src);
        assert_eq!(res.partial_program.items.len(), 2);
    }

    #[test]
    fn cst_handles_nested_generics_and_shr_without_pending_gt() {
        let src = "fn f(xs: List<Option<Int>>, n: U64) -> U64 {\n    n >> 1\n}\n";
        let res = parse_cst(src);
        assert!(res.is_ok(), "errors: {:?}", res.errors);
        assert_eq!(res.root.full_text(), src);
        assert_eq!(res.partial_program.items.len(), 1);
    }
}
