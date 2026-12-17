//! Byte-oriented outer K syntax parser capturing modules, syntax productions, priorities,
//! associativities, and rule bubbles with exact byte spans.

use kayo_kore::Span;
use serde::{Deserialize, Serialize};

use crate::FrontendError;

const BUBBLE_TERMINATORS: [&str; 6] = [
    "syntax",
    "endmodule",
    "rule",
    "claim",
    "configuration",
    "context",
];

const SENTENCE_BOUNDARIES: [&str; 9] = [
    "syntax",
    "endmodule",
    "rule",
    "claim",
    "configuration",
    "context",
    "imports",
    "module",
    "requires",
];

/// Parsed outer representation of a single `.k` source file.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct OuterFile {
    /// Top-level `requires "..."` directives in source order.
    pub requires: Vec<RequireDirective>,
    /// Modules declared in the file in source order.
    pub modules: Vec<OuterModule>,
}

/// A `requires "path"` file inclusion directive.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RequireDirective {
    /// Unquoted target path.
    pub path: String,
    /// Byte span covering the `requires` directive.
    pub span: Span,
}

/// An outer K attribute entry `key` or `key(value)`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct OuterAttribute {
    /// Attribute key name.
    pub key: String,
    /// Optional attribute value inside `(...)`.
    pub value: Option<String>,
}

/// A K `module NAME ... endmodule` block.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct OuterModule {
    /// Module name.
    pub name: String,
    /// Optional module-level attributes.
    pub attributes: Vec<OuterAttribute>,
    /// Module `imports` declarations.
    pub imports: Vec<ImportDecl>,
    /// Module sentences (syntax declarations, priorities, associativities, lexicals, bubbles).
    pub sentences: Vec<OuterSentence>,
    /// Byte span covering `module` through `endmodule`.
    pub span: Span,
}

/// A module `imports [public|private] MODULE` declaration.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ImportDecl {
    /// Imported module name.
    pub module: String,
    /// `true` for public imports, `false` for private imports.
    pub public: bool,
    /// Byte span of the `imports` declaration.
    pub span: Span,
}

/// A sentence inside an [`OuterModule`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum OuterSentence {
    /// `syntax Sort ::= ...`, `syntax Sort`, or `syntax New = Old`.
    Syntax(SyntaxDecl),
    /// `syntax priority ... > ...` or `syntax priorities ... > ...`.
    Priority(PriorityDecl),
    /// `syntax left|right|non-assoc ...`.
    Associativity(AssociativityDecl),
    /// `syntax lexical Name = r"..."`.
    Lexical(LexicalDecl),
    /// Unparsed inner sentence bubble (`rule`, `claim`, `configuration`, `context`, `context alias`).
    Bubble(RuleBubble),
}

/// A possibly parameterized sort reference in outer K syntax.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SortRef {
    /// Base sort name (for example `Int`, `Exp`, or `#Layout`).
    pub name: String,
    /// Optional sort parameters inside `{...}`.
    pub params: Vec<SortRef>,
}

impl SortRef {
    /// Creates an unparameterized sort reference.
    #[must_use]
    pub fn simple(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            params: Vec::new(),
        }
    }

    /// Formats the sort reference into its canonical name key.
    #[must_use]
    pub fn canonical_name(&self) -> String {
        if self.params.is_empty() {
            return self.name.clone();
        }
        let mut out = self.name.clone();
        out.push('{');
        for (idx, param) in self.params.iter().enumerate() {
            if idx > 0 {
                out.push(',');
            }
            out.push_str(&param.canonical_name());
        }
        out.push('}');
        out
    }
}

/// A `syntax` declaration for a sort.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SyntaxDecl {
    /// Optional LHS binder name (`name:Sort`).
    pub name: Option<String>,
    /// Optional leading sort parameter list `{S, ...}`.
    pub params: Vec<SortRef>,
    /// Declared LHS sort.
    pub sort: SortRef,
    /// Declaration body.
    pub body: SyntaxBody,
    /// Byte span of the `syntax` sentence.
    pub span: Span,
}

/// Right-hand body of a [`SyntaxDecl`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum SyntaxBody {
    /// Empty sort declaration `syntax Sort [attrs]`.
    Sort(Vec<OuterAttribute>),
    /// Priority-ordered blocks of productions `syntax Sort ::= ...`.
    Productions(Vec<PriorityBlock>),
    /// Sort synonym `syntax NewSort = OldSort [attrs]`.
    Synonym {
        /// Referenced target sort.
        target: SortRef,
        /// Optional synonym attributes.
        attributes: Vec<OuterAttribute>,
    },
}

/// Associativity modifier on a priority block or `syntax left|right|non-assoc` sentence.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Associativity {
    /// Left-associative (`left`).
    Left,
    /// Right-associative (`right`).
    Right,
    /// Non-associative (`non-assoc`).
    NonAssoc,
    /// No explicit block associativity.
    Unspecified,
}

/// A `>`-delimited priority group inside `syntax Sort ::= ...`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PriorityBlock {
    /// Optional block-level associativity prefix (`left:`, `right:`, `non-assoc:`).
    pub associativity: Associativity,
    /// `|`-separated productions sharing this priority level.
    pub productions: Vec<SyntaxProduction>,
    /// Byte span of this priority block.
    pub span: Span,
}

/// A single syntax production alternative.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SyntaxProduction {
    /// Sequence of terminals, regex tokens, nonterminals, or user lists.
    pub items: Vec<SyntaxItem>,
    /// Trailing production attributes `[...]`.
    pub attributes: Vec<OuterAttribute>,
    /// Byte span of this production.
    pub span: Span,
}

/// One element of a [`SyntaxProduction`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum SyntaxItem {
    /// Quoted literal terminal `"..."`.
    Terminal(String),
    /// Token regular expression `r"..."`.
    Regex(String),
    /// Nonterminal reference `Sort` or `name:Sort`.
    NonTerminal {
        /// Optional nonterminal binder name.
        name: Option<String>,
        /// Target sort reference.
        sort: SortRef,
    },
    /// User-defined list production `List{Sort, ","}` or `NeList{Sort, ","}`.
    UserList {
        /// Element sort.
        sort: SortRef,
        /// Separator string (may be empty `""`).
        separator: String,
        /// `true` for `NeList`, `false` for `List`.
        non_empty: bool,
    },
}

/// A `syntax priority ... > ...` or `syntax priorities ... > ...` declaration.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PriorityDecl {
    /// Priority groups ordered from highest priority to lowest.
    pub groups: Vec<Vec<String>>,
    /// Byte span of the declaration.
    pub span: Span,
}

/// A `syntax left|right|non-assoc ...` declaration.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AssociativityDecl {
    /// Declared associativity.
    pub associativity: Associativity,
    /// Production labels/tags sharing the associativity.
    pub tags: Vec<String>,
    /// Byte span of the declaration.
    pub span: Span,
}

/// A `syntax lexical Name = r"..."` declaration.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct LexicalDecl {
    /// Lexical macro identifier.
    pub name: String,
    /// Unquoted regex body.
    pub regex: String,
    /// Byte span of the declaration.
    pub span: Span,
}

/// Kind of inner-syntax sentence captured as a bubble.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum BubbleKind {
    /// `rule ...`
    Rule,
    /// `claim ...`
    Claim,
    /// `configuration ...`
    Configuration,
    /// `context ...`
    Context,
    /// `context alias ...`
    ContextAlias,
}

/// An unparsed inner-syntax sentence captured with exact byte spans for parallel parsing and
/// incremental patching.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RuleBubble {
    /// Sentence keyword kind.
    pub kind: BubbleKind,
    /// Optional leading `[label]:` identifier.
    pub label: Option<String>,
    /// Primary body text (before top-level `requires` / `ensures` clauses).
    pub body: String,
    /// Byte span of `body` within the source buffer.
    pub body_span: Span,
    /// Optional `requires ...` side condition text.
    pub requires: Option<String>,
    /// Byte span of `requires`, if present.
    pub requires_span: Option<Span>,
    /// Optional `ensures ...` postcondition text.
    pub ensures: Option<String>,
    /// Byte span of `ensures`, if present.
    pub ensures_span: Option<Span>,
    /// Complete unsplit content between `[label]:` and trailing `[attrs]`.
    pub raw_content: String,
    /// Byte span of `raw_content` within the source buffer.
    pub content_span: Span,
    /// Trailing `[...]` attributes attached to this sentence.
    pub attributes: Vec<OuterAttribute>,
    /// Full byte span from sentence keyword through trailing attributes.
    pub span: Span,
}

/// Parses an outer K source file into its [`OuterFile`] AST.
///
/// # Errors
/// Returns [`FrontendError::Parse`] if the source contains malformed outer K syntax,
/// unterminated comments or string literals, or invalid declarations.
pub fn parse_outer_file(source: &str) -> Result<OuterFile, FrontendError> {
    let mut parser = OuterParser::new(source, 0, source.len())?;
    parser.parse_file()
}

/// Parses a K source file (`.k` or literate Markdown `.md`) into its [`OuterFile`] AST.
///
/// When `path_or_name` ends with `.md`, fenced ```` ```k ```` code blocks are extracted via
/// [`crate::builtin::extract_literate_k`] while preserving exact byte offsets and line numbers.
///
/// # Errors
/// Returns [`FrontendError::Parse`] if the source contains malformed outer K syntax,
/// unterminated comments or string literals, or invalid declarations.
pub fn parse_k_source(path_or_name: &str, source: &str) -> Result<OuterFile, FrontendError> {
    if crate::builtin::is_markdown_k_path(path_or_name) {
        let extracted = crate::builtin::extract_literate_k(source);
        parse_outer_file(&extracted)
    } else {
        parse_outer_file(source)
    }
}

struct OuterParser<'a> {
    source: &'a str,
    bytes: &'a [u8],
    offset: usize,
    end: usize,
    last_start: usize,
}

impl<'a> OuterParser<'a> {
    fn new(source: &'a str, offset: usize, end: usize) -> Result<Self, FrontendError> {
        if u32::try_from(source.len()).is_err() {
            return Err(FrontendError::Parse(
                "source file exceeds 4 GiB span limit".to_owned(),
            ));
        }
        Ok(Self {
            source,
            bytes: source.as_bytes(),
            offset,
            end,
            last_start: offset,
        })
    }

    fn subparser(&self, offset: usize, end: usize) -> Self {
        Self {
            source: self.source,
            bytes: self.bytes,
            offset,
            end,
            last_start: offset,
        }
    }

    fn parse_file(&mut self) -> Result<OuterFile, FrontendError> {
        let mut requires = Vec::new();
        let mut modules = Vec::new();
        while !self.done() {
            self.skip_trivia()?;
            if self.done() {
                break;
            }
            if self.consume_word("requires") {
                let start = self.last_start;
                let path = self.parse_quoted_string()?;
                requires.push(RequireDirective {
                    path,
                    span: make_span(start, self.offset),
                });
            } else if self.peek_word("module") {
                modules.push(self.parse_module()?);
            } else {
                return Err(self.error("expected `requires` or `module`"));
            }
        }
        Ok(OuterFile { requires, modules })
    }

    fn parse_module(&mut self) -> Result<OuterModule, FrontendError> {
        self.expect_word("module")?;
        let start = self.last_start;
        let name = self.parse_module_name()?;
        let attributes = if self.peek_char_after_trivia()? == Some('[') {
            self.parse_attributes()?
        } else {
            Vec::new()
        };
        let module_is_private = attributes.iter().any(|attr| attr.key == "private");
        let mut imports = Vec::new();
        let mut sentences = Vec::new();

        loop {
            self.skip_trivia()?;
            if self.consume_word("endmodule") {
                return Ok(OuterModule {
                    name,
                    attributes,
                    imports,
                    sentences,
                    span: make_span(start, self.offset),
                });
            }
            if self.done() {
                return Err(self.error("expected `endmodule`"));
            }
            if self.peek_word("imports") {
                if !sentences.is_empty() {
                    return Err(self.error("unexpected `imports` after module sentences"));
                }
                imports.push(self.parse_import(module_is_private)?);
                continue;
            }
            sentences.push(self.parse_sentence()?);
        }
    }

    fn parse_import(&mut self, module_is_private: bool) -> Result<ImportDecl, FrontendError> {
        self.expect_word("imports")?;
        let start = self.last_start;
        self.skip_trivia()?;
        let public = if self.consume_word("public") {
            true
        } else if self.consume_word("private") {
            false
        } else {
            !module_is_private
        };
        let module = self.parse_module_name()?;
        Ok(ImportDecl {
            module,
            public,
            span: make_span(start, self.offset),
        })
    }

    fn parse_sentence(&mut self) -> Result<OuterSentence, FrontendError> {
        self.skip_trivia()?;
        if self.peek_word("syntax") {
            self.parse_syntax_sentence()
        } else {
            self.parse_bubble_sentence()
        }
    }

    fn parse_syntax_sentence(&mut self) -> Result<OuterSentence, FrontendError> {
        self.expect_word("syntax")?;
        let start = self.last_start;
        if self.consume_word("priority") || self.consume_word("priorities") {
            let (groups, end) = self.parse_priority_groups();
            return Ok(OuterSentence::Priority(PriorityDecl {
                groups,
                span: make_span(start, end),
            }));
        }
        if let Some(associativity) = self.consume_associativity() {
            let (tags, end) = self.parse_raw_words();
            return Ok(OuterSentence::Associativity(AssociativityDecl {
                associativity,
                tags,
                span: make_span(start, end),
            }));
        }
        if self.consume_word("lexical") {
            let name = self.parse_word()?;
            self.expect_char('=')?;
            let regex = self.parse_regex_literal()?;
            return Ok(OuterSentence::Lexical(LexicalDecl {
                name,
                regex,
                span: make_span(start, self.offset),
            }));
        }

        let params = if self.peek_char_after_trivia()? == Some('{') {
            self.parse_sort_list('{', '}')?
        } else {
            Vec::new()
        };
        let (name, sort) = self.parse_sort_with_optional_name()?;
        let sort_end = self.offset;
        self.skip_trivia()?;
        let (body, end) = if self.consume("::=") {
            let blocks = self.parse_priority_blocks()?;
            (SyntaxBody::Productions(blocks), self.offset)
        } else if self.consume("=") {
            let (_, target) = self.parse_sort_with_optional_name()?;
            let attributes = if self.peek_char_after_trivia()? == Some('[') {
                self.parse_attributes()?
            } else {
                Vec::new()
            };
            (SyntaxBody::Synonym { target, attributes }, self.offset)
        } else if self.peek_char_after_trivia()? == Some('[') {
            let attributes = self.parse_attributes()?;
            (SyntaxBody::Sort(attributes), self.offset)
        } else {
            (SyntaxBody::Sort(Vec::new()), sort_end)
        };
        let name = if matches!(&body, SyntaxBody::Synonym { .. }) {
            None
        } else {
            name
        };
        Ok(OuterSentence::Syntax(SyntaxDecl {
            name,
            params,
            sort,
            body,
            span: make_span(start, end),
        }))
    }

    fn parse_priority_blocks(&mut self) -> Result<Vec<PriorityBlock>, FrontendError> {
        let mut blocks = Vec::new();
        loop {
            self.skip_trivia()?;
            let start = self.offset;
            let saved = self.offset;
            let associativity = self
                .consume_associativity()
                .unwrap_or(Associativity::Unspecified);
            if associativity != Associativity::Unspecified {
                if self.peek_char_after_trivia()? == Some(':') {
                    self.expect_char(':')?;
                } else {
                    self.offset = saved;
                }
            }
            let associativity = if self.offset == saved {
                Associativity::Unspecified
            } else {
                associativity
            };

            let mut productions = Vec::new();
            loop {
                productions.push(self.parse_production()?);
                if self.peek_char_after_trivia()? == Some('|') {
                    self.expect_char('|')?;
                    continue;
                }
                break;
            }
            let end = self.offset;
            blocks.push(PriorityBlock {
                associativity,
                productions,
                span: make_span(start, end),
            });
            if self.peek_char_after_trivia()? != Some('>') {
                break;
            }
            self.expect_char('>')?;
        }
        Ok(blocks)
    }

    fn parse_production(&mut self) -> Result<SyntaxProduction, FrontendError> {
        self.skip_trivia()?;
        let start = self.offset;
        let mut items = Vec::new();
        let mut function_style = false;

        while !self.done() {
            let before_trivia = self.offset;
            self.skip_trivia()?;
            if self.at_sentence_boundary() {
                self.offset = before_trivia;
                break;
            }
            if function_style
                && !matches!(self.peek_char(), Some('|' | '>' | '[') | None)
            {
                return Err(self.error("function-style production cannot be followed by more items"));
            }
            match self.peek_char() {
                Some('|' | '>' | '[') | None => {
                    self.offset = before_trivia;
                    break;
                }
                Some('"') => items.push(SyntaxItem::Terminal(self.parse_quoted_string()?)),
                Some('(') => self.parse_parenthesized_items(&mut items)?,
                _ if self.peek_user_list("List") || self.peek_user_list("NeList") => {
                    items.push(self.parse_user_list()?);
                }
                _ if self.peek_regex() => {
                    items.push(SyntaxItem::Regex(self.parse_regex_literal()?));
                }
                _ => {
                    function_style = self.parse_nonterminal_or_func_item(&mut items)?;
                }
            }
        }

        if items.is_empty() {
            return Err(self.error("expected a syntax production"));
        }
        let attributes = if self.peek_char_after_trivia()? == Some('[') {
            self.parse_attributes()?
        } else {
            Vec::new()
        };
        Ok(SyntaxProduction {
            items,
            attributes,
            span: make_span(start, self.offset),
        })
    }

    fn parse_parenthesized_items(
        &mut self,
        items: &mut Vec<SyntaxItem>,
    ) -> Result<(), FrontendError> {
        self.expect_char('(')?;
        items.push(SyntaxItem::Terminal("(".to_owned()));
        let arguments = self.parse_nonterminals_until(')')?;
        if arguments.is_empty() {
            return Err(self.error("parenthesized production requires at least one sort"));
        }
        for (idx, arg) in arguments.into_iter().enumerate() {
            if idx > 0 {
                items.push(SyntaxItem::Terminal(",".to_owned()));
            }
            items.push(arg);
        }
        items.push(SyntaxItem::Terminal(")".to_owned()));
        Ok(())
    }

    fn parse_user_list(&mut self) -> Result<SyntaxItem, FrontendError> {
        let non_empty = self.consume_word("NeList");
        if !non_empty {
            self.expect_word("List")?;
        }
        self.expect_char('{')?;
        self.skip_trivia()?;
        let sort_start = self.offset;
        let sort_name = self.parse_word()?;
        if !is_sort_name(&sort_name) {
            return Err(self.error_at(sort_start, "invalid list element sort name"));
        }
        self.expect_char(',')?;
        let separator = self.parse_quoted_string()?;
        self.expect_char('}')?;
        Ok(SyntaxItem::UserList {
            sort: SortRef::simple(sort_name),
            separator,
            non_empty,
        })
    }

    fn parse_nonterminal_or_func_item(
        &mut self,
        items: &mut Vec<SyntaxItem>,
    ) -> Result<bool, FrontendError> {
        let ident_start = self.offset;
        let first = self.parse_word()?;
        let after_first = self.offset;
        self.skip_trivia()?;
        if self.consume(":") {
            if !is_outer_identifier(&first) {
                return Err(self.error_at(ident_start, "invalid nonterminal name"));
            }
            items.push(SyntaxItem::NonTerminal {
                name: Some(first),
                sort: self.parse_sort()?,
            });
            Ok(false)
        } else if self.consume("(") {
            if !items.is_empty() {
                return Err(
                    self.error_at(ident_start, "function-style production must be standalone")
                );
            }
            if !is_outer_identifier(&first) {
                return Err(self.error_at(ident_start, "invalid function-style production name"));
            }
            items.push(SyntaxItem::Terminal(first));
            items.push(SyntaxItem::Terminal("(".to_owned()));
            let args = self.parse_nonterminals_until(')')?;
            for (idx, arg) in args.into_iter().enumerate() {
                if idx > 0 {
                    items.push(SyntaxItem::Terminal(",".to_owned()));
                }
                items.push(arg);
            }
            items.push(SyntaxItem::Terminal(")".to_owned()));
            Ok(true)
        } else {
            self.offset = after_first;
            let sort = self.finish_sort(ident_start, first)?;
            items.push(SyntaxItem::NonTerminal { name: None, sort });
            Ok(false)
        }
    }

    fn parse_bubble_sentence(&mut self) -> Result<OuterSentence, FrontendError> {
        let (kind, start) = self.consume_bubble_keyword()?;
        let (content_start, content_end) = self.scan_bubble_span()?;
        let raw = &self.source[content_start..content_end];
        let (label, after_label_offset) = split_leading_label(raw);
        let body_region_start = content_start + after_label_offset;
        let after_label = &self.source[body_region_start..content_end];

        let (raw_content, attributes, trimmed_end) =
            self.split_trailing_attributes(after_label, body_region_start);
        let content_span = trim_span(self.source, body_region_start, trimmed_end);
        let clauses = split_rule_clauses(self.source, content_span);

        Ok(OuterSentence::Bubble(RuleBubble {
            kind,
            label,
            body: self.source[clauses.body.start as usize..clauses.body.end as usize].to_owned(),
            body_span: clauses.body,
            requires: clauses.requires.map(|sp| {
                self.source[sp.start as usize..sp.end as usize].to_owned()
            }),
            requires_span: clauses.requires,
            ensures: clauses.ensures.map(|sp| {
                self.source[sp.start as usize..sp.end as usize].to_owned()
            }),
            ensures_span: clauses.ensures,
            raw_content,
            content_span,
            attributes,
            span: make_span(start, content_end),
        }))
    }

    fn consume_bubble_keyword(&mut self) -> Result<(BubbleKind, usize), FrontendError> {
        if self.consume_word("rule") {
            Ok((BubbleKind::Rule, self.last_start))
        } else if self.consume_word("claim") {
            Ok((BubbleKind::Claim, self.last_start))
        } else if self.consume_word("configuration") {
            Ok((BubbleKind::Configuration, self.last_start))
        } else if self.consume_word("context") {
            let start = self.last_start;
            let saved = self.offset;
            if self.consume_word("alias") {
                Ok((BubbleKind::ContextAlias, start))
            } else {
                self.offset = saved;
                Ok((BubbleKind::Context, start))
            }
        } else {
            Err(self.error("expected a K sentence"))
        }
    }

    fn scan_bubble_span(&mut self) -> Result<(usize, usize), FrontendError> {
        let mut content_start: Option<usize> = None;
        let mut content_end = self.offset;

        loop {
            self.skip_trivia()?;
            if self.done() {
                break;
            }
            if self.at_bubble_terminator() {
                break;
            }
            let token_start = self.offset;
            content_start.get_or_insert(token_start);
            if self.bytes[self.offset] == b'"' {
                self.skip_quoted_literal()?;
            } else {
                while self.offset < self.end {
                    let b = self.bytes[self.offset];
                    if is_ascii_ws(b)
                        || b == b'"'
                        || self.bytes[self.offset..self.end].starts_with(b"//")
                        || self.bytes[self.offset..self.end].starts_with(b"/*")
                    {
                        break;
                    }
                    self.offset += 1;
                }
            }
            content_end = self.offset;
        }

        let start = content_start.unwrap_or(content_end);
        Ok((start, content_end))
    }

    fn skip_quoted_literal(&mut self) -> Result<(), FrontendError> {
        self.offset += 1;
        while self.offset < self.end {
            match self.bytes[self.offset] {
                b'\\' => {
                    self.offset = (self.offset + 2).min(self.end);
                }
                b'"' => {
                    self.offset += 1;
                    return Ok(());
                }
                b'\n' | b'\r' => {
                    return Err(self.error("unterminated string literal in bubble"));
                }
                _ => {
                    self.offset += 1;
                }
            }
        }
        Err(self.error("unterminated string literal in bubble"))
    }

    fn split_trailing_attributes(
        &self,
        raw: &str,
        raw_start: usize,
    ) -> (String, Vec<OuterAttribute>, usize) {
        for idx in code_bracket_offsets(raw).into_iter().rev() {
            let mut sub = self.subparser(raw_start + idx, raw_start + raw.len());
            if let Ok(attrs) = sub.parse_attributes()
                && sub.skip_trivia().is_ok()
                && sub.done()
            {
                let trimmed = raw[..idx].trim_end();
                return (trimmed.to_owned(), attrs, raw_start + trimmed.len());
            }
        }
        let trimmed = raw.trim_end();
        (trimmed.to_owned(), Vec::new(), raw_start + trimmed.len())
    }

    fn parse_attributes(&mut self) -> Result<Vec<OuterAttribute>, FrontendError> {
        self.expect_char('[')?;
        let mut attrs = Vec::new();
        loop {
            self.skip_trivia()?;
            if self.consume("]") {
                break;
            }
            let key = self.parse_unrestricted_word()?;
            if !is_attribute_key(&key) {
                return Err(self.error(format!("invalid attribute key `{key}`")));
            }
            self.skip_trivia()?;
            let value = if self.consume("(") {
                Some(self.parse_attribute_value()?)
            } else {
                None
            };
            attrs.push(OuterAttribute { key, value });
            self.skip_trivia()?;
            if self.consume(",") {
                continue;
            }
            self.expect_char(']')?;
            break;
        }
        Ok(attrs)
    }

    fn parse_attribute_value(&mut self) -> Result<String, FrontendError> {
        if self.peek_char() == Some('"') {
            let val = self.parse_quoted_string()?;
            self.skip_trivia()?;
            self.expect_raw(')')?;
            return Ok(val);
        }
        let start = self.offset;
        let mut depth = 1_usize;
        while let Some(ch) = self.bump() {
            match ch {
                '"' => return Err(self.error("quote inside unquoted attribute value")),
                '\n' | '\r' => return Err(self.error("newline inside unquoted attribute value")),
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if depth == 0 {
                        return Ok(self.source[start..self.offset - 1].to_owned());
                    }
                }
                _ => {}
            }
        }
        Err(self.error("unterminated attribute value"))
    }

    fn parse_sort(&mut self) -> Result<SortRef, FrontendError> {
        self.skip_trivia()?;
        let start = self.offset;
        let name = self.parse_word()?;
        self.finish_sort(start, name)
    }

    fn parse_sort_with_optional_name(&mut self) -> Result<(Option<String>, SortRef), FrontendError> {
        self.skip_trivia()?;
        let start = self.offset;
        let first = self.parse_word()?;
        let after_first = self.offset;
        self.skip_trivia()?;
        if self.starts_with(":") && !self.starts_with("::=") {
            self.expect_raw(':')?;
            if !is_outer_identifier(&first) {
                return Err(self.error_at(start, "invalid nonterminal name"));
            }
            Ok((Some(first), self.parse_sort()?))
        } else {
            self.offset = after_first;
            Ok((None, self.finish_sort(start, first)?))
        }
    }

    fn finish_sort(&mut self, start: usize, name: String) -> Result<SortRef, FrontendError> {
        if !is_sort_name(&name) {
            return Err(self.error_at(start, format!("invalid sort name `{name}`")));
        }
        let params = if self.peek_char_after_trivia()? == Some('{') {
            self.parse_sort_list('{', '}')?
        } else {
            Vec::new()
        };
        Ok(SortRef { name, params })
    }

    fn parse_sort_list(&mut self, open: char, close: char) -> Result<Vec<SortRef>, FrontendError> {
        self.expect_char(open)?;
        let mut sorts = Vec::new();
        self.skip_trivia()?;
        if self.peek_char() == Some(close) {
            return Err(self.error("sort parameter list cannot be empty"));
        }
        loop {
            sorts.push(self.parse_sort()?);
            self.skip_trivia()?;
            if self.peek_char() == Some(close) {
                self.bump();
                break;
            }
            self.expect_char(',')?;
        }
        Ok(sorts)
    }

    fn parse_nonterminals_until(&mut self, close: char) -> Result<Vec<SyntaxItem>, FrontendError> {
        let mut items = Vec::new();
        self.skip_trivia()?;
        if self.peek_char() == Some(close) {
            self.bump();
            return Ok(items);
        }
        loop {
            self.skip_trivia()?;
            let ident_start = self.offset;
            let first = self.parse_word()?;
            let after_first = self.offset;
            self.skip_trivia()?;
            let (name, sort) = if self.consume(":") {
                if !is_outer_identifier(&first) {
                    return Err(self.error_at(ident_start, "invalid nonterminal name"));
                }
                (Some(first), self.parse_sort()?)
            } else {
                self.offset = after_first;
                (None, self.finish_sort(ident_start, first)?)
            };
            items.push(SyntaxItem::NonTerminal { name, sort });
            self.skip_trivia()?;
            if self.peek_char() == Some(close) {
                self.bump();
                break;
            }
            self.expect_char(',')?;
        }
        Ok(items)
    }

    fn parse_priority_groups(&mut self) -> (Vec<Vec<String>>, usize) {
        let mut groups = vec![Vec::new()];
        let mut last_end = self.offset;
        while let Some((run, end)) = self.peek_whitespace_run() {
            if BUBBLE_TERMINATORS.contains(&run) {
                break;
            }
            self.offset = end;
            last_end = end;
            if run == ">" {
                groups.push(Vec::new());
            } else if let Some(group) = groups.last_mut() {
                group.push(run.to_owned());
            }
        }
        (groups, last_end)
    }

    fn parse_raw_words(&mut self) -> (Vec<String>, usize) {
        let mut words = Vec::new();
        let mut last_end = self.offset;
        while let Some((run, end)) = self.peek_whitespace_run() {
            if BUBBLE_TERMINATORS.contains(&run) {
                break;
            }
            words.push(run.to_owned());
            self.offset = end;
            last_end = end;
        }
        (words, last_end)
    }

    fn peek_whitespace_run(&mut self) -> Option<(&'a str, usize)> {
        if self.skip_trivia().is_err() {
            return None;
        }
        let start = self.offset;
        let mut end = start;
        while end < self.end {
            let b = self.bytes[end];
            if is_ascii_ws(b)
                || self.bytes[end..self.end].starts_with(b"//")
                || self.bytes[end..self.end].starts_with(b"/*")
            {
                break;
            }
            end += 1;
        }
        (start < end).then(|| (&self.source[start..end], end))
    }

    fn parse_quoted_string(&mut self) -> Result<String, FrontendError> {
        self.skip_trivia()?;
        self.expect_raw('"')?;
        let mut out = String::new();
        while let Some(ch) = self.bump() {
            match ch {
                '"' => return Ok(out),
                '\n' | '\r' => return Err(self.error("newline inside string literal")),
                '\\' => out.push(self.parse_string_escape()?),
                other => out.push(other),
            }
        }
        Err(self.error("unterminated string literal"))
    }

    fn parse_string_escape(&mut self) -> Result<char, FrontendError> {
        let Some(esc) = self.bump() else {
            return Err(self.error("unterminated escape sequence"));
        };
        match esc {
            '"' => Ok('"'),
            '\\' => Ok('\\'),
            'n' => Ok('\n'),
            'r' => Ok('\r'),
            't' => Ok('\t'),
            'f' => Ok('\u{000C}'),
            'x' => self.parse_hex_escape(2),
            'u' => self.parse_hex_escape(4),
            'U' => self.parse_hex_escape(8),
            other => Err(self.error(format!("invalid escape `\\{other}` in string literal"))),
        }
    }

    fn parse_hex_escape(&mut self, digits: usize) -> Result<char, FrontendError> {
        let mut val = 0_u32;
        for _ in 0..digits {
            let Some(digit) = self.bump().and_then(|c| c.to_digit(16)) else {
                return Err(self.error("invalid hexadecimal escape sequence"));
            };
            val = val * 16 + digit;
        }
        char::from_u32(val).ok_or_else(|| self.error("escape does not name a valid Unicode scalar"))
    }

    fn parse_regex_literal(&mut self) -> Result<String, FrontendError> {
        self.skip_trivia()?;
        if !self.consume("r") {
            return Err(self.error("expected regex literal `r\"...\"`"));
        }
        self.parse_quoted_string()
    }

    fn parse_word(&mut self) -> Result<String, FrontendError> {
        self.skip_trivia()?;
        if self.at_sentence_boundary() {
            return Err(self.error("expected identifier"));
        }
        self.parse_unrestricted_word()
    }

    fn parse_unrestricted_word(&mut self) -> Result<String, FrontendError> {
        self.skip_trivia()?;
        let start = self.offset;
        while !self.done() && !self.at_word_boundary(self.offset) {
            self.bump();
        }
        if start == self.offset {
            Err(self.error("expected identifier"))
        } else {
            Ok(self.source[start..self.offset].to_owned())
        }
    }

    fn parse_module_name(&mut self) -> Result<String, FrontendError> {
        self.skip_trivia()?;
        let start = self.offset;
        let name = self.parse_unrestricted_word()?;
        if is_module_name(&name) {
            Ok(name)
        } else {
            Err(self.error_at(start, format!("invalid module name `{name}`")))
        }
    }

    fn consume_associativity(&mut self) -> Option<Associativity> {
        if self.consume_word("left") {
            Some(Associativity::Left)
        } else if self.consume_word("right") {
            Some(Associativity::Right)
        } else if self.consume_word("non-assoc") {
            Some(Associativity::NonAssoc)
        } else {
            None
        }
    }

    fn expect_word(&mut self, word: &str) -> Result<(), FrontendError> {
        self.skip_trivia()?;
        if self.consume_word(word) {
            Ok(())
        } else {
            Err(self.error(format!("expected `{word}`")))
        }
    }

    fn consume_word(&mut self, word: &str) -> bool {
        let saved = self.offset;
        if self.skip_trivia().is_err() {
            self.offset = saved;
            return false;
        }
        if self.word_at(self.offset, word) {
            self.last_start = self.offset;
            self.offset += word.len();
            true
        } else {
            self.offset = saved;
            false
        }
    }

    fn peek_word(&mut self, word: &str) -> bool {
        let saved = self.offset;
        let ok = self.consume_word(word);
        self.offset = saved;
        ok
    }

    fn peek_regex(&mut self) -> bool {
        let saved = self.offset;
        let _ = self.skip_trivia();
        let ok = self.starts_with("r\"");
        self.offset = saved;
        ok
    }

    fn peek_user_list(&mut self, name: &str) -> bool {
        let saved = self.offset;
        let ok = self.consume_word(name)
            && self.peek_char_after_trivia().ok().flatten() == Some('{');
        self.offset = saved;
        ok
    }

    fn at_sentence_boundary(&self) -> bool {
        SENTENCE_BOUNDARIES
            .iter()
            .any(|word| self.word_at(self.offset, word))
    }

    fn at_bubble_terminator(&self) -> bool {
        BUBBLE_TERMINATORS.iter().any(|word| {
            self.source[self.offset..self.end].starts_with(word)
                && self.at_bubble_terminator_boundary(self.offset + word.len())
        })
    }

    fn at_bubble_terminator_boundary(&self, offset: usize) -> bool {
        if offset >= self.end {
            return true;
        }
        let rest = &self.bytes[offset..self.end];
        is_ascii_ws(rest[0]) || rest.starts_with(b"//") || rest.starts_with(b"/*")
    }

    fn word_at(&self, offset: usize, word: &str) -> bool {
        self.source[offset..self.end].starts_with(word) && self.at_word_boundary(offset + word.len())
    }

    fn at_word_boundary(&self, offset: usize) -> bool {
        if offset >= self.end {
            return true;
        }
        let rest = &self.bytes[offset..self.end];
        if rest.starts_with(b"//") || rest.starts_with(b"/*") {
            return true;
        }
        matches!(
            rest[0],
            b' ' | b'\t'
                | b'\n'
                | b'\r'
                | 0x0b
                | 0x0c
                | b'{'
                | b'}'
                | b'('
                | b')'
                | b'['
                | b']'
                | b','
                | b'|'
                | b'>'
                | b'='
                | b':'
                | b'"'
        )
    }

    fn expect_char(&mut self, ch: char) -> Result<(), FrontendError> {
        self.skip_trivia()?;
        self.expect_raw(ch)
    }

    fn expect_raw(&mut self, ch: char) -> Result<(), FrontendError> {
        if self.peek_char() == Some(ch) {
            self.bump();
            Ok(())
        } else {
            Err(self.error(format!("expected `{ch}`")))
        }
    }

    fn consume(&mut self, text: &str) -> bool {
        if self.starts_with(text) {
            self.last_start = self.offset;
            self.offset += text.len();
            true
        } else {
            false
        }
    }

    fn skip_trivia(&mut self) -> Result<(), FrontendError> {
        loop {
            while self.offset < self.end && is_ascii_ws(self.bytes[self.offset]) {
                self.offset += 1;
            }
            let rem = &self.bytes[self.offset..self.end];
            if rem.starts_with(b"//") {
                self.offset += 2;
                while self.offset < self.end
                    && self.bytes[self.offset] != b'\n'
                    && self.bytes[self.offset] != b'\r'
                {
                    self.offset += 1;
                }
            } else if rem.starts_with(b"/*") {
                self.offset += 2;
                let mut closed = false;
                while self.offset + 1 < self.end {
                    if self.bytes[self.offset] == b'*' && self.bytes[self.offset + 1] == b'/' {
                        self.offset += 2;
                        closed = true;
                        break;
                    }
                    self.offset += 1;
                }
                if !closed {
                    return Err(self.error("unterminated block comment"));
                }
            } else {
                return Ok(());
            }
        }
    }

    fn peek_char_after_trivia(&mut self) -> Result<Option<char>, FrontendError> {
        let saved = self.offset;
        self.skip_trivia()?;
        let ch = self.peek_char();
        self.offset = saved;
        Ok(ch)
    }

    fn starts_with(&self, text: &str) -> bool {
        self.source[self.offset..self.end].starts_with(text)
    }

    fn peek_char(&self) -> Option<char> {
        self.source[self.offset..self.end].chars().next()
    }

    fn bump(&mut self) -> Option<char> {
        let ch = self.peek_char()?;
        self.offset += ch.len_utf8();
        Some(ch)
    }

    const fn done(&self) -> bool {
        self.offset >= self.end
    }

    fn error(&self, message: impl AsRef<str>) -> FrontendError {
        self.error_at(self.offset, message)
    }

    fn error_at(&self, offset: usize, message: impl AsRef<str>) -> FrontendError {
        let (line, col) = line_col(self.source, offset);
        FrontendError::Parse(format!("{} at {line}:{col}", message.as_ref()))
    }
}

struct SplitClauses {
    body: Span,
    requires: Option<Span>,
    ensures: Option<Span>,
}

fn split_rule_clauses(source: &str, content_span: Span) -> SplitClauses {
    let start = content_span.start as usize;
    let end = content_span.end as usize;
    let bytes = source.as_bytes();
    let mut requires_kw: Option<usize> = None;
    let mut ensures_kw: Option<usize> = None;

    let mut idx = start;
    while idx < end {
        if bytes[idx..end].starts_with(b"//") {
            idx += 2;
            while idx < end && bytes[idx] != b'\n' && bytes[idx] != b'\r' {
                idx += 1;
            }
            continue;
        }
        if bytes[idx..end].starts_with(b"/*") {
            idx += 2;
            while idx + 1 < end && !(bytes[idx] == b'*' && bytes[idx + 1] == b'/') {
                idx += 1;
            }
            idx = (idx + 2).min(end);
            continue;
        }
        if bytes[idx] == b'"' {
            idx += 1;
            while idx < end {
                if bytes[idx] == b'\\' {
                    idx = (idx + 2).min(end);
                } else if bytes[idx] == b'"' {
                    idx += 1;
                    break;
                } else {
                    idx += 1;
                }
            }
            continue;
        }
        let prev_is_boundary = idx == start || is_clause_boundary(bytes[idx - 1]);
        if prev_is_boundary {
            if requires_kw.is_none()
                && ensures_kw.is_none()
                && matches_clause_word(bytes, idx, end, b"requires")
            {
                requires_kw = Some(idx);
                idx += b"requires".len();
                continue;
            }
            if ensures_kw.is_none() && matches_clause_word(bytes, idx, end, b"ensures") {
                ensures_kw = Some(idx);
                idx += b"ensures".len();
                continue;
            }
        }
        idx += 1;
    }

    match (requires_kw, ensures_kw) {
        (None, None) => SplitClauses {
            body: content_span,
            requires: None,
            ensures: None,
        },
        (Some(req), None) => SplitClauses {
            body: trim_span(source, start, req),
            requires: Some(trim_span(source, req + b"requires".len(), end)),
            ensures: None,
        },
        (None, Some(ens)) => SplitClauses {
            body: trim_span(source, start, ens),
            requires: None,
            ensures: Some(trim_span(source, ens + b"ensures".len(), end)),
        },
        (Some(req), Some(ens)) => SplitClauses {
            body: trim_span(source, start, req),
            requires: Some(trim_span(source, req + b"requires".len(), ens)),
            ensures: Some(trim_span(source, ens + b"ensures".len(), end)),
        },
    }
}

fn matches_clause_word(bytes: &[u8], idx: usize, end: usize, word: &[u8]) -> bool {
    let after = idx + word.len();
    bytes[idx..end].starts_with(word) && (after == end || is_clause_boundary(bytes[after]))
}

const fn is_clause_boundary(b: u8) -> bool {
    is_ascii_ws(b) || matches!(b, b'(' | b')' | b'[' | b']' | b'{' | b'}' | b';')
}

fn split_leading_label(raw: &str) -> (Option<String>, usize) {
    let bytes = raw.as_bytes();
    let mut i = 0_usize;
    while i < bytes.len() && is_ascii_ws(bytes[i]) {
        i += 1;
    }
    if i >= bytes.len() || bytes[i] != b'[' {
        return (None, 0);
    }
    i += 1;
    while i < bytes.len() && is_ascii_ws(bytes[i]) {
        i += 1;
    }
    let label_start = i;
    while i < bytes.len()
        && !is_ascii_ws(bytes[i])
        && bytes[i] != b']'
        && bytes[i] != b'['
    {
        i += 1;
    }
    let label_end = i;
    if label_start == label_end {
        return (None, 0);
    }
    while i < bytes.len() && is_ascii_ws(bytes[i]) {
        i += 1;
    }
    if i >= bytes.len() || bytes[i] != b']' {
        return (None, 0);
    }
    i += 1;
    while i < bytes.len() && is_ascii_ws(bytes[i]) {
        i += 1;
    }
    if i >= bytes.len() || bytes[i] != b':' {
        return (None, 0);
    }
    i += 1;
    while i < bytes.len() && is_ascii_ws(bytes[i]) {
        i += 1;
    }
    (Some(raw[label_start..label_end].to_owned()), i)
}

fn code_bracket_offsets(raw: &str) -> Vec<usize> {
    let bytes = raw.as_bytes();
    let mut offsets = Vec::new();
    let mut i = 0_usize;
    while i < bytes.len() {
        if bytes[i..].starts_with(b"//") {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' && bytes[i] != b'\r' {
                i += 1;
            }
            continue;
        }
        if bytes[i..].starts_with(b"/*") {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            i = (i + 2).min(bytes.len());
            continue;
        }
        if bytes[i] == b'"' {
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    i = (i + 2).min(bytes.len());
                } else if bytes[i] == b'"' {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        if bytes[i] == b'[' {
            offsets.push(i);
        }
        i += 1;
    }
    offsets
}

fn trim_span(source: &str, mut start: usize, mut end: usize) -> Span {
    let bytes = source.as_bytes();
    while start < end && is_ascii_ws(bytes[start]) {
        start += 1;
    }
    while end > start && is_ascii_ws(bytes[end - 1]) {
        end -= 1;
    }
    make_span(start, end)
}

fn make_span(start: usize, end: usize) -> Span {
    Span::new(
        u32::try_from(start).expect("start offset fits in u32"),
        u32::try_from(end).expect("end offset fits in u32"),
    )
}

const fn is_ascii_ws(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | b'\r' | 0x0b | 0x0c)
}

fn is_outer_identifier(ident: &str) -> bool {
    let ident = ident.strip_prefix('#').unwrap_or(ident);
    let mut chars = ident.chars();
    chars.next().is_some_and(|c| c.is_ascii_alphabetic())
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn is_sort_name(name: &str) -> bool {
    if name.chars().all(|c| c.is_ascii_digit()) && !name.is_empty() {
        return true;
    }
    let body = name.strip_prefix('#').unwrap_or(name);
    let mut chars = body.chars();
    chars.next().is_some_and(|c| c.is_ascii_uppercase())
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn is_module_name(name: &str) -> bool {
    if matches!(name, "public" | "private") {
        return false;
    }
    let mut segments = name.split('-');
    let Some(first) = segments.next() else {
        return false;
    };
    let mut first_chars = first.chars();
    first_chars
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic())
        && first_chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
        && segments.all(|seg| {
            !seg.is_empty() && seg.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        })
}

fn is_attribute_key(key: &str) -> bool {
    let base = if let Some((base, param)) = key.split_once('<') {
        let Some(param) = param.strip_suffix('>') else {
            return false;
        };
        if param.is_empty()
            || !param
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '-')
        {
            return false;
        }
        base
    } else {
        key
    };
    let mut chars = base.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    (first.is_ascii_lowercase() || ('1'..='9').contains(&first))
        && chars.all(|c| c.is_ascii_alphanumeric() || matches!(c, '-' | '.' | '_'))
}

fn line_col(source: &str, offset: usize) -> (usize, usize) {
    let clamped = offset.min(source.len());
    let prefix = &source[..clamped];
    let line = prefix.bytes().filter(|&b| b == b'\n').count() + 1;
    let col = prefix
        .rsplit_once('\n')
        .map_or(prefix.chars().count(), |(_, tail)| tail.chars().count())
        + 1;
    (line, col)
}

#[cfg(test)]
mod tests {
    use super::{
        Associativity, BubbleKind, OuterSentence, SyntaxBody, SyntaxItem, parse_outer_file,
    };

    #[test]
    fn parses_multi_module_k_file_with_rules_and_bubbles() {
        let src = r#"
            // Header comment
            requires "domains.md"

            module EXPR-SYNTAX
              imports public INT-SYNTAX
              imports private AUX

              syntax IntLit ::= r"[0-9]+" [token]
              syntax Exp ::= IntLit
                           | "(" Exp ")"          [bracket]
                           > left: Exp "*" Exp    [klabel(mul), function, total]
                           > left: Exp "+" Exp    [klabel(add), left]
              syntax Exps ::= List{Exp, ","}
              syntax NeExps ::= NeList{Exp, ","}
              syntax EmptySort [hook(DEMO.Empty)]
              syntax priorities mul > add
              syntax left mul
            endmodule

            module EXPR [public]
              imports EXPR-SYNTAX

              configuration <k> $PGM:Exp </k>

              /* Block comment with fake rule keyword inside */
              rule [add-zero]: X + 0 => X
                   requires X >Int 0
                   ensures X ==Int X
                   [simplification, priority(50)]

              claim [trivial]: 1 + 1 => 2 [trusted]

              context HOLE + _
              context alias [arith]: HOLE + _
            endmodule
        "#;

        let file = parse_outer_file(src).expect("outer K file should parse");
        assert_eq!(file.requires.len(), 1);
        assert_eq!(file.requires[0].path, "domains.md");
        assert_eq!(file.modules.len(), 2);

        let syn_mod = &file.modules[0];
        assert_eq!(syn_mod.name, "EXPR-SYNTAX");
        assert_eq!(syn_mod.imports.len(), 2);
        assert!(syn_mod.imports[0].public);
        assert!(!syn_mod.imports[1].public);

        let OuterSentence::Syntax(exp_decl) = &syn_mod.sentences[1] else {
            panic!("expected Exp syntax declaration");
        };
        assert_eq!(exp_decl.sort.name, "Exp");
        let SyntaxBody::Productions(blocks) = &exp_decl.body else {
            panic!("expected productions body");
        };
        assert_eq!(blocks.len(), 3);
        assert_eq!(blocks[1].associativity, Associativity::Left);
        assert_eq!(blocks[2].associativity, Associativity::Left);

        let sem_mod = &file.modules[1];
        assert_eq!(sem_mod.name, "EXPR");
        assert_eq!(sem_mod.sentences.len(), 5);

        let OuterSentence::Bubble(rule) = &sem_mod.sentences[1] else {
            panic!("expected rule bubble");
        };
        assert_eq!(rule.kind, BubbleKind::Rule);
        assert_eq!(rule.label.as_deref(), Some("add-zero"));
        assert_eq!(rule.body, "X + 0 => X");
        assert_eq!(rule.requires.as_deref(), Some("X >Int 0"));
        assert_eq!(rule.ensures.as_deref(), Some("X ==Int X"));
        assert_eq!(rule.attributes.len(), 2);
        assert_eq!(rule.attributes[0].key, "simplification");
        assert_eq!(rule.attributes[1].key, "priority");
        assert_eq!(rule.attributes[1].value.as_deref(), Some("50"));
        assert_eq!(
            &src[rule.body_span.start as usize..rule.body_span.end as usize],
            "X + 0 => X"
        );

        let OuterSentence::Bubble(alias) = &sem_mod.sentences[4] else {
            panic!("expected context alias bubble");
        };
        assert_eq!(alias.kind, BubbleKind::ContextAlias);
        assert_eq!(alias.label.as_deref(), Some("arith"));
    }

    #[test]
    fn parses_kore_syntax_style_module() {
        let src = r#"
module KORE-GRAMMAR-SYNTAX
  syntax #Layout ::= r"(\\/\\*([^\\*]|(\\*+([^\\*\\/])))*\\*+\\/)|(\\/\\/[^\\n]*)|([\\ \\t\\n-\\r])"
  syntax KoreId       ::= r"[A-Za-z][A-Za-z0-9'\\-]*"          [token]
  syntax KoreSlashId  ::= r"[\\\\][A-Za-z][A-Za-z0-9'\\-]*"    [token]
  syntax KoreString   ::= r"[\\\"]([^\\\"\\\\]|\\\\[tnfr\\\"\\\\])*[\\\"]" [token, prec(-1)]
  syntax KoreSymbolId ::= KoreId | KoreSlashId
  syntax KoreSort     ::= KoreId
                        | KoreId "{" KoreSorts "}"   [symbol(kore'Sort'App)]
  syntax KoreSorts    ::= List{KoreSort, ","}        [symbol(kore'Sorts)]
  syntax KorePattern  ::= "\\top" "{" KoreSort "}" "(" ")" [symbol(kore'Top)]
                        | "\\left-assoc" "{" "}" "(" KoreApp ")" [symbol(kore'LeftAssoc)]
  syntax KoreSentences ::= List{KoreSentence, ""}    [symbol(kore'Sentences)]
  syntax KoreModules  ::= NeList{KoreModule, ""}     [symbol(kore'Modules)]
endmodule
        "#;

        let file = parse_outer_file(src).expect("kore-syntax style module should parse");
        assert_eq!(file.modules.len(), 1);
        let module = &file.modules[0];
        assert_eq!(module.name, "KORE-GRAMMAR-SYNTAX");
        assert_eq!(module.sentences.len(), 10);

        let OuterSentence::Syntax(layout) = &module.sentences[0] else {
            panic!("expected #Layout syntax");
        };
        assert_eq!(layout.sort.name, "#Layout");

        let OuterSentence::Syntax(sorts) = &module.sentences[6] else {
            panic!("expected KoreSorts list syntax");
        };
        let SyntaxBody::Productions(blocks) = &sorts.body else {
            panic!("expected productions");
        };
        assert!(matches!(
            &blocks[0].productions[0].items[0],
            SyntaxItem::UserList {
                separator,
                non_empty: false,
                ..
            } if separator == ","
        ));
    }

    #[test]
    fn ignores_comments_and_strings_when_splitting_rule_attributes() {
        let src = r#"
            module M
              rule "rule endmodule [fake]" => "ok" // [commented]
                   [owise]
            endmodule
        "#;
        let file = parse_outer_file(src).expect("rule with quoted terminators parses");
        let OuterSentence::Bubble(rule) = &file.modules[0].sentences[0] else {
            panic!("expected bubble");
        };
        assert_eq!(rule.attributes.len(), 1);
        assert_eq!(rule.attributes[0].key, "owise");
        assert!(rule.body.contains("\"rule endmodule [fake]\""));
    }
}
