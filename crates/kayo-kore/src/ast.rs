//! Complete KORE 7.1.337 abstract syntax tree with iterative stack-safe operations.

use std::fmt;
use std::hash::{Hash, Hasher};

use serde::{Deserialize, Serialize};
use thiserror::Error;

use crate::string::{KoreString, LiteralEncoding};

/// Compact byte-offset span within a single source buffer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default, Serialize, Deserialize)]
pub struct Span {
    /// Inclusive starting byte offset.
    pub start: u32,
    /// Exclusive ending byte offset.
    pub end: u32,
}

impl Span {
    /// Creates a new byte span.
    #[must_use]
    pub const fn new(start: u32, end: u32) -> Self {
        Self { start, end }
    }

    /// Returns the byte length of the span.
    #[must_use]
    pub const fn len(self) -> u32 {
        self.end.saturating_sub(self.start)
    }

    /// Returns `true` when the span covers zero bytes.
    #[must_use]
    pub const fn is_empty(self) -> bool {
        self.start >= self.end
    }
}

/// Owned KORE identifier name (plain identifier, backslash symbol, or `@`-prefixed set variable).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Identifier(String);

impl Identifier {
    /// Creates an identifier from a string.
    #[must_use]
    pub fn new(name: impl Into<String>) -> Self {
        Self(name.into())
    }

    /// Returns the identifier as a string slice.
    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl AsRef<str> for Identifier {
    fn as_ref(&self) -> &str {
        &self.0
    }
}

impl From<&str> for Identifier {
    fn from(value: &str) -> Self {
        Self(value.to_owned())
    }
}

impl From<String> for Identifier {
    fn from(value: String) -> Self {
        Self(value)
    }
}

impl fmt::Display for Identifier {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// KORE sort expression.
#[derive(Serialize, Deserialize)]
pub enum Sort {
    /// Sort variable such as `S`.
    Variable(Identifier),
    /// Concrete or parameterized sort constructor such as `SortInt{}` or `SortList{S}`.
    Actual {
        /// Constructor name.
        name: Identifier,
        /// Sort arguments.
        args: Box<[Sort]>,
    },
}

impl Sort {
    /// Constructs a sort variable.
    #[must_use]
    pub fn variable(name: impl Into<Identifier>) -> Self {
        Self::Variable(name.into())
    }

    /// Constructs a parameterized sort application.
    #[must_use]
    pub fn actual(name: impl Into<Identifier>, args: impl Into<Box<[Self]>>) -> Self {
        Self::Actual {
            name: name.into(),
            args: args.into(),
        }
    }

    /// Constructs a zero-argument concrete sort such as `SortInt{}`.
    #[must_use]
    pub fn concrete(name: impl Into<Identifier>) -> Self {
        Self::Actual {
            name: name.into(),
            args: Box::new([]),
        }
    }

    fn detach_children(&mut self, work: &mut Vec<Self>) {
        if let Self::Actual { args, .. } = self
            && !args.is_empty()
        {
            let taken = std::mem::replace(args, Box::new([]));
            work.extend(Vec::from(taken));
        }
    }
}

impl Drop for Sort {
    fn drop(&mut self) {
        let mut work = Vec::new();
        self.detach_children(&mut work);
        while let Some(mut child) = work.pop() {
            child.detach_children(&mut work);
        }
    }
}

impl Clone for Sort {
    fn clone(&self) -> Self {
        struct Frame<'a> {
            name: &'a Identifier,
            args: &'a [Sort],
            built: Vec<Sort>,
        }

        let (name, args) = match self {
            Self::Variable(id) => return Self::Variable(id.clone()),
            Self::Actual { name, args } => (name, args),
        };
        if args.is_empty() {
            return Self::Actual {
                name: name.clone(),
                args: Box::new([]),
            };
        }
        let mut stack = vec![Frame {
            name,
            args,
            built: Vec::with_capacity(args.len()),
        }];
        while let Some(last_idx) = stack.len().checked_sub(1) {
            let next_arg = {
                let frame = &stack[last_idx];
                frame.args.get(frame.built.len())
            };
            if let Some(next_arg) = next_arg {
                match next_arg {
                    Self::Variable(id) => stack[last_idx].built.push(Self::Variable(id.clone())),
                    Self::Actual { name, args } if args.is_empty() => {
                        stack[last_idx].built.push(Self::Actual {
                            name: name.clone(),
                            args: Box::new([]),
                        });
                    }
                    Self::Actual { name, args } => stack.push(Frame {
                        name,
                        args,
                        built: Vec::with_capacity(args.len()),
                    }),
                }
                continue;
            }
            if let Some(done) = stack.pop() {
                let built_sort = Self::Actual {
                    name: done.name.clone(),
                    args: done.built.into_boxed_slice(),
                };
                if let Some(parent) = stack.last_mut() {
                    parent.built.push(built_sort);
                } else {
                    return built_sort;
                }
            }
        }
        Self::Actual {
            name: name.clone(),
            args: Box::new([]),
        }
    }
}

impl PartialEq for Sort {
    fn eq(&self, other: &Self) -> bool {
        let mut work = vec![(self, other)];
        while let Some((left, right)) = work.pop() {
            match (left, right) {
                (Self::Variable(a), Self::Variable(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (
                    Self::Actual {
                        name: left_name,
                        args: left_args,
                    },
                    Self::Actual {
                        name: right_name,
                        args: right_args,
                    },
                ) => {
                    if left_name != right_name || left_args.len() != right_args.len() {
                        return false;
                    }
                    for (la, ra) in left_args.iter().zip(right_args.iter()).rev() {
                        work.push((la, ra));
                    }
                }
                (Self::Variable(_), Self::Actual { .. })
                | (Self::Actual { .. }, Self::Variable(_)) => return false,
            }
        }
        true
    }
}

impl Eq for Sort {}

impl PartialOrd for Sort {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Sort {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        let mut work = vec![(self, other)];
        while let Some((left, right)) = work.pop() {
            let ord = match (left, right) {
                (Self::Variable(a), Self::Variable(b)) => a.cmp(b),
                (Self::Variable(_), Self::Actual { .. }) => std::cmp::Ordering::Less,
                (Self::Actual { .. }, Self::Variable(_)) => std::cmp::Ordering::Greater,
                (
                    Self::Actual {
                        name: left_name,
                        args: left_args,
                    },
                    Self::Actual {
                        name: right_name,
                        args: right_args,
                    },
                ) => {
                    let ord = left_name
                        .cmp(right_name)
                        .then_with(|| left_args.len().cmp(&right_args.len()));
                    if ord.is_eq() {
                        for (la, ra) in left_args.iter().zip(right_args.iter()).rev() {
                            work.push((la, ra));
                        }
                    }
                    ord
                }
            };
            if !ord.is_eq() {
                return ord;
            }
        }
        std::cmp::Ordering::Equal
    }
}

impl Hash for Sort {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let mut work = vec![self];
        while let Some(sort) = work.pop() {
            match sort {
                Self::Variable(name) => {
                    0_u8.hash(state);
                    name.hash(state);
                }
                Self::Actual { name, args } => {
                    1_u8.hash(state);
                    name.hash(state);
                    args.len().hash(state);
                    for arg in args.iter().rev() {
                        work.push(arg);
                    }
                }
            }
        }
    }
}

impl fmt::Debug for Sort {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        crate::printer::print_sort(self, f)
    }
}

/// Discriminator between KORE element variables (`X:S`) and set variables (`@X:S`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum VariableKind {
    /// Element variable bound by `\exists` / `\forall`.
    Element,
    /// Set variable (`@`-prefixed) bound by `\mu` / `\nu`.
    Set,
}

/// Sorted KORE variable carried by binders (`\exists`, `\forall`, `\mu`, `\nu`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Variable {
    /// Whether this is an element or set variable.
    pub kind: VariableKind,
    /// Variable identifier (set variables include the leading `@`).
    pub name: Identifier,
    /// Declared variable sort.
    pub sort: Sort,
}

impl Variable {
    /// Constructs a sorted element variable.
    #[must_use]
    pub fn element(name: impl Into<Identifier>, sort: Sort) -> Self {
        Self {
            kind: VariableKind::Element,
            name: name.into(),
            sort,
        }
    }

    /// Constructs a sorted set variable (name should start with `@`).
    #[must_use]
    pub fn set(name: impl Into<Identifier>, sort: Sort) -> Self {
        Self {
            kind: VariableKind::Set,
            name: name.into(),
            sort,
        }
    }
}

/// Bracketed attribute list `[attr1, attr2, ...]` attached to KORE definitions, modules, and sentences.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Attributes(pub Vec<Pattern>);

impl Attributes {
    /// Creates an empty attribute list.
    #[must_use]
    pub const fn new() -> Self {
        Self(Vec::new())
    }

    /// Returns `true` when there are no attributes.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Returns the number of attributes.
    #[must_use]
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Returns the underlying attribute patterns as a slice.
    #[must_use]
    pub fn as_slice(&self) -> &[Pattern] {
        &self.0
    }

    /// Iterates over the attribute patterns.
    pub fn iter(&self) -> std::slice::Iter<'_, Pattern> {
        self.0.iter()
    }

    /// Finds the first application attribute matching `symbol`.
    #[must_use]
    pub fn find_by_symbol(&self, symbol: &str) -> Option<&Pattern> {
        self.0.iter().find(|pat| {
            matches!(
                pat,
                Pattern::Application { symbol: head, .. } if head.as_str() == symbol
            )
        })
    }

    /// Extracts the single string literal argument of an application attribute such as `hook{}("INT.Int")`.
    #[must_use]
    pub fn string_arg(&self, symbol: &str) -> Option<&str> {
        let Pattern::Application { args, .. } = self.find_by_symbol(symbol)? else {
            return None;
        };
        match args.as_ref() {
            [Pattern::StringLiteral(value)] => Some(value.as_str()),
            _ => None,
        }
    }
}

impl<'a> IntoIterator for &'a Attributes {
    type Item = &'a Pattern;
    type IntoIter = std::slice::Iter<'a, Pattern>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// Top-level KORE definition consisting of definition attributes and one or more modules.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Definition {
    /// Definition-level attributes preceding the first module.
    pub attributes: Attributes,
    /// Ordered sequence of modules in the definition.
    pub modules: Vec<Module>,
}

/// Single named KORE module containing sentences and module-level attributes.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Module {
    /// Module name.
    pub name: Identifier,
    /// Ordered sentences declared inside the module.
    pub sentences: Vec<Sentence>,
    /// Attributes following `endmodule`.
    pub attributes: Attributes,
}

/// Single KORE sentence within a [`Module`].
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Sentence {
    /// Module import `import M [...]`.
    Import {
        /// Imported module name.
        module: Identifier,
        /// Sentence attributes.
        attributes: Attributes,
    },
    /// Sort declaration `sort S{P1, ...} [...]`.
    SortDecl {
        /// Declared sort name.
        name: Identifier,
        /// Sort parameter variable names.
        sort_vars: Box<[Identifier]>,
        /// Sentence attributes.
        attributes: Attributes,
    },
    /// Hooked sort declaration `hooked-sort S{P1, ...} [...]`.
    HookedSortDecl {
        /// Declared hooked sort name.
        name: Identifier,
        /// Sort parameter variable names.
        sort_vars: Box<[Identifier]>,
        /// Sentence attributes.
        attributes: Attributes,
    },
    /// Symbol declaration `symbol f{P1, ...}(S1, ...) : R [...]`.
    SymbolDecl {
        /// Declared symbol name.
        symbol: Identifier,
        /// Sort parameter variable names.
        sort_vars: Box<[Identifier]>,
        /// Argument sorts.
        arg_sorts: Box<[Sort]>,
        /// Result sort.
        result_sort: Sort,
        /// Sentence attributes.
        attributes: Attributes,
    },
    /// Hooked symbol declaration `hooked-symbol f{P1, ...}(S1, ...) : R [...]`.
    HookedSymbolDecl {
        /// Declared hooked symbol name.
        symbol: Identifier,
        /// Sort parameter variable names.
        sort_vars: Box<[Identifier]>,
        /// Argument sorts.
        arg_sorts: Box<[Sort]>,
        /// Result sort.
        result_sort: Sort,
        /// Sentence attributes.
        attributes: Attributes,
    },
    /// Alias declaration `alias a{P1, ...}(S1, ...) : R where left := right [...]`.
    AliasDecl {
        /// Declared alias name.
        alias: Identifier,
        /// Sort parameter variable names.
        sort_vars: Box<[Identifier]>,
        /// Argument sorts.
        arg_sorts: Box<[Sort]>,
        /// Result sort.
        result_sort: Sort,
        /// Left-hand application pattern.
        left: Box<Pattern>,
        /// Right-hand expansion pattern.
        right: Box<Pattern>,
        /// Sentence attributes.
        attributes: Attributes,
    },
    /// Axiom sentence `axiom{P1, ...} pattern [...]`.
    Axiom {
        /// Bound sort variables.
        sort_vars: Box<[Identifier]>,
        /// Axiom pattern body.
        pattern: Box<Pattern>,
        /// Sentence attributes.
        attributes: Attributes,
    },
    /// Claim sentence `claim{P1, ...} pattern [...]`.
    Claim {
        /// Bound sort variables.
        sort_vars: Box<[Identifier]>,
        /// Claim pattern body.
        pattern: Box<Pattern>,
        /// Sentence attributes.
        attributes: Attributes,
    },
}

impl Sentence {
    /// Returns the attribute list attached to this sentence.
    #[must_use]
    pub const fn attributes(&self) -> &Attributes {
        match self {
            Self::Import { attributes, .. }
            | Self::SortDecl { attributes, .. }
            | Self::HookedSortDecl { attributes, .. }
            | Self::SymbolDecl { attributes, .. }
            | Self::HookedSymbolDecl { attributes, .. }
            | Self::AliasDecl { attributes, .. }
            | Self::Axiom { attributes, .. }
            | Self::Claim { attributes, .. } => attributes,
        }
    }

    /// Returns a mutable reference to the attribute list attached to this sentence.
    #[must_use]
    pub const fn attributes_mut(&mut self) -> &mut Attributes {
        match self {
            Self::Import { attributes, .. }
            | Self::SortDecl { attributes, .. }
            | Self::HookedSortDecl { attributes, .. }
            | Self::SymbolDecl { attributes, .. }
            | Self::HookedSymbolDecl { attributes, .. }
            | Self::AliasDecl { attributes, .. }
            | Self::Axiom { attributes, .. }
            | Self::Claim { attributes, .. } => attributes,
        }
    }
}

/// Complete KORE 7.1.337 pattern expression with iterative stack-safe `Drop`, `Clone`, `PartialEq`, and `Hash`.
#[derive(Serialize, Deserialize)]
pub enum Pattern {
    /// Element variable `X:S`.
    ElementVariable {
        /// Variable identifier.
        name: Identifier,
        /// Variable sort.
        sort: Sort,
    },
    /// Set variable `@X:S` (name includes leading `@`).
    SetVariable {
        /// Variable identifier.
        name: Identifier,
        /// Variable sort.
        sort: Sort,
    },
    /// String literal `"..."`.
    StringLiteral(String),
    /// Symbol or alias application `f{S1, ...}(p1, ...)`.
    Application {
        /// Head symbol identifier.
        symbol: Identifier,
        /// Sort arguments.
        sort_args: Box<[Sort]>,
        /// Child argument patterns.
        args: Box<[Pattern]>,
    },
    /// Domain value `\dv{S}("...")`.
    DomainValue {
        /// Target domain sort.
        sort: Sort,
        /// Decoded literal payload (Unicode scalar sequence; preserves `SortBytes` wide vs byte-level distinctions).
        value: String,
    },
    /// Top pattern `\top{S}()`.
    Top {
        /// Pattern sort.
        sort: Sort,
    },
    /// Bottom pattern `\bottom{S}()`.
    Bottom {
        /// Pattern sort.
        sort: Sort,
    },
    /// Negation `\not{S}(p)`.
    Not {
        /// Pattern sort.
        sort: Sort,
        /// Negated subpattern.
        arg: Box<Pattern>,
    },
    /// Conjunction `\and{S}(p1, ...)`.
    And {
        /// Pattern sort.
        sort: Sort,
        /// Conjunct patterns.
        args: Box<[Pattern]>,
    },
    /// Disjunction `\or{S}(p1, ...)`.
    Or {
        /// Pattern sort.
        sort: Sort,
        /// Disjunct patterns.
        args: Box<[Pattern]>,
    },
    /// Implication `\implies{S}(left, right)`.
    Implies {
        /// Pattern sort.
        sort: Sort,
        /// Antecedent pattern.
        left: Box<Pattern>,
        /// Consequent pattern.
        right: Box<Pattern>,
    },
    /// Equivalence `\iff{S}(left, right)`.
    Iff {
        /// Pattern sort.
        sort: Sort,
        /// Left subpattern.
        left: Box<Pattern>,
        /// Right subpattern.
        right: Box<Pattern>,
    },
    /// Existential quantifier `\exists{S}(X:T, body)`.
    Exists {
        /// Result sort.
        sort: Sort,
        /// Bound element variable.
        variable: Box<Variable>,
        /// Quantified body.
        body: Box<Pattern>,
    },
    /// Universal quantifier `\forall{S}(X:T, body)`.
    Forall {
        /// Result sort.
        sort: Sort,
        /// Bound element variable.
        variable: Box<Variable>,
        /// Quantified body.
        body: Box<Pattern>,
    },
    /// Least fixpoint `\mu{}(@X:S, body)`.
    Mu {
        /// Bound set variable.
        variable: Box<Variable>,
        /// Fixpoint body.
        body: Box<Pattern>,
    },
    /// Greatest fixpoint `\nu{}(@X:S, body)`.
    Nu {
        /// Bound set variable.
        variable: Box<Variable>,
        /// Fixpoint body.
        body: Box<Pattern>,
    },
    /// Ceiling predicate `\ceil{S1, S2}(arg)`.
    Ceil {
        /// Operand sort.
        operand_sort: Box<Sort>,
        /// Result sort.
        result_sort: Sort,
        /// Argument pattern.
        arg: Box<Pattern>,
    },
    /// Floor predicate `\floor{S1, S2}(arg)`.
    Floor {
        /// Operand sort.
        operand_sort: Box<Sort>,
        /// Result sort.
        result_sort: Sort,
        /// Argument pattern.
        arg: Box<Pattern>,
    },
    /// Equality predicate `\equals{S1, S2}(left, right)`.
    Equals {
        /// Operand sort.
        operand_sort: Box<Sort>,
        /// Result sort.
        result_sort: Sort,
        /// Left operand.
        left: Box<Pattern>,
        /// Right operand.
        right: Box<Pattern>,
    },
    /// Membership predicate `\in{S1, S2}(left, right)`.
    In {
        /// Operand sort.
        operand_sort: Box<Sort>,
        /// Result sort.
        result_sort: Sort,
        /// Element operand.
        left: Box<Pattern>,
        /// Container operand.
        right: Box<Pattern>,
    },
    /// One-step next modality `\next{S}(arg)`.
    Next {
        /// Pattern sort.
        sort: Sort,
        /// Next-state subpattern.
        arg: Box<Pattern>,
    },
    /// Rewrite pattern `\rewrites{S}(left, right)`.
    Rewrites {
        /// Pattern sort.
        sort: Sort,
        /// Source pattern.
        left: Box<Pattern>,
        /// Target pattern.
        right: Box<Pattern>,
    },
    /// Left-associative application sugar `\left-assoc{}(f{S...}(p1, ...))`.
    LeftAssoc {
        /// Associative symbol identifier.
        symbol: Identifier,
        /// Sort arguments.
        sort_args: Box<[Sort]>,
        /// Operand patterns.
        args: Box<[Pattern]>,
    },
    /// Right-associative application sugar `\right-assoc{}(f{S...}(p1, ...))`.
    RightAssoc {
        /// Associative symbol identifier.
        symbol: Identifier,
        /// Sort arguments.
        sort_args: Box<[Sort]>,
        /// Operand patterns.
        args: Box<[Pattern]>,
    },
}

const _: () = assert!(std::mem::size_of::<Pattern>() <= 88);

impl Pattern {
    /// Converts a [`Pattern::DomainValue`] or [`Pattern::StringLiteral`] payload to a [`KoreString`]
    /// using its sort-appropriate [`LiteralEncoding`].
    #[must_use]
    pub fn as_kore_string(&self) -> Option<KoreString> {
        match self {
            Self::StringLiteral(value) => {
                Some(KoreString::from_code_points(value, LiteralEncoding::Utf8))
            }
            Self::DomainValue { sort, value } => Some(KoreString::from_code_points(
                value,
                LiteralEncoding::of_domain_value(sort),
            )),
            _ => None,
        }
    }

    /// Appends immediate child subpatterns of `self` to `out` in source order.
    pub fn direct_children<'a>(&'a self, out: &mut Vec<&'a Self>) {
        match self {
            Self::ElementVariable { .. }
            | Self::SetVariable { .. }
            | Self::StringLiteral(_)
            | Self::DomainValue { .. }
            | Self::Top { .. }
            | Self::Bottom { .. } => {}
            Self::Application { args, .. }
            | Self::And { args, .. }
            | Self::Or { args, .. }
            | Self::LeftAssoc { args, .. }
            | Self::RightAssoc { args, .. } => out.extend(args.iter()),
            Self::Not { arg, .. }
            | Self::Ceil { arg, .. }
            | Self::Floor { arg, .. }
            | Self::Next { arg, .. } => out.push(arg),
            Self::Exists { body, .. }
            | Self::Forall { body, .. }
            | Self::Mu { body, .. }
            | Self::Nu { body, .. } => out.push(body),
            Self::Implies { left, right, .. }
            | Self::Iff { left, right, .. }
            | Self::Equals { left, right, .. }
            | Self::In { left, right, .. }
            | Self::Rewrites { left, right, .. } => {
                out.push(left);
                out.push(right);
            }
        }
    }

    /// Appends mutable references to immediate child subpatterns of `self` to `out` in source order.
    pub fn direct_children_mut<'a>(&'a mut self, out: &mut Vec<&'a mut Self>) {
        match self {
            Self::ElementVariable { .. }
            | Self::SetVariable { .. }
            | Self::StringLiteral(_)
            | Self::DomainValue { .. }
            | Self::Top { .. }
            | Self::Bottom { .. } => {}
            Self::Application { args, .. }
            | Self::And { args, .. }
            | Self::Or { args, .. }
            | Self::LeftAssoc { args, .. }
            | Self::RightAssoc { args, .. } => out.extend(args.iter_mut()),
            Self::Not { arg, .. }
            | Self::Ceil { arg, .. }
            | Self::Floor { arg, .. }
            | Self::Next { arg, .. } => out.push(arg),
            Self::Exists { body, .. }
            | Self::Forall { body, .. }
            | Self::Mu { body, .. }
            | Self::Nu { body, .. } => out.push(body),
            Self::Implies { left, right, .. }
            | Self::Iff { left, right, .. }
            | Self::Equals { left, right, .. }
            | Self::In { left, right, .. }
            | Self::Rewrites { left, right, .. } => {
                out.push(left);
                out.push(right);
            }
        }
    }

    fn detach_children(&mut self, work: &mut Vec<Self>) {
        match self {
            Self::ElementVariable { .. }
            | Self::SetVariable { .. }
            | Self::StringLiteral(_)
            | Self::DomainValue { .. }
            | Self::Top { .. }
            | Self::Bottom { .. } => {}
            Self::Application { args, .. }
            | Self::And { args, .. }
            | Self::Or { args, .. }
            | Self::LeftAssoc { args, .. }
            | Self::RightAssoc { args, .. } => detach_slice(args, work),
            Self::Not { arg, .. }
            | Self::Ceil { arg, .. }
            | Self::Floor { arg, .. }
            | Self::Next { arg, .. } => detach_box(arg, work),
            Self::Exists { body, .. }
            | Self::Forall { body, .. }
            | Self::Mu { body, .. }
            | Self::Nu { body, .. } => detach_box(body, work),
            Self::Implies { left, right, .. }
            | Self::Iff { left, right, .. }
            | Self::Equals { left, right, .. }
            | Self::In { left, right, .. }
            | Self::Rewrites { left, right, .. } => {
                detach_box(left, work);
                detach_box(right, work);
            }
        }
    }

    const fn variant_tag(&self) -> u8 {
        match self {
            Self::ElementVariable { .. } => 0,
            Self::SetVariable { .. } => 1,
            Self::StringLiteral(_) => 2,
            Self::Application { .. } => 3,
            Self::DomainValue { .. } => 4,
            Self::Top { .. } => 5,
            Self::Bottom { .. } => 6,
            Self::Not { .. } => 7,
            Self::And { .. } => 8,
            Self::Or { .. } => 9,
            Self::Implies { .. } => 10,
            Self::Iff { .. } => 11,
            Self::Exists { .. } => 12,
            Self::Forall { .. } => 13,
            Self::Mu { .. } => 14,
            Self::Nu { .. } => 15,
            Self::Ceil { .. } => 16,
            Self::Floor { .. } => 17,
            Self::Equals { .. } => 18,
            Self::In { .. } => 19,
            Self::Next { .. } => 20,
            Self::Rewrites { .. } => 21,
            Self::LeftAssoc { .. } => 22,
            Self::RightAssoc { .. } => 23,
        }
    }

    pub(crate) fn shallow_eq(&self, other: &Self) -> bool {
        if self.variant_tag() != other.variant_tag() {
            return false;
        }
        match (self, other) {
            (
                Self::ElementVariable { name: ln, sort: ls },
                Self::ElementVariable { name: rn, sort: rs },
            )
            | (
                Self::SetVariable { name: ln, sort: ls },
                Self::SetVariable { name: rn, sort: rs },
            ) => ln == rn && ls == rs,
            (Self::StringLiteral(l), Self::StringLiteral(r)) => l == r,
            (
                Self::Application {
                    symbol: ls,
                    sort_args: lsa,
                    args: la,
                },
                Self::Application {
                    symbol: rs,
                    sort_args: rsa,
                    args: ra,
                },
            )
            | (
                Self::LeftAssoc {
                    symbol: ls,
                    sort_args: lsa,
                    args: la,
                },
                Self::LeftAssoc {
                    symbol: rs,
                    sort_args: rsa,
                    args: ra,
                },
            )
            | (
                Self::RightAssoc {
                    symbol: ls,
                    sort_args: lsa,
                    args: la,
                },
                Self::RightAssoc {
                    symbol: rs,
                    sort_args: rsa,
                    args: ra,
                },
            ) => ls == rs && lsa == rsa && la.len() == ra.len(),
            (
                Self::DomainValue { sort: ls, value: lv },
                Self::DomainValue { sort: rs, value: rv },
            ) => ls == rs && lv == rv,
            _ => self.shallow_eq_connective(other),
        }
    }

    fn shallow_eq_connective(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Top { sort: l }, Self::Top { sort: r })
            | (Self::Bottom { sort: l }, Self::Bottom { sort: r })
            | (Self::Not { sort: l, .. }, Self::Not { sort: r, .. })
            | (Self::Next { sort: l, .. }, Self::Next { sort: r, .. })
            | (Self::Implies { sort: l, .. }, Self::Implies { sort: r, .. })
            | (Self::Iff { sort: l, .. }, Self::Iff { sort: r, .. })
            | (Self::Rewrites { sort: l, .. }, Self::Rewrites { sort: r, .. }) => l == r,
            (Self::And { sort: ls, args: la }, Self::And { sort: rs, args: ra })
            | (Self::Or { sort: ls, args: la }, Self::Or { sort: rs, args: ra }) => {
                ls == rs && la.len() == ra.len()
            }
            (
                Self::Exists { sort: ls, variable: lv, .. },
                Self::Exists { sort: rs, variable: rv, .. },
            )
            | (
                Self::Forall { sort: ls, variable: lv, .. },
                Self::Forall { sort: rs, variable: rv, .. },
            ) => ls == rs && lv == rv,
            (Self::Mu { variable: l, .. }, Self::Mu { variable: r, .. })
            | (Self::Nu { variable: l, .. }, Self::Nu { variable: r, .. }) => l == r,
            (
                Self::Ceil { operand_sort: lo, result_sort: lr, .. },
                Self::Ceil { operand_sort: ro, result_sort: rr, .. },
            )
            | (
                Self::Floor { operand_sort: lo, result_sort: lr, .. },
                Self::Floor { operand_sort: ro, result_sort: rr, .. },
            )
            | (
                Self::Equals { operand_sort: lo, result_sort: lr, .. },
                Self::Equals { operand_sort: ro, result_sort: rr, .. },
            )
            | (
                Self::In { operand_sort: lo, result_sort: lr, .. },
                Self::In { operand_sort: ro, result_sort: rr, .. },
            ) => lo == ro && lr == rr,
            _ => false,
        }
    }

    fn rebuild_with_children(&self, mut children: Vec<Self>) -> Self {
        let mut iter = children.drain(..);
        match self {
            Self::ElementVariable { name, sort } => Self::ElementVariable {
                name: name.clone(),
                sort: sort.clone(),
            },
            Self::SetVariable { name, sort } => Self::SetVariable {
                name: name.clone(),
                sort: sort.clone(),
            },
            Self::StringLiteral(value) => Self::StringLiteral(value.clone()),
            Self::Application { symbol, sort_args, .. } => Self::Application {
                symbol: symbol.clone(),
                sort_args: sort_args.clone(),
                args: iter.collect::<Vec<_>>().into_boxed_slice(),
            },
            Self::DomainValue { sort, value } => Self::DomainValue {
                sort: sort.clone(),
                value: value.clone(),
            },
            Self::Top { sort } => Self::Top { sort: sort.clone() },
            Self::Bottom { sort } => Self::Bottom { sort: sort.clone() },
            Self::And { sort, .. } => Self::And {
                sort: sort.clone(),
                args: iter.collect::<Vec<_>>().into_boxed_slice(),
            },
            Self::Or { sort, .. } => Self::Or {
                sort: sort.clone(),
                args: iter.collect::<Vec<_>>().into_boxed_slice(),
            },
            Self::LeftAssoc { symbol, sort_args, .. } => Self::LeftAssoc {
                symbol: symbol.clone(),
                sort_args: sort_args.clone(),
                args: iter.collect::<Vec<_>>().into_boxed_slice(),
            },
            Self::RightAssoc { symbol, sort_args, .. } => Self::RightAssoc {
                symbol: symbol.clone(),
                sort_args: sort_args.clone(),
                args: iter.collect::<Vec<_>>().into_boxed_slice(),
            },
            _ => self.rebuild_fixed_children(&mut iter),
        }
    }

    fn rebuild_fixed_children(&self, iter: &mut std::vec::Drain<'_, Self>) -> Self {
        let mut next_box = || {
            Box::new(
                iter.next()
                    .unwrap_or_else(|| Self::StringLiteral(String::new())),
            )
        };
        match self {
            Self::Not { sort, .. } => Self::Not { sort: sort.clone(), arg: next_box() },
            Self::Next { sort, .. } => Self::Next { sort: sort.clone(), arg: next_box() },
            Self::Implies { sort, .. } => Self::Implies {
                sort: sort.clone(),
                left: next_box(),
                right: next_box(),
            },
            Self::Iff { sort, .. } => Self::Iff {
                sort: sort.clone(),
                left: next_box(),
                right: next_box(),
            },
            Self::Rewrites { sort, .. } => Self::Rewrites {
                sort: sort.clone(),
                left: next_box(),
                right: next_box(),
            },
            Self::Exists { sort, variable, .. } => Self::Exists {
                sort: sort.clone(),
                variable: variable.clone(),
                body: next_box(),
            },
            Self::Forall { sort, variable, .. } => Self::Forall {
                sort: sort.clone(),
                variable: variable.clone(),
                body: next_box(),
            },
            Self::Mu { variable, .. } => Self::Mu { variable: variable.clone(), body: next_box() },
            Self::Nu { variable, .. } => Self::Nu { variable: variable.clone(), body: next_box() },
            Self::Ceil { operand_sort, result_sort, .. } => Self::Ceil {
                operand_sort: operand_sort.clone(),
                result_sort: result_sort.clone(),
                arg: next_box(),
            },
            Self::Floor { operand_sort, result_sort, .. } => Self::Floor {
                operand_sort: operand_sort.clone(),
                result_sort: result_sort.clone(),
                arg: next_box(),
            },
            Self::Equals { operand_sort, result_sort, .. } => Self::Equals {
                operand_sort: operand_sort.clone(),
                result_sort: result_sort.clone(),
                left: next_box(),
                right: next_box(),
            },
            Self::In { operand_sort, result_sort, .. } => Self::In {
                operand_sort: operand_sort.clone(),
                result_sort: result_sort.clone(),
                left: next_box(),
                right: next_box(),
            },
            _ => Self::StringLiteral(String::new()),
        }
    }

    fn hash_shallow<H: Hasher>(&self, state: &mut H) {
        self.variant_tag().hash(state);
        match self {
            Self::ElementVariable { name, sort } | Self::SetVariable { name, sort } => {
                name.hash(state);
                sort.hash(state);
            }
            Self::StringLiteral(value) => value.hash(state),
            Self::Application {
                symbol,
                sort_args,
                args,
            }
            | Self::LeftAssoc {
                symbol,
                sort_args,
                args,
            }
            | Self::RightAssoc {
                symbol,
                sort_args,
                args,
            } => {
                symbol.hash(state);
                sort_args.hash(state);
                args.len().hash(state);
            }
            Self::DomainValue { sort, value } => {
                sort.hash(state);
                value.hash(state);
            }
            Self::Top { sort }
            | Self::Bottom { sort }
            | Self::Not { sort, .. }
            | Self::Next { sort, .. }
            | Self::Implies { sort, .. }
            | Self::Iff { sort, .. }
            | Self::Rewrites { sort, .. } => sort.hash(state),
            Self::And { sort, args } | Self::Or { sort, args } => {
                sort.hash(state);
                args.len().hash(state);
            }
            Self::Exists { sort, variable, .. } | Self::Forall { sort, variable, .. } => {
                sort.hash(state);
                variable.hash(state);
            }
            Self::Mu { variable, .. } | Self::Nu { variable, .. } => variable.hash(state),
            Self::Ceil {
                operand_sort,
                result_sort,
                ..
            }
            | Self::Floor {
                operand_sort,
                result_sort,
                ..
            }
            | Self::Equals {
                operand_sort,
                result_sort,
                ..
            }
            | Self::In {
                operand_sort,
                result_sort,
                ..
            } => {
                operand_sort.hash(state);
                result_sort.hash(state);
            }
        }
    }
}

fn detach_box(slot: &mut Box<Pattern>, work: &mut Vec<Pattern>) {
    if !matches!(slot.as_ref(), Pattern::StringLiteral(text) if text.is_empty()) {
        work.push(std::mem::replace(
            slot.as_mut(),
            Pattern::StringLiteral(String::new()),
        ));
    }
}

fn detach_slice(slot: &mut Box<[Pattern]>, work: &mut Vec<Pattern>) {
    if !slot.is_empty() {
        let taken = std::mem::replace(slot, Box::new([]));
        work.extend(Vec::from(taken));
    }
}

impl Drop for Pattern {
    fn drop(&mut self) {
        let mut work = Vec::new();
        self.detach_children(&mut work);
        while let Some(mut child) = work.pop() {
            child.detach_children(&mut work);
        }
    }
}

impl Clone for Pattern {
    fn clone(&self) -> Self {
        struct Frame<'a> {
            node: &'a Pattern,
            children: Vec<&'a Pattern>,
            next: usize,
            built: Vec<Pattern>,
        }

        impl<'a> Frame<'a> {
            fn new(node: &'a Pattern) -> Self {
                let mut children = Vec::new();
                node.direct_children(&mut children);
                let cap = children.len();
                Self {
                    node,
                    children,
                    next: 0,
                    built: Vec::with_capacity(cap),
                }
            }
        }

        let mut stack = vec![Frame::new(self)];
        while let Some(last_idx) = stack.len().checked_sub(1) {
            let next_child = {
                let frame = &mut stack[last_idx];
                if let Some(&child) = frame.children.get(frame.next) {
                    frame.next += 1;
                    Some(child)
                } else {
                    None
                }
            };
            if let Some(child) = next_child {
                stack.push(Frame::new(child));
                continue;
            }
            if let Some(done) = stack.pop() {
                let rebuilt = done.node.rebuild_with_children(done.built);
                if let Some(parent) = stack.last_mut() {
                    parent.built.push(rebuilt);
                } else {
                    return rebuilt;
                }
            }
        }
        Self::StringLiteral(String::new())
    }
}

impl PartialEq for Pattern {
    fn eq(&self, other: &Self) -> bool {
        let mut work = vec![(self, other)];
        let mut left_children = Vec::new();
        let mut right_children = Vec::new();
        while let Some((left, right)) = work.pop() {
            if !left.shallow_eq(right) {
                return false;
            }
            left_children.clear();
            right_children.clear();
            left.direct_children(&mut left_children);
            right.direct_children(&mut right_children);
            if left_children.len() != right_children.len() {
                return false;
            }
            for (&lc, &rc) in left_children.iter().zip(right_children.iter()).rev() {
                work.push((lc, rc));
            }
        }
        true
    }
}

impl Eq for Pattern {}

impl Hash for Pattern {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let mut work = vec![self];
        let mut children = Vec::new();
        while let Some(node) = work.pop() {
            node.hash_shallow(state);
            children.clear();
            node.direct_children(&mut children);
            for &child in children.iter().rev() {
                work.push(child);
            }
        }
    }
}

impl fmt::Debug for Pattern {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        crate::printer::print_pattern(self, f)
    }
}

/// Errors produced when lexing, parsing, printing, or validating KORE artifacts.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum KoreError {
    /// Unexpected token or malformed syntax at a source span.
    #[error("KORE syntax error at {span:?}: {message}")]
    Syntax {
        /// Location of the syntax error.
        span: Span,
        /// Human-readable error message.
        message: String,
    },
    /// Structural validation failure.
    #[error("KORE validation error: {0}")]
    Validation(String),
}
