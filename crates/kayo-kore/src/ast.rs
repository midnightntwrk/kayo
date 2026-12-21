//! Complete KORE 7.1.337 abstract syntax tree with iterative stack-safe operations.

use std::cmp::Ordering;
use std::collections::HashSet;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::sync::{Arc, OnceLock, RwLock};

use serde::{Deserialize, Deserializer, Serialize, Serializer};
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

static IDENT_INTERNER: OnceLock<RwLock<HashSet<Arc<str>>>> = OnceLock::new();

fn intern_ident(name: &str) -> Arc<str> {
    let table = IDENT_INTERNER.get_or_init(|| RwLock::new(HashSet::with_capacity(512)));
    if let Ok(guard) = table.read()
        && let Some(existing) = guard.get(name)
    {
        return Arc::clone(existing);
    }
    let arc: Arc<str> = Arc::from(name);
    if let Ok(mut guard) = table.write() {
        if let Some(existing) = guard.get(name) {
            return Arc::clone(existing);
        }
        guard.insert(Arc::clone(&arc));
    }
    arc
}

/// Interned KORE identifier name (plain identifier, backslash symbol, or `@`-prefixed set variable).
///
/// Equality uses an `O(1)` pointer fast-path on the interned `Arc<str>`, while [`Ord`], [`Hash`],
/// [`Serialize`], and [`fmt::Display`] always operate on the resolved string slice so printer
/// output, ordering, and digests are independent of interning order.
#[derive(Clone, Debug, Eq)]
pub struct Identifier(Arc<str>);

impl PartialEq for Identifier {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0) || *self.0 == *other.0
    }
}

impl PartialOrd for Identifier {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Identifier {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        if Arc::ptr_eq(&self.0, &other.0) {
            Ordering::Equal
        } else {
            self.0.as_ref().cmp(other.0.as_ref())
        }
    }
}

impl Hash for Identifier {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.as_ref().hash(state);
    }
}

impl Serialize for Identifier {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(&self.0)
    }
}

impl<'de> Deserialize<'de> for Identifier {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let s = String::deserialize(deserializer)?;
        Ok(Self::new(s))
    }
}

impl Identifier {
    /// Creates or retrieves an interned identifier from a string slice or owned string.
    #[must_use]
    pub fn new(name: impl AsRef<str>) -> Self {
        Self(intern_ident(name.as_ref()))
    }

    /// Returns the identifier as a string slice.
    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }

    /// Returns `true` when two identifiers share the exact same interned allocation.
    #[must_use]
    pub fn ptr_eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl AsRef<str> for Identifier {
    fn as_ref(&self) -> &str {
        &self.0
    }
}

impl From<&str> for Identifier {
    fn from(value: &str) -> Self {
        Self(intern_ident(value))
    }
}

impl From<String> for Identifier {
    fn from(value: String) -> Self {
        Self(intern_ident(&value))
    }
}

impl fmt::Display for Identifier {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// KORE sort expression.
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

pub(crate) fn sort_eq_slow(lhs: &Sort, rhs: &Sort) -> bool {
    let mut work = vec![(lhs, rhs)];
    while let Some((left, right)) = work.pop() {
        match (left, right) {
            (Sort::Variable(a), Sort::Variable(b)) => {
                if a != b {
                    return false;
                }
            }
            (
                Sort::Actual {
                    name: left_name,
                    args: left_args,
                },
                Sort::Actual {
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
            (Sort::Variable(_), Sort::Actual { .. }) | (Sort::Actual { .. }, Sort::Variable(_)) => {
                return false;
            }
        }
    }
    true
}

pub(crate) fn sort_cmp_slow(lhs: &Sort, rhs: &Sort) -> Ordering {
    let mut work = vec![(lhs, rhs)];
    while let Some((left, right)) = work.pop() {
        let ord = match (left, right) {
            (Sort::Variable(a), Sort::Variable(b)) => a.cmp(b),
            (Sort::Variable(_), Sort::Actual { .. }) => Ordering::Less,
            (Sort::Actual { .. }, Sort::Variable(_)) => Ordering::Greater,
            (
                Sort::Actual {
                    name: left_name,
                    args: left_args,
                },
                Sort::Actual {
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
    Ordering::Equal
}

pub(crate) fn sort_hash_slow<H: Hasher>(sort: &Sort, state: &mut H) {
    let mut work = vec![sort];
    while let Some(node) = work.pop() {
        match node {
            Sort::Variable(name) => {
                0_u8.hash(state);
                name.hash(state);
            }
            Sort::Actual { name, args } => {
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

impl PartialEq for Sort {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Variable(a), Self::Variable(b)) => a == b,
            (Self::Variable(_), Self::Actual { .. }) | (Self::Actual { .. }, Self::Variable(_)) => {
                false
            }
            (Self::Actual { name: a, args: x }, Self::Actual { name: b, args: y })
                if x.is_empty() || y.is_empty() =>
            {
                x.len() == y.len() && a == b
            }
            _ => sort_eq_slow(self, other),
        }
    }
}

impl Eq for Sort {}

impl PartialOrd for Sort {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Sort {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Variable(a), Self::Variable(b)) => a.cmp(b),
            (Self::Variable(_), Self::Actual { .. }) => Ordering::Less,
            (Self::Actual { .. }, Self::Variable(_)) => Ordering::Greater,
            (Self::Actual { name: a, args: x }, Self::Actual { name: b, args: y }) => {
                let ord = a.cmp(b).then_with(|| x.len().cmp(&y.len()));
                if ord.is_ne() || x.is_empty() {
                    ord
                } else {
                    sort_cmp_slow(self, other)
                }
            }
        }
    }
}

impl Hash for Sort {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        match self {
            Self::Variable(name) => {
                0_u8.hash(state);
                name.hash(state);
            }
            Self::Actual { name, args } if args.is_empty() => {
                1_u8.hash(state);
                name.hash(state);
                0_usize.hash(state);
            }
            Self::Actual { .. } => sort_hash_slow(self, state),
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

/// Complete KORE 7.1.337 pattern expression with iterative stack-safe `Drop`, `Clone`, `PartialEq`, `Hash`, `Serialize`, and `Deserialize`.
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

#[derive(Serialize)]
enum FlatSortRef<'a> {
    Variable(&'a Identifier),
    Actual { name: &'a Identifier, arity: usize },
}

#[derive(Deserialize)]
enum FlatSortOwned {
    Variable(Identifier),
    Actual { name: Identifier, arity: usize },
}

impl Serialize for Sort {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut nodes = Vec::new();
        let mut work = vec![(self, false)];
        while let Some((node, visited)) = work.pop() {
            match node {
                Self::Variable(id) => nodes.push(FlatSortRef::Variable(id)),
                Self::Actual { name, args } if args.is_empty() => {
                    nodes.push(FlatSortRef::Actual { name, arity: 0 });
                }
                Self::Actual { name, args } => {
                    if visited {
                        nodes.push(FlatSortRef::Actual {
                            name,
                            arity: args.len(),
                        });
                    } else {
                        work.push((node, true));
                        for arg in args.iter().rev() {
                            work.push((arg, false));
                        }
                    }
                }
            }
        }
        nodes.serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for Sort {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let nodes = Vec::<FlatSortOwned>::deserialize(deserializer)?;
        let mut stack: Vec<Self> = Vec::new();
        for node in nodes {
            match node {
                FlatSortOwned::Variable(id) => stack.push(Self::Variable(id)),
                FlatSortOwned::Actual { name, arity } => {
                    if stack.len() < arity {
                        return Err(serde::de::Error::custom(
                            "malformed serialized Sort: stack underflow",
                        ));
                    }
                    let split = stack.len() - arity;
                    let args: Box<[Self]> = stack.drain(split..).collect();
                    stack.push(Self::Actual { name, args });
                }
            }
        }
        if stack.len() != 1 {
            return Err(serde::de::Error::custom(
                "malformed serialized Sort: expected single root",
            ));
        }
        Ok(stack.pop().expect("checked stack len == 1"))
    }
}

#[derive(Serialize)]
enum FlatPatternRef<'a> {
    ElementVariable {
        name: &'a Identifier,
        sort: &'a Sort,
    },
    SetVariable {
        name: &'a Identifier,
        sort: &'a Sort,
    },
    StringLiteral(&'a str),
    Application {
        symbol: &'a Identifier,
        sort_args: &'a [Sort],
        arity: usize,
    },
    DomainValue {
        sort: &'a Sort,
        value: &'a str,
    },
    Top {
        sort: &'a Sort,
    },
    Bottom {
        sort: &'a Sort,
    },
    Not {
        sort: &'a Sort,
    },
    And {
        sort: &'a Sort,
        arity: usize,
    },
    Or {
        sort: &'a Sort,
        arity: usize,
    },
    Implies {
        sort: &'a Sort,
    },
    Iff {
        sort: &'a Sort,
    },
    Exists {
        sort: &'a Sort,
        variable: &'a Variable,
    },
    Forall {
        sort: &'a Sort,
        variable: &'a Variable,
    },
    Mu {
        variable: &'a Variable,
    },
    Nu {
        variable: &'a Variable,
    },
    Ceil {
        operand_sort: &'a Sort,
        result_sort: &'a Sort,
    },
    Floor {
        operand_sort: &'a Sort,
        result_sort: &'a Sort,
    },
    Equals {
        operand_sort: &'a Sort,
        result_sort: &'a Sort,
    },
    In {
        operand_sort: &'a Sort,
        result_sort: &'a Sort,
    },
    Next {
        sort: &'a Sort,
    },
    Rewrites {
        sort: &'a Sort,
    },
    LeftAssoc {
        symbol: &'a Identifier,
        sort_args: &'a [Sort],
        arity: usize,
    },
    RightAssoc {
        symbol: &'a Identifier,
        sort_args: &'a [Sort],
        arity: usize,
    },
}

#[derive(Deserialize)]
enum FlatPatternOwned {
    ElementVariable {
        name: Identifier,
        sort: Sort,
    },
    SetVariable {
        name: Identifier,
        sort: Sort,
    },
    StringLiteral(String),
    Application {
        symbol: Identifier,
        sort_args: Box<[Sort]>,
        arity: usize,
    },
    DomainValue {
        sort: Sort,
        value: String,
    },
    Top {
        sort: Sort,
    },
    Bottom {
        sort: Sort,
    },
    Not {
        sort: Sort,
    },
    And {
        sort: Sort,
        arity: usize,
    },
    Or {
        sort: Sort,
        arity: usize,
    },
    Implies {
        sort: Sort,
    },
    Iff {
        sort: Sort,
    },
    Exists {
        sort: Sort,
        variable: Variable,
    },
    Forall {
        sort: Sort,
        variable: Variable,
    },
    Mu {
        variable: Variable,
    },
    Nu {
        variable: Variable,
    },
    Ceil {
        operand_sort: Sort,
        result_sort: Sort,
    },
    Floor {
        operand_sort: Sort,
        result_sort: Sort,
    },
    Equals {
        operand_sort: Sort,
        result_sort: Sort,
    },
    In {
        operand_sort: Sort,
        result_sort: Sort,
    },
    Next {
        sort: Sort,
    },
    Rewrites {
        sort: Sort,
    },
    LeftAssoc {
        symbol: Identifier,
        sort_args: Box<[Sort]>,
        arity: usize,
    },
    RightAssoc {
        symbol: Identifier,
        sort_args: Box<[Sort]>,
        arity: usize,
    },
}

impl Pattern {
    fn to_flat_ref(&self) -> FlatPatternRef<'_> {
        match self {
            Self::ElementVariable { name, sort } => FlatPatternRef::ElementVariable { name, sort },
            Self::SetVariable { name, sort } => FlatPatternRef::SetVariable { name, sort },
            Self::StringLiteral(value) => FlatPatternRef::StringLiteral(value),
            Self::Application {
                symbol,
                sort_args,
                args,
            } => FlatPatternRef::Application {
                symbol,
                sort_args,
                arity: args.len(),
            },
            Self::DomainValue { sort, value } => FlatPatternRef::DomainValue { sort, value },
            Self::Top { sort } => FlatPatternRef::Top { sort },
            Self::Bottom { sort } => FlatPatternRef::Bottom { sort },
            Self::Not { sort, .. } => FlatPatternRef::Not { sort },
            Self::And { sort, args } => FlatPatternRef::And {
                sort,
                arity: args.len(),
            },
            Self::Or { sort, args } => FlatPatternRef::Or {
                sort,
                arity: args.len(),
            },
            Self::Implies { sort, .. } => FlatPatternRef::Implies { sort },
            Self::Iff { sort, .. } => FlatPatternRef::Iff { sort },
            Self::Exists { sort, variable, .. } => FlatPatternRef::Exists { sort, variable },
            Self::Forall { sort, variable, .. } => FlatPatternRef::Forall { sort, variable },
            Self::Mu { variable, .. } => FlatPatternRef::Mu { variable },
            Self::Nu { variable, .. } => FlatPatternRef::Nu { variable },
            Self::Ceil {
                operand_sort,
                result_sort,
                ..
            } => FlatPatternRef::Ceil {
                operand_sort,
                result_sort,
            },
            Self::Floor {
                operand_sort,
                result_sort,
                ..
            } => FlatPatternRef::Floor {
                operand_sort,
                result_sort,
            },
            Self::Equals {
                operand_sort,
                result_sort,
                ..
            } => FlatPatternRef::Equals {
                operand_sort,
                result_sort,
            },
            Self::In {
                operand_sort,
                result_sort,
                ..
            } => FlatPatternRef::In {
                operand_sort,
                result_sort,
            },
            Self::Next { sort, .. } => FlatPatternRef::Next { sort },
            Self::Rewrites { sort, .. } => FlatPatternRef::Rewrites { sort },
            Self::LeftAssoc {
                symbol,
                sort_args,
                args,
            } => FlatPatternRef::LeftAssoc {
                symbol,
                sort_args,
                arity: args.len(),
            },
            Self::RightAssoc {
                symbol,
                sort_args,
                args,
            } => FlatPatternRef::RightAssoc {
                symbol,
                sort_args,
                arity: args.len(),
            },
        }
    }
}

impl Serialize for Pattern {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut nodes = Vec::new();
        let mut work = vec![(self, false)];
        let mut children = Vec::new();
        while let Some((node, visited)) = work.pop() {
            if visited {
                nodes.push(node.to_flat_ref());
            } else {
                children.clear();
                node.direct_children(&mut children);
                if children.is_empty() {
                    nodes.push(node.to_flat_ref());
                } else {
                    work.push((node, true));
                    for &child in children.iter().rev() {
                        work.push((child, false));
                    }
                }
            }
        }
        nodes.serialize(serializer)
    }
}

fn pop_one<E: serde::de::Error>(stack: &mut Vec<Pattern>) -> Result<Box<Pattern>, E> {
    stack
        .pop()
        .map(Box::new)
        .ok_or_else(|| E::custom("malformed serialized Pattern: stack underflow"))
}

fn pop_two<E: serde::de::Error>(
    stack: &mut Vec<Pattern>,
) -> Result<(Box<Pattern>, Box<Pattern>), E> {
    let right = pop_one(stack)?;
    let left = pop_one(stack)?;
    Ok((left, right))
}

fn pop_many<E: serde::de::Error>(
    stack: &mut Vec<Pattern>,
    arity: usize,
) -> Result<Box<[Pattern]>, E> {
    if stack.len() < arity {
        return Err(E::custom("malformed serialized Pattern: stack underflow"));
    }
    let split = stack.len() - arity;
    Ok(stack.drain(split..).collect())
}

impl<'de> Deserialize<'de> for Pattern {
    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive iterative post-order decoder over all 24 KORE Pattern variants"
    )]
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let nodes = Vec::<FlatPatternOwned>::deserialize(deserializer)?;
        let mut stack: Vec<Self> = Vec::new();
        for node in nodes {
            let pat = match node {
                FlatPatternOwned::ElementVariable { name, sort } => {
                    Self::ElementVariable { name, sort }
                }
                FlatPatternOwned::SetVariable { name, sort } => Self::SetVariable { name, sort },
                FlatPatternOwned::StringLiteral(value) => Self::StringLiteral(value),
                FlatPatternOwned::Application {
                    symbol,
                    sort_args,
                    arity,
                } => Self::Application {
                    symbol,
                    sort_args,
                    args: pop_many(&mut stack, arity)?,
                },
                FlatPatternOwned::DomainValue { sort, value } => Self::DomainValue { sort, value },
                FlatPatternOwned::Top { sort } => Self::Top { sort },
                FlatPatternOwned::Bottom { sort } => Self::Bottom { sort },
                FlatPatternOwned::Not { sort } => Self::Not {
                    sort,
                    arg: pop_one(&mut stack)?,
                },
                FlatPatternOwned::And { sort, arity } => Self::And {
                    sort,
                    args: pop_many(&mut stack, arity)?,
                },
                FlatPatternOwned::Or { sort, arity } => Self::Or {
                    sort,
                    args: pop_many(&mut stack, arity)?,
                },
                FlatPatternOwned::Implies { sort } => {
                    let (left, right) = pop_two(&mut stack)?;
                    Self::Implies { sort, left, right }
                }
                FlatPatternOwned::Iff { sort } => {
                    let (left, right) = pop_two(&mut stack)?;
                    Self::Iff { sort, left, right }
                }
                FlatPatternOwned::Exists { sort, variable } => Self::Exists {
                    sort,
                    variable: Box::new(variable),
                    body: pop_one(&mut stack)?,
                },
                FlatPatternOwned::Forall { sort, variable } => Self::Forall {
                    sort,
                    variable: Box::new(variable),
                    body: pop_one(&mut stack)?,
                },
                FlatPatternOwned::Mu { variable } => Self::Mu {
                    variable: Box::new(variable),
                    body: pop_one(&mut stack)?,
                },
                FlatPatternOwned::Nu { variable } => Self::Nu {
                    variable: Box::new(variable),
                    body: pop_one(&mut stack)?,
                },
                FlatPatternOwned::Ceil {
                    operand_sort,
                    result_sort,
                } => Self::Ceil {
                    operand_sort: Box::new(operand_sort),
                    result_sort,
                    arg: pop_one(&mut stack)?,
                },
                FlatPatternOwned::Floor {
                    operand_sort,
                    result_sort,
                } => Self::Floor {
                    operand_sort: Box::new(operand_sort),
                    result_sort,
                    arg: pop_one(&mut stack)?,
                },
                FlatPatternOwned::Equals {
                    operand_sort,
                    result_sort,
                } => {
                    let (left, right) = pop_two(&mut stack)?;
                    Self::Equals {
                        operand_sort: Box::new(operand_sort),
                        result_sort,
                        left,
                        right,
                    }
                }
                FlatPatternOwned::In {
                    operand_sort,
                    result_sort,
                } => {
                    let (left, right) = pop_two(&mut stack)?;
                    Self::In {
                        operand_sort: Box::new(operand_sort),
                        result_sort,
                        left,
                        right,
                    }
                }
                FlatPatternOwned::Next { sort } => Self::Next {
                    sort,
                    arg: pop_one(&mut stack)?,
                },
                FlatPatternOwned::Rewrites { sort } => {
                    let (left, right) = pop_two(&mut stack)?;
                    Self::Rewrites { sort, left, right }
                }
                FlatPatternOwned::LeftAssoc {
                    symbol,
                    sort_args,
                    arity,
                } => Self::LeftAssoc {
                    symbol,
                    sort_args,
                    args: pop_many(&mut stack, arity)?,
                },
                FlatPatternOwned::RightAssoc {
                    symbol,
                    sort_args,
                    arity,
                } => Self::RightAssoc {
                    symbol,
                    sort_args,
                    args: pop_many(&mut stack, arity)?,
                },
            };
            stack.push(pat);
        }
        if stack.len() != 1 {
            return Err(serde::de::Error::custom(
                "malformed serialized Pattern: expected single root",
            ));
        }
        Ok(stack.pop().expect("checked stack len == 1"))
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

#[cfg(test)]
mod intern_tests {
    use super::Identifier;
    use std::collections::hash_map::DefaultHasher;
    use std::hash::{Hash, Hasher};

    fn hash_of<T: Hash>(value: &T) -> u64 {
        let mut h = DefaultHasher::new();
        value.hash(&mut h);
        h.finish()
    }

    #[test]
    fn identifier_interns_and_preserves_string_ord_hash_and_serde() {
        let a = Identifier::new("SortInt");
        let b = Identifier::from(String::from("SortInt"));
        let c = Identifier::from("SortBool");
        assert!(a.ptr_eq(&b), "equal identifiers must share the interned Arc");
        assert_eq!(a, b);
        assert!(c < a, "Ord must follow resolved string order, not intern order");
        assert_eq!(hash_of(&a), hash_of(&"SortInt"));
        let bytes = postcard::to_allocvec(&a).expect("serialize");
        let decoded: Identifier = postcard::from_bytes(&bytes).expect("deserialize");
        assert!(decoded.ptr_eq(&a));
    }
}

#[cfg(test)]
mod sort_fast_path_tests {
    use super::{Sort, sort_cmp_slow, sort_eq_slow, sort_hash_slow};
    use std::hash::{Hash, Hasher};

    #[derive(Default)]
    struct RecordingHasher(Vec<u8>);

    impl Hasher for RecordingHasher {
        fn finish(&self) -> u64 {
            0
        }

        fn write(&mut self, bytes: &[u8]) {
            self.0.extend_from_slice(bytes);
        }
    }

    struct Lcg(u64);

    impl Lcg {
        fn below(&mut self, bound: u64) -> u64 {
            self.0 = self
                .0
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            (self.0 >> 33) % bound
        }
    }

    const NAMES: [&str; 4] = ["SortA", "SortB", "S", "T"];

    fn random_sort(rng: &mut Lcg, depth: u32) -> Sort {
        let name = NAMES[usize::try_from(rng.below(4)).expect("index fits usize")];
        if depth == 0 || rng.below(3) == 0 {
            return if rng.below(2) == 0 {
                Sort::variable(name)
            } else {
                Sort::concrete(name)
            };
        }
        let arity = rng.below(3);
        let args: Vec<Sort> = (0..arity).map(|_| random_sort(rng, depth - 1)).collect();
        Sort::actual(name, args)
    }

    fn fast_stream(sort: &Sort) -> Vec<u8> {
        let mut h = RecordingHasher::default();
        sort.hash(&mut h);
        h.0
    }

    fn slow_stream(sort: &Sort) -> Vec<u8> {
        let mut h = RecordingHasher::default();
        sort_hash_slow(sort, &mut h);
        h.0
    }

    #[test]
    fn fast_paths_match_structural_slow_paths_on_random_sorts() {
        let mut rng = Lcg(0x5eed_1234_abcd_0001);
        let mut equal_pairs = 0_usize;
        for _ in 0..10_000 {
            let a = random_sort(&mut rng, 6);
            let b = if rng.below(4) == 0 {
                a.clone()
            } else {
                random_sort(&mut rng, 6)
            };
            assert_eq!(a == b, sort_eq_slow(&a, &b), "eq mismatch for {a:?} vs {b:?}");
            assert_eq!(a.cmp(&b), sort_cmp_slow(&a, &b), "cmp mismatch for {a:?} vs {b:?}");
            assert_eq!(b.cmp(&a), sort_cmp_slow(&b, &a), "cmp mismatch for {b:?} vs {a:?}");
            assert_eq!(fast_stream(&a), slow_stream(&a), "hash stream mismatch for {a:?}");
            if a == b {
                equal_pairs += 1;
                assert_eq!(fast_stream(&a), fast_stream(&b));
            }
        }
        assert!(equal_pairs > 0, "generator must exercise equal pairs");
    }

    #[test]
    fn nullary_and_variable_fast_paths_are_exact() {
        let int = Sort::concrete("SortInt");
        let int2 = Sort::concrete(String::from("SortInt"));
        let var = Sort::variable("SortInt");
        let list = Sort::actual("SortInt", [Sort::concrete("SortInt")]);
        assert_eq!(int, int2);
        assert_ne!(int, var);
        assert_ne!(int, list);
        assert_ne!(list, int);
        assert!(var < int, "variables order before actual sorts");
        assert!(int < list, "nullary orders before same-name applied sort");
        assert_eq!(fast_stream(&int), slow_stream(&int));
        assert_eq!(fast_stream(&var), slow_stream(&var));
        assert_ne!(fast_stream(&int), fast_stream(&var));
    }
}
