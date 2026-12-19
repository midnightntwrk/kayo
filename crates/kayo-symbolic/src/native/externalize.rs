//! Unified streaming KORE externalizer supporting both AST construction (`AstKoreSink`)
//! and zero-AST canonical text streaming (`TextKoreSink`).

use std::borrow::Cow;
use std::fmt;
use std::sync::Arc;

use kayo_kore::string::write_quoted_str;
use kayo_kore::{Identifier, Pattern, Sort as KoreSort, Variable};
use rustc_hash::FxHashMap;
use thiserror::Error;

use crate::native::collections::PersistentMap;
use crate::native::predicate::{PatternState, Predicate, PredicateKind};
use crate::native::symbol::{CollectionSymbols, SortId, SortRef, SymbolTable};
use crate::native::term::{Term, TermKind};

/// Hard upper bound on emitted KORE pattern nodes during a single externalization pass.
///
/// Prevents DAG-shared native [`Term`] trees (for example, a doubling rewrite rule
/// `c(X) => c(d(X, X))` representing `2^256` leaves in 256 `Arc` nodes) from unrolling into
/// unbounded host memory when converted to an unshared [`kayo_kore::Pattern`] tree.
pub const DEFAULT_MAX_EXTERNALIZE_NODES: usize = 500_000;

/// Errors produced while externalizing native symbolic terms, predicates, or states to KORE.
#[derive(Debug, Error)]
pub enum ExternalizeError {
    /// Referenced [`SortId`] is not present in the supplied [`SymbolTable`].
    #[error("unknown sort id `{0:?}` in symbol table")]
    UnknownSort(SortId),
    /// Formatting into a text writer failed.
    #[error("KORE text formatting error: {0}")]
    Format(#[from] fmt::Error),
    /// Sink received an unbalanced or unexpected pattern event sequence.
    #[error("malformed KORE pattern event stream: {0}")]
    MalformedEventStream(&'static str),
    /// Externalizing a DAG-shared term exceeded the unshared pattern node budget.
    #[error("KORE externalization exceeded node budget ({max_nodes} nodes)")]
    NodeBudgetExceeded {
        /// Maximum number of emitted pattern nodes permitted.
        max_nodes: usize,
    },
}

/// Streaming KORE pattern event consumed by [`KoreSink`].
#[derive(Clone, Copy, Debug)]
pub enum KorePatternEvent<'a> {
    /// Element variable `name:sort`.
    ElementVariable {
        /// Variable identifier.
        name: &'a str,
        /// Variable sort.
        sort: &'a SortRef,
    },
    /// Set variable `@name:sort` (`name` includes the leading `@`).
    SetVariable {
        /// Variable identifier including leading `@`.
        name: &'a str,
        /// Variable sort.
        sort: &'a SortRef,
    },
    /// Domain value `\dv{sort}("value")`.
    DomainValue {
        /// Domain sort.
        sort: &'a SortRef,
        /// Unquoted domain value payload.
        value: &'a str,
    },
    /// Top pattern `\top{sort}()`.
    Top {
        /// Pattern sort.
        sort: &'a SortRef,
    },
    /// Bottom pattern `\bottom{sort}()`.
    Bottom {
        /// Pattern sort.
        sort: &'a SortRef,
    },
    /// Opens a symbol application `symbol{sort_args...}(...)`.
    BeginApplication {
        /// Head symbol name.
        symbol: &'a str,
        /// Sort arguments.
        sort_args: &'a [SortRef],
        /// Number of argument subpatterns to follow.
        arity: usize,
    },
    /// Opens a negation `\not{sort}(...)`.
    BeginNot {
        /// Pattern sort.
        sort: &'a SortRef,
    },
    /// Opens a conjunction `\and{sort}(...)`.
    BeginAnd {
        /// Pattern sort.
        sort: &'a SortRef,
        /// Number of conjunct subpatterns to follow.
        arity: usize,
    },
    /// Opens a disjunction `\or{sort}(...)`.
    BeginOr {
        /// Pattern sort.
        sort: &'a SortRef,
        /// Number of disjunct subpatterns to follow.
        arity: usize,
    },
    /// Opens an implication `\implies{sort}(left, right)`.
    BeginImplies {
        /// Pattern sort.
        sort: &'a SortRef,
    },
    /// Opens an equality predicate `\equals{operand_sort, result_sort}(left, right)`.
    BeginEquals {
        /// Operand sort.
        operand_sort: &'a SortRef,
        /// Result sort.
        result_sort: &'a SortRef,
    },
    /// Opens a ceiling predicate `\ceil{operand_sort, result_sort}(arg)`.
    BeginCeil {
        /// Operand sort.
        operand_sort: &'a SortRef,
        /// Result sort.
        result_sort: &'a SortRef,
    },
    /// Opens a membership predicate `\in{operand_sort, result_sort}(left, right)`.
    BeginIn {
        /// Operand sort.
        operand_sort: &'a SortRef,
        /// Result sort.
        result_sort: &'a SortRef,
    },
    /// Opens an existential quantifier `\exists{result_sort}(var_name:var_sort, body)`.
    BeginExists {
        /// Result sort.
        result_sort: &'a SortRef,
        /// Bound element variable name.
        var_name: &'a str,
        /// Bound element variable sort.
        var_sort: &'a SortRef,
    },
    /// Closes the most recently opened composite pattern.
    End,
}

/// Object-safe streaming target for externalizing symbolic terms, predicates, and states.
pub trait KoreSink {
    /// Consumes one streaming KORE pattern event.
    ///
    /// # Errors
    /// Returns [`ExternalizeError`] if formatting fails or the event sequence is malformed.
    fn emit_pattern(&mut self, event: KorePatternEvent<'_>) -> Result<(), ExternalizeError>;
}

#[derive(Debug)]
enum AstFrameKind {
    Application {
        symbol: Identifier,
        sort_args: Box<[KoreSort]>,
    },
    Not {
        sort: KoreSort,
    },
    And {
        sort: KoreSort,
    },
    Or {
        sort: KoreSort,
    },
    Implies {
        sort: KoreSort,
    },
    Equals {
        operand_sort: KoreSort,
        result_sort: KoreSort,
    },
    Ceil {
        operand_sort: KoreSort,
        result_sort: KoreSort,
    },
    In {
        operand_sort: KoreSort,
        result_sort: KoreSort,
    },
    Exists {
        result_sort: KoreSort,
        variable: Variable,
    },
}

#[derive(Debug)]
struct AstFrame {
    kind: AstFrameKind,
    children: Vec<Pattern>,
}

/// [`KoreSink`] implementation that materializes a [`kayo_kore::Pattern`] AST directly.
#[derive(Debug, Default)]
pub struct AstKoreSink {
    frames: Vec<AstFrame>,
    root: Option<Pattern>,
}

impl AstKoreSink {
    /// Creates an empty AST sink.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            frames: Vec::new(),
            root: None,
        }
    }

    /// Consumes the sink and returns the completed [`kayo_kore::Pattern`].
    ///
    /// # Errors
    /// Returns [`ExternalizeError::MalformedEventStream`] if frames remain unclosed or no pattern
    /// was emitted.
    pub fn finish(self) -> Result<Pattern, ExternalizeError> {
        if !self.frames.is_empty() {
            return Err(ExternalizeError::MalformedEventStream(
                "unclosed composite pattern frame",
            ));
        }
        self.root.ok_or(ExternalizeError::MalformedEventStream(
            "no pattern emitted to AstKoreSink",
        ))
    }

    fn push_frame(&mut self, kind: AstFrameKind, capacity: usize) {
        self.frames.push(AstFrame {
            kind,
            children: Vec::with_capacity(capacity),
        });
    }

    fn emit_begin_event(&mut self, event: KorePatternEvent<'_>) {
        let (kind, cap) = match event {
            KorePatternEvent::BeginApplication {
                symbol,
                sort_args,
                arity,
            } => (
                AstFrameKind::Application {
                    symbol: Identifier::new(symbol),
                    sort_args: sort_args
                        .iter()
                        .map(SortRef::to_kore_sort)
                        .collect::<Vec<_>>()
                        .into_boxed_slice(),
                },
                arity,
            ),
            KorePatternEvent::BeginNot { sort } => {
                (AstFrameKind::Not { sort: sort.to_kore_sort() }, 1)
            }
            KorePatternEvent::BeginAnd { sort, arity } => {
                (AstFrameKind::And { sort: sort.to_kore_sort() }, arity)
            }
            KorePatternEvent::BeginOr { sort, arity } => {
                (AstFrameKind::Or { sort: sort.to_kore_sort() }, arity)
            }
            KorePatternEvent::BeginImplies { sort } => {
                (AstFrameKind::Implies { sort: sort.to_kore_sort() }, 2)
            }
            KorePatternEvent::BeginEquals {
                operand_sort,
                result_sort,
            } => (
                AstFrameKind::Equals {
                    operand_sort: operand_sort.to_kore_sort(),
                    result_sort: result_sort.to_kore_sort(),
                },
                2,
            ),
            KorePatternEvent::BeginCeil {
                operand_sort,
                result_sort,
            } => (
                AstFrameKind::Ceil {
                    operand_sort: operand_sort.to_kore_sort(),
                    result_sort: result_sort.to_kore_sort(),
                },
                1,
            ),
            KorePatternEvent::BeginIn {
                operand_sort,
                result_sort,
            } => (
                AstFrameKind::In {
                    operand_sort: operand_sort.to_kore_sort(),
                    result_sort: result_sort.to_kore_sort(),
                },
                2,
            ),
            KorePatternEvent::BeginExists {
                result_sort,
                var_name,
                var_sort,
            } => (
                AstFrameKind::Exists {
                    result_sort: result_sort.to_kore_sort(),
                    variable: Variable::element(var_name, var_sort.to_kore_sort()),
                },
                1,
            ),
            KorePatternEvent::ElementVariable { .. }
            | KorePatternEvent::SetVariable { .. }
            | KorePatternEvent::DomainValue { .. }
            | KorePatternEvent::Top { .. }
            | KorePatternEvent::Bottom { .. }
            | KorePatternEvent::End => return,
        };
        self.push_frame(kind, cap);
    }

    fn push_completed(&mut self, pattern: Pattern) -> Result<(), ExternalizeError> {
        if let Some(frame) = self.frames.last_mut() {
            frame.children.push(pattern);
            Ok(())
        } else if self.root.is_none() {
            self.root = Some(pattern);
            Ok(())
        } else {
            Err(ExternalizeError::MalformedEventStream(
                "multiple root patterns emitted to AstKoreSink",
            ))
        }
    }
}

impl KoreSink for AstKoreSink {
    fn emit_pattern(&mut self, event: KorePatternEvent<'_>) -> Result<(), ExternalizeError> {
        match event {
            KorePatternEvent::ElementVariable { name, sort } => {
                self.push_completed(Pattern::ElementVariable {
                    name: Identifier::new(name),
                    sort: sort.to_kore_sort(),
                })
            }
            KorePatternEvent::SetVariable { name, sort } => {
                self.push_completed(Pattern::SetVariable {
                    name: Identifier::new(name),
                    sort: sort.to_kore_sort(),
                })
            }
            KorePatternEvent::DomainValue { sort, value } => {
                self.push_completed(Pattern::DomainValue {
                    sort: sort.to_kore_sort(),
                    value: value.to_owned(),
                })
            }
            KorePatternEvent::Top { sort } => self.push_completed(Pattern::Top {
                sort: sort.to_kore_sort(),
            }),
            KorePatternEvent::Bottom { sort } => self.push_completed(Pattern::Bottom {
                sort: sort.to_kore_sort(),
            }),
            KorePatternEvent::BeginApplication { .. }
            | KorePatternEvent::BeginNot { .. }
            | KorePatternEvent::BeginAnd { .. }
            | KorePatternEvent::BeginOr { .. }
            | KorePatternEvent::BeginImplies { .. }
            | KorePatternEvent::BeginEquals { .. }
            | KorePatternEvent::BeginCeil { .. }
            | KorePatternEvent::BeginIn { .. }
            | KorePatternEvent::BeginExists { .. } => {
                self.emit_begin_event(event);
                Ok(())
            }
            KorePatternEvent::End => {
                let frame = self.frames.pop().ok_or(
                    ExternalizeError::MalformedEventStream("unexpected End without open frame"),
                )?;
                let pattern = close_ast_frame(frame)?;
                self.push_completed(pattern)
            }
        }
    }
}

fn close_ast_frame(frame: AstFrame) -> Result<Pattern, ExternalizeError> {
    let mut children = frame.children.into_iter();
    match frame.kind {
        AstFrameKind::Application { symbol, sort_args } => Ok(Pattern::Application {
            symbol,
            sort_args,
            args: children.collect::<Vec<_>>().into_boxed_slice(),
        }),
        AstFrameKind::Not { sort } => {
            let arg = take_single_child(&mut children)?;
            Ok(Pattern::Not {
                sort,
                arg: Box::new(arg),
            })
        }
        AstFrameKind::And { sort } => Ok(Pattern::And {
            sort,
            args: children.collect::<Vec<_>>().into_boxed_slice(),
        }),
        AstFrameKind::Or { sort } => Ok(Pattern::Or {
            sort,
            args: children.collect::<Vec<_>>().into_boxed_slice(),
        }),
        AstFrameKind::Implies { sort } => {
            let (left, right) = take_pair_children(&mut children)?;
            Ok(Pattern::Implies {
                sort,
                left: Box::new(left),
                right: Box::new(right),
            })
        }
        AstFrameKind::Equals {
            operand_sort,
            result_sort,
        } => {
            let (left, right) = take_pair_children(&mut children)?;
            Ok(Pattern::Equals {
                operand_sort: Box::new(operand_sort),
                result_sort,
                left: Box::new(left),
                right: Box::new(right),
            })
        }
        AstFrameKind::Ceil {
            operand_sort,
            result_sort,
        } => {
            let arg = take_single_child(&mut children)?;
            Ok(Pattern::Ceil {
                operand_sort: Box::new(operand_sort),
                result_sort,
                arg: Box::new(arg),
            })
        }
        AstFrameKind::In {
            operand_sort,
            result_sort,
        } => {
            let (left, right) = take_pair_children(&mut children)?;
            Ok(Pattern::In {
                operand_sort: Box::new(operand_sort),
                result_sort,
                left: Box::new(left),
                right: Box::new(right),
            })
        }
        AstFrameKind::Exists {
            result_sort,
            variable,
        } => {
            let body = take_single_child(&mut children)?;
            Ok(Pattern::Exists {
                sort: result_sort,
                variable: Box::new(variable),
                body: Box::new(body),
            })
        }
    }
}

fn take_single_child(
    children: &mut std::vec::IntoIter<Pattern>,
) -> Result<Pattern, ExternalizeError> {
    let first = children.next().ok_or(ExternalizeError::MalformedEventStream(
        "expected unary child pattern",
    ))?;
    if children.next().is_some() {
        return Err(ExternalizeError::MalformedEventStream(
            "expected exactly one child pattern",
        ));
    }
    Ok(first)
}

fn take_pair_children(
    children: &mut std::vec::IntoIter<Pattern>,
) -> Result<(Pattern, Pattern), ExternalizeError> {
    let left = children.next().ok_or(ExternalizeError::MalformedEventStream(
        "expected first binary child pattern",
    ))?;
    let right = children.next().ok_or(ExternalizeError::MalformedEventStream(
        "expected second binary child pattern",
    ))?;
    if children.next().is_some() {
        return Err(ExternalizeError::MalformedEventStream(
            "expected exactly two child patterns",
        ));
    }
    Ok((left, right))
}

/// [`KoreSink`] implementation streaming canonical KORE text directly to `W` without allocating
/// any intermediate [`kayo_kore::Pattern`] AST nodes.
#[derive(Debug)]
pub struct TextKoreSink<W: fmt::Write> {
    writer: W,
    child_counts: Vec<usize>,
}

impl<W: fmt::Write> TextKoreSink<W> {
    /// Creates a streaming text sink wrapping `writer`.
    #[must_use]
    pub const fn new(writer: W) -> Self {
        Self {
            writer,
            child_counts: Vec::new(),
        }
    }

    /// Borrows the underlying writer.
    #[must_use]
    pub const fn writer(&self) -> &W {
        &self.writer
    }

    /// Consumes the sink and returns the underlying writer.
    ///
    /// # Errors
    /// Returns [`ExternalizeError::MalformedEventStream`] if any composite frame was left unclosed.
    pub fn finish(self) -> Result<W, ExternalizeError> {
        if !self.child_counts.is_empty() {
            return Err(ExternalizeError::MalformedEventStream(
                "unclosed composite pattern frame in TextKoreSink",
            ));
        }
        Ok(self.writer)
    }

    /// Consumes the sink and returns the underlying writer without checking open frames.
    #[must_use]
    pub fn into_inner(self) -> W {
        self.writer
    }

    fn begin_item(&mut self) -> Result<(), ExternalizeError> {
        if let Some(count) = self.child_counts.last_mut() {
            if *count > 0 {
                self.writer.write_str(", ")?;
            }
            *count += 1;
        }
        Ok(())
    }

    fn write_nullary(&mut self, head: &str, sort: &SortRef) -> Result<(), ExternalizeError> {
        self.begin_item()?;
        self.writer.write_str(head)?;
        sort.write_kore_sort(&mut self.writer)?;
        self.writer.write_str("}()")?;
        Ok(())
    }

    fn write_application_open(
        &mut self,
        symbol: &str,
        sort_args: &[SortRef],
    ) -> Result<(), ExternalizeError> {
        self.begin_item()?;
        self.writer.write_str(symbol)?;
        self.writer.write_char('{')?;
        for (idx, sort) in sort_args.iter().enumerate() {
            if idx > 0 {
                self.writer.write_str(", ")?;
            }
            sort.write_kore_sort(&mut self.writer)?;
        }
        self.writer.write_str("}(")?;
        self.child_counts.push(0);
        Ok(())
    }

    fn write_one_sort_open(
        &mut self,
        head: &str,
        sort: &SortRef,
    ) -> Result<(), ExternalizeError> {
        self.begin_item()?;
        self.writer.write_str(head)?;
        sort.write_kore_sort(&mut self.writer)?;
        self.writer.write_str("}(")?;
        self.child_counts.push(0);
        Ok(())
    }

    fn write_two_sort_open(
        &mut self,
        head: &str,
        first: &SortRef,
        second: &SortRef,
    ) -> Result<(), ExternalizeError> {
        self.begin_item()?;
        self.writer.write_str(head)?;
        first.write_kore_sort(&mut self.writer)?;
        self.writer.write_str(", ")?;
        second.write_kore_sort(&mut self.writer)?;
        self.writer.write_str("}(")?;
        self.child_counts.push(0);
        Ok(())
    }

    fn write_exists_open(
        &mut self,
        result_sort: &SortRef,
        var_name: &str,
        var_sort: &SortRef,
    ) -> Result<(), ExternalizeError> {
        self.begin_item()?;
        self.writer.write_str("\\exists{")?;
        result_sort.write_kore_sort(&mut self.writer)?;
        self.writer.write_str("}(")?;
        self.writer.write_str(var_name)?;
        self.writer.write_char(':')?;
        var_sort.write_kore_sort(&mut self.writer)?;
        self.writer.write_str(", ")?;
        self.child_counts.push(0);
        Ok(())
    }
}

impl<W: fmt::Write> KoreSink for TextKoreSink<W> {
    fn emit_pattern(&mut self, event: KorePatternEvent<'_>) -> Result<(), ExternalizeError> {
        match event {
            KorePatternEvent::ElementVariable { name, sort }
            | KorePatternEvent::SetVariable { name, sort } => {
                self.begin_item()?;
                self.writer.write_str(name)?;
                self.writer.write_char(':')?;
                sort.write_kore_sort(&mut self.writer)?;
                Ok(())
            }
            KorePatternEvent::DomainValue { sort, value } => {
                self.begin_item()?;
                self.writer.write_str("\\dv{")?;
                sort.write_kore_sort(&mut self.writer)?;
                self.writer.write_str("}(")?;
                write_quoted_str(value, &mut self.writer)?;
                self.writer.write_char(')')?;
                Ok(())
            }
            KorePatternEvent::Top { sort } => self.write_nullary("\\top{", sort),
            KorePatternEvent::Bottom { sort } => self.write_nullary("\\bottom{", sort),
            KorePatternEvent::BeginApplication {
                symbol, sort_args, ..
            } => self.write_application_open(symbol, sort_args),
            KorePatternEvent::BeginNot { sort } => self.write_one_sort_open("\\not{", sort),
            KorePatternEvent::BeginAnd { sort, .. } => self.write_one_sort_open("\\and{", sort),
            KorePatternEvent::BeginOr { sort, .. } => self.write_one_sort_open("\\or{", sort),
            KorePatternEvent::BeginImplies { sort } => self.write_one_sort_open("\\implies{", sort),
            KorePatternEvent::BeginEquals {
                operand_sort,
                result_sort,
            } => self.write_two_sort_open("\\equals{", operand_sort, result_sort),
            KorePatternEvent::BeginCeil {
                operand_sort,
                result_sort,
            } => self.write_two_sort_open("\\ceil{", operand_sort, result_sort),
            KorePatternEvent::BeginIn {
                operand_sort,
                result_sort,
            } => self.write_two_sort_open("\\in{", operand_sort, result_sort),
            KorePatternEvent::BeginExists {
                result_sort,
                var_name,
                var_sort,
            } => self.write_exists_open(result_sort, var_name, var_sort),
            KorePatternEvent::End => {
                if self.child_counts.pop().is_none() {
                    return Err(ExternalizeError::MalformedEventStream(
                        "unexpected End without open frame in TextKoreSink",
                    ));
                }
                self.writer.write_char(')')?;
                Ok(())
            }
        }
    }
}

enum EmitOp<'a> {
    Term(&'a Term),
    Predicate(&'a Predicate, SortId),
    BeginOwnedApp { symbol: Arc<str>, arity: usize },
    BeginBindingEq { var_id: u32, value: &'a Term, result_sort: SortId },
    ElemVar { var_id: u32, sort: SortId },
    End,
}

/// Externalizes `term` into `sink` iteratively without intermediate AST allocation.
///
/// # Errors
/// Returns [`ExternalizeError`] if a referenced sort is missing from `table` or `sink` fails.
pub fn externalize_term(
    term: &Term,
    table: &SymbolTable,
    sink: &mut dyn KoreSink,
) -> Result<(), ExternalizeError> {
    let mut stack = vec![EmitOp::Term(term)];
    run_emit_stack(&mut stack, table, None, sink)
}

/// Externalizes `predicate` at `result_sort` into `sink` iteratively.
///
/// # Errors
/// Returns [`ExternalizeError`] if a referenced sort is missing from `table` or `sink` fails.
pub fn externalize_predicate(
    predicate: &Predicate,
    result_sort: SortId,
    table: &SymbolTable,
    sink: &mut dyn KoreSink,
) -> Result<(), ExternalizeError> {
    let mut stack = vec![EmitOp::Predicate(predicate, result_sort)];
    run_emit_stack(&mut stack, table, None, sink)
}

/// Externalizes a symbolic [`PatternState`] (term, path condition, and substitution bindings)
/// into `sink` iteratively.
///
/// # Errors
/// Returns [`ExternalizeError`] if a referenced sort is missing from `table` or `sink` fails.
pub fn externalize_state(
    state: &PatternState,
    table: &SymbolTable,
    sink: &mut dyn KoreSink,
) -> Result<(), ExternalizeError> {
    externalize_state_with_vars(state, table, None, sink)
}

/// Externalizes a symbolic [`PatternState`] with optional per-request variable name overrides.
///
/// # Errors
/// Returns [`ExternalizeError`] if a referenced sort is missing from `table` or `sink` fails.
#[expect(
    clippy::implicit_hasher,
    reason = "internal helper taking FxHashMap of request-scoped variable names"
)]
pub fn externalize_state_with_vars(
    state: &PatternState,
    table: &SymbolTable,
    extra_var_names: Option<&FxHashMap<u32, String>>,
    sink: &mut dyn KoreSink,
) -> Result<(), ExternalizeError> {
    let result_sort = state.term.sort();
    let include_predicate = !state.predicate.is_true();
    let conjunct_count = 1 + usize::from(include_predicate) + state.substitution.len();

    if conjunct_count == 1 {
        let mut stack = vec![EmitOp::Term(&state.term)];
        return run_emit_stack(&mut stack, table, extra_var_names, sink);
    }

    let sort_ref = resolve_sort(table, result_sort)?;
    sink.emit_pattern(KorePatternEvent::BeginAnd {
        sort: sort_ref,
        arity: conjunct_count,
    })?;

    let mut stack = Vec::with_capacity(conjunct_count + 1);
    stack.push(EmitOp::End);
    for (var_id, value) in state.substitution.iter().rev() {
        stack.push(EmitOp::BeginBindingEq {
            var_id: *var_id,
            value,
            result_sort,
        });
    }
    if include_predicate {
        stack.push(EmitOp::Predicate(&state.predicate, result_sort));
    }
    stack.push(EmitOp::Term(&state.term));
    run_emit_stack(&mut stack, table, extra_var_names, sink)
}

/// Convenience wrapper externalizing `term` into a [`kayo_kore::Pattern`].
///
/// # Errors
/// Returns [`ExternalizeError`] if a referenced sort is missing from `table`.
pub fn term_to_kore_pattern(term: &Term, table: &SymbolTable) -> Result<Pattern, ExternalizeError> {
    let mut sink = AstKoreSink::new();
    externalize_term(term, table, &mut sink)?;
    sink.finish()
}

/// Convenience wrapper streaming `term` directly into canonical KORE text without AST allocation.
///
/// # Errors
/// Returns [`ExternalizeError`] if a referenced sort is missing from `table`.
pub fn term_to_kore_string(term: &Term, table: &SymbolTable) -> Result<String, ExternalizeError> {
    let mut sink = TextKoreSink::new(String::new());
    externalize_term(term, table, &mut sink)?;
    sink.finish()
}

/// Convenience wrapper externalizing `predicate` into a [`kayo_kore::Pattern`].
///
/// # Errors
/// Returns [`ExternalizeError`] if a referenced sort is missing from `table`.
pub fn predicate_to_kore_pattern(
    predicate: &Predicate,
    result_sort: SortId,
    table: &SymbolTable,
) -> Result<Pattern, ExternalizeError> {
    let mut sink = AstKoreSink::new();
    externalize_predicate(predicate, result_sort, table, &mut sink)?;
    sink.finish()
}

/// Convenience wrapper streaming `predicate` directly into canonical KORE text.
///
/// # Errors
/// Returns [`ExternalizeError`] if a referenced sort is missing from `table`.
pub fn predicate_to_kore_string(
    predicate: &Predicate,
    result_sort: SortId,
    table: &SymbolTable,
) -> Result<String, ExternalizeError> {
    let mut sink = TextKoreSink::new(String::new());
    externalize_predicate(predicate, result_sort, table, &mut sink)?;
    sink.finish()
}

/// Convenience wrapper externalizing `state` into a [`kayo_kore::Pattern`].
///
/// # Errors
/// Returns [`ExternalizeError`] if a referenced sort is missing from `table`.
pub fn state_to_kore_pattern(
    state: &PatternState,
    table: &SymbolTable,
) -> Result<Pattern, ExternalizeError> {
    state_to_kore_pattern_with_vars(state, table, None)
}

/// Convenience wrapper externalizing `state` into a [`kayo_kore::Pattern`] with optional
/// per-request variable name overrides.
///
/// # Errors
/// Returns [`ExternalizeError`] if a referenced sort is missing from `table`.
#[expect(
    clippy::implicit_hasher,
    reason = "internal helper taking FxHashMap of request-scoped variable names"
)]
pub fn state_to_kore_pattern_with_vars(
    state: &PatternState,
    table: &SymbolTable,
    extra_var_names: Option<&FxHashMap<u32, String>>,
) -> Result<Pattern, ExternalizeError> {
    let mut sink = AstKoreSink::new();
    externalize_state_with_vars(state, table, extra_var_names, &mut sink)?;
    sink.finish()
}

/// Convenience wrapper streaming `state` directly into canonical KORE text.
///
/// # Errors
/// Returns [`ExternalizeError`] if a referenced sort is missing from `table`.
pub fn state_to_kore_string(
    state: &PatternState,
    table: &SymbolTable,
) -> Result<String, ExternalizeError> {
    let mut sink = TextKoreSink::new(String::new());
    externalize_state(state, table, &mut sink)?;
    sink.finish()
}

fn run_emit_stack(
    stack: &mut Vec<EmitOp<'_>>,
    table: &SymbolTable,
    extra_var_names: Option<&FxHashMap<u32, String>>,
    sink: &mut dyn KoreSink,
) -> Result<(), ExternalizeError> {
    let mut emitted_nodes = 0usize;
    while let Some(op) = stack.pop() {
        if !matches!(op, EmitOp::End) {
            emitted_nodes += 1;
            if emitted_nodes > DEFAULT_MAX_EXTERNALIZE_NODES {
                return Err(ExternalizeError::NodeBudgetExceeded {
                    max_nodes: DEFAULT_MAX_EXTERNALIZE_NODES,
                });
            }
        }
        match op {
            EmitOp::End => sink.emit_pattern(KorePatternEvent::End)?,
            EmitOp::BeginOwnedApp { symbol, arity } => {
                sink.emit_pattern(KorePatternEvent::BeginApplication {
                    symbol: &symbol,
                    sort_args: &[],
                    arity,
                })?;
            }
            EmitOp::BeginBindingEq {
                var_id,
                value,
                result_sort,
            } => {
                let operand_sort = resolve_sort(table, value.sort())?;
                let res_sort = resolve_sort(table, result_sort)?;
                sink.emit_pattern(KorePatternEvent::BeginEquals {
                    operand_sort,
                    result_sort: res_sort,
                })?;
                let var_name = resolve_variable_name(table, extra_var_names, var_id, false);
                sink.emit_pattern(KorePatternEvent::ElementVariable {
                    name: &var_name,
                    sort: operand_sort,
                })?;
                stack.push(EmitOp::End);
                stack.push(EmitOp::Term(value));
            }
            EmitOp::ElemVar { var_id, sort } => {
                let sort_ref = resolve_sort(table, sort)?;
                let name = resolve_variable_name(table, extra_var_names, var_id, false);
                sink.emit_pattern(KorePatternEvent::ElementVariable {
                    name: &name,
                    sort: sort_ref,
                })?;
            }
            EmitOp::Term(term) => emit_term_op(term, table, extra_var_names, sink, stack)?,
            EmitOp::Predicate(predicate, result_sort) => {
                emit_predicate_op(predicate, result_sort, table, extra_var_names, sink, stack)?;
            }
        }
    }
    Ok(())
}

fn emit_term_op<'a>(
    term: &'a Term,
    table: &SymbolTable,
    extra_var_names: Option<&FxHashMap<u32, String>>,
    sink: &mut dyn KoreSink,
    stack: &mut Vec<EmitOp<'a>>,
) -> Result<(), ExternalizeError> {
    match term.kind() {
        TermKind::Variable { id, sort, is_set } => {
            let sort_ref = resolve_sort(table, *sort)?;
            let name = resolve_variable_name(table, extra_var_names, *id, *is_set);
            if *is_set {
                sink.emit_pattern(KorePatternEvent::SetVariable {
                    name: &name,
                    sort: sort_ref,
                })
            } else {
                sink.emit_pattern(KorePatternEvent::ElementVariable {
                    name: &name,
                    sort: sort_ref,
                })
            }
        }
        TermKind::Bool(value) => {
            emit_domain_value(term.sort(), if *value { "true" } else { "false" }, table, sink)
        }
        TermKind::Int(value) => {
            let formatted = value.to_string();
            emit_domain_value(term.sort(), &formatted, table, sink)
        }
        TermKind::String(value) => emit_domain_value(term.sort(), value, table, sink),
        TermKind::Bytes(bytes) => {
            let decoded: String = bytes.iter().copied().map(char::from).collect();
            emit_domain_value(term.sort(), &decoded, table, sink)
        }
        TermKind::DomainValue { sort, value } => emit_domain_value(*sort, value, table, sink),
        TermKind::Application { symbol, args } => {
            let mut resolved_sort_args = Vec::with_capacity(symbol.sort_args().len());
            for &sort_id in symbol.sort_args() {
                resolved_sort_args.push(resolve_sort(table, sort_id)?.clone());
            }
            sink.emit_pattern(KorePatternEvent::BeginApplication {
                symbol: symbol.name(),
                sort_args: &resolved_sort_args,
                arity: args.len(),
            })?;
            stack.push(EmitOp::End);
            for arg in args.iter().rev() {
                stack.push(EmitOp::Term(arg));
            }
            Ok(())
        }
        TermKind::BuiltinList { sort, items } => {
            let refs: Vec<&Term> = items.iter().collect();
            emit_unary_collection(*sort, &refs, CollectionSymbols::default_list, table, sink, stack)
        }
        TermKind::BuiltinSet { sort, elements } => {
            let refs: Vec<&Term> = elements.iter().collect();
            emit_unary_collection(*sort, &refs, CollectionSymbols::default_set, table, sink, stack)
        }
        TermKind::BuiltinMap { sort, entries } => {
            let syms = table
                .collection_symbols(*sort)
                .cloned()
                .unwrap_or_else(CollectionSymbols::default_map);
            enqueue_map_collection(&syms, entries, sink, stack)
        }
        TermKind::Injection { from, to, child } => {
            let from_sort = resolve_sort(table, *from)?.clone();
            let to_sort = resolve_sort(table, *to)?.clone();
            let sort_args = [from_sort, to_sort];
            sink.emit_pattern(KorePatternEvent::BeginApplication {
                symbol: "inj",
                sort_args: &sort_args,
                arity: 1,
            })?;
            stack.push(EmitOp::End);
            stack.push(EmitOp::Term(child));
            Ok(())
        }
        TermKind::As {
            var_id,
            sort,
            pattern,
        } => {
            let sort_ref = resolve_sort(table, *sort)?;
            sink.emit_pattern(KorePatternEvent::BeginAnd {
                sort: sort_ref,
                arity: 2,
            })?;
            stack.push(EmitOp::End);
            stack.push(EmitOp::ElemVar {
                var_id: *var_id,
                sort: *sort,
            });
            stack.push(EmitOp::Term(pattern));
            Ok(())
        }
        TermKind::Bottom { sort } => {
            let sort_ref = resolve_sort(table, *sort)?;
            sink.emit_pattern(KorePatternEvent::Bottom { sort: sort_ref })
        }
    }
}

fn emit_domain_value(
    sort: SortId,
    value: &str,
    table: &SymbolTable,
    sink: &mut dyn KoreSink,
) -> Result<(), ExternalizeError> {
    let sort_ref = resolve_sort(table, sort)?;
    sink.emit_pattern(KorePatternEvent::DomainValue {
        sort: sort_ref,
        value,
    })
}

fn emit_unary_collection<'a>(
    sort: SortId,
    items: &[&'a Term],
    default_syms: fn() -> CollectionSymbols,
    table: &SymbolTable,
    sink: &mut dyn KoreSink,
    stack: &mut Vec<EmitOp<'a>>,
) -> Result<(), ExternalizeError> {
    let syms = table
        .collection_symbols(sort)
        .cloned()
        .unwrap_or_else(default_syms);
    enqueue_unary_collection(&syms, items, sink, stack)
}

fn enqueue_unary_collection<'a>(
    syms: &CollectionSymbols,
    items: &[&'a Term],
    sink: &mut dyn KoreSink,
    stack: &mut Vec<EmitOp<'a>>,
) -> Result<(), ExternalizeError> {
    match items {
        [] => {
            sink.emit_pattern(KorePatternEvent::BeginApplication {
                symbol: &syms.unit,
                sort_args: &[],
                arity: 0,
            })?;
            sink.emit_pattern(KorePatternEvent::End)
        }
        [single] => {
            sink.emit_pattern(KorePatternEvent::BeginApplication {
                symbol: &syms.element,
                sort_args: &[],
                arity: 1,
            })?;
            stack.push(EmitOp::End);
            stack.push(EmitOp::Term(single));
            Ok(())
        }
        [prefix @ .., last] => {
            for _ in 0..prefix.len() {
                stack.push(EmitOp::End);
            }
            stack.push(EmitOp::End);
            stack.push(EmitOp::Term(last));
            stack.push(EmitOp::BeginOwnedApp {
                symbol: Arc::clone(&syms.element),
                arity: 1,
            });
            for item in prefix.iter().rev() {
                stack.push(EmitOp::End);
                stack.push(EmitOp::Term(item));
                stack.push(EmitOp::BeginOwnedApp {
                    symbol: Arc::clone(&syms.element),
                    arity: 1,
                });
                stack.push(EmitOp::BeginOwnedApp {
                    symbol: Arc::clone(&syms.concat),
                    arity: 2,
                });
            }
            Ok(())
        }
    }
}

fn enqueue_map_collection<'a>(
    syms: &CollectionSymbols,
    entries: &'a PersistentMap,
    sink: &mut dyn KoreSink,
    stack: &mut Vec<EmitOp<'a>>,
) -> Result<(), ExternalizeError> {
    let refs: Vec<&'a (Term, Term)> = entries.iter().collect();
    match refs.as_slice() {
        [] => {
            sink.emit_pattern(KorePatternEvent::BeginApplication {
                symbol: &syms.unit,
                sort_args: &[],
                arity: 0,
            })?;
            sink.emit_pattern(KorePatternEvent::End)
        }
        [(key, value)] => {
            sink.emit_pattern(KorePatternEvent::BeginApplication {
                symbol: &syms.element,
                sort_args: &[],
                arity: 2,
            })?;
            stack.push(EmitOp::End);
            stack.push(EmitOp::Term(value));
            stack.push(EmitOp::Term(key));
            Ok(())
        }
        [prefix @ .., (last_key, last_value)] => {
            for _ in 0..prefix.len() {
                stack.push(EmitOp::End);
            }
            stack.push(EmitOp::End);
            stack.push(EmitOp::Term(last_value));
            stack.push(EmitOp::Term(last_key));
            stack.push(EmitOp::BeginOwnedApp {
                symbol: Arc::clone(&syms.element),
                arity: 2,
            });
            for (key, value) in prefix.iter().rev() {
                stack.push(EmitOp::End);
                stack.push(EmitOp::Term(value));
                stack.push(EmitOp::Term(key));
                stack.push(EmitOp::BeginOwnedApp {
                    symbol: Arc::clone(&syms.element),
                    arity: 2,
                });
                stack.push(EmitOp::BeginOwnedApp {
                    symbol: Arc::clone(&syms.concat),
                    arity: 2,
                });
            }
            Ok(())
        }
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "predicate externalization handles all PredicateKind variants including Meet and NotExistsTerm"
)]
fn emit_predicate_op<'a>(
    predicate: &'a Predicate,
    result_sort: SortId,
    table: &SymbolTable,
    extra_var_names: Option<&FxHashMap<u32, String>>,
    sink: &mut dyn KoreSink,
    stack: &mut Vec<EmitOp<'a>>,
) -> Result<(), ExternalizeError> {
    let res_sort = resolve_sort(table, result_sort)?;
    match predicate.kind() {
        PredicateKind::True => sink.emit_pattern(KorePatternEvent::Top { sort: res_sort }),
        PredicateKind::False => sink.emit_pattern(KorePatternEvent::Bottom { sort: res_sort }),
        PredicateKind::Equals(left, right) => {
            let operand_sort = resolve_sort(table, left.sort())?;
            sink.emit_pattern(KorePatternEvent::BeginEquals {
                operand_sort,
                result_sort: res_sort,
            })?;
            stack.push(EmitOp::End);
            stack.push(EmitOp::Term(right));
            stack.push(EmitOp::Term(left));
            Ok(())
        }
        PredicateKind::Ceil(term) => {
            let operand_sort = resolve_sort(table, term.sort())?;
            sink.emit_pattern(KorePatternEvent::BeginCeil {
                operand_sort,
                result_sort: res_sort,
            })?;
            stack.push(EmitOp::End);
            stack.push(EmitOp::Term(term));
            Ok(())
        }
        PredicateKind::In(left, right) => {
            let operand_sort = resolve_sort(table, left.sort())?;
            sink.emit_pattern(KorePatternEvent::BeginIn {
                operand_sort,
                result_sort: res_sort,
            })?;
            stack.push(EmitOp::End);
            stack.push(EmitOp::Term(right));
            stack.push(EmitOp::Term(left));
            Ok(())
        }
        PredicateKind::Not(inner) => {
            sink.emit_pattern(KorePatternEvent::BeginNot { sort: res_sort })?;
            stack.push(EmitOp::End);
            stack.push(EmitOp::Predicate(inner, result_sort));
            Ok(())
        }
        PredicateKind::NotTerm(term) => {
            sink.emit_pattern(KorePatternEvent::BeginNot { sort: res_sort })?;
            stack.push(EmitOp::End);
            stack.push(EmitOp::Term(term));
            Ok(())
        }
        PredicateKind::NotExistsTerm(payload) => {
            sink.emit_pattern(KorePatternEvent::BeginNot { sort: res_sort })?;
            stack.push(EmitOp::End);
            for &(var_id, var_sort_id) in payload.vars.as_ref() {
                let var_sort = resolve_sort(table, var_sort_id)?;
                let var_name = resolve_variable_name(table, extra_var_names, var_id, false);
                sink.emit_pattern(KorePatternEvent::BeginExists {
                    result_sort: res_sort,
                    var_name: &var_name,
                    var_sort,
                })?;
                stack.push(EmitOp::End);
            }
            stack.push(EmitOp::Term(&payload.term));
            Ok(())
        }
        PredicateKind::Meet(payload) => {
            let op_sort = resolve_sort(table, payload.subject.sort())?;
            sink.emit_pattern(KorePatternEvent::BeginCeil {
                operand_sort: op_sort,
                result_sort: res_sort,
            })?;
            stack.push(EmitOp::End);
            sink.emit_pattern(KorePatternEvent::BeginAnd {
                sort: op_sort,
                arity: 2,
            })?;
            stack.push(EmitOp::End);
            stack.push(EmitOp::Term(&payload.subject));
            for &(var_id, var_sort_id) in payload.lhs_vars.as_ref() {
                let var_sort = resolve_sort(table, var_sort_id)?;
                let var_name = resolve_variable_name(table, extra_var_names, var_id, false);
                sink.emit_pattern(KorePatternEvent::BeginExists {
                    result_sort: op_sort,
                    var_name: &var_name,
                    var_sort,
                })?;
                stack.push(EmitOp::End);
            }
            stack.push(EmitOp::Term(&payload.lhs));
            Ok(())
        }
        PredicateKind::And(items) => match items.as_ref() {
            [] => sink.emit_pattern(KorePatternEvent::Top { sort: res_sort }),
            [single] => {
                stack.push(EmitOp::Predicate(single, result_sort));
                Ok(())
            }
            many => {
                sink.emit_pattern(KorePatternEvent::BeginAnd {
                    sort: res_sort,
                    arity: many.len(),
                })?;
                stack.push(EmitOp::End);
                for item in many.iter().rev() {
                    stack.push(EmitOp::Predicate(item, result_sort));
                }
                Ok(())
            }
        },
        PredicateKind::Or(items) => match items.as_ref() {
            [] => sink.emit_pattern(KorePatternEvent::Bottom { sort: res_sort }),
            [single] => {
                stack.push(EmitOp::Predicate(single, result_sort));
                Ok(())
            }
            many => {
                sink.emit_pattern(KorePatternEvent::BeginOr {
                    sort: res_sort,
                    arity: many.len(),
                })?;
                stack.push(EmitOp::End);
                for item in many.iter().rev() {
                    stack.push(EmitOp::Predicate(item, result_sort));
                }
                Ok(())
            }
        },
        PredicateKind::Implies(left, right) => {
            sink.emit_pattern(KorePatternEvent::BeginImplies { sort: res_sort })?;
            stack.push(EmitOp::End);
            stack.push(EmitOp::Predicate(right, result_sort));
            stack.push(EmitOp::Predicate(left, result_sort));
            Ok(())
        }
        PredicateKind::Exists { var_id, sort, body } => {
            let var_sort = resolve_sort(table, *sort)?;
            let var_name = resolve_variable_name(table, extra_var_names, *var_id, false);
            sink.emit_pattern(KorePatternEvent::BeginExists {
                result_sort: res_sort,
                var_name: &var_name,
                var_sort,
            })?;
            stack.push(EmitOp::End);
            stack.push(EmitOp::Predicate(body, result_sort));
            Ok(())
        }
    }
}

fn resolve_sort(table: &SymbolTable, id: SortId) -> Result<&SortRef, ExternalizeError> {
    table.sort(id).ok_or(ExternalizeError::UnknownSort(id))
}

fn resolve_variable_name<'a>(
    table: &'a SymbolTable,
    extra_var_names: Option<&'a FxHashMap<u32, String>>,
    id: u32,
    is_set: bool,
) -> Cow<'a, str> {
    if let Some(name) = extra_var_names.and_then(|m| m.get(&id).map(String::as_str)) {
        return if is_set && !name.starts_with('@') {
            Cow::Owned(format!("@{name}"))
        } else {
            Cow::Borrowed(name)
        };
    }
    let name_taken_by_other = |candidate: &str| -> bool {
        if table
            .variable_id(candidate)
            .is_some_and(|other_id| other_id != id)
        {
            return true;
        }
        extra_var_names.is_some_and(|m| {
            m.iter()
                .any(|(&other_id, other_name)| other_id != id && other_name == candidate)
        })
    };
    let fresh_non_colliding = |base: &str| -> String {
        let first = format!("{base}'Fresh{id}");
        if !name_taken_by_other(&first) {
            return first;
        }
        let mut suffix = 1_u32;
        loop {
            let candidate = format!("{base}'Fresh{id}_{suffix}");
            if !name_taken_by_other(&candidate) {
                return candidate;
            }
            suffix = suffix.saturating_add(1);
        }
    };
    if let Some(name) = table.variable_name(id) {
        let base = if is_set && !name.starts_with('@') {
            Cow::Owned(format!("@{name}"))
        } else {
            Cow::Borrowed(name)
        };
        if !name_taken_by_other(base.as_ref()) {
            return base;
        }
        return Cow::Owned(fresh_non_colliding(base.as_ref()));
    }
    let fallback = if is_set {
        format!("@V{id}")
    } else {
        format!("V{id}")
    };
    if name_taken_by_other(&fallback) {
        let prefix = if is_set { "@Vfresh" } else { "Vfresh" };
        let first = format!("{prefix}{id}");
        if !name_taken_by_other(&first) {
            return Cow::Owned(first);
        }
        Cow::Owned(fresh_non_colliding(&first))
    } else {
        Cow::Owned(fallback)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native::symbol::{DefinitionEpoch, SymbolFlags};

    #[test]
    fn exponential_doubling_dag_hits_node_budget_instead_of_oom() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(1));
        let sort_s = table.intern_sort("SortS").id();
        let leaf_sym = table.intern_symbol("leaf", &[], sort_s, SymbolFlags::CONSTRUCTOR, None);
        let pair_sym = table.intern_symbol(
            "pair",
            &[sort_s, sort_s],
            sort_s,
            SymbolFlags::CONSTRUCTOR,
            None,
        );

        let mut term = Term::application(leaf_sym, Vec::new());
        for _ in 0..60 {
            term = Term::application(pair_sym.clone(), vec![term.clone(), term]);
        }

        let err = term_to_kore_pattern(&term, &table)
            .expect_err("60-deep doubling DAG must fail with NodeBudgetExceeded");
        assert!(
            matches!(err, ExternalizeError::NodeBudgetExceeded { .. }),
            "expected NodeBudgetExceeded, got {err:?}"
        );
    }

    #[test]
    fn unnamed_fresh_variable_does_not_capture_existing_v7_in_symbol_table() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(2));
        let sort_int = table.intern_sort("SortInt").id();
        // Existing user variable registered as "V7" with numeric id 2.
        table.register_variable_name(2, "V7");

        // Fresh unnamed variable with numeric id 7 would naively format as "V7" and capture id 2!
        let existing_v7 = Term::element_variable(2, sort_int);
        let fresh_id7 = Term::element_variable(7, sort_int);
        let pair_sym = table.intern_symbol(
            "pair",
            &[sort_int, sort_int],
            sort_int,
            SymbolFlags::CONSTRUCTOR,
            None,
        );
        let term = Term::application(pair_sym, [existing_v7, fresh_id7]);
        let rendered = term_to_kore_string(&term, &table).expect("externalize succeeds");
        assert!(
            rendered.contains("V7:SortInt{}"),
            "existing V7 name should be preserved: {rendered}"
        );
        assert!(
            rendered.contains("Vfresh7:SortInt{}"),
            "fresh id 7 must avoid colliding with table's V7: {rendered}"
        );
    }
}
