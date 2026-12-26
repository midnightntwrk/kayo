#![forbid(unsafe_code)]
//! Compiler-owned diagnostic registry, structured JSON payload, and `annotate-snippets` renderer.
//!
//! The compiler owns canonical refusal codes, explanation prose, and remediation guidance here.
//! `hillclimb.toml` corpora and obligation suites verify that every static diagnostic code is
//! exercised and never rots.

use crate::lang::span::{DiagnosticLabel, LangError, Span};
use annotate_snippets::{AnnotationKind, Group, Level, Renderer, Snippet};
use serde::Serialize;

/// Stage at which a diagnostic refusal occurs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum DiagnosticPhase {
    /// Enforced statically during parsing, elaboration, or proof checking.
    Static,
    /// Enforced dynamically during evaluation.
    Runtime,
}

impl DiagnosticPhase {
    /// Return the lowercase display label for this phase.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Static => "static",
            Self::Runtime => "runtime",
        }
    }
}

/// Logical grouping of compiler diagnostics for `kayo explain --list` and structured output.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum DiagnosticCategory {
    /// Pattern matching, constructors, structs, tuples, and mappings.
    PatternsAndTypes,
    /// Linear and affine resource tracking.
    Linearity,
    /// State machines, tapes, rules, refinement, and typestates.
    MachinesAndTypestates,
    /// Algebraic effects, hooks, and handler wiring.
    EffectsAndHooks,
    /// Grammars, scanners, tokens, and precedence declarations.
    GrammarsAndTokens,
    /// Laws, queries, and World-1/World-2 isolation.
    LawsAndIsolation,
    /// Multi-file modules, imports, and visibility.
    ModulesAndVisibility,
    /// Runtime arithmetic, termination, preconditions, and execution checks.
    RuntimeExecution,
}

impl DiagnosticCategory {
    /// Return the human-readable heading for this category.
    #[must_use]
    pub const fn label(self) -> &'static str {
        match self {
            Self::PatternsAndTypes => "Patterns, Types & Mappings",
            Self::Linearity => "Linear & Affine Resources",
            Self::MachinesAndTypestates => "Machines, Tapes & Typestates",
            Self::EffectsAndHooks => "Effects & Hooks",
            Self::GrammarsAndTokens => "Grammars & Tokens",
            Self::LawsAndIsolation => "Laws, Queries & World Isolation",
            Self::ModulesAndVisibility => "Modules & Visibility",
            Self::RuntimeExecution => "Runtime Execution",
        }
    }
}

/// Compiler-owned documentation entry for a canonical refusal code.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct DiagnosticDoc {
    /// Canonical kebab-case refusal code (e.g. `"readonly-tape-mutation"`), or a parameterized
    /// code pattern `family:<param>` (e.g. `"fuel-exhausted:<N>"`).
    pub code: &'static str,
    /// Whether the refusal is enforced statically or at runtime.
    pub phase: DiagnosticPhase,
    /// Functional subsystem owning this diagnostic.
    pub category: DiagnosticCategory,
    /// Concise one-line summary of the invariant violated.
    pub summary: &'static str,
    /// Normative explanation of the language rule and why this refusal exists.
    pub explanation: &'static str,
    /// Actionable guidance for resolving the violation.
    pub how_to_fix: &'static str,
}

impl DiagnosticDoc {
    /// Return the code family: the code with any `:<param>` suffix removed.
    #[must_use]
    pub fn family(&self) -> &'static str {
        self.code.split_once(':').map_or(self.code, |(family, _)| family)
    }

    /// Return the parameter name of a parameterized code (`N` for `fuel-exhausted:<N>`).
    #[must_use]
    pub fn parameter(&self) -> Option<&'static str> {
        let (_, param) = self.code.split_once(':')?;
        param.strip_prefix('<')?.strip_suffix('>')
    }

    /// Return `true` when `code` is this entry's code or an instance of its parameterized pattern.
    ///
    /// A parameter named `N` accepts only ASCII digits; any other parameter accepts a non-empty
    /// run of printable ASCII characters.
    #[must_use]
    pub fn matches(&self, code: &str) -> bool {
        let Some(param) = self.parameter() else {
            return code == self.code;
        };
        let Some((family, value)) = code.split_once(':') else {
            return false;
        };
        family == self.family() && parameter_value_is_valid(param, value)
    }
}

fn parameter_value_is_valid(param: &str, value: &str) -> bool {
    !value.is_empty()
        && if param == "N" {
            value.bytes().all(|b| b.is_ascii_digit())
        } else {
            value.bytes().all(|b| b.is_ascii_graphic())
        }
}

/// Complete compiler-owned catalog of canonical static and runtime refusal codes.
pub const DIAGNOSTIC_CATALOG: &[DiagnosticDoc] = &[
    // --- Lowering and core verification ---
    DiagnosticDoc {
        code: "duplicate-core-function",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::ModulesAndVisibility,
        summary: "Two elaborated functions have the same name",
        explanation: "The executable program needs a unique name for each source function and each helper synthesized for a mapping or machine.",
        how_to_fix: "Check for a declaration that conflicts with a generated helper. If both names were generated, report the conflicting declarations as a compiler bug.",
    },
    DiagnosticDoc {
        code: "reserved-tool-prefix",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::ModulesAndVisibility,
        summary: "A declaration name starts with the reserved `__tool__` prefix",
        explanation: "The `__tool__` prefix is reserved exclusively for compiler-synthesized stateless effect handler functions.",
        how_to_fix: "Rename the declaration so it does not start with `__tool__`.",
    },
    DiagnosticDoc {
        code: "reserved-builtin-type",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::PatternsAndTypes,
        summary: "A user declaration shadows a reserved compiler built-in type",
        explanation: "Built-in compiler runtime types such as `SyntaxArena` have fixed host representations and cannot be redeclared by user code.",
        how_to_fix: "Rename the user declaration to avoid colliding with the reserved built-in type.",
    },
    DiagnosticDoc {
        code: "module-id-collision",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::ModulesAndVisibility,
        summary: "Two distinct source files resolved to the same module identifier",
        explanation: "Every loaded module in a compilation must have a unique module identifier corresponding to one canonical file.",
        how_to_fix: "Check your package directory layout or module imports so distinct files do not share one module identifier.",
    },
    DiagnosticDoc {
        code: "invalid-float-literal",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::PatternsAndTypes,
        summary: "The compiler could not convert a decimal floating-point literal",
        explanation: "Lowering converts each decimal literal to the exact bits of its F32 or F64 type. An exponent outside the decimal parser's supported range prevents conversion.",
        how_to_fix: "Check the digits and exponent, then rewrite the value with a smaller exponent.",
    },
    DiagnosticDoc {
        code: "invalid-core",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::PatternsAndTypes,
        summary: "A lowered expression violates a core invariant",
        explanation: "Core verification found an inconsistent type, operation, projection or binder after type checking. This indicates a compiler bug.",
        how_to_fix: "Report the verifier detail and the smallest source program that reproduces it.",
    },
    DiagnosticDoc {
        code: "transform-unknown-fn",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::ModulesAndVisibility,
        summary: "The function selected for alpha-renaming is missing",
        explanation: "The transform renames local bindings within a top-level function declared in the supplied source file.",
        how_to_fix: "Check the function name and supply the source file that declares it.",
    },
    DiagnosticDoc {
        code: "unlowered-expression",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::EffectsAndHooks,
        summary: "An effect handler or lambda remained after elaboration",
        explanation: "A handler must specialize a machine operation and a callback must belong to a supported collection operation. Neither can be evaluated as a standalone value.",
        how_to_fix: "Use the handler in a machine rule or pass the callback directly to a supported combinator.",
    },
    DiagnosticDoc {
        code: "cyclic-const",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::PatternsAndTypes,
        summary: "A top-level constant depends on itself directly or through helper functions",
        explanation: "Top-level `const` declarations are evaluated in topological dependency order at elaboration time. Cyclic constant graphs have no well-founded initialization order.",
        how_to_fix: "Break the cycle between the named `const` initializers so constants form a DAG.",
    },
    DiagnosticDoc {
        code: "const-eval-refused",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::PatternsAndTypes,
        summary: "A top-level constant initializer refused during elaboration",
        explanation: "Top-level `const` initializers must evaluate cleanly to a concrete value during elaboration without arithmetic overflow, division by zero, assertion failure, or early exit.",
        how_to_fix: "Fix the initializer expression so it evaluates without refusing.",
    },
    DiagnosticDoc {
        code: "non-terminating-recursion",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::PatternsAndTypes,
        summary: "A recursive function lacks structural recursion, `#[decreases(...)]`, or `partial fn`",
        explanation: "Every recursive function must either recurse structurally on one fixed inductive parameter, declare a `#[decreases(...)]` termination measure, or opt into fuel-indexed evaluation via `partial fn`. A measure is checked only on self-calls in the body, so it cannot justify a self-call in a `requires` clause or in the measure itself, or a cycle through another function or a grammar. A grammar must not parse, unparse, or lex with itself through its own guards, item expressions, or scanner rules.",
        how_to_fix: "For a function that only calls itself, pass a strict subterm of the same inductive parameter in every recursive call, add `#[decreases(measure)]` if every self-call is in the body, or mark it `partial fn`. For functions that call each other in a cycle, restructure them so that each function has one fixed inductive parameter, and every call between the functions passes a strict subterm of the caller's fixed parameter as the callee's fixed parameter, merge them into one self-recursive function with a measure, or mark every function in the cycle `partial fn`. Remove the self-reference from a cyclic grammar.",
    },
    // --- Patterns, Types & Mappings ---
    DiagnosticDoc {
        code: "bits-width-mismatch",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::PatternsAndTypes,
        summary: "A `bits!` pattern does not partition its unsigned fixed-width scrutinee",
        explanation: "A `bits![...]` pattern, in a `mapping` arm or a `match` arm, partitions an unsigned fixed-width integer (`U8`, `U16`, `U32`, `U64` or `U256`) into disjoint bit slices. Every field must be at least 1 bit wide, every literal field must fit in its declared width, and the sum of all field widths must equal the exact width of the scrutinee type so encoding and decoding form a total bijection.",
        how_to_fix: "Use an unsigned fixed-width scrutinee, and adjust the bit widths and literals in the `bits![...]` pattern so the widths sum to the scrutinee width (for example 8 for `U8`, 16 for `U16`, or 256 for `U256`).",
    },
    DiagnosticDoc {
        code: "ctor-arity-mismatch",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::PatternsAndTypes,
        summary: "Enum variant pattern supplies the wrong number of payload arguments",
        explanation: "Every tuple-style enum variant pattern must supply the exact number of sub-patterns declared by that variant in its `enum` definition.",
        how_to_fix: "Match the pattern's argument count to the variant declaration, using `_` for unused payload positions.",
    },
    DiagnosticDoc {
        code: "duplicate-type-param",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::PatternsAndTypes,
        summary: "A declaration lists the same type parameter twice",
        explanation: "Each generic parameter of a `struct`, `enum` or `fn` names one distinct type; a repeated name would make every use of it ambiguous.",
        how_to_fix: "Rename or remove the repeated type parameter.",
    },
    DiagnosticDoc {
        code: "try-without-target",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::PatternsAndTypes,
        summary: "A `?` appears where no enclosing boundary can receive its early exit",
        explanation: "`?` propagates a failure to the nearest function, query or rule boundary. Contracts (`requires`, `decreases`), constants, laws, tests and handle arms have no such target, so a `?` inside them has nowhere to go. A lambda or fold callback is not a boundary: a `?` in its body also completes the enclosing function, query or rule, and the callback must itself return the matching `Option` or `Result`.",
        how_to_fix: "Match on the `Option`/`Result` explicitly, make the callback return the matching `Option`/`Result`, or move the expression into a function, query or rule body.",
    },
    DiagnosticDoc {
        code: "ast-depth-limit",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::PatternsAndTypes,
        summary: "The source nests expressions, patterns or types deeper than the host AST-depth budget",
        explanation: "Every checker and backend walks the surface AST, so elaboration refuses a program whose nesting exceeds `HostBudgetLimits::ast_depth` before any recursive pass can exhaust the host stack. Sequential statements in a block do not add depth.",
        how_to_fix: "Flatten the nesting, for example by binding intermediate results with `let` or by splitting the expression into helper functions.",
    },
    DiagnosticDoc {
        code: "mutual-recursion-measure",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::PatternsAndTypes,
        summary: "Mutually recursive functions rely on `#[decreases]` measures that are not checked across the cycle",
        explanation: "A `#[decreases]` measure is verified only on direct self-calls. Functions that call each other in a cycle would be accepted as total without any proof that the cycle terminates.",
        how_to_fix: "Remove the `#[decreases]` attributes if each function has one fixed inductive parameter, and every call between the functions passes a strict subterm of the caller's fixed parameter as the callee's fixed parameter: this structural recursion is checked across the cycle. Otherwise merge the cycle into one self-recursive function with a single measure, or mark every function in the cycle `partial fn`.",
    },
    DiagnosticDoc {
        code: "duplicate-enum-variant",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::PatternsAndTypes,
        summary: "An `enum` declares two variants with the same name",
        explanation: "Variant names within an `enum` must be unique so constructor dispatch, pattern matching, and Lean/KORE lowering remain unambiguous.",
        how_to_fix: "Rename or remove the duplicate variant declaration.",
    },
    DiagnosticDoc {
        code: "duplicate-pattern-field",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::PatternsAndTypes,
        summary: "A struct pattern binds or matches the same field more than once",
        explanation: "Each field in a struct pattern may appear at most once so field projection and resource consumption stay deterministic.",
        how_to_fix: "Remove the repeated field from the struct pattern and combine constraints into a single sub-pattern or guard.",
    },
    DiagnosticDoc {
        code: "invalid-ctor-pattern",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::PatternsAndTypes,
        summary: "Pattern uses a constructor that does not exist or does not match the variant shape",
        explanation: "Constructor patterns must reference a declared enum variant (or built-in `Option`/`Result` variant) using the matching syntax (unit, tuple, or struct variant).",
        how_to_fix: "Check the enum and variant spelling and ensure unit, tuple, and struct variant forms match the declaration.",
    },
    DiagnosticDoc {
        code: "non-exhaustive-mapping",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::PatternsAndTypes,
        summary: "A `mapping` does not cover every variant of its target enum",
        explanation: "Bidirectional `mapping` declarations must cover all declared variants (or provide a fallback arm) so encoding and decoding cannot silently miss a case.",
        how_to_fix: "Add mapping arms for the uncovered enum variants.",
    },
    DiagnosticDoc {
        code: "non-exhaustive-match",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::PatternsAndTypes,
        summary: "A `match` expression does not cover all possible input shapes",
        explanation: "Kayo checks pattern usefulness (Maranget exhaustiveness) statically so every reachable scrutinee value matches at least one unguarded arm. Arms with guards (`if ...`) do not contribute to exhaustiveness because guards may fail at runtime.",
        how_to_fix: "Add arms for the missing pattern witness reported in the diagnostic message, or add an unguarded fallback arm.",
    },
    DiagnosticDoc {
        code: "or-pat-binder-mismatch",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::PatternsAndTypes,
        summary: "Alternatives of an or-pattern (`p1 | p2`) bind different variable sets",
        explanation: "Every branch of an or-pattern must bind the exact same set of variable names so the arm body sees a well-defined environment regardless of which alternative matched.",
        how_to_fix: "Ensure every alternative in `|` binds identical variable names, or split the arm into separate match arms.",
    },
    DiagnosticDoc {
        code: "tuple-arity-mismatch",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::PatternsAndTypes,
        summary: "Tuple pattern arity does not match the scrutinee tuple arity",
        explanation: "A tuple pattern must have the exact same number of elements as the tuple value being matched.",
        how_to_fix: "Adjust the tuple pattern to match the scrutinee's element count.",
    },
    DiagnosticDoc {
        code: "tuple-index-out-of-bounds",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::PatternsAndTypes,
        summary: "Tuple projection `.N` exceeds the tuple's statically known arity",
        explanation: "Tuple projections are zero-indexed (`t.0`, `t.1`, ...) and must stay strictly less than the tuple's element count.",
        how_to_fix: "Use a valid index `0 <= N < arity` for the tuple type.",
    },
    DiagnosticDoc {
        code: "unknown-struct-field",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::PatternsAndTypes,
        summary: "Struct pattern references a field not declared on that struct",
        explanation: "Every named field in a struct pattern must exist on the referenced `struct` (or struct variant) declaration.",
        how_to_fix: "Fix the field name spelling or update the struct definition.",
    },
    DiagnosticDoc {
        code: "unknown-struct-pattern",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::PatternsAndTypes,
        summary: "Struct pattern references an undeclared struct or struct variant",
        explanation: "The type name in a struct pattern must resolve to a declared `struct` or struct-shaped `enum` variant in scope.",
        how_to_fix: "Import or declare the struct type, or correct its name in the pattern.",
    },

    // --- Linear & Affine Resources ---
    DiagnosticDoc {
        code: "affine-unconsumed",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::Linearity,
        summary: "An `affine` value was neither consumed nor explicitly discarded before scope exit",
        explanation: "Values of an `affine` struct type (or structs transitively containing an affine value) must be explicitly consumed or dropped with `discard(x)` on every control-flow path. Implicit scope-exit drops are refused so resource lifetimes stay explicit.",
        how_to_fix: "Consume the value on all branches, return it, or explicitly call `discard(x)` on paths that do not consume it.",
    },
    DiagnosticDoc {
        code: "linear-already-consumed",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::Linearity,
        summary: "A `linear` or `affine` resource was used after it had already been moved or consumed",
        explanation: "Linear and affine resources cannot be duplicated. Once a binding is moved into a function call, constructor, destructuring `match`, or `discard(...)`, subsequent uses of the same binding are statically refused.",
        how_to_fix: "Pass or return the resource once, read copyable fields before consuming it, or thread the returned resource explicitly.",
    },
    DiagnosticDoc {
        code: "linear-at-alias",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::Linearity,
        summary: "An `@`-pattern aliases a `linear` or `affine` value while also destructuring it",
        explanation: "Binding `x @ Pat` on a linear or affine value would create two simultaneous owners (`x` and the bindings inside `Pat`), violating single-ownership resource discipline.",
        how_to_fix: "Destructure the resource directly without an `@` alias, or move the whole value without simultaneously binding its inner fields.",
    },
    DiagnosticDoc {
        code: "linear-cannot-discard",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::Linearity,
        summary: "`discard(...)` was called on a `linear` value",
        explanation: "A `linear` resource must be genuinely consumed (transferred or destructured) and cannot be discarded. Only `affine` resources permit `discard(...)`.",
        how_to_fix: "Consume the linear value by destructuring or passing it to a consuming function, or declare the struct `affine` if discarding is intended.",
    },
    DiagnosticDoc {
        code: "guarded-rule-owned-input",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::Linearity,
        summary: "A rule that may not fire takes a `linear` or `affine` input",
        explanation: "A guarded rule (`requires`, a refutable `let`, a `?`, or a refutable state or tape pattern) can decline to fire after the caller has handed over its input. The input would then be dropped with no owner.",
        how_to_fix: "Make the rule total, or take a copyable input (such as an identifier) and look the resource up on a tape.",
    },
    DiagnosticDoc {
        code: "pool-member-not-copyable",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::Linearity,
        summary: "A `Pool<M>` holds members that carry a `linear` or `affine` resource",
        explanation: "A pool prunes members that reach a terminal state and copies members out through `Pool::entries`, so it would drop or duplicate any resource its members own.",
        how_to_fix: "Keep the resource outside the pooled machine, or store it on copyable tapes only.",
    },
    DiagnosticDoc {
        code: "linear-field-borrow",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::Linearity,
        summary: "Attempted dot-projection on a field that owns a `linear` or `affine` resource",
        explanation: "Dot projection (`e.field`) is permitted only for copyable fields of a linear/affine container. Extracting a linear or affine field via `.field` would leave the parent container partially moved.",
        how_to_fix: "Destructure the enclosing struct with `match` (or `let Struct { field, .. } = ...`) to transfer ownership of the resource field cleanly.",
    },
    DiagnosticDoc {
        code: "linear-shadowing",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::Linearity,
        summary: "A new binding shadows an unconsumed `linear` or `affine` variable",
        explanation: "Shadowing an active linear or affine binding would make the original resource unreachable without consuming it.",
        how_to_fix: "Consume (or for `affine`, `discard`) the existing resource before rebinding the name, or choose a distinct variable name.",
    },
    DiagnosticDoc {
        code: "linear-generic-violation",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::Linearity,
        summary: "A generic function violates the resource rules of its argument type",
        explanation: "The compiler checks the generic body again when a type parameter receives a linear or affine type. Duplicating the argument or dropping a linear argument violates its ownership rules.",
        how_to_fix: "Use each linear argument exactly once on every path and each affine argument at most once.",
    },
    DiagnosticDoc {
        code: "linear-unconsumed",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::Linearity,
        summary: "A `linear` value was dropped or left unconsumed on at least one control-flow path",
        explanation: "Every `linear` resource (including values nested inside composite structs or tuples) must be consumed exactly once along every execution path. Wildcard drops (`let _ = x`), `..` struct skips over linear fields, and asymmetric `if`/`match` branches are statically refused.",
        how_to_fix: "Consume the linear value along all branches (or return it to the caller) and explicitly bind linear fields when destructuring.",
    },

    // --- Machines, Tapes & Typestates ---
    DiagnosticDoc {
        code: "duplicate-states-block",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A `machine` declares more than one `states { ... }` block",
        explanation: "Each `machine` has a single typestate automaton defined by at most one `states { ... }` declaration.",
        how_to_fix: "Merge all state declarations into a single `states { ... }` block.",
    },
    DiagnosticDoc {
        code: "duplicate-tape",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A `machine` or `tapes` group declares two tapes with the same name",
        explanation: "Tape names in a machine's state configuration (including tapes expanded via `..Group`) must be unique.",
        how_to_fix: "Rename or remove the duplicate tape declaration.",
    },
    DiagnosticDoc {
        code: "duplicate-tape-diff",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A machine rule mentions the same tape more than once in its transition header",
        explanation: "Each tape may appear at most once in a rule's `{ tape: pat => expr, ... }` header so state updates remain atomic and unambiguous.",
        how_to_fix: "Combine reads and writes for that tape into a single entry in the rule header.",
    },
    DiagnosticDoc {
        code: "emit-without-event-tape",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A rule uses `emit` in a machine that does not declare `emits <EventType>`",
        explanation: "The `emit` statement appends to the machine's typed event log, which exists only when the machine header declares `emits <EventType>`.",
        how_to_fix: "Add `emits <EventType>` to the `machine` declaration or remove the `emit` statement.",
    },
    DiagnosticDoc {
        code: "rule-return-without-type",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A rule `where` block contains a trailing return expression without an explicit `-> RetTy`",
        explanation: "Standalone machine transitions do not evaluate trailing `where` return expressions; only callable/handler rules with an explicit `-> RetTy` return a value.",
        how_to_fix: "Add `-> RetTy` to the rule header or turn the trailing expression into `requires ...;` or `let _ = ...;`.",
    },
    DiagnosticDoc {
        code: "missing-state-transition",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A rule in a stateful machine does not specify its `from -> to` typestate transition",
        explanation: "When a machine declares `states { ... }`, every rule must declare which state it fires from and which state(s) it transitions to (`in From -> To`).",
        how_to_fix: "Annotate the rule with an explicit state transition matching the machine's `states { ... }` block.",
    },
    DiagnosticDoc {
        code: "private-submachine-tape",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A parent machine directly accessed an internal tape of a sub-machine",
        explanation: "Sub-machine state is encapsulated: parent machines interact with sub-machines through their declared rules and state transitions, not by mutating or reading internal sub-machine tapes directly.",
        how_to_fix: "Expose the needed operation as a rule on the sub-machine and invoke it from the parent rule.",
    },
    DiagnosticDoc {
        code: "readonly-tape-mutation",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A rule attempts to mutate a tape declared `readonly`",
        explanation: "Tapes marked `readonly` represent immutable inputs or environment parameters for a machine run and may only be matched/read (`tape: pat`), never updated (`tape: pat => expr`).",
        how_to_fix: "Remove the `=> ...` update on the `readonly` tape, or remove the `readonly` modifier if the tape is mutable state.",
    },
    DiagnosticDoc {
        code: "result-try-in-rule",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "The `?` operator was used on a `Result` inside a machine rule",
        explanation: "Machine rule guards and transitions are atomic Matching Logic rewrites; partial failure propagation via `Result` `?` is not permitted inside a rule body because rule failure must be explicit via `requires` or typed state transitions.",
        how_to_fix: "Match on the `Result` explicitly inside the rule (or return `Option` / use `requires`) instead of applying `?`.",
    },
    DiagnosticDoc {
        code: "shadowed-rule",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A rule is completely shadowed by an earlier rule with identical patterns and no distinguishing guard",
        explanation: "Kayo forbids dead/shadowed rules that can never fire because a strictly more general earlier rule always matches first.",
        how_to_fix: "Disambiguate the rules with mutually exclusive patterns or guards, or remove the unreachable rule.",
    },
    DiagnosticDoc {
        code: "nested-else",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A `requires … else` or `let … else` clause appears inside another else arm",
        explanation: "An else arm lowers to one twin rule that must always fire once its guard holds. A nested else clause would need a twin of a twin, so the arm only accepts `let`, `emit`, tape updates (`tape => expr;`) and a state target (`-> State;`).",
        how_to_fix: "Hoist the inner condition into its own `requires … else` clause in the rule's `where` block.",
    },
    DiagnosticDoc {
        code: "else-arm-not-total",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "An else arm contains a construct that can fail",
        explanation: "The twin rule generated from an else arm fires exactly when the clause fails, so the arm itself must be total: no `requires`, no refutable `let` pattern, and no top-level `?`.",
        how_to_fix: "Use irrefutable `let` bindings and `?`-free expressions in the arm; move partial logic into the rule's `where` block.",
    },
    DiagnosticDoc {
        code: "else-on-input-rule",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A callable rule (with parameters or `()`) uses `requires … else` or `let … else`",
        explanation: "Callable rules are invoked by name, so the step relation never chooses between the rule and its else twin; the twin could never run.",
        how_to_fix: "Return the failure through the rule's result type, or move the else clause to an autonomous (parameterless) rule.",
    },
    DiagnosticDoc {
        code: "else-condition-not-functional",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "An else clause's condition (or an earlier clause) is not a function of the configuration",
        explanation: "A rule and its else twin are disjoint only if the condition denotes one value. `unconstrained` values and effect operations without `#[functional]` can make both `C` and `!C` hold, which would make the step relation depend on rule order.",
        how_to_fix: "Mark deterministic effect operations `#[functional]`, or remove `unconstrained` from the condition and the clauses before it.",
    },
    DiagnosticDoc {
        code: "else-arm-unknown-tape",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "An else arm updates a tape the machine does not declare",
        explanation: "Tape updates in an else arm (`tape => expr;`) become the twin rule's tape diffs and must name a declared tape.",
        how_to_fix: "Fix the tape name or declare the tape in the machine's `tapes { ... }` block.",
    },
    DiagnosticDoc {
        code: "else-arm-duplicate-update",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "An else arm updates the same tape twice",
        explanation: "Tape updates are simultaneous, so each tape may be written at most once per rule, including in an else twin.",
        how_to_fix: "Combine the two updates into one expression.",
    },
    DiagnosticDoc {
        code: "else-arm-missing-state-target",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "An else arm in a stateful rule does not name its target state",
        explanation: "The twin of a rule with a typestate transition keeps the rule's `From` state and must declare where it goes.",
        how_to_fix: "Add `-> State;` to the else arm.",
    },
    DiagnosticDoc {
        code: "else-on-irrefutable-let",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "`let … else` uses an irrefutable pattern and no top-level `?`",
        explanation: "With an irrefutable pattern and no `?`, the binding can never fail, so the else arm's twin rule could never fire.",
        how_to_fix: "Remove the else arm, or make the operand fallible with `?` or a refutable pattern.",
    },
    DiagnosticDoc {
        code: "reserved-rule-suffix",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A rule name contains the reserved `__else` marker",
        explanation: "Unnamed else twins are called `{rule}__else{k}`; user rule names must not collide with that namespace.",
        how_to_fix: "Rename the rule, or name the twin explicitly with `else name { ... }`.",
    },
    DiagnosticDoc {
        code: "duplicate-rule",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "An else twin's name collides with another rule in the sealed machine",
        explanation: "Each else twin becomes a rule of the machine and needs a unique name for coverage keys, waivers and rule invocation.",
        how_to_fix: "Choose a different twin name in `else name { ... }`.",
    },
    DiagnosticDoc {
        code: "unhandled-variant",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A decoded enum variant reaches a machine position that no rule can step",
        explanation: "Some function, constant or test constructs `E::c`, and at a tape position where the machine discriminates on `E`, every rule definitely refuses `E::c`: its pattern demands another constructor, or its `where` clauses partially evaluate to `requires false`, a refuted `let`, or a propagated `None`/`Err`. The machine would silently get stuck. The check is enforced for machines that carry a `#[stuck(...)]` attribute; `kayo check` reports it for every machine.",
        how_to_fix: "Add a rule (or an else arm) that steps the variant, or document the intended halt with `#[stuck(E::c, reason = \"…\")]` before `machine`.",
    },
    DiagnosticDoc {
        code: "stale-stuck-optout",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A `#[stuck(E::c, …)]` opt-out suppresses nothing",
        explanation: "The machine now steps `E::c` (or nothing decodes it), so the opt-out no longer documents a real halt and would hide a future regression.",
        how_to_fix: "Remove the stale `#[stuck(...)]` attribute.",
    },
    DiagnosticDoc {
        code: "shadowed-tape",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A local binding or parameter shadows a tape name in scope",
        explanation: "Shadowing a machine tape with a rule parameter or `let` binder obscures whether a name refers to the tape value or the local variable.",
        how_to_fix: "Rename the local binding or parameter so it does not collide with the machine's tape name.",
    },
    DiagnosticDoc {
        code: "state-transition-on-stateless-machine",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A rule declares a typestate transition on a machine without a `states { ... }` block",
        explanation: "State transitions (`in S1 -> S2`) are valid only when the enclosing machine declares explicit states.",
        how_to_fix: "Add a `states { ... }` block to the machine or remove the state transition annotation from the rule.",
    },
    DiagnosticDoc {
        code: "transition-from-terminal-state",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A rule attempts to transition out of a `terminal` state",
        explanation: "States marked `terminal` represent halting configurations from which no further rules may fire.",
        how_to_fix: "Remove the outgoing rule or remove the `terminal` qualifier from the state declaration.",
    },
    DiagnosticDoc {
        code: "unknown-machine-state",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A rule, transition, or state-set type references a state not declared in the machine's `states { ... }` block",
        explanation: "Every source and target state name in a rule, and every state in a type such as `Conn::Open` or `Conn::{Open, Closed}`, must match a state declared in the machine's `states` block.",
        how_to_fix: "Add the missing state to `states { ... }` or fix the state name spelling.",
    },
    DiagnosticDoc {
        code: "multiple-emits-per-rule",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A rule, or one of its else arms, emits more than one event",
        explanation: "A machine step produces at most one event. A rule path with several `emit` clauses would have to drop or reorder events.",
        how_to_fix: "Emit a single event whose payload carries all of the information, or split the rule.",
    },
    DiagnosticDoc {
        code: "pool-spawn-terminal",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "`Pool::spawn` adds a member that is already in a terminal state",
        explanation: "A pool prunes terminal members after each step, so spawning one in a terminal state would make it vanish before it ever ran.",
        how_to_fix: "Spawn the member in a non-terminal state.",
    },
    DiagnosticDoc {
        code: "unknown-pool-machine",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "`Pool<M>` references an undeclared machine type `M`",
        explanation: "The element type parameter of `Pool<M>` must be a declared `machine` in scope.",
        how_to_fix: "Declare or import the machine `M`, or fix the type argument to `Pool<...>`.",
    },
    DiagnosticDoc {
        code: "retired-v1-refines",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "Kayo v1 machine inheritance (`refines Base`, `override rule`, `remove rule`) was retired in Kayo v2",
        explanation: "Kayo v2 has no machine inheritance: a machine never copies tapes, states, or rules from another machine. Shared behaviour is stated once as an `abi` that both machines implement, and the relation between an implementation and its specification is a standalone `refinement` declaration checked by the refinement pipeline.",
        how_to_fix: "Extract the shared interface into an `abi`, declare each machine standalone as `machine Impl : Abi { ... }` with all of its rules, and write `refinement Name : Impl => Spec { map = ...; observes = { ... }; }`.",
    },
    // --- v2 `abi` conformance, standalone `refinement`, transparency, relations and `law_group` scoping ---
    DiagnosticDoc {
        code: "transparent-partial-fn",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::LawsAndIsolation,
        summary: "A `transparent fn` is also declared `partial`",
        explanation: "A transparent body is part of the reviewed interface that callers and proofs may unfold, and a `partial` body has no definition without fuel, so `transparent partial fn` (including `pub transparent partial fn`) is rejected. A transparent body that calls a `partial fn` terminates only if that call does, and Lean v2 packages refuse such a body because they lower no fuel-bounded function.",
        how_to_fix: "Drop `partial` and make any recursion structural or measured with `#[decreases(...)]`, or drop `transparent` to keep the body opaque.",
    },
    DiagnosticDoc {
        code: "transparent-private-ref",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::ModulesAndVisibility,
        summary: "A `pub transparent fn` body references a non-`pub` declaration",
        explanation: "The body of a `pub transparent fn` is exported as part of its reviewed interface, so it may only mention `pub` declarations, builtins and its own locals; a private helper would leak through the projection.",
        how_to_fix: "Make the referenced declaration `pub`, inline it into the transparent body, or drop `transparent` from the function.",
    },
    DiagnosticDoc {
        code: "unknown-abi",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A machine header or generic bound names an undeclared `abi`",
        explanation: "`machine M : Abi` and bounds such as `<S: Abi>` must name an `abi` declared in the program or imported from another module.",
        how_to_fix: "Declare or import the `abi`, or fix its spelling in the machine header or bound.",
    },
    DiagnosticDoc {
        code: "abi-not-an-abi",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "An `abi` position names a struct, enum, machine or effect",
        explanation: "Only `abi` declarations may appear after `:` in a machine header or as a generic bound; other type declarations do not describe an interface.",
        how_to_fix: "Declare an `abi` listing the required `fn` / `rule` rows and implement that instead.",
    },
    DiagnosticDoc {
        code: "abi-arity-mismatch",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "An `abi` is applied to the wrong number or kind of generic arguments",
        explanation: "`abi Name<...>` must be applied to exactly one argument per declared parameter, using a const `Nat` expression for each `const W: Nat` parameter and a type for each type parameter; const arguments may only mention the machine's own const parameters.",
        how_to_fix: "Match the arguments to the `abi`'s generic parameter list, or declare the missing const parameter on the machine.",
    },
    DiagnosticDoc {
        code: "abi-bound-unsatisfied",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A generic argument does not satisfy the `abi` bound of its parameter",
        explanation: "The argument for `S: Abi<...>` must be a machine that declares `: Abi<...>` with the same arguments, or a parameter with the same bound. Code that takes such a parameter may call every member of the `abi` on it at any time, so each implementing rule must also fire in every non-terminal state without a guard, and the machine that makes the calls must declare every effect of the argument. A `refinement` subject only needs the declaration.",
        how_to_fix: "Declare the `abi` in the machine header, supply a machine whose implementing rules are enabled in every non-terminal state, or add the missing effect to the enclosing machine.",
    },
    DiagnosticDoc {
        code: "abi-missing-member",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A machine does not implement every row of its `abi`",
        explanation: "A machine that declares `: Abi` must provide a rule for every `fn` and `rule` row of that `abi`, with the same name.",
        how_to_fix: "Add the missing rule to the machine, or remove the row from the `abi` if it is not part of the shared interface.",
    },
    DiagnosticDoc {
        code: "abi-signature-mismatch",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "An implementing rule's parameters or return type differ from its `abi` row",
        explanation: "Each implementing rule must take exactly the `abi` row's parameter types, in order, and return its declared type (Unit when omitted), after substituting the `abi`'s generic arguments.",
        how_to_fix: "Change the rule signature to match the `abi` row, or change the `abi` row itself.",
    },
    DiagnosticDoc {
        code: "iface-member-collision",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "Two interfaces implemented by one machine declare the same member with conflicting signatures",
        explanation: "When a machine implements multiple `abi` or `effect` interfaces (`machine M : A, B`), two interfaces that share a member name with identical substituted signatures are satisfied by one rule; conflicting signatures cannot be satisfied simultaneously.",
        how_to_fix: "Align the member signatures across the implemented interfaces, rename the colliding member, or split the machine.",
    },
    DiagnosticDoc {
        code: "generic-effect-in-hook-slot",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::EffectsAndHooks,
        summary: "A generic `effect<T>` cannot appear in a machine's `[...]` hook capability list or `handle` clause",
        explanation: "Generic `effect<T>` interfaces are supported only as machine-header contracts (`machine M : Eff<Concrete>`) where every type parameter is instantiated. Bare `[Eff]` hook slots have no type-argument list, so using a generic effect there would leave its parameters uninstantiated.",
        how_to_fix: "Implement the generic effect in the machine header with concrete type arguments (`machine M : Eff<Concrete>`), or use a non-generic `effect` in the `[...]` hook slot.",
    },
    DiagnosticDoc {
        code: "generic-effect-call-unsupported",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::EffectsAndHooks,
        summary: "A generic `effect<T>` operation cannot be called or bound directly as a bare hook",
        explanation: "Direct `Eff::op(...)` calls and `with { Eff::op(...) => ... }` hook bindings require a non-generic `effect` with concrete operation signatures. Generic `effect<T>` declarations are supported only as machine-header contracts (`machine M : Eff<Concrete>`).",
        how_to_fix: "Call an implementing machine's rule instead of calling the generic effect directly, or remove the generic parameters if you need a direct runtime hook.",
    },
    DiagnosticDoc {
        code: "dev-dep-in-world1",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::ModulesAndVisibility,
        summary: "A World-1 specification module imports a package declared only in `[dev-dependencies]`",
        explanation: "In World-1 specification mode, only `[dependencies]` are visible to specification modules. Packages declared solely in `[dev-dependencies]` are isolated to tool/test entrypoints loaded in tool mode.",
        how_to_fix: "Move the dependency to `[dependencies]` if World-1 specifications require it, or move the import into a tool/dev module.",
    },
    DiagnosticDoc {
        code: "workspace-root-escape",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::ModulesAndVisibility,
        summary: "A manifest, entry, dependency, or import resolved outside the configured `--workspace-root`",
        explanation: "When workspace confinement is enabled, every manifest, source file, dependency path, and imported module must canonicalize inside the configured workspace root directory.",
        how_to_fix: "Keep all workspace manifests, dependencies, and imports within `--workspace-root`, or pass a root directory that encloses them.",
    },
    DiagnosticDoc {
        code: "refinement-invalid-subject",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A `refinement` names a subject that is not a fully applied machine",
        explanation: "The `Impl` and `Spec` of `refinement R : Impl => Spec` (and of refinement-bounded parameters) must each be a declared machine applied to all of its generic arguments, or a generic type parameter of the refinement.",
        how_to_fix: "Name a declared machine and supply its generic arguments (e.g. `Hw<4>`), or declare the subject as a generic parameter.",
    },
    DiagnosticDoc {
        code: "refinement-invalid-observes",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A `refinement` observes something that is not an `abi` member or emitted event",
        explanation: "`observes = { ... }` is functional observability: each entry must be an `abi` `fn` / `rule` row or an emitted event of the implementation or specification, listed once. Private tapes and non-`abi` rules are never observable.",
        how_to_fix: "Observe only `abi` members or emitted events, remove duplicates, or add the member to the shared `abi`.",
    },
    DiagnosticDoc {
        code: "refinement-invalid-allow-undef",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A `refinement` lists the same `allow_undef` label twice",
        explanation: "`allow_undef = { ... }` is a set of `undef(...)` labels the implementation may additionally exhibit; each label may appear once. Omitting the field allows none.",
        how_to_fix: "Remove the duplicate label from `allow_undef`.",
    },
    DiagnosticDoc {
        code: "crash-empty-persist",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A `refinement` `crash` clause names no persistent medium",
        explanation: "`crash = { persist = ...; }` states which media survive a crash and how each one fails, so `persist` must list at least one `tape.rule`.",
        how_to_fix: "List the crash rule of each persistent tape (e.g. `persist = disk.power_loss;`), or remove the `crash` clause.",
    },
    DiagnosticDoc {
        code: "crash-invalid-tape",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A `crash` clause names a tape that is not a persistent submachine",
        explanation: "Every tape in `persist`, `faults` and `barrier` must be a tape of the implementation whose type is a declared machine, listed once per field. A tape in `faults` or `barrier` must also be listed in `persist`.",
        how_to_fix: "Name a machine-typed tape of the implementation, remove duplicates, and list the tape in `persist` before using it in `faults` or `barrier`.",
    },
    DiagnosticDoc {
        code: "crash-invalid-rule",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A `crash` clause names a rule with the wrong signature",
        explanation: "On the tape's machine, a `persist` rule must be an input rule with at most one parameter (the fault choice) and no return value, a `faults` rule must be `rule f() -> List<T>` where `T` is the parameter type of that tape's `persist` rule, and a `barrier` rule must be an input rule with no parameters and no return value.",
        how_to_fix: "Name an existing input rule of the tape's machine, or change its signature to the one the field requires.",
    },
    DiagnosticDoc {
        code: "crash-invalid-reboot",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A `crash` clause reboots into something that is not a unit state",
        explanation: "`reboot = State;` must name a payload-free state declared in `states { ... }` of the implementation, because volatile state is lost in a crash. Omitting the field reboots into the initial state.",
        how_to_fix: "Name a unit state of the implementation, or remove `reboot` to use the initial state.",
    },
    DiagnosticDoc {
        code: "refinement-invalid-map",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A `refinement` `map` is not a relation over `(Impl, Spec)` states",
        explanation: "`map = name;` must name a declared `relation`, or a `fn` returning `Bool`, whose two parameters are the implementation state (or trace) followed by the specification state (or trace).",
        how_to_fix: "Point `map` at a relation or `Bool` fn declared as `(impl: Impl, spec: Spec)`, in that order.",
    },
    DiagnosticDoc {
        code: "proof-only-relation-in-exec",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::LawsAndIsolation,
        summary: "A `#[proof_only] relation` is used in executable code",
        explanation: "A `#[proof_only] relation` is an existential proof witness with no executable body; it may only appear in a refinement `map`, a `law` or a `premise`, never in a `fn`, `const`, rule or `test`.",
        how_to_fix: "Move the use into a law, premise or refinement `map`, or replace it with an executable `fn`.",
    },
    DiagnosticDoc {
        code: "relation-in-exec",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::LawsAndIsolation,
        summary: "A `relation` is called from executable code",
        explanation: "A `relation` is a declaration whose meaning is supplied by proofs; it has no executable body and may only appear in a refinement `map`, a `law` or a `premise`.",
        how_to_fix: "Use an executable `fn` in code, and keep the `relation` for refinement maps, laws and premises.",
    },
    DiagnosticDoc {
        code: "unknown-law-group",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::LawsAndIsolation,
        summary: "A `law_group` is used without being declared or activated",
        explanation: "`using G@\"ver\"` requires `G` to be declared in, or activated by `use law_group` into, the current module; `use law_group m::G@\"ver\"` requires module `m` to declare `G`. `import` binds names only and never brings laws ambiently.",
        how_to_fix: "Declare the `law_group`, add `use law_group <module>::G@\"ver\";`, or fix the group or module name.",
    },
    DiagnosticDoc {
        code: "law-group-version-mismatch",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::LawsAndIsolation,
        summary: "A `law_group` is pinned at a version other than the declared one",
        explanation: "Both `use law_group m::G@\"ver\"` and `using G@\"ver\"` must pin exactly the version written on `law_group G@\"ver\"`, so a statement never silently changes when the group is revised.",
        how_to_fix: "Update the pinned version to the declared `law_group` version (or revise the group's version deliberately).",
    },
    DiagnosticDoc {
        code: "unknown-law-group-member",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::LawsAndIsolation,
        summary: "`using G except { L }` names a law that is not a member of `G`",
        explanation: "Every name in an `except { ... }` list must be a `law` or `premise` declared inside the activated `law_group`.",
        how_to_fix: "Remove the name from `except`, or fix its spelling to an existing member of the group.",
    },
    DiagnosticDoc {
        code: "polymorphic-recursion",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "Generic instantiation would not terminate",
        explanation: "Monomorphization copies a generic declaration once per closed argument list. On a cycle of generic `fn` calls or machine instantiations every generic argument must be closed or a lone parameter, otherwise (e.g. `f::<N + 1>` or `M<List<T>>`) the instance set is infinite.",
        how_to_fix: "Break the recursive instantiation, or pass the parameter unchanged (or a literal) around the cycle.",
    },
    DiagnosticDoc {
        code: "ambiguous-type-argument",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::PatternsAndTypes,
        summary: "A generic argument of a recursive call cannot be inferred",
        explanation: "On a cycle of generic calls every generic argument must be determined by the call, because it decides whether the instance set is finite. A parameter that neither the value arguments nor the expected result type mention stays undetermined.",
        how_to_fix: "Write the argument explicitly, for example `f::<N>(x)`, or annotate the expected type so that it determines the parameter.",
    },
    DiagnosticDoc {
        code: "instantiation-limit",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "Monomorphization produces too many instances",
        explanation: "Monomorphization emits one copy of each generic machine and const-generic `fn` per closed argument list. The number of machine and `fn` instances together is bounded, so a finite but very large instance set is refused. `const-instance-limit` is the separate bound on the instances that elaboration visits to check const `Nat` ranges.",
        how_to_fix: "Reduce the number of distinct argument lists, for example by reusing the same instance or by removing levels of generic declarations.",
    },
    DiagnosticDoc {
        code: "private-in-public",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::ModulesAndVisibility,
        summary: "A `pub` signature names a private declaration",
        explanation: "Every type in the interface of a `pub` declaration (fn parameters and result, struct fields, enum variants, `abi` rows, relation parameters, and machine tapes, states and rule signatures) must itself be `pub`, otherwise importers depend on a declaration they cannot name.",
        how_to_fix: "Mark the named type `pub`, or remove `pub` from the declaration that exposes it.",
    },
    DiagnosticDoc {
        code: "const-instance-limit",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "The declarations apply more generic instances than the host const-step budget",
        explanation: "Elaboration visits every distinct instance that the declarations reach, because each instance must have const `Nat` arguments in range. Declarations that each apply two further instances double that number at every level, so the visit is bounded by `HostBudgetLimits::const_steps`.",
        how_to_fix: "Reduce the number of distinct arguments, for example by applying the same instance in several fields or by removing levels of generic declarations.",
    },
    DiagnosticDoc {
        code: "const-nat-out-of-range",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A const `Nat` argument is negative or too large",
        explanation: "A const `Nat` argument must have a non-negative value in `0..=9223372036854775807` at every intermediate subtraction and in its final form. This holds for closed arguments such as `M<2 - 5>`, for open subtractions that can go negative such as `Word<N - 1 + 1>`, and for every argument that instantiation produces.",
        how_to_fix: "Change the argument, or the arithmetic of the declaration that passes it on, so that every instance has a value in range.",
    },
    DiagnosticDoc {
        code: "instantiate-open-argument",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A generic argument is not closed",
        explanation: "Monomorphization replaces a generic machine by its closed instances, so no declaration outside a generic machine may name an instantiated machine with arguments that are still open, as `struct W<T> { m: M<T> }` does.",
        how_to_fix: "Name the machine with closed arguments, for example `M<U8>` or `M<2>`.",
    },
    DiagnosticDoc {
        code: "instantiate-name-collision",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "The name of an instance is already declared",
        explanation: "`M<2>` is emitted as `M__2`; another declaration already uses that name.",
        how_to_fix: "Rename the declaration that uses the instance name.",
    },
    DiagnosticDoc {
        code: "unknown-submachine-rule",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A parent machine invokes a rule name that does not exist on the target sub-machine",
        explanation: "Sub-machine calls (`sub.rule(...)`) must reference a declared rule on that sub-machine's type.",
        how_to_fix: "Check the sub-machine's rule names and argument signature.",
    },
    DiagnosticDoc {
        code: "unknown-tape",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A rule references a tape name not declared in the machine's `tapes { ... }` block",
        explanation: "Every tape named in a rule header must be declared directly in the machine's `tapes { ... }` block or expanded from a `tapes` group.",
        how_to_fix: "Declare the tape in `tapes { ... }` or fix the tape name in the rule header.",
    },
    DiagnosticDoc {
        code: "unknown-tapes-group",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A `..Group` spread references an undeclared `tapes` group",
        explanation: "Spreading a reusable tape group (`..GroupName`) requires a prior `tapes GroupName { ... }` declaration in scope.",
        how_to_fix: "Declare or import the `tapes` group before spreading it.",
    },
    DiagnosticDoc {
        code: "unresolved-rule-overlap",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "Two machine rules can be enabled simultaneously on the same configuration",
        explanation: "Kayo forbids silent `[owise]` priority fallthrough. Pairs of rules in the same machine must have statically disjoint patterns or guards (discharged structurally or by Z3) unless explicitly ordered.",
        how_to_fix: "Tighten the `requires` guards or tape patterns on the overlapping rules so at most one rule can fire in any reachable state.",
    },
    DiagnosticDoc {
        code: "wrong-submachine-state",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::MachinesAndTypestates,
        summary: "A parent rule invokes a sub-machine rule when the sub-machine is not guaranteed to be in the required typestate",
        explanation: "Typestate checking tracks the possible states of every sub-machine tape across rule steps. Calling a rule requires the sub-machine's current typestate to match the rule's `from` state.",
        how_to_fix: "Match on the sub-machine's state before invoking the rule, or transition the sub-machine into the required state first.",
    },

    // --- Effects & Hooks ---
    DiagnosticDoc {
        code: "effect-handler-mismatch",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::EffectsAndHooks,
        summary: "An effect handler machine does not implement the operations and signatures required by the `effect`",
        explanation: "When handling `handle expr with Eff => handler`, the handler machine must provide a matching rule with compatible parameter and return types for every operation declared in `effect Eff`.",
        how_to_fix: "Add or update the handler machine's rules so every operation in the `effect` signature is implemented with matching arity and types.",
    },
    DiagnosticDoc {
        code: "effect-in-closure",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::EffectsAndHooks,
        summary: "A lambda inside an effect-handled rule invokes a handled effect",
        explanation: "Handler state is threaded sequentially through the rule body. A lambda body may run zero or many times, so the handler state it produces cannot flow back to the enclosing rule.",
        how_to_fix: "Perform the effect operation outside the lambda, or fold explicitly with `List::fold` so the handler state is part of the accumulator.",
    },
    DiagnosticDoc {
        code: "effect-in-quantifier",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::EffectsAndHooks,
        summary: "A `forall`/`exists` predicate inside an effect-handled rule invokes a handled effect",
        explanation: "Quantifier predicates short-circuit and are evaluated a data-dependent number of times, so the handler state they produce cannot flow back to the enclosing rule.",
        how_to_fix: "Compute the effect results before the quantifier and quantify over pure values.",
    },
    DiagnosticDoc {
        code: "undeclared-hook",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::EffectsAndHooks,
        summary: "A function or rule calls an effect/hook operation not declared in its capability list",
        explanation: "Effect and hook calls are capability-checked: a machine or rule invoking `Eff::op(...)` must declare `[Eff]` (or handle `Eff` inline) so external side effects remain explicit in signatures.",
        how_to_fix: "Declare `[Eff]` on the enclosing machine/effect list or wrap the call in a `handle ... with Eff => ...` expression.",
    },
    DiagnosticDoc {
        code: "effect-escapes-handler",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::EffectsAndHooks,
        summary: "A handled rule performs an effect, directly or through a called function, that no handler covers",
        explanation: "A sub-machine run inside an effect handler is closed over exactly the effects its handlers answer. Effects reached transitively through called functions count, so an unhandled one would escape the handler scope.",
        how_to_fix: "Add a handler for the escaping effect, or move the call outside the handled sub-machine.",
    },
    DiagnosticDoc {
        code: "stateful-effect-handler",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::EffectsAndHooks,
        summary: "An effect handler keeps state across operations",
        explanation: "Effect handlers are elaborated as pure per-operation answers. A handler that threads state between operations has no sound lowering and is refused rather than silently reset.",
        how_to_fix: "Keep the state on a tape of the enclosing machine and make the handler a pure function of its arguments.",
    },
    DiagnosticDoc {
        code: "unknown-effect",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::EffectsAndHooks,
        summary: "A machine capability bracket or `handle` clause references an undeclared `effect`",
        explanation: "Every effect name referenced in `[Eff]` or `handle ... with Eff => ...` must match a declared `effect` in scope.",
        how_to_fix: "Declare or import the `effect` before referencing it, or fix its spelling.",
    },

    // --- Grammars & Tokens ---
    DiagnosticDoc {
        code: "duplicate-nonterminal",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::GrammarsAndTokens,
        summary: "A `grammar` declares two nonterminals with the same name",
        explanation: "Each nonterminal in a multi-nonterminal `grammar` must have a unique name.",
        how_to_fix: "Rename or merge the duplicate nonterminal blocks.",
    },
    DiagnosticDoc {
        code: "grammar-start-type-mismatch",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::GrammarsAndTokens,
        summary: "The start nonterminal's AST return type does not match the grammar's declared output type",
        explanation: "In `grammar G : Source <-> Ast`, the start nonterminal must produce values of type `Ast`.",
        how_to_fix: "Align the start nonterminal's type annotation with the grammar header's target AST type.",
    },
    DiagnosticDoc {
        code: "invalid-format-target",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::GrammarsAndTokens,
        summary: "A `format { ... }` directive references an undeclared nonterminal, constructor, or binding",
        explanation: "Every nonterminal (`Nt`), constructor (`Enum::Variant`), or named child binding (`Enum::Variant.field`) referenced in a co-located `grammar` `format { ... }` block must exist in that grammar so layout rules remain refactor-safe and verifiable.",
        how_to_fix: "Check the spelling of the nonterminal, constructor, or production binding in the `format { ... }` block against the rules in the enclosing `grammar`.",
    },
    DiagnosticDoc {
        code: "invalid-scanner-machine",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::GrammarsAndTokens,
        summary: "A grammar's Tier-B scanner machine does not satisfy the scanner interface contract",
        explanation: "A stateful scanner machine referenced by a `grammar` must expose the required `src: Str` and `tokens: List<...>` tapes, a non-terminal start state, a terminal EOF state, and must not declare `emits`.",
        how_to_fix: "Update the scanner machine's tapes, states, and rules to match the Tier-B scanner contract.",
    },
    DiagnosticDoc {
        code: "mixed-grammar-style",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::GrammarsAndTokens,
        summary: "A `grammar` mixes single-nonterminal top-level productions with explicit `nonterm` blocks",
        explanation: "A grammar must use either the flat single-nonterminal shorthand or explicit named `nonterm` declarations consistently, not both.",
        how_to_fix: "Move all top-level productions into explicit `nonterm` blocks (or use only top-level productions).",
    },
    DiagnosticDoc {
        code: "unknown-nonterminal",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::GrammarsAndTokens,
        summary: "A grammar production references an undeclared nonterminal or token",
        explanation: "Every symbol appearing on the right-hand side of a grammar production must resolve to a declared token or nonterminal in that grammar.",
        how_to_fix: "Declare the missing nonterminal or token (or spread `..TokensGroup;`), or fix the symbol spelling.",
    },
    DiagnosticDoc {
        code: "unknown-precedence-ctor",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::GrammarsAndTokens,
        summary: "A `precedence { ... }` entry names a constructor not produced by any rule in the grammar",
        explanation: "Precedence and associativity declarations must correspond to actual production constructors so parser conflict resolution and `*_unparse` parenthesization stay sound.",
        how_to_fix: "Fix the constructor name in `precedence { ... }` or add the corresponding grammar production.",
    },
    DiagnosticDoc {
        code: "unknown-tokens-group",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::GrammarsAndTokens,
        summary: "A `..TokensGroup` spread references an undeclared `tokens` group",
        explanation: "Spreading a reusable token group (`..GroupName`) inside `tokens` or `grammar` requires a declared `tokens GroupName { ... }` item in scope.",
        how_to_fix: "Declare or import the `tokens` group before referencing it.",
    },

    // --- Laws, Queries & World Isolation ---
    DiagnosticDoc {
        code: "invalid-law-domain",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::LawsAndIsolation,
        summary: "A `law` uses a quantifier or domain form not valid for its target construct",
        explanation: "Law declarations must quantify over well-formed value domains or valid machine step/run specifications so Z3 and Lean 4 backends can discharge them soundly.",
        how_to_fix: "Check the law's quantifier domain and machine/step syntax.",
    },
    DiagnosticDoc {
        code: "machine-run-in-world1",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::LawsAndIsolation,
        summary: "`Machine::run(...)` was called inside a pure World-1 expression (`fn`, `const`, or `where`)",
        explanation: "Kayo enforces strict World-1 / World-2 isolation: unbounded `Machine::run` traces belong in World-2 (`test`, `law`, `query`), while World-1 pure functions and rule guards must remain total and deterministic.",
        how_to_fix: "Move `Machine::run(...)` into a `test`, `query`, or `law` block, or invoke a single bounded sub-machine rule step instead.",
    },
    DiagnosticDoc {
        code: "world2-cycle",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::LawsAndIsolation,
        summary: "A query or law calls itself directly or indirectly",
        explanation: "World-2 queries and laws must form an acyclic dependency graph so that each definition can be emitted after its callees.",
        how_to_fix: "Break the cycle by factoring shared computation into a function or an independent query.",
    },
    DiagnosticDoc {
        code: "query-in-where",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::LawsAndIsolation,
        summary: "A World-2 `query` was invoked inside a machine rule `where` clause or pure World-1 expression",
        explanation: "Queries inspect full execution traces and are restricted to World-2 contexts (`test` and `law`). Machine transitions cannot depend on future or trace-level queries.",
        how_to_fix: "Compute the condition from current tape state using a pure `fn`, or move the `query` call into a `test` or `law`.",
    },
    DiagnosticDoc {
        code: "unknown-law-machine",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::LawsAndIsolation,
        summary: "A step or run `law` references an undeclared `machine`",
        explanation: "A machine-scoped `law` (`steps(M)` / `runs(M)`) must reference a `machine` declared in scope.",
        how_to_fix: "Declare or import the target machine, or fix its name in the `law` header.",
    },

    // --- Modules & Visibility ---
    DiagnosticDoc {
        code: "import-cycle",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::ModulesAndVisibility,
        summary: "Module `import` declarations form a cycle",
        explanation: "Kayo module dependency graphs must be acyclic (a DAG) so declaration ordering, content digests, and Lean/KORE emission remain deterministic.",
        how_to_fix: "Extract shared types or helpers into a common lower-level module imported by both files.",
    },
    DiagnosticDoc {
        code: "duplicate-declaration",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::ModulesAndVisibility,
        summary: "A declaration name is already in use",
        explanation: "Each name must identify one declaration within its namespace in the import closure.",
        how_to_fix: "Rename the second declaration or remove the duplicate import definition.",
    },
    DiagnosticDoc {
        code: "unknown-width-op",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::PatternsAndTypes,
        summary: "Unknown integer operation",
        explanation: "Integer operations must have a signature for the selected width.",
        how_to_fix: "Check the operation name and argument count for this integer width.",
    },
    DiagnosticDoc {
        code: "builtin-width-unsupported",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::PatternsAndTypes,
        summary: "Fixed-width bit builtin on an unbounded or signed width",
        explanation: "Two's-complement bit builtins (`clz`, `ctz`, `popcnt`, `rotl`, `rotr`, `lt_s`, `le_s`, `gt_s`, `ge_s`, `div_s`, `rem_s`, `checked_div_s`, `checked_rem_s`, `shr_s_masked`, `shr_s_sat`, `sext`) are defined only for the fixed-width unsigned carriers `U8`, `U16`, `U32`, `U64`, and `U256`; `Int` has no bit width and `I64` already carries signed semantics.",
        how_to_fix: "Convert the operand to a fixed-width unsigned carrier first (for example `I64::to_u64(x)`), then call the builtin on that width.",
    },
    DiagnosticDoc {
        code: "unresolved-name",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::ModulesAndVisibility,
        summary: "A variable has no binding in scope",
        explanation: "A variable must refer to a lexical binding, a tape or a declared constant.",
        how_to_fix: "Check the spelling and bind the variable before using it.",
    },
    DiagnosticDoc {
        code: "type-mismatch",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::PatternsAndTypes,
        summary: "The expression does not match its expected type",
        explanation: "Every operation must have a known signature and compatible argument and result types.",
        how_to_fix: "Check the operation name, arguments and expected result type.",
    },
    DiagnosticDoc {
        code: "private-import",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::ModulesAndVisibility,
        summary: "An `import` or expression references an item not marked `pub` in its defining module",
        explanation: "When a module uses explicit `pub` visibility annotations, non-`pub` items are private to that module and cannot be imported or accessed from other modules.",
        how_to_fix: "Mark the item `pub` in its defining module if it is part of the module's public interface, or use a public wrapper instead.",
    },
    DiagnosticDoc {
        code: "empty-pub-import",
        phase: DiagnosticPhase::Static,
        category: DiagnosticCategory::ModulesAndVisibility,
        summary: "A `pub import` does not list any names to re-export",
        explanation: "`pub import` re-exports explicitly named public items so a module's public surface and verification cone stay explicit. Writing `pub import m;` or `pub import m::{};` names nothing to re-export.",
        how_to_fix: "List the items to re-export (`pub import m::{item_a, item_b};`), or drop `pub` if you only want a private import.",
    },

    // --- Key Runtime Refusals ---
    DiagnosticDoc {
        code: "assertion-failed",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::RuntimeExecution,
        summary: "An `assert(...)` condition evaluated to `false` at runtime",
        explanation: "Runtime assertions refuse execution immediately when their boolean predicate evaluates to `false`.",
        how_to_fix: "Inspect the failing input or state that violated the assertion and fix either the implementation or the test expectation.",
    },
    DiagnosticDoc {
        code: "empty-trace",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::RuntimeExecution,
        summary: "`.last` or an index was taken of an empty trace or list",
        explanation: "`Trace` projections need at least one recorded step.",
        how_to_fix: "Check that the trace is non-empty first.",
    },
    DiagnosticDoc {
        code: "sext-zero-width",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::RuntimeExecution,
        summary: "`W::sext(x, 0)` has no sign bit to extend",
        explanation: "Sign extension reads bit `n - 1`, which does not exist when `n` is `0`.",
        how_to_fix: "Guard the width with `n > 0`.",
    },
    DiagnosticDoc {
        code: "signed-div-overflow",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::RuntimeExecution,
        summary: "Signed division of the minimum value by `-1` overflows",
        explanation: "The quotient of the smallest signed value and `-1` is not representable at the same width.",
        how_to_fix: "Guard the divisor, or use a wider type.",
    },
    DiagnosticDoc {
        code: "call-depth-limit:<N>",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::RuntimeExecution,
        summary: "Function calls nested deeper than the evaluator's call-depth limit `N`",
        explanation: "The evaluator stops when the active call stack exceeds `N` frames. The outcome is `incomplete:call-depth-limit:<N>`, not a refusal: the program may still terminate under a larger limit.",
        how_to_fix: "Check recursive base cases, or restructure deep recursion as a fold or a machine loop.",
    },
    DiagnosticDoc {
        code: "call-fuel-exhausted",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::RuntimeExecution,
        summary: "An evaluation consumed its entire call fuel",
        explanation: "Each function call, each iteration of a self tail call and each element of a `List::fold` consumes one unit of a bounded per-evaluation call fuel. The outcome of an evaluation that needs more is `incomplete:call-fuel-exhausted`, not a refusal: the program may still terminate under a larger limit.",
        how_to_fix: "Check the recursion's base case, or bound the iteration with a `#[decreases(...)]` measure. For folds, shorten the list or avoid nesting folds over the same data: a fold over `n` elements inside another costs about `n * n` units. If the work is intended, raise `call_fuel` in the `budget` of the case.",
    },
    DiagnosticDoc {
        code: "fuel-exhausted:<N>",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::RuntimeExecution,
        summary: "A machine run took more than `N` steps",
        explanation: "`Machine::run` steps the machine until it halts or reaches the step bound `N`. Reaching the bound yields `incomplete:fuel-exhausted:<N>`, not a refusal.",
        how_to_fix: "Check that the machine reaches a terminal state or a configuration where no rule is enabled.",
    },
    DiagnosticDoc {
        code: "machine-step-limit",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::RuntimeExecution,
        summary: "A machine run exceeded the step limit of a fuel-indexed specification leg",
        explanation: "Fuel-indexed legs (Lean and the self-hosted IR specification) bound `Machine::run` by a step count and refuse with this code when the bound is reached.",
        how_to_fix: "Check that the machine reaches a terminal state or a configuration where no rule is enabled.",
    },
    DiagnosticDoc {
        code: "decreases-negative",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::RuntimeExecution,
        summary: "A `#[decreases(...)]` termination measure evaluated to a negative integer",
        explanation: "Termination measures must stay well-founded (`>= 0`) on every recursive invocation.",
        how_to_fix: "Choose a non-negative measure (such as `List::len(xs)` or an unsigned counter) or guard negative inputs before recursing.",
    },
    DiagnosticDoc {
        code: "decreases-not-decreasing",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::RuntimeExecution,
        summary: "A recursive call did not strictly decrease its `#[decreases(...)]` measure",
        explanation: "Each recursive call must produce a strictly smaller termination measure than the caller so termination is guaranteed across all backends.",
        how_to_fix: "Ensure the recursive arguments strictly shrink the measure, or update `#[decreases(...)]` to track the quantity that actually decreases.",
    },
    DiagnosticDoc {
        code: "div-by-zero",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::RuntimeExecution,
        summary: "Checked division or remainder was evaluated with a zero divisor",
        explanation: "Division (`/`, `trunc_div`) and remainder (`%`, `trunc_rem`) are checked by default across all integer widths and refuse when the divisor is zero.",
        how_to_fix: "Guard the divisor with `if b == 0` or `requires b != 0`, or use `T::checked_div`/`T::checked_rem` returning `Option<T>`.",
    },
    DiagnosticDoc {
        code: "fn-requires-failed",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::RuntimeExecution,
        summary: "A function's `requires` precondition evaluated to `false`",
        explanation: "Functions with `requires <pred>` refuse calls whose arguments violate the declared precondition.",
        how_to_fix: "Validate or constrain arguments at the call site before invoking the function.",
    },
    DiagnosticDoc {
        code: "hook-unbound",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::RuntimeExecution,
        summary: "An external hook/effect operation was invoked without a bound implementation",
        explanation: "External hooks must be backed either by an inline `handle ... with Eff => ...` handler or a compiled Wasm hook registered in `kayo.toml`.",
        how_to_fix: "Handle the effect inline or configure the hook implementation in `kayo.toml`.",
    },
    DiagnosticDoc {
        code: "input-rule-arity-mismatch",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::RuntimeExecution,
        summary: "An input-driven machine rule was called with the wrong number of arguments",
        explanation: "Direct rule invocations must supply the exact argument count declared in the rule signature.",
        how_to_fix: "Match the call arguments to the rule's parameter list.",
    },
    DiagnosticDoc {
        code: "input-rule-not-enabled",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::RuntimeExecution,
        summary: "An invoked machine rule was not enabled in the current configuration",
        explanation: "The called rule's pattern match, typestate, or `requires` guard did not hold for the machine's current state.",
        how_to_fix: "Check the machine's state and `requires` clauses before invoking the rule.",
    },
    DiagnosticDoc {
        code: "int-overflow",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::RuntimeExecution,
        summary: "Fixed-width checked arithmetic overflowed the target integer range",
        explanation: "Fixed-width operators (`+`, `-`, `*`, `/`) in Kayo are checked by default and refuse on overflow instead of silently wrapping.",
        how_to_fix: "Use explicit `wrapping_*`, `saturating_*`, or `checked_*` operations when wrapping/clamping/optional overflow behavior is intended, or widen the integer type.",
    },
    DiagnosticDoc {
        code: "int-underflow",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::RuntimeExecution,
        summary: "Fixed-width checked arithmetic underflowed below the target integer minimum",
        explanation: "Fixed-width subtraction and arithmetic are checked by default and refuse when the result falls below the type's minimum (for example `0u8 - 1u8`).",
        how_to_fix: "Guard the subtraction, use `wrapping_sub`/`saturating_sub`/`checked_sub`, or use a signed integer type.",
    },
    DiagnosticDoc {
        code: "let-pattern-mismatch",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::RuntimeExecution,
        summary: "A refutable `let` pattern failed to match the runtime value",
        explanation: "A destructuring `let` binding requires the runtime value to match the pattern shape.",
        how_to_fix: "Use an exhaustive `match` expression when multiple shapes are possible.",
    },
    DiagnosticDoc {
        code: "unbound-var",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::RuntimeExecution,
        summary: "Expression evaluated a variable name not bound in the current environment",
        explanation: "Every identifier referenced in an expression must be bound by a parameter, `let`, pattern, tape, or `const` in scope.",
        how_to_fix: "Check the variable spelling or bind it before use.",
    },
    DiagnosticDoc {
        code: "unparse-failed",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::RuntimeExecution,
        summary: "Bidirectional grammar `*_unparse` could not render an AST node back to source text",
        explanation: "Every AST value passed to `G_unparse` must correspond to a valid production of grammar `G`.",
        how_to_fix: "Ensure the AST value only uses constructors and shapes defined by the grammar.",
    },
    DiagnosticDoc {
        code: "unknown-machine",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::RuntimeExecution,
        summary: "An evaluation or trace replay referenced a machine not declared in the specification",
        explanation: "Machine execution, checkpoint loading, and ITF trace replay require the target machine name to match a machine declared in the compiled `CoreProgram`.",
        how_to_fix: "Check the machine name in the call or trace metadata against the machines defined in the specification.",
    },
    DiagnosticDoc {
        code: "unknown-tool-handler",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::EffectsAndHooks,
        summary: "No `[tools]` handler matched the requested handler name",
        explanation: "Tool discovery registers each `[tools]` effect handler declared in `kayo.toml` and its implementing `pub machine`.",
        how_to_fix: "Run `kayo tools list` to inspect discovered handlers and pass a matching handler name.",
    },
    DiagnosticDoc {
        code: "unknown-tool-rule",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::EffectsAndHooks,
        summary: "The tool handler does not expose the requested rule",
        explanation: "Every tool invocation must target an operation rule exposed by the selected `[tools]` handler machine.",
        how_to_fix: "Check the rule names listed by `kayo tools list` for this handler and update the invocation.",
    },
    DiagnosticDoc {
        code: "unknown-tool-tape",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::EffectsAndHooks,
        summary: "A tool tape override named a tape not declared on the handler machine",
        explanation: "Initial tape overrides passed to a tool invocation must correspond to tapes declared on the handler machine; stateless handlers accept no tape overrides.",
        how_to_fix: "Remove the unknown tape key or rename it to match a tape declared on the handler machine.",
    },
    DiagnosticDoc {
        code: "invalid-tool-arg",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::EffectsAndHooks,
        summary: "A JSON argument payload could not be decoded for the tool rule's parameter types",
        explanation: "Tool rule arguments must be supplied as a JSON array (or single value for unary rules) whose elements match each parameter's Kayo type.",
        how_to_fix: "Pass a JSON array matching the rule's parameter types and structure.",
    },
    DiagnosticDoc {
        code: "invalid-tool-tape",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::EffectsAndHooks,
        summary: "A JSON tape override payload was malformed or did not match the tape's type",
        explanation: "Tool tape overrides must be a JSON object mapping declared tape names to JSON values decodable as each tape's declared Kayo type.",
        how_to_fix: "Pass a JSON object whose values match the declared types of the handler's tapes.",
    },
    DiagnosticDoc {
        code: "tool-arg-arity-mismatch",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::EffectsAndHooks,
        summary: "A tool rule was invoked with the wrong number of positional arguments",
        explanation: "Each tool rule requires the exact number of positional arguments declared by its effect operation signature.",
        how_to_fix: "Supply the exact argument count expected by the tool rule.",
    },
    DiagnosticDoc {
        code: "unsupported-default-tape",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::EffectsAndHooks,
        summary: "A default initial value could not be synthesized for an omitted tool tape",
        explanation: "Omitted tapes on stateful tool handlers are initialized with synthesized type defaults, which is impossible for `Pool`, `ConstNat`, empty enums, or cyclic nominal types.",
        how_to_fix: "Supply an explicit JSON initial value for the tape, or use a tape type with a finite non-cyclic default.",
    },
    DiagnosticDoc {
        code: "invalid-ide-core-handler",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::EffectsAndHooks,
        summary: "An `IdeCore` tool handler exposes none of the expected rules (`diag`, `symbols`, `refs`)",
        explanation: "The `IdeCore` host judge requires the handler machine to expose at least one of the standard `IdeCore` rules.",
        how_to_fix: "Implement at least one of `diag`, `symbols`, or `refs` on the `IdeCore` handler machine.",
    },
    DiagnosticDoc {
        code: "invalid-formatter-handler",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::EffectsAndHooks,
        summary: "A `Formatter` tool handler does not expose a `fmt` rule",
        explanation: "The `Formatter` host judge requires the handler machine to expose a `fmt` rule.",
        how_to_fix: "Implement the `fmt` rule on the `Formatter` handler machine.",
    },
    DiagnosticDoc {
        code: "unknown-verify-fn",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::EffectsAndHooks,
        summary: "Tool verification referenced a function not found in the compiled `CoreProgram`",
        explanation: "Contract law verification expects every synthesized or referenced verification function to exist in the lowered `CoreProgram`.",
        how_to_fix: "Verify that the referenced function is declared and reachable in the tool specification.",
    },
    DiagnosticDoc {
        code: "tool-sandbox-refused",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::RuntimeExecution,
        summary: "The selected tool sandbox refused to execute the tool rule",
        explanation: "A tool rule may be refused by a sandbox backend when the feature is not compiled in, the handler uses capabilities disallowed in strict sandbox mode, or sandbox execution fails setup.",
        how_to_fix: "Run with a compatible `--sandbox` mode, build with `--features wasm-hooks` for Wasm execution, or adjust the handler to stay within sandboxed capabilities.",
    },
    DiagnosticDoc {
        code: "tool-eval-refused",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::RuntimeExecution,
        summary: "Tool rule evaluation ended in a runtime refusal",
        explanation: "Evaluating the tool handler rule triggered a runtime refusal such as an assertion failure, precondition failure, or arithmetic overflow.",
        how_to_fix: "Inspect the refusal reason in the diagnostic message and fix the tool inputs or handler logic.",
    },
    DiagnosticDoc {
        code: "tool-eval-incomplete",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::RuntimeExecution,
        summary: "Tool rule evaluation did not finish within its execution budget",
        explanation: "The tool handler exceeded its call fuel, step bound, memory limit, or call-depth limit before producing a result.",
        how_to_fix: "Check the handler for non-termination or raise the execution budget if the work is expected.",
    },
    DiagnosticDoc {
        code: "tool-eval-cancelled",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::RuntimeExecution,
        summary: "Tool rule evaluation was cancelled before completion",
        explanation: "A cancellation token interrupted execution of the sandboxed tool rule.",
        how_to_fix: "Retry the request if cancellation was transient.",
    },
    DiagnosticDoc {
        code: "tool-eval-soundness-fault",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::RuntimeExecution,
        summary: "Tool rule evaluation encountered an internal soundness fault",
        explanation: "The evaluator detected an invariant violation or soundness fault while executing the tool rule.",
        how_to_fix: "Report the minimal reproducing specification and input as a compiler/evaluator bug.",
    },
    DiagnosticDoc {
        code: "tool-eval-unexpected",
        phase: DiagnosticPhase::Runtime,
        category: DiagnosticCategory::RuntimeExecution,
        summary: "Tool rule evaluation returned an unexpected outcome variant",
        explanation: "An internal outcome conversion received a finished outcome where a failure variant was expected.",
        how_to_fix: "Inspect the handler return type and report the issue if it reproduces on valid specifications.",
    },
];

/// Look up compiler-owned documentation for an emitted refusal code.
///
/// Matches a plain catalog code exactly, or an instance of a parameterized catalog pattern
/// (`fuel-exhausted:200000` matches `fuel-exhausted:<N>`). Bare families and pattern strings do
/// not match; use [`lookup_diagnostic_family`] for user queries.
#[must_use]
pub fn lookup_diagnostic(code: &str) -> Option<&'static DiagnosticDoc> {
    DIAGNOSTIC_CATALOG.iter().find(|doc| doc.matches(code))
}

/// Look up documentation for a user query that names an emitted code, a code family
/// (`fuel-exhausted`), or a catalog pattern string (`fuel-exhausted:<N>`).
#[must_use]
pub fn lookup_diagnostic_family(query: &str) -> Option<&'static DiagnosticDoc> {
    lookup_diagnostic(query).or_else(|| {
        DIAGNOSTIC_CATALOG
            .iter()
            .find(|doc| doc.code == query || doc.family() == query)
    })
}

/// Return the full compiler-owned diagnostic catalog.
#[must_use]
pub const fn all_diagnostics() -> &'static [DiagnosticDoc] {
    DIAGNOSTIC_CATALOG
}

/// Iterate over all static refusal codes registered in [`DIAGNOSTIC_CATALOG`].
pub fn static_refusal_codes() -> impl Iterator<Item = &'static str> {
    DIAGNOSTIC_CATALOG
        .iter()
        .filter(|doc| doc.phase == DiagnosticPhase::Static)
        .map(|doc| doc.code)
}

/// Suggest up to 3 close diagnostic codes when a user queries an unknown code.
#[must_use]
pub fn suggest_similar_codes(query: &str) -> Vec<&'static str> {
    let q = query.trim().to_ascii_lowercase();
    if q.is_empty() {
        return Vec::new();
    }
    let mut scored: Vec<(usize, &'static str)> = DIAGNOSTIC_CATALOG
        .iter()
        .filter_map(|doc| {
            let code = doc.code;
            if code.contains(&q) || q.contains(code) {
                return Some((0, code));
            }
            let dist = levenshtein(&q, code);
            let max_dist = (code.len() / 3).clamp(2, 5);
            (dist <= max_dist).then_some((dist, code))
        })
        .collect();
    scored.sort_by_key(|(d, code)| (*d, *code));
    scored.into_iter().take(3).map(|(_, code)| code).collect()
}

fn levenshtein(a: &str, b: &str) -> usize {
    let b_chars: Vec<char> = b.chars().collect();
    let mut prev: Vec<usize> = (0..=b_chars.len()).collect();
    let mut curr = vec![0; b_chars.len() + 1];
    for (i, ac) in a.chars().enumerate() {
        curr[0] = i + 1;
        for (j, &bc) in b_chars.iter().enumerate() {
            let cost = usize::from(ac != bc);
            curr[j + 1] = (prev[j + 1] + 1).min(curr[j] + 1).min(prev[j] + cost);
        }
        std::mem::swap(&mut prev, &mut curr);
    }
    prev[b_chars.len()]
}

/// Machine-readable diagnostic payload emitted for `--json` CLI output and editor/agent tooling.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct StructuredDiagnostic {
    /// Error family (`"refusal"`, `"parse"`, `"io"`, or `"backend"`).
    pub kind: &'static str,
    /// Canonical refusal code when applicable.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub code: Option<&'static str>,
    /// Enforcement phase (`"static"` or `"runtime"`) when known.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub phase: Option<DiagnosticPhase>,
    /// Subsystem category when registered in [`DIAGNOSTIC_CATALOG`].
    #[serde(skip_serializing_if = "Option::is_none")]
    pub category: Option<DiagnosticCategory>,
    /// Primary diagnostic message.
    pub message: String,
    /// Source file path when known.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub path: Option<String>,
    /// Primary source span when present.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub span: Option<Span>,
    /// Secondary related spans.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub labels: Vec<DiagnosticLabel>,
    /// Supplementary notes or witnesses.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub notes: Vec<String>,
    /// Actionable help guidance.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub help: Option<String>,
    /// Ready-to-run `kayo explain <code>` command when documented in the catalog.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub explain: Option<String>,
}

impl StructuredDiagnostic {
    /// Build a [`StructuredDiagnostic`] from any [`LangError`].
    #[must_use]
    pub fn from_lang_error(err: &LangError) -> Self {
        match err {
            LangError::Refusal {
                code,
                message,
                context,
                ..
            } => {
                let doc = lookup_diagnostic(code);
                let help = context
                    .help
                    .clone()
                    .or_else(|| doc.map(|d| d.how_to_fix.to_owned()));
                Self {
                    kind: "refusal",
                    code: Some(code),
                    phase: doc.map(|d| d.phase),
                    category: doc.map(|d| d.category),
                    message: message.clone(),
                    path: context.source_path.clone(),
                    span: context.span.is_real().then_some(context.span),
                    labels: context.labels.clone(),
                    notes: context.notes.clone(),
                    help,
                    explain: doc.map(|_| format!("kayo explain {code}")),
                }
            }
            LangError::Parse {
                message, context, ..
            } => Self {
                kind: "parse",
                code: Some("parse-error"),
                phase: Some(DiagnosticPhase::Static),
                category: Some(DiagnosticCategory::GrammarsAndTokens),
                message: message.clone(),
                path: context.source_path.clone(),
                span: context.span.is_real().then_some(context.span),
                labels: context.labels.clone(),
                notes: context.notes.clone(),
                help: context.help.clone(),
                explain: None,
            },
            LangError::Io { context, detail } => Self {
                kind: "io",
                code: None,
                phase: None,
                category: None,
                message: format!("{context}: {detail}"),
                path: Some(context.clone()),
                span: None,
                labels: Vec::new(),
                notes: Vec::new(),
                help: None,
                explain: None,
            },
            LangError::Backend { backend, detail } => Self {
                kind: "backend",
                code: None,
                phase: None,
                category: None,
                message: format!("{backend} backend error: {detail}"),
                path: None,
                span: None,
                labels: Vec::new(),
                notes: Vec::new(),
                help: None,
                explain: None,
            },
        }
    }
}

/// Clamp a [`Span`] into a safe UTF-8 byte range inside `source`.
fn safe_byte_range(source: &str, span: Span) -> Option<std::ops::Range<usize>> {
    if source.is_empty() {
        return None;
    }
    let len = source.len();
    let mut start = if span.start < len && source.is_char_boundary(span.start) {
        span.start
    } else if span.line > 0 {
        byte_offset_for_line_col(source, span.line, span.col)?
    } else {
        return None;
    };
    let mut end = if span.end >= start && span.end <= len && source.is_char_boundary(span.end) {
        span.end
    } else {
        start
    };
    if end == start {
        if start < len {
            let ch_len = source[start..].chars().next().map_or(0, char::len_utf8);
            end = (start + ch_len).min(len);
        } else if let Some((prev_idx, _)) = source.char_indices().next_back() {
            start = prev_idx;
            end = len;
        }
    }
    (start <= end && end <= len).then_some(start..end)
}

fn byte_offset_for_line_col(source: &str, target_line: u32, target_col: u32) -> Option<usize> {
    if target_line == 0 {
        return None;
    }
    let mut line = 1u32;
    let mut col = 1u32;
    for (idx, ch) in source.char_indices() {
        if line == target_line && col >= target_col.max(1) {
            return Some(idx);
        }
        if ch == '\n' {
            if line == target_line {
                return Some(idx);
            }
            line += 1;
            col = 1;
        } else {
            col += 1;
        }
    }
    (line == target_line).then_some(source.len())
}

/// Check whether `span` is consistent with `source` (exact line/column match at `span.start`).
#[must_use]
pub fn span_matches_source(source: &str, span: Span) -> bool {
    if !span.is_real() || span.start > source.len() || span.end > source.len() {
        return false;
    }
    if !source.is_char_boundary(span.start) || !source.is_char_boundary(span.end) {
        return false;
    }
    if span.line == 0 {
        return true;
    }
    let (line, col) = crate::lang::cst::line_col_at(source, span.start);
    usize::try_from(span.line).ok() == Some(line) && usize::try_from(span.col).ok() == Some(col)
}

fn render_spanned_error(
    renderer: &Renderer,
    id: &str,
    message: &str,
    loc: (u32, u32),
    context: &crate::lang::span::DiagnosticContext,
    doc: Option<&DiagnosticDoc>,
) -> String {
    let (line, col) = loc;
    let mut group = Group::with_title(Level::ERROR.primary_title(message).id(id));
    let mut has_snippet = false;

    if let Some(source) = context.source_text.as_deref()
        && let Some(primary_range) = safe_byte_range(source, context.span)
    {
        let mut snippet = Snippet::source(source).fold(true);
        if let Some(path) = context.source_path.as_deref() {
            snippet = snippet.path(path);
        }
        snippet = snippet.annotation(AnnotationKind::Primary.span(primary_range));
        for lbl in &context.labels {
            if lbl.path.is_none()
                && let Some(range) = safe_byte_range(source, lbl.span)
            {
                snippet =
                    snippet.annotation(AnnotationKind::Context.span(range).label(&lbl.message));
            }
        }
        group = group.element(snippet);
        has_snippet = true;
    }

    let loc_note = if !has_snippet && line > 0 {
        let prefix = context.source_path.as_deref().unwrap_or("<input>");
        Some(format!("at {prefix}:{line}:{col}"))
    } else {
        None
    };
    if let Some(loc_str) = &loc_note {
        group = group.element(Level::NOTE.message(loc_str));
    }
    for note in &context.notes {
        group = group.element(Level::NOTE.message(note));
    }
    if let Some(help) = context.help.as_deref().or_else(|| doc.map(|d| d.how_to_fix)) {
        group = group.element(Level::HELP.message(help));
    }
    let explain_msg = doc.map(|_| format!("run `kayo explain {id}` for more information"));
    if let Some(explain) = &explain_msg {
        group = group.element(Level::HELP.message(explain));
    }

    renderer.render(&[group])
}

/// Render a [`LangError`] using `annotate-snippets` (plain or ANSI-styled).
#[must_use]
pub fn render_lang_error(err: &LangError, styled: bool) -> String {
    let renderer = if styled {
        Renderer::styled()
    } else {
        Renderer::plain()
    };

    match err {
        LangError::Refusal {
            code,
            line,
            col,
            message,
            context,
        } => render_spanned_error(
            &renderer,
            code,
            message,
            (*line, *col),
            context,
            lookup_diagnostic(code),
        ),
        LangError::Parse {
            span_line,
            span_col,
            message,
            context,
        } => render_spanned_error(
            &renderer,
            "parse-error",
            message,
            (*span_line, *span_col),
            context,
            None,
        ),
        LangError::Io { context, detail } => {
            let title = format!("I/O error ({context}): {detail}");
            let group = Group::with_title(Level::ERROR.primary_title(&title));
            renderer.render(&[group])
        }
        LangError::Backend { backend, detail } => {
            let title = format!("{backend} backend error: {detail}");
            let group = Group::with_title(Level::ERROR.primary_title(&title));
            renderer.render(&[group])
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;
    use std::path::{Path, PathBuf};

    use super::{
        DIAGNOSTIC_CATALOG, DiagnosticPhase, lookup_diagnostic, lookup_diagnostic_family,
    };

    fn is_kebab_code(s: &str) -> bool {
        s.contains('-')
            && !s.starts_with('-')
            && !s.ends_with('-')
            && !s.contains("--")
            && s.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
    }

    fn rust_sources(dir: &Path, out: &mut Vec<PathBuf>) {
        let entries = std::fs::read_dir(dir)
            .unwrap_or_else(|e| panic!("failed to read {}: {e}", dir.display()));
        for entry in entries {
            let path = entry.expect("dir entry").path();
            if path.is_dir() {
                rust_sources(&path, out);
            } else if path.extension().is_some_and(|e| e == "rs") {
                out.push(path);
            }
        }
    }

    fn literals_after(text: &str, needle: &str, out: &mut BTreeSet<String>) {
        let mut rest = text;
        while let Some(at) = rest.find(needle) {
            rest = &rest[at + needle.len()..];
            if let Some(body) = rest.trim_start().strip_prefix('"')
                && let Some(end) = body.find('"')
                && is_kebab_code(&body[..end])
            {
                out.insert(body[..end].to_owned());
            }
        }
    }

    fn trailing_code_arguments(text: &str, callee: &str, out: &mut BTreeSet<String>) {
        let mut rest = text;
        while let Some(at) = rest.find(callee) {
            rest = &rest[at + callee.len()..];
            let call = rest.split(';').next().unwrap_or_default();
            if let Some(close) = call.find("\")")
                && let Some(open) = call[..close].rfind('"')
                && is_kebab_code(&call[open + 1..close])
            {
                out.insert(call[open + 1..close].to_owned());
            }
        }
    }

    fn emitted_static_codes() -> BTreeSet<String> {
        let mut files = Vec::new();
        rust_sources(&Path::new(env!("CARGO_MANIFEST_DIR")).join("src/lang"), &mut files);
        let mut codes = BTreeSet::new();
        for path in files {
            if path.ends_with("diagnostics.rs") {
                continue;
            }
            let text = std::fs::read_to_string(&path)
                .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
            for needle in [
                "LangError::refusal(",
                "let code =",
                "Linearity::Linear =>",
                "Linearity::Affine =>",
            ] {
                literals_after(&text, needle, &mut codes);
            }
            for callee in [".unify(", " arity("] {
                trailing_code_arguments(&text, callee, &mut codes);
            }
        }
        codes
    }

    #[test]
    fn catalog_codes_are_unique_well_formed_and_documented() {
        let mut codes = BTreeSet::new();
        let mut families = BTreeSet::new();
        for doc in DIAGNOSTIC_CATALOG {
            assert!(codes.insert(doc.code), "duplicate catalog code `{}`", doc.code);
            assert!(families.insert(doc.family()), "duplicate catalog family `{}`", doc.family());
            assert!(is_kebab_code(doc.family()), "malformed catalog code `{}`", doc.code);
            if doc.code != doc.family() {
                let param = doc.parameter().unwrap_or_else(|| {
                    panic!("`{}` must spell its parameter as `family:<name>`", doc.code)
                });
                assert!(
                    !param.is_empty() && param.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_'),
                    "malformed parameter in `{}`",
                    doc.code
                );
            }
            for (field, text) in [
                ("summary", doc.summary),
                ("explanation", doc.explanation),
                ("how_to_fix", doc.how_to_fix),
            ] {
                assert!(!text.trim().is_empty(), "empty {field} for `{}`", doc.code);
            }
            assert_eq!(lookup_diagnostic_family(doc.code), Some(doc));
            assert_eq!(lookup_diagnostic_family(doc.family()), Some(doc));
        }
    }

    #[test]
    fn every_emitted_static_refusal_code_is_catalogued() {
        let emitted = emitted_static_codes();
        assert!(
            emitted.contains("readonly-tape-mutation") && emitted.contains("type-mismatch"),
            "refusal-code scanner found no codes: {emitted:?}"
        );
        let missing: Vec<&String> = emitted
            .iter()
            .filter(|code| {
                lookup_diagnostic(code).is_none_or(|doc| doc.phase != DiagnosticPhase::Static)
            })
            .collect();
        assert!(
            missing.is_empty(),
            "static refusal code(s) emitted in kayo-lang-core missing from DIAGNOSTIC_CATALOG: {missing:?}"
        );
    }

    #[test]
    fn every_emitted_workspace_refusal_code_is_catalogued() {
        let crates_dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .expect("crates/");
        let mut files = Vec::new();
        for entry in std::fs::read_dir(crates_dir).expect("read crates/") {
            let src = entry.expect("crate entry").path().join("src");
            if src.is_dir() {
                rust_sources(&src, &mut files);
            }
        }
        let mut emitted = BTreeSet::new();
        for path in files {
            let fname = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
            if fname == "diagnostics.rs" || fname == "tests.rs" || fname.ends_with("_tests.rs") {
                continue;
            }
            let full = std::fs::read_to_string(&path)
                .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
            let prod = full.split("\n#[cfg(test)]").next().unwrap_or(full.as_str());
            literals_after(prod, "LangError::refusal(", &mut emitted);
        }
        assert!(
            emitted.contains("tool-eval-refused") && emitted.contains("unknown-machine"),
            "workspace refusal-code scanner missed expected runtime codes: {emitted:?}"
        );
        let missing: Vec<&String> = emitted
            .iter()
            .filter(|code| lookup_diagnostic(code).is_none())
            .collect();
        assert!(
            missing.is_empty(),
            "production refusal code(s) missing from DIAGNOSTIC_CATALOG: {missing:?}"
        );
    }

    #[test]
    fn parameterized_codes_match_only_well_formed_instances() {
        let fuel = lookup_diagnostic("fuel-exhausted:200000").expect("fuel instance");
        assert_eq!(fuel.code, "fuel-exhausted:<N>");
        assert_eq!(fuel.parameter(), Some("N"));
        assert_eq!(
            lookup_diagnostic("call-depth-limit:512").map(|d| d.code),
            Some("call-depth-limit:<N>")
        );
        for rejected in [
            "fuel-exhausted",
            "fuel-exhausted:",
            "fuel-exhausted:<N>",
            "fuel-exhausted:12x",
            "call-depth-limit:-1",
            "readonly-tape-mutation:1",
            "no-such-code",
        ] {
            assert!(lookup_diagnostic(rejected).is_none(), "`{rejected}` must not match");
        }
        assert_eq!(lookup_diagnostic_family("fuel-exhausted"), Some(fuel));
        assert_eq!(lookup_diagnostic_family("fuel-exhausted:<N>"), Some(fuel));
        assert!(lookup_diagnostic_family("no-such-code").is_none());
        assert!(lookup_diagnostic_family("refused:readonly-tape-mutation").is_none());
    }
}
