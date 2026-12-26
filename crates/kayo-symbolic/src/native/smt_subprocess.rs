//! Pure-Rust, zero-FFI SMT-LIB2 subprocess solver driver and encoder.
//!
//! Spawns one fresh, process-group-isolated solver subprocess (such as `z3` or `cvc5`) per
//! uncached validity decision via [`SubprocessSmtFactory`], translates [`Predicate`] and [`Term`]
//! trees into typed SMT-LIB2 declarations and assertions with scoped `push`/`pop` tracking, and
//! guarantees safe process-group teardown on drop without `unsafe` code. Z3 factories may opt
//! into a persistent worker pool ([`SubprocessSmtFactory::with_worker_pool`]) whose processes are
//! `(reset)` and resynchronized between calls and discarded on any failure.

use std::fmt::Write as _;
#[cfg(not(target_arch = "wasm32"))]
use std::io::{BufReader, BufWriter, Read, Write};
use std::ops::ControlFlow;
use std::path::{Path, PathBuf};
#[cfg(not(target_arch = "wasm32"))]
use std::process::{ChildStderr, ChildStdin, ChildStdout};
#[cfg(not(target_arch = "wasm32"))]
use std::sync::Arc;
#[cfg(not(target_arch = "wasm32"))]
use std::sync::atomic::{AtomicU64, Ordering};

use kayo_hooks::{SmallInt, descriptor};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::native::predicate::{Predicate, PredicateKind};
#[cfg(not(target_arch = "wasm32"))]
use crate::native::smt::{SmtSatResult, SmtSolverFactory, SmtSolverSession};
use crate::native::symbol::{SortId, Symbol, SymbolTable};
use crate::native::term::{Term, TermKind};
#[cfg(not(target_arch = "wasm32"))]
use crate::request::SymbolicError;

pub use kayo_process::tools::{ResolvedZ3, resolved_z3};

const MAX_SANITIZED_SYMBOL_LEN: usize = 40;

/// Configured external SMT-LIB2 solver executable and default invocation arguments.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum SmtSolverBinary {
    /// Z3 binary invoked with `-in -smt2`.
    Z3(PathBuf),
    /// CVC5 binary invoked with `--lang smt2 --incremental`.
    Cvc5(PathBuf),
    /// Custom solver binary with explicit command-line arguments.
    Custom {
        /// Path or command name of the solver executable.
        program: PathBuf,
        /// Base command-line arguments passed before [`SubprocessSmtConfig::extra_args`].
        args: Vec<String>,
    },
}

impl SmtSolverBinary {
    /// Returns the executable path for this solver configuration.
    #[must_use]
    pub fn program(&self) -> &Path {
        match self {
            Self::Z3(path) | Self::Cvc5(path) => path.as_path(),
            Self::Custom { program, .. } => program.as_path(),
        }
    }

    /// Returns `true` when this binary targets `Z3`.
    #[must_use]
    pub const fn is_z3(&self) -> bool {
        matches!(self, Self::Z3(_))
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn default_args(&self) -> Vec<String> {
        match self {
            Self::Z3(_) => vec!["-in".to_owned(), "-smt2".to_owned()],
            Self::Cvc5(_) => vec!["--lang".to_owned(), "smt2".to_owned(), "--incremental".to_owned()],
            Self::Custom { args, .. } => args.clone(),
        }
    }
}

/// Configuration for spawning an external SMT-LIB2 solver subprocess.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SubprocessSmtConfig {
    /// Solver binary and invocation flavor.
    pub solver: SmtSolverBinary,
    /// Deterministic solver resource limit (`rlimit`); `0` leaves the limit unset.
    pub rlimit: u32,
    /// Optional per-query wall-clock timeout in milliseconds (`(set-option :timeout <ms>)`).
    pub timeout_ms: Option<u64>,
    /// Additional solver command-line arguments appended after default solver flags.
    pub extra_args: Vec<String>,
    /// Optional SMT-LIB2 logic emitted via `(set-logic <logic>)` on session startup (for example `ALL`).
    pub default_logic: Option<String>,
}

impl SubprocessSmtConfig {
    /// Creates a new configuration for `solver` with no resource limit or extra arguments.
    #[must_use]
    pub fn new(solver: SmtSolverBinary) -> Self {
        Self {
            solver,
            rlimit: 0,
            timeout_ms: None,
            extra_args: Vec::new(),
            default_logic: None,
        }
    }

    /// Creates a `Z3` subprocess configuration using the given binary path.
    #[must_use]
    pub fn z3(path: impl Into<PathBuf>) -> Self {
        Self::new(SmtSolverBinary::Z3(path.into()))
    }

    /// Creates a `CVC5` subprocess configuration using the given binary path.
    #[must_use]
    pub fn cvc5(path: impl Into<PathBuf>) -> Self {
        Self::new(SmtSolverBinary::Cvc5(path.into()))
    }

    /// Creates a custom solver subprocess configuration with explicit arguments.
    #[must_use]
    pub fn custom(program: impl Into<PathBuf>, args: Vec<String>) -> Self {
        Self::new(SmtSolverBinary::Custom {
            program: program.into(),
            args,
        })
    }

    /// Uses the process-wide [`resolved_z3`] binary (`KAYO_Z3_BIN`, then `PATH`, then common Nix
    /// and system installation paths, canonicalized and version-probed once).
    ///
    /// Always returns `None` on `wasm32` targets where OS subprocesses are unavailable.
    #[must_use]
    pub fn discover_z3() -> Option<Self> {
        resolved_z3().map(|z3| Self::z3(z3.path.clone()))
    }

    /// Sets the deterministic `rlimit` value.
    #[must_use]
    pub fn with_rlimit(mut self, rlimit: u32) -> Self {
        self.rlimit = rlimit;
        self
    }

    /// Sets the optional per-query timeout in milliseconds.
    #[must_use]
    pub fn with_timeout_ms(mut self, timeout_ms: Option<u64>) -> Self {
        self.timeout_ms = timeout_ms;
        self
    }

    /// Replaces the extra solver command-line arguments.
    #[must_use]
    pub fn with_extra_args(mut self, extra_args: Vec<String>) -> Self {
        self.extra_args = extra_args;
        self
    }

    /// Appends one extra solver command-line argument.
    #[must_use]
    pub fn with_extra_arg(mut self, arg: impl Into<String>) -> Self {
        self.extra_args.push(arg.into());
        self
    }

    /// Sets the SMT-LIB2 logic emitted on startup via `(set-logic ...)`.
    #[must_use]
    pub fn with_default_logic(mut self, logic: impl Into<String>) -> Self {
        self.default_logic = Some(logic.into());
        self
    }
}

/// Pure-Rust SMT-LIB2 encoding result containing emitted declarations and the translated expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EncodedSmt2 {
    /// Required `(declare-sort ...)`, `(declare-const ...)`, and `(declare-fun ...)` commands.
    pub declarations: Vec<String>,
    /// Encoded SMT-LIB2 expression.
    pub expression: String,
}

impl EncodedSmt2 {
    /// Renders all declarations followed by `(assert <expression>)` as a standalone SMT-LIB2 snippet.
    #[must_use]
    pub fn to_assert_script(&self) -> String {
        let mut out = String::new();
        for decl in &self.declarations {
            out.push_str(decl);
            out.push('\n');
        }
        let _ = writeln!(out, "(assert {})", self.expression);
        out
    }
}

/// Translates `predicate` into SMT-LIB2 declarations and expression without external dependencies.
#[must_use]
pub fn encode_predicate_smt2(predicate: &Predicate) -> EncodedSmt2 {
    let mut encoder = SmtEncoderState::new();
    encoder.encode_predicate(predicate)
}

/// Translates `predicate` into SMT-LIB2 using `table` to pre-resolve builtin KORE sorts.
#[must_use]
pub fn encode_predicate_smt2_with_table(predicate: &Predicate, table: &SymbolTable) -> EncodedSmt2 {
    let mut encoder = SmtEncoderState::with_symbol_table(table);
    encoder.encode_predicate(predicate)
}

/// Translates `term` into SMT-LIB2 declarations and expression without external dependencies.
#[must_use]
pub fn encode_term_smt2(term: &Term) -> EncodedSmt2 {
    let mut encoder = SmtEncoderState::new();
    encoder.encode_term(term)
}

/// Translates `term` into SMT-LIB2 using `table` to pre-resolve builtin KORE sorts.
#[must_use]
pub fn encode_term_smt2_with_table(term: &Term, table: &SymbolTable) -> EncodedSmt2 {
    let mut encoder = SmtEncoderState::with_symbol_table(table);
    encoder.encode_term(term)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum SmtSort {
    Bool,
    Int,
    String,
    Uninterpreted(SortId),
}

impl SmtSort {
    fn write_name(self, out: &mut String) {
        match self {
            Self::Bool => out.push_str("Bool"),
            Self::Int => out.push_str("Int"),
            Self::String => out.push_str("String"),
            Self::Uninterpreted(id) => {
                let _ = write!(out, "Sort_{}", id.raw());
            }
        }
    }

    fn name_string(self) -> String {
        let mut out = String::new();
        self.write_name(&mut out);
        out
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct FunSignature {
    arg_sorts: Vec<SmtSort>,
    result_sort: SmtSort,
}

/// Matching-logic definedness of an encoded term: `⟦t⟧ ≠ ∅` holds always, never, or exactly when
/// the SMT-LIB2 Boolean expression holds.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Def {
    Always,
    Never,
    When(String),
}

impl Def {
    fn and(self, other: Self) -> Self {
        match (self, other) {
            (Self::Never, _) | (_, Self::Never) => Self::Never,
            (Self::Always, d) | (d, Self::Always) => d,
            (Self::When(a), Self::When(b)) if a == b => Self::When(a),
            (Self::When(a), Self::When(b)) => Self::When(format!("(and {a} {b})")),
        }
    }

    fn to_smt(&self) -> String {
        match self {
            Self::Always => "true".to_owned(),
            Self::Never => "false".to_owned(),
            Self::When(d) => d.clone(),
        }
    }
}

/// `\equals(l, r)` for functional-or-bottom patterns: `(def_l ↔ def_r) ∧ (def_l → l = r)`.
fn ml_equals(dl: &Def, dr: &Def, eq: impl FnOnce() -> String) -> String {
    match (dl, dr) {
        (Def::Never, Def::Never) => "true".to_owned(),
        (Def::Never, Def::Always) | (Def::Always, Def::Never) => "false".to_owned(),
        (Def::Never, Def::When(d)) | (Def::When(d), Def::Never) => format!("(not {d})"),
        (Def::Always, Def::Always) => eq(),
        (Def::Always, Def::When(d)) | (Def::When(d), Def::Always) => {
            format!("(and {d} {})", eq())
        }
        (Def::When(a), Def::When(b)) if a == b => format!("(=> {a} {})", eq()),
        (Def::When(a), Def::When(b)) => format!("(and (= {a} {b}) (=> {a} {}))", eq()),
    }
}

fn partial_div_hook(symbol: &Symbol) -> bool {
    symbol
        .hook()
        .and_then(descriptor)
        .is_some_and(|desc| {
            matches!(
                desc.canonical_name,
                "INT.ediv" | "INT.emod" | "INT.tdiv" | "INT.tmod"
            )
        })
}

fn term_children(term: &Term) -> Vec<&Term> {
    match term.kind() {
        TermKind::Application { args, .. } => args.iter().collect(),
        TermKind::BuiltinList { items, .. } => items.iter().collect(),
        TermKind::BuiltinSet { elements, .. } => elements.iter().collect(),
        TermKind::BuiltinMap { entries, .. } => {
            entries.iter().flat_map(|(key, value)| [key, value]).collect()
        }
        TermKind::Injection { child, .. } | TermKind::As { pattern: child, .. } => vec![child],
        TermKind::Variable { .. }
        | TermKind::Bool(_)
        | TermKind::Int(_)
        | TermKind::String(_)
        | TermKind::Bytes(_)
        | TermKind::DomainValue { .. }
        | TermKind::Bottom { .. } => Vec::new(),
    }
}

#[derive(Default, Debug)]
struct ScopeDeclarations {
    inferred_sorts: Vec<SortId>,
    declared_sorts: Vec<SortId>,
    declared_vars: Vec<String>,
    declared_funs: Vec<String>,
    def_terms: Vec<Term>,
}

#[derive(Debug)]
struct SmtEncoderState {
    sort_map: FxHashMap<SortId, SmtSort>,
    declared_sorts: FxHashSet<SortId>,
    declared_vars: FxHashMap<String, SmtSort>,
    declared_funs: FxHashMap<String, FunSignature>,
    scopes: Vec<ScopeDeclarations>,
    bound_vars: FxHashMap<u32, usize>,
    meet_aliases: FxHashMap<u32, usize>,
    def_memo: FxHashMap<Term, Def>,
    opaque_defs: u64,
}

impl SmtEncoderState {
    fn new() -> Self {
        Self {
            sort_map: FxHashMap::default(),
            declared_sorts: FxHashSet::default(),
            declared_vars: FxHashMap::default(),
            declared_funs: FxHashMap::default(),
            scopes: vec![ScopeDeclarations::default()],
            bound_vars: FxHashMap::default(),
            meet_aliases: FxHashMap::default(),
            def_memo: FxHashMap::default(),
            opaque_defs: 0,
        }
    }

    fn with_symbol_table(table: &SymbolTable) -> Self {
        let mut state = Self::new();
        for sort in table.sorts() {
            match table.sort_hook_name(sort.id()) {
                Some("BOOL.Bool") => {
                    state.sort_map.insert(sort.id(), SmtSort::Bool);
                }
                Some("INT.Int") => {
                    state.sort_map.insert(sort.id(), SmtSort::Int);
                }
                Some("STRING.String") => {
                    state.sort_map.insert(sort.id(), SmtSort::String);
                }
                _ => {}
            }
        }
        if let Some(sort) = table.sort_by_name("SortBool") {
            state.sort_map.entry(sort.id()).or_insert(SmtSort::Bool);
        }
        if let Some(sort) = table.sort_by_name("SortInt") {
            state.sort_map.entry(sort.id()).or_insert(SmtSort::Int);
        }
        if let Some(sort) = table.sort_by_name("SortString") {
            state.sort_map.entry(sort.id()).or_insert(SmtSort::String);
        }
        state
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn push_scope(&mut self) {
        self.scopes.push(ScopeDeclarations::default());
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn pop_scope(&mut self) -> Result<(), SymbolicError> {
        if self.scopes.len() <= 1 {
            return Err(SymbolicError::Engine(
                "cannot pop SMT declaration scope below base frame".to_owned(),
            ));
        }
        let Some(frame) = self.scopes.pop() else {
            return Err(SymbolicError::Engine(
                "missing SMT declaration scope frame".to_owned(),
            ));
        };
        for sort_id in frame.inferred_sorts {
            self.sort_map.remove(&sort_id);
        }
        for sort_id in frame.declared_sorts {
            self.declared_sorts.remove(&sort_id);
        }
        for var_name in frame.declared_vars {
            self.declared_vars.remove(&var_name);
        }
        for fun_name in frame.declared_funs {
            self.declared_funs.remove(&fun_name);
        }
        for term in frame.def_terms {
            self.def_memo.remove(&term);
        }
        Ok(())
    }

    fn encode_predicate(&mut self, predicate: &Predicate) -> EncodedSmt2 {
        self.infer_sorts_from_predicate(predicate);
        let mut declarations = Vec::new();
        let expression = self.translate_predicate(predicate, &mut declarations);
        EncodedSmt2 {
            declarations,
            expression,
        }
    }

    fn encode_term(&mut self, term: &Term) -> EncodedSmt2 {
        self.infer_sorts_from_term(term);
        let mut declarations = Vec::new();
        let (expression, _) = self.translate_term(term, &mut declarations);
        EncodedSmt2 {
            declarations,
            expression,
        }
    }

    fn hint_sort(&mut self, sort_id: SortId, sort: SmtSort) {
        if self.sort_map.contains_key(&sort_id) {
            return;
        }
        self.sort_map.insert(sort_id, sort);
        if let Some(scope) = self.scopes.last_mut() {
            scope.inferred_sorts.push(sort_id);
        }
    }

    fn infer_sorts_from_predicate(&mut self, predicate: &Predicate) {
        let _ = predicate.visit_terms(&mut |term| {
            self.infer_sort_from_single_term(term);
            ControlFlow::Continue(())
        });
    }

    fn infer_sorts_from_term(&mut self, term: &Term) {
        let _ = term.visit_terms(&mut |node| {
            self.infer_sort_from_single_term(node);
            ControlFlow::Continue(())
        });
    }

    fn infer_sort_from_single_term(&mut self, term: &Term) {
        match term.kind() {
            TermKind::Bool(_) => self.hint_sort(term.sort(), SmtSort::Bool),
            TermKind::Int(_) => self.hint_sort(term.sort(), SmtSort::Int),
            TermKind::String(_) => self.hint_sort(term.sort(), SmtSort::String),
            TermKind::Application { symbol, .. } => {
                if let Some(hook_id) = symbol.hook()
                    && let Some(desc) = descriptor(hook_id)
                {
                    self.infer_sorts_from_hook(desc.canonical_name, symbol);
                }
            }
            TermKind::Variable { .. }
            | TermKind::Bytes(_)
            | TermKind::DomainValue { .. }
            | TermKind::BuiltinList { .. }
            | TermKind::BuiltinSet { .. }
            | TermKind::BuiltinMap { .. }
            | TermKind::Injection { .. }
            | TermKind::As { .. }
            | TermKind::Bottom { .. } => {}
        }
    }

    fn infer_sorts_from_hook(&mut self, hook_name: &str, symbol: &Symbol) {
        match hook_name {
            "INT.add"
            | "INT.sub"
            | "INT.mul"
            | "INT.ediv"
            | "INT.emod"
            | "INT.abs"
            | "INT.min"
            | "INT.max" => {
                self.hint_sort(symbol.result_sort(), SmtSort::Int);
                for &arg_sort in symbol.arg_sorts() {
                    self.hint_sort(arg_sort, SmtSort::Int);
                }
            }
            "INT.lt" | "INT.le" | "INT.gt" | "INT.ge" | "INT.eq" | "INT.ne" => {
                self.hint_sort(symbol.result_sort(), SmtSort::Bool);
                for &arg_sort in symbol.arg_sorts() {
                    self.hint_sort(arg_sort, SmtSort::Int);
                }
            }
            "BOOL.and"
            | "BOOL.andThen"
            | "BOOL.or"
            | "BOOL.orElse"
            | "BOOL.not"
            | "BOOL.implies"
            | "BOOL.xor"
            | "BOOL.eq"
            | "BOOL.ne" => {
                self.hint_sort(symbol.result_sort(), SmtSort::Bool);
                for &arg_sort in symbol.arg_sorts() {
                    self.hint_sort(arg_sort, SmtSort::Bool);
                }
            }
            "KEQUAL.eq" | "KEQUAL.ne" => {
                self.hint_sort(symbol.result_sort(), SmtSort::Bool);
            }
            "KEQUAL.ite" => {
                if let Some(&cond_sort) = symbol.arg_sorts().first() {
                    self.hint_sort(cond_sort, SmtSort::Bool);
                }
            }
            _ => {}
        }
    }

    fn resolve_sort(&mut self, sort_id: SortId, decls: &mut Vec<String>) -> SmtSort {
        let smt_sort = if let Some(&existing) = self.sort_map.get(&sort_id) {
            existing
        } else {
            let uninterpreted = SmtSort::Uninterpreted(sort_id);
            self.sort_map.insert(sort_id, uninterpreted);
            if let Some(scope) = self.scopes.last_mut() {
                scope.inferred_sorts.push(sort_id);
            }
            uninterpreted
        };

        if let SmtSort::Uninterpreted(uninterp_id) = smt_sort
            && self.declared_sorts.insert(uninterp_id)
        {
            if let Some(scope) = self.scopes.last_mut() {
                scope.declared_sorts.push(uninterp_id);
            }
            decls.push(format!("(declare-sort Sort_{} 0)", uninterp_id.raw()));
        }
        smt_sort
    }

    fn declare_const(&mut self, base_name: &str, sort: SmtSort, decls: &mut Vec<String>) -> String {
        if let Some(&existing_sort) = self.declared_vars.get(base_name) {
            if existing_sort == sort {
                return base_name.to_owned();
            }
            let disambiguated = format!("{base_name}_{}", sort.name_string());
            return self.declare_const_exact(disambiguated, sort, decls);
        }
        self.declare_const_exact(base_name.to_owned(), sort, decls)
    }

    fn declare_const_exact(
        &mut self,
        name: String,
        sort: SmtSort,
        decls: &mut Vec<String>,
    ) -> String {
        if let Some(&existing) = self.declared_vars.get(&name)
            && existing == sort
        {
            return name;
        }
        let mut cmd = String::from("(declare-const ");
        cmd.push_str(&name);
        cmd.push(' ');
        sort.write_name(&mut cmd);
        cmd.push(')');
        decls.push(cmd);

        self.declared_vars.insert(name.clone(), sort);
        if let Some(scope) = self.scopes.last_mut() {
            scope.declared_vars.push(name.clone());
        }
        name
    }

    fn declare_fun(
        &mut self,
        base_name: &str,
        arg_sorts: &[SmtSort],
        result_sort: SmtSort,
        decls: &mut Vec<String>,
    ) -> String {
        let target_sig = FunSignature {
            arg_sorts: arg_sorts.to_vec(),
            result_sort,
        };
        let actual_name = match self.declared_funs.get(base_name) {
            Some(existing) if *existing == target_sig => return base_name.to_owned(),
            Some(_) => format_disambiguated_fun_name(base_name, arg_sorts, result_sort),
            None => base_name.to_owned(),
        };

        if let Some(existing) = self.declared_funs.get(&actual_name)
            && *existing == target_sig
        {
            return actual_name;
        }

        let mut cmd = String::from("(declare-fun ");
        cmd.push_str(&actual_name);
        cmd.push_str(" (");
        for (idx, &arg_sort) in arg_sorts.iter().enumerate() {
            if idx > 0 {
                cmd.push(' ');
            }
            arg_sort.write_name(&mut cmd);
        }
        cmd.push_str(") ");
        result_sort.write_name(&mut cmd);
        cmd.push(')');
        decls.push(cmd);

        self.declared_funs.insert(actual_name.clone(), target_sig);
        if let Some(scope) = self.scopes.last_mut() {
            scope.declared_funs.push(actual_name.clone());
        }
        actual_name
    }

    fn bind_var(&mut self, var_id: u32) {
        let count = self.bound_vars.entry(var_id).or_insert(0);
        *count = count.saturating_add(1);
    }

    fn unbind_var(&mut self, var_id: u32) {
        if let Some(count) = self.bound_vars.get_mut(&var_id) {
            if *count <= 1 {
                self.bound_vars.remove(&var_id);
            } else {
                *count -= 1;
            }
        }
    }

    fn is_bound(&self, var_id: u32) -> bool {
        self.bound_vars.contains_key(&var_id)
    }

    fn bind_meet_alias(&mut self, var_id: u32) {
        let count = self.meet_aliases.entry(var_id).or_insert(0);
        *count = count.saturating_add(1);
    }

    fn unbind_meet_alias(&mut self, var_id: u32) {
        if let Some(count) = self.meet_aliases.get_mut(&var_id) {
            if *count <= 1 {
                self.meet_aliases.remove(&var_id);
            } else {
                *count -= 1;
            }
        }
    }

    fn translate_predicate(&mut self, predicate: &Predicate, decls: &mut Vec<String>) -> String {
        let mut stack = vec![PredFrame::Enter(predicate)];
        let mut results: Vec<String> = Vec::new();

        while let Some(frame) = stack.pop() {
            match frame {
                PredFrame::Enter(node) => {
                    self.step_predicate_enter(node, &mut stack, &mut results, decls);
                }
                PredFrame::ExitNot => {
                    let inner = results.pop().unwrap_or_else(|| "true".to_owned());
                    results.push(format!("(not {inner})"));
                }
                PredFrame::ExitNary { op, count } => {
                    let start = results.len().saturating_sub(count);
                    let mut expr = String::from("(");
                    expr.push_str(op);
                    for item in &results[start..] {
                        expr.push(' ');
                        expr.push_str(item);
                    }
                    expr.push(')');
                    results.truncate(start);
                    results.push(expr);
                }
                PredFrame::ExitImplies => {
                    let cons = results.pop().unwrap_or_else(|| "true".to_owned());
                    let ante = results.pop().unwrap_or_else(|| "true".to_owned());
                    results.push(format!("(=> {ante} {cons})"));
                }
                PredFrame::ExitExists { var_id, var_sort } => {
                    self.unbind_var(var_id);
                    let body = results.pop().unwrap_or_else(|| "true".to_owned());
                    let mut expr = String::from("(exists ((v_");
                    let _ = write!(expr, "{var_id} ");
                    var_sort.write_name(&mut expr);
                    let _ = write!(expr, ")) {body})");
                    results.push(expr);
                }
            }
        }

        results.pop().unwrap_or_else(|| "true".to_owned())
    }

    #[expect(
        clippy::too_many_lines,
        reason = "iterative predicate encoder handles each PredicateKind variant in one dispatch"
    )]
    fn step_predicate_enter<'a>(
        &mut self,
        node: &'a Predicate,
        stack: &mut Vec<PredFrame<'a>>,
        results: &mut Vec<String>,
        decls: &mut Vec<String>,
    ) {
        match node.kind() {
            PredicateKind::True => results.push("true".to_owned()),
            PredicateKind::False => results.push("false".to_owned()),
            PredicateKind::Equals(left, right) => {
                let expr = self.encode_equals_predicate(left, right, decls);
                results.push(expr);
            }
            PredicateKind::Ceil(term) => {
                let expr = self.encode_ceil_predicate(term, decls);
                results.push(expr);
            }
            PredicateKind::In(element, container) => {
                let expr = self.encode_in_predicate(element, container, decls);
                results.push(expr);
            }
            PredicateKind::Not(inner) => {
                stack.push(PredFrame::ExitNot);
                stack.push(PredFrame::Enter(inner));
            }
            PredicateKind::NotTerm(term) => {
                let (term_expr, term_sort) = self.translate_term(term, decls);
                let base_name = format!("__kayo_not_term_{}", term_sort.name_string());
                let fun_name = self.declare_fun(&base_name, &[term_sort], SmtSort::Bool, decls);
                results.push(format!("({fun_name} {term_expr})"));
            }
            PredicateKind::NotExistsTerm(payload) => {
                let mut binders = Vec::with_capacity(payload.vars.len());
                for &(var_id, sort_id) in &payload.vars {
                    let var_sort = self.resolve_sort(sort_id, decls);
                    self.bind_var(var_id);
                    binders.push((var_id, var_sort));
                }
                let (term_expr, term_sort) = self.translate_term(&payload.term, decls);
                for &(var_id, _) in payload.vars.iter().rev() {
                    self.unbind_var(var_id);
                }
                let base_name = format!("__kayo_not_exists_term_{}", term_sort.name_string());
                let fun_name = self.declare_fun(&base_name, &[term_sort], SmtSort::Bool, decls);
                let call = format!("({fun_name} {term_expr})");
                if binders.is_empty() {
                    results.push(call);
                } else {
                    let mut binder_list = String::new();
                    for (idx, (vid, vsort)) in binders.iter().enumerate() {
                        if idx > 0 {
                            binder_list.push(' ');
                        }
                        let _ = write!(binder_list, "(v_{vid} {})", vsort.name_string());
                    }
                    results.push(format!("(forall ({binder_list}) {call})"));
                }
            }
            PredicateKind::Meet(payload) => {
                // `lhs_vars` bind only inside `lhs`; `subject` is outside the binder. The binders
                // are rendered in the reserved `mv_` namespace so a free (or outer-bound) `v_i`
                // in `subject` is never captured once both sides sit under one `exists`.
                let (subj_expr, subj_sort) = self.translate_term(&payload.subject, decls);
                let mut binders = Vec::with_capacity(payload.lhs_vars.len());
                for &(var_id, sort_id) in &payload.lhs_vars {
                    let var_sort = self.resolve_sort(sort_id, decls);
                    self.bind_var(var_id);
                    self.bind_meet_alias(var_id);
                    binders.push((var_id, var_sort));
                }
                let (lhs_expr, lhs_sort) = self.translate_term(&payload.lhs, decls);
                for &(var_id, _) in payload.lhs_vars.iter().rev() {
                    self.unbind_meet_alias(var_id);
                    self.unbind_var(var_id);
                }
                let base_name = format!(
                    "__kayo_meet_{}_{}",
                    lhs_sort.name_string(),
                    subj_sort.name_string()
                );
                let fun_name = self.declare_fun(
                    &base_name,
                    &[lhs_sort, subj_sort],
                    SmtSort::Bool,
                    decls,
                );
                let call = format!("({fun_name} {lhs_expr} {subj_expr})");
                if binders.is_empty() {
                    results.push(call);
                } else {
                    let mut binder_list = String::new();
                    for (idx, (vid, vsort)) in binders.iter().enumerate() {
                        if idx > 0 {
                            binder_list.push(' ');
                        }
                        let _ = write!(binder_list, "(mv_{vid} {})", vsort.name_string());
                    }
                    results.push(format!("(exists ({binder_list}) {call})"));
                }
            }
            PredicateKind::And(items) => {
                push_nary_predicate("and", "true", items, stack, results);
            }
            PredicateKind::Or(items) => {
                push_nary_predicate("or", "false", items, stack, results);
            }
            PredicateKind::Implies(ante, cons) => {
                stack.push(PredFrame::ExitImplies);
                stack.push(PredFrame::Enter(cons));
                stack.push(PredFrame::Enter(ante));
            }
            PredicateKind::Exists { var_id, sort, body } => {
                let var_sort = self.resolve_sort(*sort, decls);
                self.bind_var(*var_id);
                stack.push(PredFrame::ExitExists {
                    var_id: *var_id,
                    var_sort,
                });
                stack.push(PredFrame::Enter(body));
            }
        }
    }

    fn encode_equals_predicate(
        &mut self,
        left: &Term,
        right: &Term,
        decls: &mut Vec<String>,
    ) -> String {
        let dl = self.definedness(left, decls);
        let dr = self.definedness(right, decls);
        ml_equals(&dl, &dr, || {
            let (left_expr, left_sort) = self.translate_term(left, decls);
            let (right_expr, right_sort) = self.translate_term(right, decls);
            if left_sort == right_sort {
                return format!("(= {left_expr} {right_expr})");
            }
            let base_name = format!(
                "__kayo_eq_{}_{}",
                left_sort.name_string(),
                right_sort.name_string()
            );
            let fun_name =
                self.declare_fun(&base_name, &[left_sort, right_sort], SmtSort::Bool, decls);
            format!("({fun_name} {left_expr} {right_expr})")
        })
    }

    fn encode_ceil_predicate(&mut self, term: &Term, decls: &mut Vec<String>) -> String {
        self.definedness(term, decls).to_smt()
    }

    fn encode_in_predicate(
        &mut self,
        element: &Term,
        container: &Term,
        decls: &mut Vec<String>,
    ) -> String {
        let defined = self
            .definedness(element, decls)
            .and(self.definedness(container, decls));
        if defined == Def::Never {
            return "false".to_owned();
        }
        let (elem_expr, elem_sort) = self.translate_term(element, decls);
        let (cont_expr, cont_sort) = self.translate_term(container, decls);
        let base_name = format!(
            "__kayo_in_{}_{}",
            elem_sort.name_string(),
            cont_sort.name_string()
        );
        let fun_name = self.declare_fun(&base_name, &[elem_sort, cont_sort], SmtSort::Bool, decls);
        let membership = format!("({fun_name} {elem_expr} {cont_expr})");
        match defined {
            Def::When(d) => format!("(and {d} {membership})"),
            Def::Always | Def::Never => membership,
        }
    }

    /// Computes `def_root` bottom-up, naming each distinct partial subterm's definedness once.
    ///
    /// Under a quantifier binder the definedness is kept inline and unmemoized, because a
    /// top-level `define-fun` cannot mention bound variables.
    fn definedness(&mut self, root: &Term, decls: &mut Vec<String>) -> Def {
        if root.is_ceil_free() {
            return Def::Always;
        }
        let persistent = self.bound_vars.is_empty();
        let mut local: FxHashMap<Term, Def> = FxHashMap::default();
        let mut stack: Vec<(&Term, bool)> = vec![(root, false)];
        while let Some((node, expanded)) = stack.pop() {
            if node.is_ceil_free()
                || local.contains_key(node)
                || (persistent && self.def_memo.contains_key(node))
            {
                continue;
            }
            if !expanded {
                stack.push((node, true));
                stack.extend(term_children(node).into_iter().map(|child| (child, false)));
                continue;
            }
            let def = self.local_def(node, &local, decls);
            if persistent {
                let named = self.name_def(def, decls);
                self.def_memo.insert(node.clone(), named);
                if let Some(scope) = self.scopes.last_mut() {
                    scope.def_terms.push(node.clone());
                }
            } else {
                local.insert(node.clone(), def);
            }
        }
        self.child_def(root, &local, decls)
    }

    fn child_def(
        &mut self,
        child: &Term,
        local: &FxHashMap<Term, Def>,
        decls: &mut Vec<String>,
    ) -> Def {
        if child.is_ceil_free() {
            return Def::Always;
        }
        let memo = if self.bound_vars.is_empty() {
            self.def_memo.get(child)
        } else {
            None
        };
        if let Some(def) = local.get(child).or(memo) {
            return def.clone();
        }
        self.opaque_defs = self.opaque_defs.saturating_add(1);
        let name = format!("__kayo_def_opaque_{}", self.opaque_defs);
        Def::When(self.declare_const(&name, SmtSort::Bool, decls))
    }

    fn local_def(
        &mut self,
        node: &Term,
        local: &FxHashMap<Term, Def>,
        decls: &mut Vec<String>,
    ) -> Def {
        match node.kind() {
            TermKind::Bottom { .. } => Def::Never,
            TermKind::Variable {
                id,
                sort,
                is_set: true,
            } => {
                let name = format!("__kayo_def_setvar_{id}_{}", sort.raw());
                Def::When(self.declare_const(&name, SmtSort::Bool, decls))
            }
            TermKind::DomainValue { sort, value } => {
                let digest = short_blake3_hex(b"kayo-smt-def-dv", value.as_bytes());
                let name = format!("__kayo_def_dv_{}_{digest}", sort.raw());
                Def::When(self.declare_const(&name, SmtSort::Bool, decls))
            }
            TermKind::Variable { is_set: false, .. }
            | TermKind::Bool(_)
            | TermKind::Int(_)
            | TermKind::String(_)
            | TermKind::Bytes(_) => Def::Always,
            TermKind::Injection { child, .. } | TermKind::As { pattern: child, .. } => {
                self.child_def(child, local, decls)
            }
            TermKind::Application { symbol, args } => {
                let mut def = Def::Always;
                for arg in args {
                    def = def.and(self.child_def(arg, local, decls));
                }
                if def == Def::Never {
                    return def;
                }
                def.and(self.symbol_local_def(symbol, args, decls))
            }
            TermKind::BuiltinList { items, .. } => {
                let mut def = Def::Always;
                for item in items {
                    def = def.and(self.child_def(item, local, decls));
                }
                def
            }
            TermKind::BuiltinSet { sort, elements } => {
                let mut def = Def::Always;
                for elem in elements {
                    def = def.and(self.child_def(elem, local, decls));
                }
                if def == Def::Never || elements.is_validated_distinct() || elements.len() <= 1 {
                    return def;
                }
                let keys: Vec<&Term> = elements.iter().collect();
                def.and(self.distinct_keys_def(node, *sort, &keys, decls))
            }
            TermKind::BuiltinMap { sort, entries } => {
                let mut def = Def::Always;
                for (key, value) in entries {
                    def = def
                        .and(self.child_def(key, local, decls))
                        .and(self.child_def(value, local, decls));
                }
                if def == Def::Never || entries.is_validated_distinct() || entries.len() <= 1 {
                    return def;
                }
                let keys: Vec<&Term> = entries.iter().map(|(key, _)| key).collect();
                def.and(self.distinct_keys_def(node, *sort, &keys, decls))
            }
        }
    }

    fn symbol_local_def(&mut self, symbol: &Symbol, args: &[Term], decls: &mut Vec<String>) -> Def {
        if partial_div_hook(symbol)
            && let [_, divisor] = args
        {
            let (div_expr, div_sort) = self.translate_term(divisor, decls);
            if div_sort == SmtSort::Int {
                return Def::When(format!("(not (= {div_expr} 0))"));
            }
        }
        if symbol.is_locally_ceil_free() {
            return Def::Always;
        }
        let mut encoded_args = Vec::with_capacity(args.len());
        for arg in args {
            encoded_args.push(self.translate_term(arg, decls));
        }
        let arg_sorts: Vec<SmtSort> = encoded_args.iter().map(|(_, sort)| *sort).collect();
        let base_name = format!("__kayo_defsym_{}", symbol.id().raw());
        let fun_name = self.declare_fun(&base_name, &arg_sorts, SmtSort::Bool, decls);
        Def::When(format_fun_call(&fun_name, &encoded_args))
    }

    fn distinct_keys_def(
        &mut self,
        collection: &Term,
        sort: SortId,
        keys: &[&Term],
        decls: &mut Vec<String>,
    ) -> Def {
        let mut encoded = Vec::with_capacity(keys.len());
        for key in keys {
            encoded.push(self.translate_term(key, decls));
        }
        let shared_sort = encoded.first().map(|(_, sort)| *sort);
        if encoded.iter().all(|(_, key_sort)| Some(*key_sort) == shared_sort) {
            let mut out = String::from("(distinct");
            for (expr, _) in &encoded {
                out.push(' ');
                out.push_str(expr);
            }
            out.push(')');
            return Def::When(out);
        }
        let (coll_expr, coll_sort) = self.translate_term(collection, decls);
        let base_name = format!("__kayo_defsym_coll_{}", sort.raw());
        let fun_name = self.declare_fun(&base_name, &[coll_sort], SmtSort::Bool, decls);
        Def::When(format!("({fun_name} {coll_expr})"))
    }

    /// Replaces a compound `When(s)` with a scoped `(define-fun __kayo_def_<digest> () Bool s)`.
    fn name_def(&mut self, def: Def, decls: &mut Vec<String>) -> Def {
        let Def::When(body) = def else {
            return def;
        };
        if !body.starts_with('(') {
            return Def::When(body);
        }
        let name = format!(
            "__kayo_def_{}",
            short_blake3_hex(b"kayo-smt-def", body.as_bytes())
        );
        if !self.declared_funs.contains_key(&name) {
            decls.push(format!("(define-fun {name} () Bool {body})"));
            self.declared_funs.insert(
                name.clone(),
                FunSignature {
                    arg_sorts: Vec::new(),
                    result_sort: SmtSort::Bool,
                },
            );
            if let Some(scope) = self.scopes.last_mut() {
                scope.declared_funs.push(name.clone());
            }
        }
        Def::When(name)
    }

    fn translate_term(&mut self, term: &Term, decls: &mut Vec<String>) -> (String, SmtSort) {
        let mut stack = vec![TermFrame::Enter(term)];
        let mut results: Vec<(String, SmtSort)> = Vec::new();

        while let Some(frame) = stack.pop() {
            match frame {
                TermFrame::Enter(node) => {
                    self.step_term_enter(node, &mut stack, &mut results, decls);
                }
                TermFrame::ExitApp {
                    symbol,
                    arg_count,
                    result_sort,
                } => {
                    let start = results.len().saturating_sub(arg_count);
                    let expr =
                        self.encode_application(symbol, &results[start..], result_sort, decls);
                    results.truncate(start);
                    results.push((expr, result_sort));
                }
                TermFrame::ExitInjection { from, to, to_smt } => {
                    let (child_expr, child_sort) = results
                        .pop()
                        .unwrap_or_else(|| ("__kayo_missing".to_owned(), to_smt));
                    let base_name = format!("__kayo_inj_{}_{}", from.raw(), to.raw());
                    let fun_name = self.declare_fun(&base_name, &[child_sort], to_smt, decls);
                    results.push((format!("({fun_name} {child_expr})"), to_smt));
                }
                TermFrame::ExitCollection {
                    prefix,
                    sort_id,
                    coll_smt,
                    arg_count,
                } => {
                    let start = results.len().saturating_sub(arg_count);
                    let expr = self.encode_collection(
                        prefix,
                        sort_id,
                        coll_smt,
                        &results[start..],
                        decls,
                    );
                    results.truncate(start);
                    results.push((expr, coll_smt));
                }
            }
        }

        results
            .pop()
            .unwrap_or_else(|| ("true".to_owned(), SmtSort::Bool))
    }

    fn step_term_enter<'a>(
        &mut self,
        node: &'a Term,
        stack: &mut Vec<TermFrame<'a>>,
        results: &mut Vec<(String, SmtSort)>,
        decls: &mut Vec<String>,
    ) {
        match node.kind() {
            TermKind::Variable { id, sort, is_set } => {
                results.push(self.encode_variable(*id, *sort, *is_set, decls));
            }
            TermKind::Bool(value) => {
                results.push(self.encode_bool_literal(node.sort(), *value, decls));
            }
            TermKind::Int(value) => {
                results.push(self.encode_int_literal(node.sort(), value, decls));
            }
            TermKind::String(value) => {
                results.push(self.encode_string_literal(node.sort(), value, decls));
            }
            TermKind::Bytes(bytes) => {
                results.push(self.encode_bytes_literal(node.sort(), bytes, decls));
            }
            TermKind::DomainValue { sort, value } => {
                results.push(self.encode_domain_value(*sort, value, decls));
            }
            TermKind::Bottom { sort } => {
                let smt_sort = self.resolve_sort(*sort, decls);
                let base_name = format!("__kayo_bottom_{}", sort.raw());
                let name = self.declare_fun(&base_name, &[], smt_sort, decls);
                results.push((name, smt_sort));
            }
            TermKind::Application { symbol, args } => {
                let result_sort = self.resolve_sort(symbol.result_sort(), decls);
                stack.push(TermFrame::ExitApp {
                    symbol,
                    arg_count: args.len(),
                    result_sort,
                });
                for arg in args.iter().rev() {
                    stack.push(TermFrame::Enter(arg));
                }
            }
            TermKind::Injection { from, to, child } => {
                let to_smt = self.resolve_sort(*to, decls);
                stack.push(TermFrame::ExitInjection {
                    from: *from,
                    to: *to,
                    to_smt,
                });
                stack.push(TermFrame::Enter(child));
            }
            TermKind::As { pattern, .. } => {
                stack.push(TermFrame::Enter(pattern));
            }
            TermKind::BuiltinList { sort, items } => {
                let coll_smt = self.resolve_sort(*sort, decls);
                push_collection_items("list", *sort, coll_smt, items.len(), items.iter(), stack);
            }
            TermKind::BuiltinSet { sort, elements } => {
                let coll_smt = self.resolve_sort(*sort, decls);
                push_collection_items(
                    "set",
                    *sort,
                    coll_smt,
                    elements.len(),
                    elements.iter(),
                    stack,
                );
            }
            TermKind::BuiltinMap { sort, entries } => {
                let coll_smt = self.resolve_sort(*sort, decls);
                stack.push(TermFrame::ExitCollection {
                    prefix: "map",
                    sort_id: *sort,
                    coll_smt,
                    arg_count: entries.len().saturating_mul(2),
                });
                let start = stack.len();
                for (key, value) in entries {
                    stack.push(TermFrame::Enter(key));
                    stack.push(TermFrame::Enter(value));
                }
                stack[start..].reverse();
            }
        }
    }

    fn encode_variable(
        &mut self,
        id: u32,
        sort: SortId,
        is_set: bool,
        decls: &mut Vec<String>,
    ) -> (String, SmtSort) {
        let smt_sort = self.resolve_sort(sort, decls);
        if !is_set && self.meet_aliases.contains_key(&id) {
            return (format!("mv_{id}"), smt_sort);
        }
        if !is_set && self.is_bound(id) {
            return (format!("v_{id}"), smt_sort);
        }
        let base_name = if is_set {
            format!("sv_{id}")
        } else {
            format!("v_{id}")
        };
        let declared = self.declare_const(&base_name, smt_sort, decls);
        (declared, smt_sort)
    }

    fn encode_bool_literal(
        &mut self,
        sort: SortId,
        value: bool,
        decls: &mut Vec<String>,
    ) -> (String, SmtSort) {
        let smt_sort = self.resolve_sort(sort, decls);
        let lit = if value { "true" } else { "false" };
        if smt_sort == SmtSort::Bool {
            return (lit.to_owned(), SmtSort::Bool);
        }
        let coerce = format!("__kayo_bool_{}", smt_sort.name_string());
        let fun = self.declare_fun(&coerce, &[SmtSort::Bool], smt_sort, decls);
        (format!("({fun} {lit})"), smt_sort)
    }

    fn encode_int_literal(
        &mut self,
        sort: SortId,
        value: &SmallInt,
        decls: &mut Vec<String>,
    ) -> (String, SmtSort) {
        let smt_sort = self.resolve_sort(sort, decls);
        let lit = format_small_int_smt2(value);
        if smt_sort == SmtSort::Int {
            return (lit, SmtSort::Int);
        }
        let coerce = format!("__kayo_int_{}", smt_sort.name_string());
        let fun = self.declare_fun(&coerce, &[SmtSort::Int], smt_sort, decls);
        (format!("({fun} {lit})"), smt_sort)
    }

    fn encode_string_literal(
        &mut self,
        sort: SortId,
        value: &str,
        decls: &mut Vec<String>,
    ) -> (String, SmtSort) {
        let smt_sort = self.resolve_sort(sort, decls);
        if has_wide_codepoint(value) {
            return (self.encode_string_value(smt_sort, value, decls), smt_sort);
        }
        let lit = format_string_smt2(value);
        if smt_sort == SmtSort::String {
            return (lit, SmtSort::String);
        }
        let coerce = format!("__kayo_str_{}", smt_sort.name_string());
        let fun = self.declare_fun(&coerce, &[SmtSort::String], smt_sort, decls);
        (format!("({fun} {lit})"), smt_sort)
    }

    /// Single string-value path shared by string literals and `String`-sorted domain values.
    ///
    /// SMT-LIB2 string escapes only reach `\u{2FFFF}`, so a value containing a wider code point
    /// becomes an unconstrained constant named by its content digest, identical on both paths.
    fn encode_string_value(
        &mut self,
        smt_sort: SmtSort,
        value: &str,
        decls: &mut Vec<String>,
    ) -> String {
        if has_wide_codepoint(value) {
            let digest = short_blake3_hex(b"kayo-smt-wide-str", value.as_bytes());
            return self.declare_const(&format!("__kayo_wide_str_{digest}"), smt_sort, decls);
        }
        format_string_smt2(value)
    }

    fn encode_bytes_literal(
        &mut self,
        sort: SortId,
        bytes: &[u8],
        decls: &mut Vec<String>,
    ) -> (String, SmtSort) {
        let smt_sort = self.resolve_sort(sort, decls);
        let digest = short_blake3_hex(b"kayo-smt-bytes", bytes);
        let base_name = format!("__kayo_bytes_{digest}");
        let name = self.declare_const(&base_name, smt_sort, decls);
        (name, smt_sort)
    }

    fn encode_domain_value(
        &mut self,
        sort: SortId,
        value: &str,
        decls: &mut Vec<String>,
    ) -> (String, SmtSort) {
        let smt_sort = self.resolve_sort(sort, decls);
        match smt_sort {
            SmtSort::Int => {
                if let Ok(parsed) = SmallInt::parse_radix(value, 10) {
                    return (format_small_int_smt2(&parsed), SmtSort::Int);
                }
            }
            SmtSort::Bool => {
                if value == "true" || value == "false" {
                    return (value.to_owned(), SmtSort::Bool);
                }
            }
            SmtSort::String => {
                return (
                    self.encode_string_value(SmtSort::String, value, decls),
                    SmtSort::String,
                );
            }
            SmtSort::Uninterpreted(_) => {}
        }
        let digest = short_blake3_hex(b"kayo-smt-dv", value.as_bytes());
        let base_name = format!("__kayo_dv_{}_{digest}", sort.raw());
        let name = self.declare_const(&base_name, smt_sort, decls);
        (name, smt_sort)
    }

    fn encode_application(
        &mut self,
        symbol: &Symbol,
        args: &[(String, SmtSort)],
        result_sort: SmtSort,
        decls: &mut Vec<String>,
    ) -> String {
        if let Some(hook_id) = symbol.hook()
            && let Some(desc) = descriptor(hook_id)
        {
            match (desc.canonical_name, args) {
                ("INT.ediv", [(a, SmtSort::Int), (b, SmtSort::Int)])
                    if result_sort == SmtSort::Int =>
                {
                    let undef = self.declare_fun(
                        "__kayo_partial_ediv",
                        &[SmtSort::Int, SmtSort::Int],
                        SmtSort::Int,
                        decls,
                    );
                    return format!("(ite (= {b} 0) ({undef} {a} {b}) (div {a} {b}))");
                }
                ("INT.emod", [(a, SmtSort::Int), (b, SmtSort::Int)])
                    if result_sort == SmtSort::Int =>
                {
                    let undef = self.declare_fun(
                        "__kayo_partial_emod",
                        &[SmtSort::Int, SmtSort::Int],
                        SmtSort::Int,
                        decls,
                    );
                    return format!("(ite (= {b} 0) ({undef} {a} {b}) (mod {a} {b}))");
                }
                ("INT.tdiv" | "INT.tmod", [(a, SmtSort::Int), (b, SmtSort::Int)])
                    if result_sort == SmtSort::Int =>
                {
                    let is_div = desc.canonical_name == "INT.tdiv";
                    let undef = self.declare_fun(
                        if is_div {
                            "__kayo_partial_tdiv"
                        } else {
                            "__kayo_partial_tmod"
                        },
                        &[SmtSort::Int, SmtSort::Int],
                        SmtSort::Int,
                        decls,
                    );
                    let quotient = format!(
                        "(ite (>= {a} 0) (ite (> {b} 0) (div {a} {b}) (- (div {a} (- {b})))) \
                         (ite (> {b} 0) (- (div (- {a}) {b})) (div (- {a}) (- {b}))))"
                    );
                    let defined = if is_div {
                        quotient
                    } else {
                        format!("(- {a} (* {b} {quotient}))")
                    };
                    return format!("(ite (= {b} 0) ({undef} {a} {b}) {defined})");
                }
                _ => {}
            }
            if let Some(builtin) = try_encode_builtin_hook(desc.canonical_name, args, result_sort) {
                return builtin;
            }
        }

        let base_name = format_symbol_fun_name(symbol);
        let arg_sorts: Vec<SmtSort> = args.iter().map(|(_, sort)| *sort).collect();
        let fun_name = self.declare_fun(&base_name, &arg_sorts, result_sort, decls);
        format_fun_call(&fun_name, args)
    }

    fn encode_collection(
        &mut self,
        prefix: &str,
        sort_id: SortId,
        coll_smt: SmtSort,
        args: &[(String, SmtSort)],
        decls: &mut Vec<String>,
    ) -> String {
        let base_name = format!("__kayo_{prefix}_{}_{}", sort_id.raw(), args.len());
        let arg_sorts: Vec<SmtSort> = args.iter().map(|(_, sort)| *sort).collect();
        let fun_name = self.declare_fun(&base_name, &arg_sorts, coll_smt, decls);
        format_fun_call(&fun_name, args)
    }
}

enum PredFrame<'a> {
    Enter(&'a Predicate),
    ExitNot,
    ExitNary { op: &'static str, count: usize },
    ExitImplies,
    ExitExists { var_id: u32, var_sort: SmtSort },
}

enum TermFrame<'a> {
    Enter(&'a Term),
    ExitApp {
        symbol: &'a Symbol,
        arg_count: usize,
        result_sort: SmtSort,
    },
    ExitInjection {
        from: SortId,
        to: SortId,
        to_smt: SmtSort,
    },
    ExitCollection {
        prefix: &'static str,
        sort_id: SortId,
        coll_smt: SmtSort,
        arg_count: usize,
    },
}

fn push_nary_predicate<'a>(
    op: &'static str,
    identity: &str,
    items: &'a [Predicate],
    stack: &mut Vec<PredFrame<'a>>,
    results: &mut Vec<String>,
) {
    if items.is_empty() {
        results.push(identity.to_owned());
    } else if items.len() == 1 {
        stack.push(PredFrame::Enter(&items[0]));
    } else {
        stack.push(PredFrame::ExitNary {
            op,
            count: items.len(),
        });
        for item in items.iter().rev() {
            stack.push(PredFrame::Enter(item));
        }
    }
}

fn push_collection_items<'a>(
    prefix: &'static str,
    sort_id: SortId,
    coll_smt: SmtSort,
    len: usize,
    items: impl IntoIterator<Item = &'a Term>,
    stack: &mut Vec<TermFrame<'a>>,
) {
    stack.push(TermFrame::ExitCollection {
        prefix,
        sort_id,
        coll_smt,
        arg_count: len,
    });
    let start = stack.len();
    for item in items {
        stack.push(TermFrame::Enter(item));
    }
    stack[start..].reverse();
}

fn try_encode_builtin_hook(
    hook_name: &str,
    args: &[(String, SmtSort)],
    result_sort: SmtSort,
) -> Option<String> {
    match (hook_name, args) {
        ("INT.add", [(a, SmtSort::Int), (b, SmtSort::Int)]) if result_sort == SmtSort::Int => {
            Some(format!("(+ {a} {b})"))
        }
        ("INT.sub", [(a, SmtSort::Int), (b, SmtSort::Int)]) if result_sort == SmtSort::Int => {
            Some(format!("(- {a} {b})"))
        }
        ("INT.mul", [(a, SmtSort::Int), (b, SmtSort::Int)]) if result_sort == SmtSort::Int => {
            Some(format!("(* {a} {b})"))
        }
        ("INT.ediv", [(a, SmtSort::Int), (b, SmtSort::Int)]) if result_sort == SmtSort::Int => {
            Some(format!("(div {a} {b})"))
        }
        ("INT.emod", [(a, SmtSort::Int), (b, SmtSort::Int)]) if result_sort == SmtSort::Int => {
            Some(format!("(mod {a} {b})"))
        }
        ("INT.abs", [(a, SmtSort::Int)]) if result_sort == SmtSort::Int => {
            Some(format!("(abs {a})"))
        }
        ("INT.lt", [(a, SmtSort::Int), (b, SmtSort::Int)]) if result_sort == SmtSort::Bool => {
            Some(format!("(< {a} {b})"))
        }
        ("INT.le", [(a, SmtSort::Int), (b, SmtSort::Int)]) if result_sort == SmtSort::Bool => {
            Some(format!("(<= {a} {b})"))
        }
        ("INT.gt", [(a, SmtSort::Int), (b, SmtSort::Int)]) if result_sort == SmtSort::Bool => {
            Some(format!("(> {a} {b})"))
        }
        ("INT.ge", [(a, SmtSort::Int), (b, SmtSort::Int)]) if result_sort == SmtSort::Bool => {
            Some(format!("(>= {a} {b})"))
        }
        ("INT.eq" | "BOOL.eq" | "KEQUAL.eq", [(a, sa), (b, sb)])
            if result_sort == SmtSort::Bool
                && sa == sb
                && (hook_name == "KEQUAL.eq"
                    || (hook_name == "INT.eq" && *sa == SmtSort::Int)
                    || (hook_name == "BOOL.eq" && *sa == SmtSort::Bool)) =>
        {
            Some(format!("(= {a} {b})"))
        }
        ("INT.ne" | "BOOL.ne" | "KEQUAL.ne", [(a, sa), (b, sb)])
            if result_sort == SmtSort::Bool
                && sa == sb
                && (hook_name == "KEQUAL.ne"
                    || (hook_name == "INT.ne" && *sa == SmtSort::Int)
                    || (hook_name == "BOOL.ne" && *sa == SmtSort::Bool)) =>
        {
            Some(format!("(not (= {a} {b}))"))
        }
        ("BOOL.and" | "BOOL.andThen", [(a, SmtSort::Bool), (b, SmtSort::Bool)])
            if result_sort == SmtSort::Bool =>
        {
            Some(format!("(and {a} {b})"))
        }
        ("BOOL.or" | "BOOL.orElse", [(a, SmtSort::Bool), (b, SmtSort::Bool)])
            if result_sort == SmtSort::Bool =>
        {
            Some(format!("(or {a} {b})"))
        }
        ("BOOL.not", [(a, SmtSort::Bool)]) if result_sort == SmtSort::Bool => {
            Some(format!("(not {a})"))
        }
        ("BOOL.implies", [(a, SmtSort::Bool), (b, SmtSort::Bool)])
            if result_sort == SmtSort::Bool =>
        {
            Some(format!("(=> {a} {b})"))
        }
        ("BOOL.xor", [(a, SmtSort::Bool), (b, SmtSort::Bool)]) if result_sort == SmtSort::Bool => {
            Some(format!("(xor {a} {b})"))
        }
        ("KEQUAL.ite", [(cond, SmtSort::Bool), (then_branch, st), (else_branch, se)])
            if *st == *se && *st == result_sort =>
        {
            Some(format!("(ite {cond} {then_branch} {else_branch})"))
        }
        _ => None,
    }
}

fn format_fun_call(fun_name: &str, args: &[(String, SmtSort)]) -> String {
    if args.is_empty() {
        return fun_name.to_owned();
    }
    let mut out = String::from("(");
    out.push_str(fun_name);
    for (arg_expr, _) in args {
        out.push(' ');
        out.push_str(arg_expr);
    }
    out.push(')');
    out
}

fn format_small_int_smt2(value: &SmallInt) -> String {
    match value {
        SmallInt::Inline(n) if *n < 0 => format!("(- {})", n.unsigned_abs()),
        SmallInt::Inline(n) => n.to_string(),
        SmallInt::Big(big) => {
            let text = big.to_string();
            if let Some(magnitude) = text.strip_prefix('-') {
                format!("(- {magnitude})")
            } else {
                text
            }
        }
    }
}

fn has_wide_codepoint(value: &str) -> bool {
    value.chars().any(|ch| u32::from(ch) > 0x2FFFF)
}

fn format_string_smt2(value: &str) -> String {
    let mut out = String::with_capacity(value.len().saturating_add(2));
    out.push('"');
    for ch in value.chars() {
        match ch {
            '"' => out.push_str("\"\""),
            '\\' => out.push_str("\\u{5c}"),
            ' '..='~' => out.push(ch),
            other => {
                let _ = write!(out, "\\u{{{:x}}}", u32::from(other));
            }
        }
    }
    out.push('"');
    out
}

fn format_symbol_fun_name(symbol: &Symbol) -> String {
    let mut out = format!("sym_{}", symbol.id().raw());
    let name = symbol.name();
    if !name.is_empty() {
        out.push('_');
        for ch in name.chars().take(MAX_SANITIZED_SYMBOL_LEN) {
            if ch.is_ascii_alphanumeric() || ch == '_' {
                out.push(ch);
            } else {
                out.push('_');
            }
        }
    }
    out
}

fn format_disambiguated_fun_name(
    base_name: &str,
    arg_sorts: &[SmtSort],
    result_sort: SmtSort,
) -> String {
    let mut out = String::from(base_name);
    out.push_str("__a");
    for sort in arg_sorts {
        out.push('_');
        sort.write_name(&mut out);
    }
    out.push_str("__r_");
    result_sort.write_name(&mut out);
    out
}

fn short_blake3_hex(domain: &[u8], payload: &[u8]) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(domain);
    hasher.update(&[0]);
    hasher.update(payload);
    let digest = hasher.finalize();
    let bytes = digest.as_bytes();
    let mut out = String::with_capacity(32);
    for &byte in &bytes[..16] {
        let _ = write!(out, "{byte:02x}");
    }
    out
}

#[cfg(not(target_arch = "wasm32"))]
mod host_subprocess {
    use std::fmt::Write as _;
    use std::sync::mpsc::{self, Receiver, RecvTimeoutError};
    use std::sync::{Mutex, PoisonError};
    use std::thread;
    use std::time::{Duration, Instant};

    use super::{
        Arc, AtomicU64, BufReader, BufWriter, ChildStderr, ChildStdin, ChildStdout,
        Ordering, Predicate, Read, SmtEncoderState, SmtSatResult, SmtSolverFactory,
        SmtSolverSession, SubprocessSmtConfig, SymbolTable, SymbolicError, Write,
    };
    use crate::native::smt::UnknownReason;

    const STDERR_TAIL_BYTES: usize = 8 * 1024;
    const MAX_SMT_LINE_BYTES: usize = 16 * 1024 * 1024;
    const MAX_SMT_FRAME_BYTES: usize = 64 * 1024 * 1024;
    const SMT_LINE_CHANNEL_BOUND: usize = 64;
    const POOL_SYNC_DEADLINE: Duration = Duration::from_secs(10);
    static NEXT_FRAME_NONCE: AtomicU64 = AtomicU64::new(0);

    fn next_frame_nonce() -> String {
        format!(
            "kayo-{}-{}",
            std::process::id(),
            NEXT_FRAME_NONCE.fetch_add(1, Ordering::Relaxed)
        )
    }

    /// Parent-side wall-clock bound on one solver answer: the solver's own `:timeout` plus a
    /// grace period of the same length (at least one second).
    fn parent_deadline(config: &SubprocessSmtConfig) -> Option<Duration> {
        config
            .timeout_ms
            .filter(|&ms| ms > 0)
            .map(|ms| Duration::from_millis(ms.saturating_add(ms.max(1_000))))
    }

    enum ReadFailure {
        Eof,
        Deadline,
        Io(String),
    }

    enum CheckFailure {
        Deadline,
        Fatal(SymbolicError),
    }

    impl From<SymbolicError> for CheckFailure {
        fn from(err: SymbolicError) -> Self {
            Self::Fatal(err)
        }
    }

    fn drain_stderr(mut stderr: ChildStderr, tail: &Mutex<Vec<u8>>) {
        let mut chunk = [0_u8; 1024];
        loop {
            match stderr.read(&mut chunk) {
                Ok(0) | Err(_) => return,
                Ok(n) => {
                    let mut buf = tail.lock().unwrap_or_else(PoisonError::into_inner);
                    buf.extend_from_slice(&chunk[..n]);
                    let excess = buf.len().saturating_sub(STDERR_TAIL_BYTES);
                    buf.drain(..excess);
                }
            }
        }
    }

    fn forward_stdout(stdout: ChildStdout, lines: &mpsc::SyncSender<Result<String, String>>) {
        let mut reader = BufReader::new(stdout);
        let mut line = String::new();
        loop {
            match kayo_process::read_bounded_utf8_line(&mut reader, &mut line, MAX_SMT_LINE_BYTES) {
                Ok(0) => return,
                Ok(_) => {
                    if lines.send(Ok(std::mem::take(&mut line))).is_err() {
                        return;
                    }
                }
                Err(err) => {
                    let _ = lines.send(Err(err.to_string()));
                    return;
                }
            }
        }
    }

    /// One live solver process: piped stdin, a thread forwarding stdout lines, and a thread
    /// draining stderr into a bounded tail so the solver can never block on a full pipe.
    #[derive(Debug)]
    struct SolverProcess {
        child: kayo_process::StreamingChild,
        stdin: Option<BufWriter<ChildStdin>>,
        lines: Receiver<Result<String, String>>,
        stderr_tail: Arc<Mutex<Vec<u8>>>,
        reaped: bool,
    }

    impl SolverProcess {
        fn spawn(config: &SubprocessSmtConfig) -> Result<Self, SymbolicError> {
            let spec = kayo_process::ProcessSpec::new(config.solver.program())
                .args(config.solver.default_args())
                .args(&config.extra_args)
                .without_concurrency_limit();

            let mut child = kayo_process::StreamingChild::spawn(&spec).map_err(|err| {
                SymbolicError::Engine(format!(
                    "failed to spawn SMT solver `{}`: {err}",
                    config.solver.program().display()
                ))
            })?;
            let fail = |child: &mut kayo_process::StreamingChild, msg: String| {
                child.kill_and_reap();
                SymbolicError::Engine(msg)
            };

            let Some(stdin) = child.take_stdin() else {
                return Err(fail(&mut child, "spawned SMT solver did not expose piped stdin".to_owned()));
            };
            let Some(stdout) = child.take_stdout() else {
                return Err(fail(&mut child, "spawned SMT solver did not expose piped stdout".to_owned()));
            };
            let stderr_tail = Arc::new(Mutex::new(Vec::new()));
            if let Some(stderr) = child.take_stderr() {
                let tail = Arc::clone(&stderr_tail);
                if let Err(err) = thread::Builder::new()
                    .name("kayo-smt-stderr".to_owned())
                    .spawn(move || drain_stderr(stderr, &tail))
                {
                    return Err(fail(&mut child, format!("failed to start SMT stderr drain: {err}")));
                }
            }
            let (tx, lines) = mpsc::sync_channel(SMT_LINE_CHANNEL_BOUND);
            if let Err(err) = thread::Builder::new()
                .name("kayo-smt-stdout".to_owned())
                .spawn(move || forward_stdout(stdout, &tx))
            {
                return Err(fail(&mut child, format!("failed to start SMT stdout reader: {err}")));
            }

            Ok(Self {
                child,
                stdin: Some(BufWriter::new(stdin)),
                lines,
                stderr_tail,
                reaped: false,
            })
        }

        fn write_line(&mut self, line: &str) -> Result<(), SymbolicError> {
            let Some(stdin) = self.stdin.as_mut() else {
                return Err(SymbolicError::Engine("SMT solver stdin is closed".to_owned()));
            };
            stdin
                .write_all(line.as_bytes())
                .and_then(|()| stdin.write_all(b"\n"))
                .map_err(|err| {
                    SymbolicError::Engine(format!("failed writing to SMT solver stdin: {err}"))
                })
        }

        fn flush(&mut self) -> Result<(), SymbolicError> {
            let Some(stdin) = self.stdin.as_mut() else {
                return Err(SymbolicError::Engine("SMT solver stdin is closed".to_owned()));
            };
            stdin.flush().map_err(|err| {
                SymbolicError::Engine(format!("failed flushing SMT solver stdin: {err}"))
            })
        }

        fn write_preamble(&mut self, config: &SubprocessSmtConfig, rlimit: u32) -> Result<(), SymbolicError> {
            self.write_line("(set-option :print-success false)")?;
            if let Some(logic) = config.default_logic.as_deref().map(str::trim)
                && !logic.is_empty()
            {
                self.write_line(&format!("(set-logic {logic})"))?;
            }
            if rlimit > 0 && config.solver.is_z3() {
                self.write_line(&format!("(set-option :rlimit {rlimit})"))?;
            }
            if let Some(timeout_ms) = config.timeout_ms
                && timeout_ms > 0
                && config.solver.is_z3()
            {
                self.write_line(&format!("(set-option :timeout {timeout_ms})"))?;
            }
            self.flush()
        }

        fn read_nonempty(&mut self, deadline: Option<Instant>) -> Result<String, ReadFailure> {
            loop {
                let received = match deadline {
                    Some(at) => self
                        .lines
                        .recv_timeout(at.saturating_duration_since(Instant::now()))
                        .map_err(|err| match err {
                            RecvTimeoutError::Timeout => ReadFailure::Deadline,
                            RecvTimeoutError::Disconnected => ReadFailure::Eof,
                        })?,
                    None => self.lines.recv().map_err(|_| ReadFailure::Eof)?,
                };
                let line = received.map_err(ReadFailure::Io)?;
                let trimmed = line.trim();
                if !trimmed.is_empty() {
                    return Ok(trimmed.to_owned());
                }
            }
        }

        /// Reads every non-empty line up to the `(echo "<nonce>")` frame terminator.
        fn read_frame(&mut self, nonce: &str, deadline: Option<Instant>) -> Result<Vec<String>, CheckFailure> {
            let mut body = Vec::new();
            let mut total_bytes: usize = 0;
            loop {
                let line = self.read_nonempty(deadline).map_err(|f| self.read_failure(f))?;
                if line == nonce || line.strip_prefix('"').and_then(|l| l.strip_suffix('"')) == Some(nonce) {
                    return Ok(body);
                }
                total_bytes = total_bytes.saturating_add(line.len());
                if total_bytes > MAX_SMT_FRAME_BYTES {
                    return Err(self.read_failure(ReadFailure::Io(format!(
                        "SMT solver frame exceeded maximum {MAX_SMT_FRAME_BYTES} bytes"
                    ))));
                }
                body.push(line);
            }
        }

        fn read_failure(&mut self, failure: ReadFailure) -> CheckFailure {
            match failure {
                ReadFailure::Deadline => CheckFailure::Deadline,
                ReadFailure::Eof => CheckFailure::Fatal(SymbolicError::Engine(self.describe_eof())),
                ReadFailure::Io(err) => CheckFailure::Fatal(SymbolicError::Engine(format!(
                    "failed reading SMT solver stdout: {err}"
                ))),
            }
        }

        /// Resets a pooled process to its start-up state and proves the stream is in sync.
        fn reset_for_reuse(&mut self, config: &SubprocessSmtConfig, rlimit: u32) -> Result<(), SymbolicError> {
            self.write_line("(reset)")?;
            self.write_preamble(config, rlimit)?;
            let nonce = next_frame_nonce();
            self.write_line(&format!("(echo \"{nonce}\")"))?;
            self.flush()?;
            match self.read_frame(&nonce, Some(Instant::now() + POOL_SYNC_DEADLINE)) {
                Ok(stray) if stray.is_empty() => Ok(()),
                Ok(stray) => Err(SymbolicError::Engine(format!(
                    "pooled SMT solver emitted unexpected output after reset: {}",
                    stray.join(" | ")
                ))),
                Err(CheckFailure::Deadline) => Err(SymbolicError::Engine(
                    "pooled SMT solver did not acknowledge reset in time".to_owned(),
                )),
                Err(CheckFailure::Fatal(err)) => Err(err),
            }
        }

        fn describe_eof(&mut self) -> String {
            let mut detail = String::from(
                "SMT solver closed stdout unexpectedly before answering `(check-sat)`",
            );
            if let Ok(Some(status)) = self.child.try_wait() {
                self.reaped = true;
                let _ = write!(detail, " (exit status: {status})");
            }
            let tail = String::from_utf8_lossy(
                &self.stderr_tail.lock().unwrap_or_else(PoisonError::into_inner),
            )
            .into_owned();
            let trimmed = tail.trim();
            if !trimmed.is_empty() {
                let _ = write!(detail, ": {trimmed}");
            }
            detail
        }

        fn terminate(&mut self) {
            if !self.reaped {
                self.child.kill_and_reap();
                self.reaped = true;
            }
        }
    }

    impl Drop for SolverProcess {
        fn drop(&mut self) {
            if let Some(mut stdin) = self.stdin.take() {
                let _ = stdin.write_all(b"(exit)\n");
                let _ = stdin.flush();
            }
            if self.reaped {
                return;
            }
            if matches!(self.child.try_wait(), Ok(Some(_))) {
                self.reaped = true;
                return;
            }
            self.terminate();
        }
    }

    /// Idle Z3 processes kept alive between validity calls.
    #[derive(Debug)]
    struct WorkerPool {
        idle: Mutex<Vec<SolverProcess>>,
        max_idle: usize,
        reused: AtomicU64,
    }

    impl WorkerPool {
        fn take(&self) -> Option<SolverProcess> {
            self.idle.lock().unwrap_or_else(PoisonError::into_inner).pop()
        }

        fn give_back(&self, process: SolverProcess) {
            let rejected = {
                let mut idle = self.idle.lock().unwrap_or_else(PoisonError::into_inner);
                if idle.len() < self.max_idle {
                    idle.push(process);
                    drop(idle);
                    None
                } else {
                    drop(idle);
                    Some(process)
                }
            };
            drop(rejected);
        }
    }

/// Process-group-guarded SMT-LIB2 solver subprocess implementing [`SmtSolverSession`].
///
/// On Unix, the solver is spawned into its own process group (`process_group(0)`). Dropping the
/// session sends `(exit)`, closes standard input, and terminates the entire process group if the
/// child has not yet exited, without any `unsafe` code.
///
/// Sessions created by a pooled [`SubprocessSmtFactory`] (Z3 only) return their process to the
/// pool on drop when every exchange succeeded; the next session sends `(reset)`, re-emits the
/// full preamble, and synchronizes on an `(echo "kayo-<nonce>")` frame before use. Any error,
/// parse failure, protocol desynchronization, or deadline discards the process.
#[derive(Debug)]
pub struct SubprocessSmtSession {
    process: Option<SolverProcess>,
    pid: u32,
    framed: bool,
    answer_deadline: Option<Duration>,
    healthy: bool,
    expired: bool,
    scope_depth: usize,
    encoder: SmtEncoderState,
    pool: Option<Arc<WorkerPool>>,
}

impl SubprocessSmtSession {
    /// Spawns a fresh SMT-LIB2 solver subprocess configured from `config`.
    ///
    /// When `rlimit_override` is `Some(limit)`, it takes precedence over `config.rlimit`.
    ///
    /// # Errors
    /// Returns [`SymbolicError::Engine`] if spawning the subprocess, capturing stdio pipes, or
    /// sending startup options fails.
    pub fn spawn(
        config: &SubprocessSmtConfig,
        rlimit_override: Option<u32>,
        symbol_table: Option<&SymbolTable>,
    ) -> Result<Self, SymbolicError> {
        let rlimit = rlimit_override.unwrap_or(config.rlimit);
        let mut process = SolverProcess::spawn(config)?;
        process.write_preamble(config, rlimit)?;
        Ok(Self::with_process(process, config, symbol_table, None))
    }

    fn with_process(
        process: SolverProcess,
        config: &SubprocessSmtConfig,
        symbol_table: Option<&SymbolTable>,
        pool: Option<Arc<WorkerPool>>,
    ) -> Self {
        Self {
            pid: process.child.id(),
            process: Some(process),
            framed: config.solver.is_z3(),
            answer_deadline: parent_deadline(config),
            healthy: true,
            expired: false,
            scope_depth: 0,
            encoder: symbol_table
                .map_or_else(SmtEncoderState::new, SmtEncoderState::with_symbol_table),
            pool,
        }
    }

    /// Takes an idle pooled process that survives `(reset)` and resynchronization.
    fn reuse(
        pool: &Arc<WorkerPool>,
        config: &SubprocessSmtConfig,
        rlimit: u32,
        symbol_table: Option<&SymbolTable>,
    ) -> Option<Self> {
        while let Some(mut process) = pool.take() {
            if process.reset_for_reuse(config, rlimit).is_ok() {
                pool.reused.fetch_add(1, Ordering::Relaxed);
                return Some(Self::with_process(process, config, symbol_table, Some(Arc::clone(pool))));
            }
        }
        None
    }

    fn spawn_pooled(
        pool: &Arc<WorkerPool>,
        config: &SubprocessSmtConfig,
        rlimit: u32,
        symbol_table: Option<&SymbolTable>,
    ) -> Result<Self, SymbolicError> {
        let mut process = SolverProcess::spawn(config)?;
        process.write_preamble(config, rlimit)?;
        Ok(Self::with_process(process, config, symbol_table, Some(Arc::clone(pool))))
    }

    /// Returns the OS process identifier of the solver child process.
    #[must_use]
    pub const fn pid(&self) -> u32 {
        self.pid
    }

    /// Returns the current `push`/`pop` assertion scope depth.
    #[must_use]
    pub const fn scope_depth(&self) -> usize {
        self.scope_depth
    }

    /// Returns `true` once a parent-side deadline expired and the solver process was discarded;
    /// every later `check_sat` answers `unknown` (timeout) without contacting a solver.
    #[must_use]
    pub const fn is_expired(&self) -> bool {
        self.expired
    }

    fn process_mut(&mut self) -> Result<&mut SolverProcess, SymbolicError> {
        self.process
            .as_mut()
            .ok_or_else(|| SymbolicError::Engine("SMT solver process was discarded".to_owned()))
    }

    fn track<T>(&mut self, result: Result<T, SymbolicError>) -> Result<T, SymbolicError> {
        if result.is_err() {
            self.healthy = false;
        }
        result
    }

    fn write_line(&mut self, line: &str) -> Result<(), SymbolicError> {
        let result = self.process_mut().and_then(|p| p.write_line(line));
        self.track(result)
    }

    fn expire(&mut self) {
        self.expired = true;
        self.healthy = false;
        if let Some(mut process) = self.process.take() {
            process.terminate();
        }
    }

    fn check_sat_framed(&mut self, deadline: Option<Instant>) -> Result<SmtSatResult, CheckFailure> {
        let framed = self.framed;
        let process = self.process_mut()?;
        process.write_line("(check-sat)")?;
        let nonce = framed.then(next_frame_nonce);
        if let Some(nonce) = &nonce {
            process.write_line(&format!("(echo \"{nonce}\")"))?;
        }
        process.flush()?;

        let answer = process.read_nonempty(deadline).map_err(|f| process.read_failure(f))?;
        let result = match answer.as_str() {
            "sat" => SmtSatResult::Sat,
            "unsat" => SmtSatResult::Unsat,
            "unknown" => SmtSatResult::Unknown(UnknownReason::Unspecified),
            other => {
                return Err(CheckFailure::Fatal(SymbolicError::Engine(format!(
                    "SMT solver returned unexpected response to `(check-sat)`: {other}"
                ))));
            }
        };
        let Some(nonce) = nonce else {
            return Ok(result);
        };
        let stray = process.read_frame(&nonce, deadline)?;
        if !stray.is_empty() {
            return Err(CheckFailure::Fatal(SymbolicError::Engine(format!(
                "SMT solver emitted unexpected output after `(check-sat)`: {}",
                stray.join(" | ")
            ))));
        }
        if !matches!(result, SmtSatResult::Unknown(_)) {
            return Ok(result);
        }

        let reason_nonce = next_frame_nonce();
        process.write_line("(get-info :reason-unknown)")?;
        process.write_line(&format!("(echo \"{reason_nonce}\")"))?;
        process.flush()?;
        let reason = process.read_frame(&reason_nonce, deadline)?.join(" ");
        if reason.starts_with("(error") {
            return Err(CheckFailure::Fatal(SymbolicError::Engine(format!(
                "SMT solver rejected `(get-info :reason-unknown)`: {reason}"
            ))));
        }
        Ok(SmtSatResult::Unknown(UnknownReason::classify(&reason)))
    }
}

impl SmtSolverSession for SubprocessSmtSession {
    fn push(&mut self) -> Result<(), SymbolicError> {
        if !self.expired {
            self.write_line("(push 1)")?;
        }
        self.encoder.push_scope();
        self.scope_depth = self.scope_depth.saturating_add(1);
        Ok(())
    }

    fn pop(&mut self) -> Result<(), SymbolicError> {
        if self.scope_depth == 0 {
            self.healthy = false;
            return Err(SymbolicError::Engine(
                "cannot pop SMT solver scope at depth 0".to_owned(),
            ));
        }
        if !self.expired {
            self.write_line("(pop 1)")?;
        }
        let popped = self.encoder.pop_scope();
        self.track(popped)?;
        self.scope_depth -= 1;
        Ok(())
    }

    fn assert_formula(&mut self, formula: &Predicate) -> Result<(), SymbolicError> {
        let encoded = self.encoder.encode_predicate(formula);
        if self.expired {
            return Ok(());
        }
        for decl in &encoded.declarations {
            self.write_line(decl)?;
        }
        self.write_line(&format!("(assert {})", encoded.expression))
    }

    fn check_sat(&mut self) -> Result<SmtSatResult, SymbolicError> {
        if self.expired {
            return Ok(SmtSatResult::Unknown(UnknownReason::Timeout));
        }
        let deadline = self.answer_deadline.map(|d| Instant::now() + d);
        match self.check_sat_framed(deadline) {
            Ok(result) => Ok(result),
            Err(CheckFailure::Deadline) => {
                self.expire();
                Ok(SmtSatResult::Unknown(UnknownReason::Timeout))
            }
            Err(CheckFailure::Fatal(err)) => {
                self.healthy = false;
                Err(err)
            }
        }
    }
}

impl Drop for SubprocessSmtSession {
    fn drop(&mut self) {
        let Some(process) = self.process.take() else {
            return;
        };
        match &self.pool {
            Some(pool) if self.healthy && !self.expired => pool.give_back(process),
            _ => drop(process),
        }
    }
}

/// [`SmtSolverFactory`] spawning one fresh isolated [`SubprocessSmtSession`] per uncached validity
/// call so solver `rlimit` budgets, learned lemmas, and declarations can never leak across calls.
///
/// With [`Self::with_worker_pool`] (Z3 only), idle processes are instead kept alive and fully
/// reset between calls; see [`SubprocessSmtSession`] for the reuse protocol.
#[derive(Clone, Debug)]
pub struct SubprocessSmtFactory {
    config: SubprocessSmtConfig,
    symbol_table: Option<Arc<SymbolTable>>,
    sessions_spawned: Arc<AtomicU64>,
    pool: Option<Arc<WorkerPool>>,
}

impl SubprocessSmtFactory {
    /// Creates a new subprocess solver factory from `config`.
    #[must_use]
    pub fn new(config: SubprocessSmtConfig) -> Self {
        Self {
            config,
            symbol_table: None,
            sessions_spawned: Arc::new(AtomicU64::new(0)),
            pool: None,
        }
    }

    /// Keeps up to `max_idle` healthy Z3 processes alive between validity calls. Ignored for
    /// non-Z3 solvers and when `max_idle == 0`.
    #[must_use]
    pub fn with_worker_pool(mut self, max_idle: usize) -> Self {
        self.pool = (max_idle > 0 && self.config.solver.is_z3()).then(|| {
            Arc::new(WorkerPool {
                idle: Mutex::new(Vec::with_capacity(max_idle)),
                max_idle,
                reused: AtomicU64::new(0),
            })
        });
        self
    }

    /// Returns `true` when this factory reuses pooled solver processes.
    #[must_use]
    pub const fn is_pooled(&self) -> bool {
        self.pool.is_some()
    }

    /// Returns how many sessions were served by a reset, pooled process.
    #[must_use]
    pub fn workers_reused(&self) -> u64 {
        self.pool
            .as_ref()
            .map_or(0, |pool| pool.reused.load(Ordering::SeqCst))
    }

    /// Returns the number of idle pooled processes.
    #[must_use]
    pub fn idle_workers(&self) -> usize {
        self.pool.as_ref().map_or(0, |pool| {
            pool.idle.lock().unwrap_or_else(PoisonError::into_inner).len()
        })
    }

    /// Creates a subprocess factory using auto-discovered `z3`, returning `None` if unavailable.
    #[must_use]
    pub fn discover_z3() -> Option<Self> {
        SubprocessSmtConfig::discover_z3().map(Self::new)
    }

    /// Attaches a [`SymbolTable`] so builtin KORE sorts (`SortInt`, `SortBool`, `SortString`) are
    /// resolved deterministically before the first formula is asserted.
    #[must_use]
    pub fn with_symbol_table(mut self, symbol_table: Arc<SymbolTable>) -> Self {
        self.symbol_table = Some(symbol_table);
        self
    }

    /// Returns the underlying [`SubprocessSmtConfig`].
    #[must_use]
    pub const fn config(&self) -> &SubprocessSmtConfig {
        &self.config
    }

    /// Returns the total number of isolated solver subprocesses spawned by this factory.
    #[must_use]
    pub fn sessions_spawned(&self) -> u64 {
        self.sessions_spawned.load(Ordering::SeqCst)
    }
}

impl SmtSolverFactory for SubprocessSmtFactory {
    fn new_scoped_session(
        &self,
        rlimit: u32,
    ) -> Result<Box<dyn SmtSolverSession>, SymbolicError> {
        let effective_rlimit = if rlimit > 0 {
            rlimit
        } else {
            self.config.rlimit
        };
        let table = self.symbol_table.as_deref();
        let session = match &self.pool {
            Some(pool) => {
                if let Some(session) =
                    SubprocessSmtSession::reuse(pool, &self.config, effective_rlimit, table)
                {
                    return Ok(Box::new(session));
                }
                SubprocessSmtSession::spawn_pooled(pool, &self.config, effective_rlimit, table)?
            }
            None => SubprocessSmtSession::spawn(&self.config, Some(effective_rlimit), table)?,
        };
        self.sessions_spawned.fetch_add(1, Ordering::SeqCst);
        Ok(Box::new(session))
    }
}
}

#[cfg(not(target_arch = "wasm32"))]
pub use host_subprocess::{SubprocessSmtFactory, SubprocessSmtSession};

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use kayo_hooks::{SmallInt, lookup_hook};

    use super::{
        SmtEncoderState, SmtSolverBinary, SubprocessSmtConfig, SubprocessSmtFactory,
        encode_predicate_smt2, encode_predicate_smt2_with_table, encode_term_smt2,
        encode_term_smt2_with_table,
    };
    use crate::config::SmtMode;
    use crate::native::predicate::Predicate;
    use crate::native::smt::{
        SmtOutcome, SmtSatResult, SmtSolverFactory, SmtSolverSession, UnknownReason,
        ValidityDecider,
    };
    use crate::native::symbol::{DefinitionEpoch, SortId, Symbol, SymbolFlags, SymbolTable};
    use crate::native::term::Term;

    struct TestSymbols {
        table: SymbolTable,
        sort_bool: SortId,
        sort_int: SortId,
        sort_string: SortId,
        sort_kitem: SortId,
        int_add: Symbol,
        int_sub: Symbol,
        int_mul: Symbol,
        int_lt: Symbol,
        int_gt: Symbol,
        bool_and: Symbol,
        kequal_ite: Symbol,
        uninterp_fn: Symbol,
    }

    impl TestSymbols {
        fn build() -> Self {
            let mut table = SymbolTable::new(DefinitionEpoch::new(101));
            let sort_bool = table.intern_sort("SortBool").id();
            let sort_int = table.intern_sort("SortInt").id();
            let sort_string = table.intern_sort("SortString").id();
            let sort_kitem = table.intern_sort("SortKItem").id();

            let hook = |name: &str| lookup_hook(name).expect("builtin hook must exist").id;

            let int_add = table.intern_symbol(
                "addInt",
                &[sort_int, sort_int],
                sort_int,
                SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
                Some(hook("INT.add")),
            );
            let int_sub = table.intern_symbol(
                "subInt",
                &[sort_int, sort_int],
                sort_int,
                SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
                Some(hook("INT.sub")),
            );
            let int_mul = table.intern_symbol(
                "mulInt",
                &[sort_int, sort_int],
                sort_int,
                SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
                Some(hook("INT.mul")),
            );
            let int_lt = table.intern_symbol(
                "ltInt",
                &[sort_int, sort_int],
                sort_bool,
                SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
                Some(hook("INT.lt")),
            );
            let int_greater_than = table.intern_symbol(
                "gtInt",
                &[sort_int, sort_int],
                sort_bool,
                SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
                Some(hook("INT.gt")),
            );
            let bool_and = table.intern_symbol(
                "andBool",
                &[sort_bool, sort_bool],
                sort_bool,
                SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
                Some(hook("BOOL.and")),
            );
            let kequal_ite = table.intern_symbol(
                "iteInt",
                &[sort_bool, sort_int, sort_int],
                sort_int,
                SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
                Some(hook("KEQUAL.ite")),
            );
            let uninterp_fn = table.intern_symbol(
                "custom'Hash'Fn",
                &[sort_int, sort_string],
                sort_kitem,
                SymbolFlags::FUNCTION,
                None,
            );

            Self {
                table,
                sort_bool,
                sort_int,
                sort_string,
                sort_kitem,
                int_add,
                int_sub,
                int_mul,
                int_lt,
                int_gt: int_greater_than,
                bool_and,
                kequal_ite,
                uninterp_fn,
            }
        }
    }

    #[test]
    fn encodes_integers_strings_booleans_and_arithmetic_hooks() {
        let s = TestSymbols::build();

        let pos = Term::int_literal(s.sort_int, 42_i64);
        assert_eq!(encode_term_smt2(&pos).expression, "42");

        let neg = Term::int_literal(s.sort_int, -17_i64);
        assert_eq!(encode_term_smt2(&neg).expression, "(- 17)");

        let min_i64 = Term::int_literal(s.sort_int, i64::MIN);
        assert_eq!(
            encode_term_smt2(&min_i64).expression,
            "(- 9223372036854775808)"
        );

        let big_pos = SmallInt::parse_radix("123456789012345678901234567890", 10)
            .expect("positive bigint parses");
        let big_neg = SmallInt::parse_radix("-987654321098765432109876543210", 10)
            .expect("negative bigint parses");
        assert_eq!(
            encode_term_smt2(&Term::int_literal(s.sort_int, big_pos)).expression,
            "123456789012345678901234567890"
        );
        assert_eq!(
            encode_term_smt2(&Term::int_literal(s.sort_int, big_neg)).expression,
            "(- 987654321098765432109876543210)"
        );

        let quoted = Term::string_literal(s.sort_string, "say \"hi\"\nnow");
        assert_eq!(
            encode_term_smt2(&quoted).expression,
            "\"say \"\"hi\"\"\\u{a}now\""
        );

        let x = Term::element_variable(0, s.sort_int);
        let y = Term::element_variable(1, s.sort_int);
        let sum = Term::application(s.int_add.clone(), [x.clone(), y.clone()]);
        let lt_expr = Term::application(s.int_lt.clone(), [sum, Term::int_literal(s.sort_int, 100_i64)]);
        let pred = Predicate::equals(lt_expr, Term::bool_literal(s.sort_bool, true));

        let encoded = encode_predicate_smt2(&pred);
        assert_eq!(encoded.expression, "(= (< (+ v_0 v_1) 100) true)");
        assert!(encoded.declarations.contains(&"(declare-const v_0 Int)".to_owned()));
        assert!(encoded.declarations.contains(&"(declare-const v_1 Int)".to_owned()));
        assert_eq!(encoded.declarations.len(), 2);

        let cond = Term::application(
            s.bool_and,
            [
                Term::bool_literal(s.sort_bool, true),
                Term::application(s.int_lt, [x, y]),
            ],
        );
        let ite = Term::application(
            s.kequal_ite,
            [
                cond,
                Term::application(s.int_mul, [pos, neg]),
                Term::application(
                    s.int_sub,
                    [
                        Term::int_literal(s.sort_int, 5_i64),
                        Term::int_literal(s.sort_int, 2_i64),
                    ],
                ),
            ],
        );
        let encoded_ite = encode_term_smt2(&ite);
        assert_eq!(
            encoded_ite.expression,
            "(ite (and true (< v_0 v_1)) (* 42 (- 17)) (- 5 2))"
        );
    }

    #[test]
    fn encodes_uninterpreted_functions_exists_and_scoped_deduplication() {
        let s = TestSymbols::build();
        let x = Term::element_variable(0, s.sort_int);
        let label = Term::string_literal(s.sort_string, "k");
        let call = Term::application(s.uninterp_fn.clone(), [x.clone(), label]);
        let target = Term::element_variable(2, s.sort_kitem);

        let body = Predicate::equals(call, target);
        let exists = Predicate::exists(0, s.sort_int, body);

        let encoded = encode_predicate_smt2_with_table(&exists, &s.table);
        let expected_fn = format!("sym_{}_custom_Hash_Fn", s.uninterp_fn.id().raw());
        let expected_def = format!("__kayo_defsym_{}", s.uninterp_fn.id().raw());
        let expected_sort = format!("Sort_{}", s.sort_kitem.raw());

        assert_eq!(
            encoded.expression,
            format!(
                "(exists ((v_0 Int)) (and ({expected_def} v_0 \"k\") (= ({expected_fn} v_0 \"k\") v_2)))"
            ),
            "a partial function under a binder carries its inline definedness guard"
        );
        assert!(
            encoded
                .declarations
                .contains(&format!("(declare-fun {expected_def} (Int String) Bool)"))
        );
        assert!(
            !encoded
                .declarations
                .iter()
                .any(|decl| decl.starts_with("(define-fun")),
            "definedness under a binder is never hoisted into a top-level define-fun"
        );
        assert!(
            encoded
                .declarations
                .contains(&format!("(declare-sort {expected_sort} 0)"))
        );
        assert!(
            encoded
                .declarations
                .contains(&format!("(declare-const v_2 {expected_sort})"))
        );
        assert!(
            encoded
                .declarations
                .contains(&format!("(declare-fun {expected_fn} (Int String) {expected_sort})"))
        );
        assert!(
            !encoded
                .declarations
                .iter()
                .any(|decl| decl.starts_with("(declare-const v_0 "))
        );

        let mut stateful = SmtEncoderState::with_symbol_table(&s.table);
        let p_outer = Predicate::equals(x.clone(), Term::int_literal(s.sort_int, 1_i64));
        let first = stateful.encode_predicate(&p_outer);
        assert_eq!(first.declarations, vec!["(declare-const v_0 Int)"]);

        stateful.push_scope();
        let y = Term::element_variable(1, s.sort_int);
        let p_inner = Predicate::equals(x, y.clone());
        let inner = stateful.encode_predicate(&p_inner);
        assert_eq!(inner.declarations, vec!["(declare-const v_1 Int)"]);

        stateful.pop_scope().expect("pop inner scope");
        stateful.push_scope();
        let inner_again = stateful.encode_predicate(&Predicate::equals(
            y,
            Term::int_literal(s.sort_int, 2_i64),
        ));
        assert_eq!(inner_again.declarations, vec!["(declare-const v_1 Int)"]);
        stateful.pop_scope().expect("pop second inner scope");
        assert!(stateful.pop_scope().is_err());
    }

    struct PartialSymbols {
        tdiv: Symbol,
        int_eq: Symbol,
    }

    fn intern_partial_symbols(table: &mut SymbolTable, sort_int: SortId, sort_bool: SortId) -> PartialSymbols {
        let hook = |name: &str| lookup_hook(name).expect("builtin hook must exist").id;
        let tdiv = table.intern_symbol(
            "tdivInt",
            &[sort_int, sort_int],
            sort_int,
            SymbolFlags::FUNCTION,
            Some(hook("INT.tdiv")),
        );
        let int_eq = table.intern_symbol(
            "eqInt",
            &[sort_int, sort_int],
            sort_bool,
            SymbolFlags::FUNCTION | SymbolFlags::TOTAL,
            Some(hook("INT.eq")),
        );
        PartialSymbols { tdiv, int_eq }
    }

    #[test]
    fn ceil_free_equals_encoding_is_unchanged() {
        let s = TestSymbols::build();
        let x = Term::element_variable(0, s.sort_int);
        let y = Term::element_variable(1, s.sort_int);
        let sum = Term::application(s.int_add.clone(), [x, y]);
        assert!(sum.is_ceil_free());
        let encoded = encode_predicate_smt2_with_table(
            &Predicate::equals(sum, Term::int_literal(s.sort_int, 3_i64)),
            &s.table,
        );
        assert_eq!(encoded.expression, "(= (+ v_0 v_1) 3)");
        assert_eq!(
            encoded.declarations,
            vec!["(declare-const v_0 Int)", "(declare-const v_1 Int)"]
        );
    }

    #[test]
    fn partial_division_equals_names_definedness_once() {
        let mut s = TestSymbols::build();
        let p = intern_partial_symbols(&mut s.table, s.sort_int, s.sort_bool);
        let x = Term::element_variable(0, s.sort_int);
        let y = Term::element_variable(1, s.sort_int);
        let quotient = Term::application(p.tdiv, [x, y]);
        assert!(!quotient.is_ceil_free());

        let encoded = encode_predicate_smt2_with_table(
            &Predicate::equals(quotient.clone(), quotient),
            &s.table,
        );
        let defs: Vec<&String> = encoded
            .declarations
            .iter()
            .filter(|decl| decl.starts_with("(define-fun __kayo_def_"))
            .collect();
        assert_eq!(defs.len(), 1, "declarations: {:?}", encoded.declarations);
        assert!(defs[0].ends_with(" () Bool (not (= v_1 0)))"), "{}", defs[0]);
        let name = defs[0]
            .strip_prefix("(define-fun ")
            .and_then(|rest| rest.split_whitespace().next())
            .expect("define-fun name");
        assert!(
            encoded.expression.starts_with(&format!("(=> {name} (= ")),
            "{}",
            encoded.expression
        );

        let ceil = encode_predicate_smt2_with_table(
            &Predicate::ceil(Term::application(
                s.int_sub.clone(),
                [Term::element_variable(0, s.sort_int), Term::int_literal(s.sort_int, 1_i64)],
            )),
            &s.table,
        );
        assert_eq!(ceil.expression, "true");

        let bottom = Term::bottom(s.sort_int);
        let both_bottom = encode_predicate_smt2_with_table(
            &Predicate::equals(bottom.clone(), bottom.clone()),
            &s.table,
        );
        assert_eq!(both_bottom.expression, "true");
        let one_bottom = encode_predicate_smt2_with_table(
            &Predicate::equals(bottom, Term::int_literal(s.sort_int, 0_i64)),
            &s.table,
        );
        assert_eq!(one_bottom.expression, "false");
    }

    #[test]
    fn wide_string_literal_and_domain_value_share_one_constant() {
        let s = TestSymbols::build();
        let wide = "\u{30000}";
        let literal = encode_term_smt2_with_table(&Term::string_literal(s.sort_string, wide), &s.table);
        let dv = encode_term_smt2_with_table(&Term::valid_domain_value(s.sort_string, wide), &s.table);
        assert!(literal.expression.starts_with("__kayo_wide_str_"), "{}", literal.expression);
        assert_eq!(literal.expression, dv.expression);
        assert_eq!(literal.declarations, dv.declarations);

        let narrow = encode_term_smt2_with_table(&Term::valid_domain_value(s.sort_string, "abc"), &s.table);
        assert_eq!(narrow.expression, "\"abc\"");
    }

    #[test]
    fn meet_binders_never_capture_free_subject_variables() {
        let s = TestSymbols::build();
        let shared_id = 0;
        let bound = Term::element_variable(shared_id, s.sort_int);
        let lhs = Term::application(
            s.int_add.clone(),
            [bound.clone(), Term::int_literal(s.sort_int, 1_i64)],
        );
        let free_subject = Term::application(
            s.int_add.clone(),
            [Term::element_variable(shared_id, s.sort_int), Term::int_literal(s.sort_int, 2_i64)],
        );
        let meet = Predicate::meet(vec![(shared_id, s.sort_int)], lhs, free_subject);
        let encoded = encode_predicate_smt2_with_table(&meet, &s.table);
        assert!(
            encoded.expression.starts_with("(exists ((mv_0 Int))"),
            "{}",
            encoded.expression
        );
        assert!(encoded.expression.contains("(+ mv_0 1)"), "{}", encoded.expression);
        assert!(
            encoded.expression.contains("(+ v_0 2)"),
            "free subject variable must stay free: {}",
            encoded.expression
        );
        assert!(!encoded.expression.contains("(+ v_0 1)"), "{}", encoded.expression);
        assert!(encoded.declarations.contains(&"(declare-const v_0 Int)".to_owned()));

        let outer = Predicate::exists(
            shared_id,
            s.sort_int,
            Predicate::meet(
                vec![(shared_id, s.sort_int)],
                Term::application(s.int_add.clone(), [bound, Term::int_literal(s.sort_int, 3_i64)]),
                Term::element_variable(shared_id, s.sort_int),
            ),
        );
        let nested = encode_predicate_smt2_with_table(&outer, &s.table);
        assert!(
            nested.expression.starts_with("(exists ((v_0 Int)) (exists ((mv_0 Int))"),
            "{}",
            nested.expression
        );
        assert!(nested.expression.contains("(+ mv_0 3)"), "{}", nested.expression);
        assert!(nested.expression.contains(" v_0)"), "outer binder still reaches subject: {}", nested.expression);
    }

    fn live_z3_or_skip() -> Option<SubprocessSmtConfig> {
        let config = SubprocessSmtConfig::discover_z3();
        assert!(
            !(config.is_none() && kayo_process::env_config::require_z3()),
            "KAYO_REQUIRE_Z3=1 but no z3 binary was found"
        );
        config
    }

    fn live_decider(config: SubprocessSmtConfig, table: &SymbolTable) -> ValidityDecider {
        let factory = Arc::new(
            SubprocessSmtFactory::new(config.with_rlimit(370_000))
                .with_symbol_table(Arc::new(table.clone())),
        );
        ValidityDecider::new(
            table.epoch(),
            SmtMode::Z3 {
                rlimit: 370_000,
                timeout_ms: None,
            },
            factory as Arc<dyn SmtSolverFactory>,
            16,
        )
    }

    #[test]
    fn live_z3_respects_partial_division_definedness() {
        let Some(config) = live_z3_or_skip() else {
            return;
        };
        let mut s = TestSymbols::build();
        let p = intern_partial_symbols(&mut s.table, s.sort_int, s.sort_bool);
        let mut decider = live_decider(config, &s.table);
        let x = Term::element_variable(0, s.sort_int);
        let y = Term::element_variable(1, s.sort_int);
        let zero = Term::int_literal(s.sort_int, 0_i64);
        let quotient = Term::application(p.tdiv.clone(), [x.clone(), y.clone()]);
        let y_is_zero = Predicate::equals(y.clone(), zero.clone());

        let self_eq = Term::application(p.int_eq, [quotient.clone(), quotient.clone()]);
        let acceptance = decider
            .decide_validity(
                &y_is_zero,
                &Predicate::equals(self_eq, Term::bool_literal(s.sort_bool, true)),
            )
            .expect("acceptance query");
        assert_ne!(acceptance, SmtOutcome::Valid, "INT.eq over an undefined quotient is bottom");

        let by_zero = Term::application(p.tdiv, [x, zero]);
        let bottom_eq_bottom = decider
            .decide_validity(&Predicate::truth(), &Predicate::equals(by_zero.clone(), by_zero))
            .expect("bottom equals bottom query");
        assert_eq!(bottom_eq_bottom, SmtOutcome::Valid);

        let defined = decider
            .decide_validity(&Predicate::not(y_is_zero), &Predicate::ceil(quotient.clone()))
            .expect("guarded ceil query");
        assert_eq!(defined, SmtOutcome::Valid);
        let unguarded = decider
            .decide_validity(&Predicate::truth(), &Predicate::ceil(quotient))
            .expect("unguarded ceil query");
        assert_ne!(unguarded, SmtOutcome::Valid);
    }

    #[test]
    fn live_z3_wide_strings_do_not_collide_with_escape_text() {
        let Some(config) = live_z3_or_skip() else {
            return;
        };
        let s = TestSymbols::build();
        let mut decider = live_decider(config, &s.table);

        let wide_dv = Term::valid_domain_value(s.sort_string, "\u{30000}");
        let escape_text = Term::string_literal(s.sort_string, "\\u{30000}");
        let collision = decider
            .decide_validity(&Predicate::truth(), &Predicate::equals(wide_dv, escape_text))
            .expect("wide string query");
        assert_ne!(collision, SmtOutcome::Valid);

        let same = decider
            .decide_validity(
                &Predicate::truth(),
                &Predicate::equals(
                    Term::valid_domain_value(s.sort_string, "abc"),
                    Term::string_literal(s.sort_string, "abc"),
                ),
            )
            .expect("narrow string query");
        assert_eq!(same, SmtOutcome::Valid);
    }

    #[cfg(unix)]
    #[test]
    fn mock_subprocess_integrates_with_validity_decider_cache_and_clean_drop() {
        use super::SubprocessSmtSession;
        use crate::request::SymbolicError;

        let s = TestSymbols::build();
        let x = Term::element_variable(0, s.sort_int);
        let y = Term::element_variable(1, s.sort_int);

        let script = r#"
mode="unsat"
while IFS= read -r line; do
  case "$line" in
    "(pop 1)") mode="unsat" ;;
    *"999"*) mode="sat" ;;
    "(check-sat)") printf '%s\n' "$mode" ;;
    "(exit)") exit 0 ;;
  esac
done
"#;
        let config = SubprocessSmtConfig::custom("sh", vec!["-c".to_owned(), script.to_owned()])
            .with_default_logic("ALL");
        let factory = Arc::new(
            SubprocessSmtFactory::new(config).with_symbol_table(Arc::new(s.table.clone())),
        );
        let mut decider = ValidityDecider::new(
            s.table.epoch(),
            SmtMode::Z3 {
                rlimit: 100_000,
                timeout_ms: None,
            },
            Arc::clone(&factory) as Arc<dyn SmtSolverFactory>,
            16,
        );

        let premise = Predicate::equals(x.clone(), y.clone());
        let g1 = Predicate::equals(x.clone(), Term::int_literal(s.sort_int, 1_i64));
        let g2 = Predicate::equals(y, Term::int_literal(s.sort_int, 2_i64));
        let multi_valid = Predicate::and([g1, g2]);

        let out1 = decider
            .decide_validity(&premise, &multi_valid)
            .expect("mock valid multi-conjunct succeeds");
        assert_eq!(out1, SmtOutcome::Valid);
        assert_eq!(factory.sessions_spawned(), 1);
        assert_eq!(decider.smt_queries(), 2);

        let out1_cached = decider
            .decide_validity(&premise, &multi_valid)
            .expect("cached query succeeds");
        assert_eq!(out1_cached, SmtOutcome::Valid);
        assert_eq!(factory.sessions_spawned(), 1);
        assert_eq!(decider.cache().hits(), 1);

        let invalid_goal = Predicate::equals(x, Term::int_literal(s.sort_int, 999_i64));
        let out2 = decider
            .decide_validity(&premise, &invalid_goal)
            .expect("mock invalid query succeeds");
        assert_eq!(out2, SmtOutcome::Invalid);
        assert_eq!(factory.sessions_spawned(), 2);

        let error_config = SubprocessSmtConfig::custom(
            "sh",
            vec![
                "-c".to_owned(),
                "while IFS= read -r l; do case \"$l\" in \"(check-sat)\") printf '(error \"bad\")\\n'; exit 0 ;; esac; done".to_owned(),
            ],
        );
        let mut err_session =
            SubprocessSmtSession::spawn(&error_config, None, None).expect("spawn error mock");
        let err = err_session
            .check_sat()
            .expect_err("solver error line must fail check_sat");
        assert!(matches!(err, SymbolicError::Engine(_)));
        drop(err_session);

        let sleeper_config = SubprocessSmtConfig::custom(
            "sh",
            vec!["-c".to_owned(), "sleep 30".to_owned()],
        );
        let sleeper =
            SubprocessSmtSession::spawn(&sleeper_config, None, None).expect("spawn sleeper");
        assert!(sleeper.pid() > 0);
        drop(sleeper);
    }

    #[test]
    fn live_z3_proves_arithmetic_validity_invalidity_and_isolation() {
        let Some(config) = SubprocessSmtConfig::discover_z3() else {
            return;
        };
        assert!(matches!(config.solver, SmtSolverBinary::Z3(_)));

        let s = TestSymbols::build();
        let x = Term::element_variable(0, s.sort_int);
        let y = Term::element_variable(1, s.sort_int);
        let zero = Term::int_literal(s.sort_int, 0_i64);
        let one = Term::int_literal(s.sort_int, 1_i64);
        let ten = Term::int_literal(s.sort_int, 10_i64);
        let b_true = Term::bool_literal(s.sort_bool, true);

        let x_gt_0 = Predicate::equals(
            Term::application(s.int_gt.clone(), [x.clone(), zero.clone()]),
            b_true.clone(),
        );
        let y_gt_0 = Predicate::equals(
            Term::application(s.int_gt.clone(), [y.clone(), zero.clone()]),
            b_true.clone(),
        );
        let sum = Term::application(s.int_add.clone(), [x.clone(), y]);
        let sum_gt_0 = Predicate::equals(
            Term::application(s.int_gt.clone(), [sum.clone(), zero]),
            b_true.clone(),
        );
        let sum_gt_1 = Predicate::equals(
            Term::application(s.int_gt.clone(), [sum, one]),
            b_true.clone(),
        );
        let x_above_ten = Predicate::equals(
            Term::application(s.int_gt, [x, ten]),
            b_true,
        );

        let premise = Predicate::and([x_gt_0.clone(), y_gt_0]);
        let factory = Arc::new(
            SubprocessSmtFactory::new(config.with_rlimit(370_000))
                .with_symbol_table(Arc::new(s.table.clone())),
        );
        let mut decider = ValidityDecider::new(
            s.table.epoch(),
            SmtMode::Z3 {
                rlimit: 370_000,
                timeout_ms: None,
            },
            Arc::clone(&factory) as Arc<dyn SmtSolverFactory>,
            16,
        );

        let valid_multi = Predicate::and([sum_gt_0, sum_gt_1]);
        let outcome_valid = decider
            .decide_validity(&premise, &valid_multi)
            .expect("live z3 validity check succeeds");
        assert_eq!(outcome_valid, SmtOutcome::Valid);
        assert_eq!(factory.sessions_spawned(), 1);
        assert_eq!(decider.smt_queries(), 2);

        let cached_valid = decider
            .decide_validity(&premise, &valid_multi)
            .expect("cached validity check succeeds");
        assert_eq!(cached_valid, SmtOutcome::Valid);
        assert_eq!(factory.sessions_spawned(), 1);
        assert_eq!(decider.cache().hits(), 1);

        let outcome_invalid = decider
            .decide_validity(&x_gt_0, &x_above_ten)
            .expect("live z3 invalidity check succeeds");
        assert_eq!(outcome_invalid, SmtOutcome::Invalid);
        assert_eq!(factory.sessions_spawned(), 2);
        assert_eq!(decider.smt_queries(), 3);
    }

    /// Executable stand-in for `z3` that understands the pool protocol: `(echo "...")` frames,
    /// `(get-info :reason-unknown)`, `(reset)` (counted in `<script>.resets`), and `(exit)`.
    #[cfg(unix)]
    struct MockZ3 {
        path: std::path::PathBuf,
    }

    #[cfg(unix)]
    impl MockZ3 {
        fn new(check_sat_action: &str, reason: &str) -> Self {
            use std::os::unix::fs::PermissionsExt;
            use std::sync::atomic::{AtomicUsize, Ordering};

            static NEXT: AtomicUsize = AtomicUsize::new(0);
            let path = std::env::temp_dir().join(format!(
                "kayo-mock-z3-{}-{}.sh",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            let script = format!(
                r#"#!/bin/sh
while IFS= read -r line; do
  case "$line" in
    "(check-sat)") {check_sat_action} ;;
    "(get-info :reason-unknown)") printf '%s\n' '(:reason-unknown "{reason}")' ;;
    '(echo "'*) n=${{line#'(echo "'}}; n=${{n%'")'}}; printf '%s\n' "$n" ;;
    "(reset)") echo r >> "$0.resets" ;;
    "(exit)") exit 0 ;;
  esac
done
"#
            );
            std::fs::write(&path, script).expect("write mock z3");
            std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755))
                .expect("make mock z3 executable");
            Self { path }
        }

        fn config(&self) -> SubprocessSmtConfig {
            SubprocessSmtConfig::z3(&self.path)
        }

        fn resets(&self) -> usize {
            std::fs::read_to_string(self.resets_path()).map_or(0, |s| s.lines().count())
        }

        fn resets_path(&self) -> std::path::PathBuf {
            let mut name = self.path.clone().into_os_string();
            name.push(".resets");
            name.into()
        }
    }

    #[cfg(unix)]
    impl Drop for MockZ3 {
        fn drop(&mut self) {
            let _ = std::fs::remove_file(&self.path);
            let _ = std::fs::remove_file(self.resets_path());
        }
    }

    #[cfg(unix)]
    #[test]
    fn pooled_mock_z3_reuses_reset_processes() {
        let mock = MockZ3::new("printf 'unsat\\n'", "");
        let factory = SubprocessSmtFactory::new(mock.config()).with_worker_pool(2);
        assert!(factory.is_pooled());
        let mut idle_after_each = Vec::new();
        for _ in 0..3 {
            let mut session = factory.new_scoped_session(1_000).expect("session");
            session.push().expect("push");
            assert_eq!(session.check_sat().expect("check"), SmtSatResult::Unsat);
            session.pop().expect("pop");
            drop(session);
            idle_after_each.push(factory.idle_workers());
        }
        assert_eq!(factory.sessions_spawned(), 1, "one process serves every call");
        assert_eq!(factory.workers_reused(), 2);
        assert_eq!(idle_after_each, vec![1, 1, 1]);
        assert_eq!(mock.resets(), 2, "each reuse sends `(reset)` first");

        let unpooled = SubprocessSmtFactory::new(SubprocessSmtConfig::custom("sh", vec![]))
            .with_worker_pool(4);
        assert!(!unpooled.is_pooled(), "pooling is Z3-only");
    }

    #[cfg(unix)]
    #[test]
    fn pooled_mock_z3_classifies_unknown_reasons_and_keeps_worker() {
        for (reason, expected) in [
            ("max. resource limit exceeded", UnknownReason::ResourceLimit),
            ("(incomplete quantifiers)", UnknownReason::Incomplete),
            ("timeout", UnknownReason::Timeout),
            ("smt tactic failed", UnknownReason::Unspecified),
        ] {
            let mock = MockZ3::new("printf 'unknown\\n'", reason);
            let factory = SubprocessSmtFactory::new(mock.config()).with_worker_pool(1);
            let mut session = factory.new_scoped_session(1_000).expect("session");
            assert_eq!(
                session.check_sat().expect("check"),
                SmtSatResult::Unknown(expected),
                "{reason}"
            );
            drop(session);
            assert_eq!(factory.idle_workers(), 1, "an unknown answer is not a protocol error");
        }
    }

    #[cfg(unix)]
    #[test]
    fn pooled_mock_z3_discards_desynchronized_or_failed_processes() {
        let mock = MockZ3::new("printf 'sat\\nstray\\n'", "");
        let factory = SubprocessSmtFactory::new(mock.config()).with_worker_pool(2);
        for round in 1..=2 {
            let mut session = factory.new_scoped_session(1_000).expect("session");
            let err = session.check_sat().expect_err("stray output inside a frame is fatal");
            assert!(err.to_string().contains("stray"), "{err}");
            drop(session);
            assert_eq!(factory.idle_workers(), 0, "desynchronized process is never pooled");
            assert_eq!(factory.sessions_spawned(), round);
        }
        assert_eq!(factory.workers_reused(), 0);

        let garbage = MockZ3::new("printf 'maybe\\n'", "");
        let factory = SubprocessSmtFactory::new(garbage.config()).with_worker_pool(2);
        let mut session = factory.new_scoped_session(1_000).expect("session");
        assert!(session.check_sat().is_err());
        drop(session);
        assert_eq!(factory.idle_workers(), 0);
    }

    #[cfg(unix)]
    #[test]
    fn parent_deadline_expires_hung_solver_without_pooling_it() {
        use super::SubprocessSmtSession;

        let mock = MockZ3::new("sleep 30", "");
        let config = mock.config().with_timeout_ms(Some(50));
        let started = std::time::Instant::now();
        let mut session = SubprocessSmtSession::spawn(&config, None, None).expect("spawn");
        assert_eq!(
            session.check_sat().expect("deadline yields unknown"),
            SmtSatResult::Unknown(UnknownReason::Timeout)
        );
        assert!(session.is_expired());
        session.push().expect("push after expiry");
        session.assert_formula(&Predicate::truth()).expect("assert after expiry");
        assert_eq!(
            session.check_sat().expect("expired session"),
            SmtSatResult::Unknown(UnknownReason::Timeout)
        );
        session.pop().expect("pop after expiry");
        drop(session);
        assert!(started.elapsed() < std::time::Duration::from_secs(10));

        let factory = SubprocessSmtFactory::new(config).with_worker_pool(2);
        let mut pooled = factory.new_scoped_session(1_000).expect("session");
        assert_eq!(
            pooled.check_sat().expect("deadline"),
            SmtSatResult::Unknown(UnknownReason::Timeout)
        );
        drop(pooled);
        assert_eq!(factory.idle_workers(), 0, "timed-out process is discarded");
    }

    #[test]
    fn live_z3_pooled_and_fresh_workers_agree() {
        let Some(config) = live_z3_or_skip() else {
            return;
        };
        let s = TestSymbols::build();
        let x = Term::element_variable(0, s.sort_int);
        let y = Term::element_variable(1, s.sort_int);
        let b = Term::element_variable(0, s.sort_bool);
        let zero = Term::int_literal(s.sort_int, 0_i64);
        let ten = Term::int_literal(s.sort_int, 10_i64);
        let tt = Term::bool_literal(s.sort_bool, true);
        let gt = |l: &Term, r: &Term| {
            Predicate::equals(Term::application(s.int_gt.clone(), [l.clone(), r.clone()]), tt.clone())
        };
        let sum = Term::application(s.int_add.clone(), [x.clone(), y.clone()]);
        let queries = vec![
            (Predicate::and([gt(&x, &zero), gt(&y, &zero)]), gt(&sum, &zero)),
            (gt(&x, &zero), gt(&x, &ten)),
            (Predicate::truth(), Predicate::equals(b.clone(), tt.clone())),
            (gt(&x, &zero), gt(&sum, &y)),
            (Predicate::equals(b, tt.clone()), gt(&x, &x)),
            (Predicate::and([gt(&x, &zero), gt(&y, &zero)]), gt(&sum, &zero)),
        ];

        let decider_for = |factory: &Arc<SubprocessSmtFactory>| {
            ValidityDecider::new(
                s.table.epoch(),
                SmtMode::Z3 {
                    rlimit: 370_000,
                    timeout_ms: None,
                },
                Arc::clone(factory) as Arc<dyn SmtSolverFactory>,
                16,
            )
        };
        let base = config.with_rlimit(370_000);
        let fresh = Arc::new(
            SubprocessSmtFactory::new(base.clone()).with_symbol_table(Arc::new(s.table.clone())),
        );
        let pooled = Arc::new(
            SubprocessSmtFactory::new(base)
                .with_symbol_table(Arc::new(s.table.clone()))
                .with_worker_pool(1),
        );
        let mut fresh_decider = decider_for(&fresh);
        let mut pooled_decider = decider_for(&pooled);

        let mut fresh_outcomes = Vec::new();
        let mut pooled_outcomes = Vec::new();
        for (premise, goal) in &queries {
            fresh_outcomes.push(fresh_decider.decide_validity_uncached(premise, goal).expect("fresh"));
            pooled_outcomes.push(pooled_decider.decide_validity_uncached(premise, goal).expect("pooled"));
        }
        assert_eq!(pooled_outcomes, fresh_outcomes);
        assert_eq!(
            fresh_outcomes,
            vec![
                SmtOutcome::Valid,
                SmtOutcome::Invalid,
                SmtOutcome::Invalid,
                SmtOutcome::Valid,
                SmtOutcome::Invalid,
                SmtOutcome::Valid,
            ]
        );
        let solver_calls = u64::try_from(queries.len()).expect("small");
        assert_eq!(fresh.sessions_spawned(), solver_calls);
        assert_eq!(pooled.sessions_spawned(), 1, "re-declaring v_0 at a new sort needs `(reset)`");
        assert_eq!(pooled.workers_reused(), solver_calls - 1);
    }
}
