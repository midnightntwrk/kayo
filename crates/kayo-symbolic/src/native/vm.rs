//! Strictly-symbolic (`C-01`) register bytecode VM for compiled rewrite & equation rules (`WB-01`).
//!
//! Compiles eligible [`CompiledRule`] instances (trivial `requires`/`ensures`, non-collection
//! structural `lhs`, closed `rhs`, zero held-invalid DVs) into a flat non-recursive register
//! bytecode program avoiding per-step `FxHashMap` substitutions and intermediate RHS tree walks.
//!
//! Soundness contract:
//! - Every symbolic ambiguity (variables in subject position, non-constructor subjects where
//!   equations could reduce, transitivity injections, symbolic non-linear variable comparisons)
//!   returns [`VmExec::Fallback`] so the canonical tree-walking matcher/simplifier takes over.
//! - `CallHook` and `Construct` opcodes preserve bottom collapse, `HookEval::ResultWithGuard`,
//!   `PollTracker` poll & memory accounting, `CoverageCollector` hook-poll recording, and
//!   `MAY_CONTAIN_HELD_INVALID_DV` safety.

use kayo_hooks::{HookId, descriptor};
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

use crate::external_hooks::ExternalHookRegistry;
use crate::native::hooks_eval::{HookEval, eval_pure_hook_with_budget, hook_work_cost};
use crate::native::index::CompiledRule;
use crate::native::predicate::Predicate;
use crate::native::simplify::{CoverageCollector, PollTracker, SimplifyHalt};
use crate::native::symbol::{SortId, Symbol, SymbolId, SymbolTable};
use crate::native::term::{Term, TermKind};
use crate::request::StopReason;

/// Single pattern-matching instruction operating on flat register slots.
#[derive(Clone, Debug, PartialEq, Eq)]
enum MatchOp {
    /// Verify `regs[reg]` is an application of `symbol_id` with `arity` args and bind its children
    /// to `regs[first_child_reg .. first_child_reg + arity]`.
    App {
        reg: u16,
        symbol_id: SymbolId,
        arity: u16,
        first_child_reg: u16,
    },
    /// Verify `regs[reg]` is `inj{from_sort, to_sort}(child)` and bind `child` into `inner_reg`.
    Inj {
        reg: u16,
        from_sort: SortId,
        to_sort: SortId,
        inner_reg: u16,
    },
    /// Verify `regs[reg]` has exact sort `expected_sort` (used for bound variable slots).
    Sort { reg: u16, expected_sort: SortId },
    /// Verify `regs[reg]` structurally equals constant `expected`.
    Const { reg: u16, expected: Term },
    /// Verify non-linear repeated pattern variable bindings `regs[reg_a]` and `regs[reg_b]` agree.
    VarEq { reg_a: u16, reg_b: u16 },
}

/// Build-phase operand: a borrowed match-file binding or an owned build-file value.
///
/// Build ops only ever write the build file, so a synthesized term can never clobber a binding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Operand {
    Match(u16),
    Build(u16),
}

/// Single RHS synthesis / inline pure-hook evaluation instruction.
#[derive(Clone, Debug, PartialEq, Eq)]
enum BuildOp {
    /// Load a ground constant term into `build[dst]`.
    LoadConst { dst: u16, term: Term },
    /// Construct `Term::application(symbol, args)` with strict bottom collapse.
    Construct {
        dst: u16,
        symbol: Symbol,
        args: Box<[Operand]>,
    },
    /// Construct `Term::injection(from, to, arg)` with strict bottom collapse.
    ConstructInj {
        dst: u16,
        from: SortId,
        to: SortId,
        arg: Operand,
    },
    /// Evaluate pure builtin `hook_id` inline when arguments are simplified and free of held-invalid
    /// DVs, preserving bottom collapse, `ResultWithGuard`, poll accounting, and symbolic residuals.
    CallHook {
        dst: u16,
        hook_id: HookId,
        symbol: Symbol,
        args: Box<[Operand]>,
    },
}

const MATCH_REGS_INLINE: usize = 16;
const BUILD_REGS_INLINE: usize = 8;

type MatchRegs<'s> = SmallVec<[Option<&'s Term>; MATCH_REGS_INLINE]>;
type BuildRegs = SmallVec<[Option<Term>; BUILD_REGS_INLINE]>;

fn load_operand(op: Operand, mregs: &[Option<&Term>], bregs: &[Option<Term>]) -> Option<Term> {
    match op {
        Operand::Match(r) => mregs.get(usize::from(r)).copied().flatten().cloned(),
        Operand::Build(r) => bregs.get(usize::from(r)).cloned().flatten(),
    }
}

fn operand_simplified(op: Operand, msimp: &[bool], bsimp: &[bool]) -> bool {
    match op {
        Operand::Match(r) => msimp.get(usize::from(r)).copied().unwrap_or(false),
        Operand::Build(r) => bsimp.get(usize::from(r)).copied().unwrap_or(false),
    }
}

/// Compiled flat register bytecode program for one [`CompiledRule`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuleProgram {
    match_ops: Box<[MatchOp]>,
    build_ops: Box<[BuildOp]>,
    result: Operand,
    match_regs: u16,
    build_regs: u16,
}

/// Outcome of executing a [`RuleProgram`] against a candidate subject term.
#[derive(Debug)]
pub enum VmExec {
    /// Subject definitely does not match the rule's left-hand side.
    NoMatch,
    /// Subject matched and RHS synthesized cleanly (plus any `ResultWithGuard` path guards).
    Matched {
        /// Resulting term (may still contain non-hook function applications for the outer loop).
        term: Term,
        /// Additional path-condition guards emitted by inline `CallHook` evaluations.
        guards: Vec<Predicate>,
    },
    /// Rule fired and collapsed cleanly to `\bottom{sort}()`.
    Bottom(SortId),
    /// Symbolic ambiguity or unsupported condition encountered; fall back to tree-walking matcher.
    Fallback,
    /// Execution halted due to poll/memory budget or host refusal.
    Halt(SimplifyHalt),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Position {
    Root,
    Nested,
}

impl Position {
    fn admits_decomposition(self, symbol: &Symbol) -> bool {
        match self {
            Self::Root => true,
            Self::Nested => symbol.is_pure_constructor() || symbol.is_injective(),
        }
    }
}

struct Compiler {
    match_ops: Vec<MatchOp>,
    build_ops: Vec<BuildOp>,
    var_regs: FxHashMap<(u32, SortId), u16>,
    next_reg: u16,
    next_build_reg: u16,
}

impl Compiler {
    fn alloc_reg(&mut self) -> Option<u16> {
        let r = self.next_reg;
        self.next_reg = self.next_reg.checked_add(1)?;
        Some(r)
    }

    fn alloc_build_reg(&mut self) -> Option<u16> {
        let r = self.next_build_reg;
        self.next_build_reg = self.next_build_reg.checked_add(1)?;
        Some(r)
    }

    fn alloc_contiguous(&mut self, count: usize) -> Option<u16> {
        let count_u16 = u16::try_from(count).ok()?;
        let start = self.next_reg;
        self.next_reg = self.next_reg.checked_add(count_u16)?;
        Some(start)
    }

    #[expect(clippy::too_many_lines, reason = "LHS pattern bytecode compiler handles all matchable TermKind variants")]
    fn compile_lhs(&mut self, pat: &Term, reg: u16, pos: Position) -> bool {
        if pat.may_contain_held_invalid_dv() || pat.contains_overloaded() {
            return false;
        }
        match pat.kind() {
            TermKind::Variable {
                id,
                sort,
                is_set: false,
            } => {
                if let Some(&prev_reg) = self.var_regs.get(&(*id, *sort)) {
                    self.match_ops.push(MatchOp::Sort {
                        reg,
                        expected_sort: *sort,
                    });
                    self.match_ops.push(MatchOp::VarEq {
                        reg_a: prev_reg,
                        reg_b: reg,
                    });
                } else {
                    self.match_ops.push(MatchOp::Sort {
                        reg,
                        expected_sort: *sort,
                    });
                    self.var_regs.insert((*id, *sort), reg);
                }
                true
            }
            TermKind::Bool(_) | TermKind::Int(_) | TermKind::String(_) | TermKind::Bytes(_) => {
                self.match_ops.push(MatchOp::Const {
                    reg,
                    expected: pat.clone(),
                });
                true
            }
            TermKind::Application { symbol, args } => {
                // Collection/hooked symbols in LHS require AC/collection matching in `matcher.rs`.
                if symbol.hook().is_some() || symbol.is_overloaded() {
                    return false;
                }
                if !pos.admits_decomposition(symbol) {
                    return false;
                }
                let Some(arity) = u16::try_from(args.len()).ok() else {
                    return false;
                };
                let Some(first_child_reg) = self.alloc_contiguous(args.len()) else {
                    return false;
                };
                self.match_ops.push(MatchOp::App {
                    reg,
                    symbol_id: symbol.id(),
                    arity,
                    first_child_reg,
                });
                for (i, child) in args.iter().enumerate() {
                    let child_reg = first_child_reg + u16::try_from(i).expect("fits in u16");
                    if !self.compile_lhs(child, child_reg, Position::Nested) {
                        return false;
                    }
                }
                true
            }
            TermKind::Injection { from, to, child } => {
                let Some(inner_reg) = self.alloc_reg() else {
                    return false;
                };
                self.match_ops.push(MatchOp::Inj {
                    reg,
                    from_sort: *from,
                    to_sort: *to,
                    inner_reg,
                });
                self.compile_lhs(child, inner_reg, Position::Nested)
            }
            TermKind::As {
                var_id,
                sort,
                pattern,
            } => {
                if let Some(&prev_reg) = self.var_regs.get(&(*var_id, *sort)) {
                    self.match_ops.push(MatchOp::Sort {
                        reg,
                        expected_sort: *sort,
                    });
                    self.match_ops.push(MatchOp::VarEq {
                        reg_a: prev_reg,
                        reg_b: reg,
                    });
                } else {
                    self.match_ops.push(MatchOp::Sort {
                        reg,
                        expected_sort: *sort,
                    });
                    self.var_regs.insert((*var_id, *sort), reg);
                }
                self.compile_lhs(pattern, reg, pos)
            }
            TermKind::DomainValue { .. }
            | TermKind::Variable { is_set: true, .. }
            | TermKind::BuiltinList { .. }
            | TermKind::BuiltinSet { .. }
            | TermKind::BuiltinMap { .. }
            | TermKind::Bottom { .. } => false,
        }
    }

    fn compile_rhs(&mut self, rhs: &Term) -> Option<Operand> {
        if rhs.may_contain_held_invalid_dv() {
            return None;
        }
        // Any ground constructor-like literal subterm loads in 1 instruction.
        if rhs.is_ground() && rhs.is_constructor_like() && !rhs.has_builtin_collection() {
            let dst = self.alloc_build_reg()?;
            self.build_ops.push(BuildOp::LoadConst {
                dst,
                term: rhs.clone(),
            });
            return Some(Operand::Build(dst));
        }
        match rhs.kind() {
            TermKind::Variable {
                id,
                sort,
                is_set: false,
            } => self.var_regs.get(&(*id, *sort)).copied().map(Operand::Match),
            TermKind::Bool(_)
            | TermKind::Int(_)
            | TermKind::String(_)
            | TermKind::Bytes(_)
            | TermKind::DomainValue { .. } => {
                let dst = self.alloc_build_reg()?;
                self.build_ops.push(BuildOp::LoadConst {
                    dst,
                    term: rhs.clone(),
                });
                Some(Operand::Build(dst))
            }
            TermKind::Injection { from, to, child } => {
                let arg = self.compile_rhs(child)?;
                let dst = self.alloc_build_reg()?;
                self.build_ops.push(BuildOp::ConstructInj {
                    dst,
                    from: *from,
                    to: *to,
                    arg,
                });
                Some(Operand::Build(dst))
            }
            TermKind::Application { symbol, args } => {
                let mut arg_regs = Vec::with_capacity(args.len());
                for arg in args {
                    arg_regs.push(self.compile_rhs(arg)?);
                }
                let dst = self.alloc_build_reg()?;
                if let Some(hook_id) = symbol.hook()
                    && descriptor(hook_id)
                        .is_some_and(|d| d.is_pure() && usize::from(d.arity) == arg_regs.len())
                {
                    self.build_ops.push(BuildOp::CallHook {
                        dst,
                        hook_id,
                        symbol: symbol.clone(),
                        args: arg_regs.into_boxed_slice(),
                    });
                } else {
                    self.build_ops.push(BuildOp::Construct {
                        dst,
                        symbol: symbol.clone(),
                        args: arg_regs.into_boxed_slice(),
                    });
                }
                Some(Operand::Build(dst))
            }
            TermKind::Variable { is_set: true, .. }
            | TermKind::BuiltinList { .. }
            | TermKind::BuiltinSet { .. }
            | TermKind::BuiltinMap { .. }
            | TermKind::As { .. }
            | TermKind::Bottom { .. } => None,
        }
    }
}

impl RuleProgram {
    /// Compiles an eligible [`CompiledRule`] into flat register bytecode, returning `None` for
    /// rules with side conditions, collection patterns, unbound RHS variables, or held-invalid DVs.
    #[must_use]
    pub fn compile(rule: &CompiledRule) -> Option<Self> {
        if !rule.requires.is_true() || !rule.ensures.is_true() || rule.is_self_equation {
            return None;
        }
        let mut compiler = Compiler {
            match_ops: Vec::new(),
            build_ops: Vec::new(),
            var_regs: FxHashMap::default(),
            next_reg: 1, // match reg 0 holds the root subject term
            next_build_reg: 0,
        };
        if !compiler.compile_lhs(&rule.lhs, 0, Position::Root) {
            return None;
        }
        let result = compiler.compile_rhs(&rule.rhs)?;
        Some(Self {
            match_ops: compiler.match_ops.into_boxed_slice(),
            build_ops: compiler.build_ops.into_boxed_slice(),
            result,
            match_regs: compiler.next_reg,
            build_regs: compiler.next_build_reg,
        })
    }

    /// Returns `(match_regs, build_regs)` register file sizes.
    #[cfg(test)]
    const fn register_files(&self) -> (u16, u16) {
        (self.match_regs, self.build_regs)
    }

    /// Executes this compiled rule program against `subject`.
    ///
    /// When `subject_is_simplified` is `true`, inline `CallHook` instructions evaluate pure hooks
    /// directly whenever their arguments are simplified and free of held-invalid DVs.
    #[expect(
        clippy::too_many_lines,
        reason = "flat register VM dispatch loop handling match ops and build/CallHook ops"
    )]
    pub fn try_execute<'s>(
        &self,
        subject: &'s Term,
        subject_is_simplified: bool,
        table: &SymbolTable,
        external_hooks: Option<&ExternalHookRegistry>,
        polls: &mut PollTracker,
        coverage: &mut CoverageCollector,
    ) -> VmExec {
        // O(1) bitfield preflight: overloaded symbols require coercion matching.
        // Non-ceil-free children are checked per bound slot (`MatchOp::Sort`), not on the root
        // function application itself (since partial function heads have `!is_ceil_free()`).
        if subject.contains_overloaded() {
            return VmExec::Fallback;
        }
        let n = usize::from(self.match_regs);
        let mut regs: MatchRegs<'s> = SmallVec::from_elem(None, n);
        let mut simplified: SmallVec<[bool; MATCH_REGS_INLINE]> = SmallVec::from_elem(false, n);
        regs[0] = Some(subject);
        simplified[0] = subject_is_simplified;

        // --- Phase 1: Match ---
        for op in &self.match_ops {
            match op {
                MatchOp::App {
                    reg,
                    symbol_id,
                    arity,
                    first_child_reg,
                } => {
                    let Some(cur) = regs[usize::from(*reg)] else {
                        return VmExec::Fallback;
                    };
                    match cur.kind() {
                        TermKind::Application { symbol, args } => {
                            if symbol.id() == *symbol_id && args.len() == usize::from(*arity) {
                                let child_simp = simplified[usize::from(*reg)];
                                for (i, child) in args.iter().enumerate() {
                                    let slot = usize::from(*first_child_reg) + i;
                                    regs[slot] = Some(child);
                                    simplified[slot] = child_simp;
                                }
                            } else if symbol.is_pure_constructor() {
                                return VmExec::NoMatch;
                            } else {
                                // Non-constructor application could match symbolically or reduce.
                                return VmExec::Fallback;
                            }
                        }
                        TermKind::Variable { .. }
                        | TermKind::BuiltinList { .. }
                        | TermKind::BuiltinSet { .. }
                        | TermKind::BuiltinMap { .. } => return VmExec::Fallback,
                        _ if cur.is_constructor_like() => return VmExec::NoMatch,
                        _ => return VmExec::Fallback,
                    }
                }
                MatchOp::Inj {
                    reg,
                    from_sort,
                    to_sort,
                    inner_reg,
                } => {
                    let Some(cur) = regs[usize::from(*reg)] else {
                        return VmExec::Fallback;
                    };
                    match cur.kind() {
                        TermKind::Injection { from, to, child } => {
                            if from == from_sort && to == to_sort {
                                regs[usize::from(*inner_reg)] = Some(child);
                                simplified[usize::from(*inner_reg)] = simplified[usize::from(*reg)];
                            } else {
                                // Subsort transitivity or sort mismatch: defer to full matcher.
                                return VmExec::Fallback;
                            }
                        }
                        TermKind::Variable { .. }
                        | TermKind::BuiltinList { .. }
                        | TermKind::BuiltinSet { .. }
                        | TermKind::BuiltinMap { .. } => return VmExec::Fallback,
                        _ if cur.is_constructor_like() => return VmExec::NoMatch,
                        _ => return VmExec::Fallback,
                    }
                }
                MatchOp::Sort { reg, expected_sort } => {
                    let Some(cur) = regs[usize::from(*reg)] else {
                        return VmExec::Fallback;
                    };
                    if cur.sort() != *expected_sort {
                        return VmExec::NoMatch;
                    }
                    if !cur.is_ceil_free() {
                        return VmExec::Fallback;
                    }
                }
                MatchOp::Const { reg, expected } => {
                    let Some(cur) = regs[usize::from(*reg)] else {
                        return VmExec::Fallback;
                    };
                    if cur == expected {
                        continue;
                    }
                    if cur.is_ground()
                        && cur.is_constructor_like()
                        && !cur.has_builtin_collection()
                        && !expected.has_builtin_collection()
                    {
                        return VmExec::NoMatch;
                    }
                    return VmExec::Fallback;
                }
                MatchOp::VarEq { reg_a, reg_b } => {
                    let (Some(a), Some(b)) = (regs[usize::from(*reg_a)], regs[usize::from(*reg_b)])
                    else {
                        return VmExec::Fallback;
                    };
                    if a == b {
                        continue;
                    }
                    if a.is_ground()
                        && b.is_ground()
                        && a.is_constructor_like()
                        && b.is_constructor_like()
                    {
                        return VmExec::NoMatch;
                    }
                    return VmExec::Fallback;
                }
            }
        }

        // --- Phase 2: Build + Inline Pure Hook Execution ---
        let mut guards: Vec<Predicate> = Vec::new();
        let profiling = coverage.is_profiling();
        let nb = usize::from(self.build_regs);
        let mut bregs: BuildRegs = SmallVec::from_elem(None, nb);
        let mut bsimp: SmallVec<[bool; BUILD_REGS_INLINE]> = SmallVec::from_elem(false, nb);
        for op in &self.build_ops {
            match op {
                BuildOp::LoadConst { dst, term } => {
                    bregs[usize::from(*dst)] = Some(term.clone());
                    bsimp[usize::from(*dst)] = term.is_constructor_like() || term.is_evaluated();
                }
                BuildOp::ConstructInj { dst, from, to, arg } => {
                    let Some(child) = load_operand(*arg, &regs, &bregs) else {
                        return VmExec::Fallback;
                    };
                    if matches!(child.kind(), TermKind::Bottom { .. }) {
                        return VmExec::Bottom(*to);
                    }
                    let built = if table.inj_collapse_enabled() {
                        match child.kind() {
                            TermKind::Injection {
                                from: inner_from,
                                to: inner_to,
                                child: inner_child,
                            } if inner_to == from => {
                                if inner_from == to {
                                    inner_child.clone()
                                } else {
                                    Term::injection(*inner_from, *to, inner_child.clone())
                                }
                            }
                            _ if from == to => child,
                            _ => Term::injection(*from, *to, child),
                        }
                    } else {
                        Term::injection(*from, *to, child)
                    };
                    bregs[usize::from(*dst)] = Some(built);
                    bsimp[usize::from(*dst)] = operand_simplified(*arg, &simplified, &bsimp);
                }
                BuildOp::Construct { dst, symbol, args } => {
                    let mut arg_terms = Vec::with_capacity(args.len());
                    let mut all_simp = true;
                    for &areg in args {
                        let Some(v) = load_operand(areg, &regs, &bregs) else {
                            return VmExec::Fallback;
                        };
                        if matches!(v.kind(), TermKind::Bottom { .. }) {
                            return VmExec::Bottom(symbol.result_sort());
                        }
                        all_simp &= operand_simplified(areg, &simplified, &bsimp);
                        arg_terms.push(v);
                    }
                    let built = Term::application(symbol.clone(), arg_terms);
                    bregs[usize::from(*dst)] = Some(built);
                    bsimp[usize::from(*dst)] = symbol.is_constructor() && all_simp;
                }
                BuildOp::CallHook {
                    dst,
                    hook_id,
                    symbol,
                    args,
                } => {
                    let mut arg_terms = Vec::with_capacity(args.len());
                    let mut all_simp = true;
                    let mut any_held_invalid = false;
                    for &areg in args {
                        let Some(v) = load_operand(areg, &regs, &bregs) else {
                            return VmExec::Fallback;
                        };
                        if matches!(v.kind(), TermKind::Bottom { .. }) {
                            return VmExec::Bottom(symbol.result_sort());
                        }
                        all_simp &= operand_simplified(areg, &simplified, &bsimp);
                        any_held_invalid |= v.may_contain_held_invalid_dv();
                        arg_terms.push(v);
                    }
                    let ext_override = external_hooks.is_some_and(|reg| {
                        symbol
                            .hook_name()
                            .is_some_and(|name| reg.contains(name))
                    });
                    if profiling || !all_simp || any_held_invalid || ext_override {
                        let built = Term::application(symbol.clone(), arg_terms);
                        bregs[usize::from(*dst)] = Some(built);
                        bsimp[usize::from(*dst)] = false;
                        continue;
                    }
                    let extra_polls = descriptor(*hook_id).map_or(0, |desc| {
                        if desc.is_pure() && usize::from(desc.arity) == arg_terms.len() {
                            hook_work_cost(desc.canonical_name, &arg_terms)
                        } else {
                            0
                        }
                    });
                    let charged = 1_u64.saturating_add(extra_polls);
                    if let Err(reason) = polls.charge_polls(charged) {
                        return VmExec::Halt(SimplifyHalt::Stop(reason));
                    }
                    coverage.record_hook_polls(symbol.id(), charged);
                    match eval_pure_hook_with_budget(
                        *hook_id,
                        symbol,
                        &arg_terms,
                        table,
                        Some(&mut *polls),
                    ) {
                        HookEval::Result(reduced) => {
                            if matches!(reduced.kind(), TermKind::Bottom { .. }) {
                                return VmExec::Bottom(reduced.sort());
                            }
                            let is_simp = reduced.is_constructor_like() || reduced.is_evaluated();
                            bregs[usize::from(*dst)] = Some(reduced);
                            bsimp[usize::from(*dst)] = is_simp;
                        }
                        HookEval::ResultWithGuard(reduced, guard) => {
                            if guard.is_false() || matches!(reduced.kind(), TermKind::Bottom { .. }) {
                                return VmExec::Bottom(symbol.result_sort());
                            }
                            if !guard.is_true() {
                                guards.push(guard);
                            }
                            let is_simp = reduced.is_constructor_like() || reduced.is_evaluated();
                            bregs[usize::from(*dst)] = Some(reduced);
                            bsimp[usize::from(*dst)] = is_simp;
                        }
                        HookEval::Bottom(sort) => return VmExec::Bottom(sort),
                        HookEval::Symbolic => {
                            let built = Term::application(symbol.clone(), arg_terms);
                            bregs[usize::from(*dst)] = Some(built);
                            bsimp[usize::from(*dst)] = false;
                        }
                        HookEval::HostRefused(detail) => {
                            polls.record_stop_with_detail(StopReason::HostRefused, detail);
                            return VmExec::Halt(SimplifyHalt::Stop(StopReason::HostRefused));
                        }
                        HookEval::MemoryLimit(detail) => {
                            polls.record_stop_with_detail(StopReason::MemoryLimit, detail);
                            return VmExec::Halt(SimplifyHalt::Stop(StopReason::MemoryLimit));
                        }
                    }
                }
            }
        }

        let final_term = match self.result {
            Operand::Match(r) => regs[usize::from(r)].cloned(),
            Operand::Build(r) => bregs[usize::from(r)].take(),
        };
        let Some(final_term) = final_term else {
            return VmExec::Fallback;
        };
        VmExec::Matched {
            term: final_term,
            guards,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::native::index::RuleId;
    use crate::native::matcher::{
        MatchOutcome, apply_substitution, match_term_all_tracked, match_term_tracked,
    };
    use crate::native::symbol::{DefinitionEpoch, SymbolFlags};
    use crate::request::{CoverageConfig, ExecutionBudget, TheoryKind};
    use kayo_hooks::lookup_hook;

    struct RefinementFixture {
        table: SymbolTable,
        s: SortId,
        c0: Symbol,
        c1: Symbol,
        p2: Symbol,
        k: Symbol,
        f: Symbol,
        g: Symbol,
        top: Symbol,
    }

    impl RefinementFixture {
        #[expect(clippy::many_single_char_names, reason = "compact test fixture sort/symbol names")]
        fn new() -> Self {
            let mut table = SymbolTable::new(DefinitionEpoch::new(7));
            let s = table.intern_sort("SortS").id();
            let t = table.intern_sort("SortT").id();
            let c0 = table.intern_symbol("Lblc0", &[], s, SymbolFlags::CONSTRUCTOR, None);
            let c1 = table.intern_symbol("Lblc1", &[s], s, SymbolFlags::CONSTRUCTOR, None);
            let p2 = table.intern_symbol("Lblp2", &[s, s], s, SymbolFlags::CONSTRUCTOR, None);
            let k = table.intern_symbol(
                "Lblk",
                &[s],
                s,
                SymbolFlags::CONSTRUCTOR | SymbolFlags::FUNCTION,
                None,
            );
            let f = table.intern_symbol("Lblf", &[s], s, SymbolFlags::FUNCTION, None);
            let g = table.intern_symbol(
                "Lblg",
                &[s],
                s,
                SymbolFlags::FUNCTION | SymbolFlags::INJECTIVE | SymbolFlags::FUNCTIONAL,
                None,
            );
            let top = table.intern_symbol("Lbltop", &[s], t, SymbolFlags::CONSTRUCTOR, None);
            Self {
                table,
                s,
                c0,
                c1,
                p2,
                k,
                f,
                g,
                top,
            }
        }

        fn app(symbol: &Symbol, args: Vec<Term>) -> Term {
            Term::application(symbol.clone(), args)
        }

        fn c0(&self) -> Term {
            Self::app(&self.c0, Vec::new())
        }

        fn var(&self, id: u32) -> Term {
            Term::element_variable(id, self.s)
        }

        fn top(&self, inner: Term) -> Term {
            Self::app(&self.top, vec![inner])
        }

        fn close_once(&self, xs: &[Term], pair_leaves: Option<&[Term]>) -> Vec<Term> {
            let mut out = xs.to_vec();
            for head in [&self.c1, &self.k, &self.f, &self.g] {
                for x in xs {
                    out.push(Self::app(head, vec![x.clone()]));
                }
            }
            if let Some(leaves) = pair_leaves {
                for a in leaves {
                    for b in leaves {
                        out.push(Self::app(&self.p2, vec![a.clone(), b.clone()]));
                    }
                }
            }
            out
        }

        fn rule(lhs: Term, rhs: Term) -> CompiledRule {
            CompiledRule::new(RuleId::new(0), TheoryKind::Rewrite, lhs, rhs)
        }

        fn vm(&self, prog: &RuleProgram, subject: &Term) -> VmExec {
            let mut polls = PollTracker::new(ExecutionBudget::default());
            let mut cov = CoverageCollector::new(CoverageConfig::default());
            prog.try_execute(subject, false, &self.table, None, &mut polls, &mut cov)
        }

        fn tree(&self, lhs: &Term, subject: &Term) -> Vec<MatchOutcome> {
            let mut polls = PollTracker::new(ExecutionBudget::default());
            match_term_all_tracked(lhs, subject, &self.table, &mut polls)
                .expect("unbounded match")
                .into_iter()
                .filter(|o| !matches!(o, MatchOutcome::NoMatch))
                .collect()
        }
    }

    #[test]
    fn vm_refines_tree_matcher_exhaustive() {
        let fx = RefinementFixture::new();
        let leaves = [fx.c0(), fx.var(1), fx.var(2)];
        let level1 = fx.close_once(&leaves, Some(&leaves));
        let patterns = fx.close_once(&level1, None);
        let subj_leaves = [fx.c0(), fx.var(100)];
        let mut subjects = fx.close_once(&subj_leaves, Some(&subj_leaves));
        subjects = fx.close_once(&subjects, None);
        subjects = fx.close_once(&subjects, None);

        let (mut total, mut no_match, mut matched) = (0_usize, 0_usize, 0_usize);
        for p in &patterns {
            let lhs = fx.top(p.clone());
            let rule = RefinementFixture::rule(lhs.clone(), p.clone());
            let Some(prog) = RuleProgram::compile(&rule) else {
                continue;
            };
            for s in &subjects {
                let subj = fx.top(s.clone());
                total += 1;
                let tree = fx.tree(&lhs, &subj);
                match fx.vm(&prog, &subj) {
                    VmExec::NoMatch => {
                        no_match += 1;
                        assert!(tree.is_empty(), "VM NoMatch, tree {tree:?}: {lhs:?} vs {subj:?}");
                    }
                    VmExec::Matched { term, guards } => {
                        matched += 1;
                        assert!(guards.is_empty());
                        let [
                            MatchOutcome::Matched {
                                substitution,
                                side_condition,
                            },
                        ] = tree.as_slice()
                        else {
                            panic!("VM Matched, tree {tree:?}: {lhs:?} vs {subj:?}");
                        };
                        assert!(side_condition.is_true(), "{lhs:?} vs {subj:?}");
                        assert_eq!(apply_substitution(p, substitution, &fx.table), term);
                    }
                    VmExec::Fallback => {}
                    other => panic!("unexpected {other:?}: {lhs:?} vs {subj:?}"),
                }
            }
        }
        assert!(no_match > 0 && matched > 0, "vacuous: {no_match} NoMatch / {matched} Matched");
        assert!((no_match + matched) * 10 >= total, "vacuous: {}/{total}", no_match + matched);
    }

    #[test]
    fn vm_rejects_nested_plain_function_head() {
        let fx = RefinementFixture::new();
        let lhs = fx.top(RefinementFixture::app(&fx.f, vec![fx.c0()]));
        assert!(RuleProgram::compile(&RefinementFixture::rule(lhs, fx.c0())).is_none());
        let lhs_k = fx.top(RefinementFixture::app(&fx.k, vec![fx.c0()]));
        assert!(RuleProgram::compile(&RefinementFixture::rule(lhs_k, fx.c0())).is_none());
    }

    #[test]
    fn vm_ctor_function_subject_is_fallback() {
        let fx = RefinementFixture::new();
        let lhs = fx.top(RefinementFixture::app(&fx.c1, vec![fx.c0()]));
        let prog = RuleProgram::compile(&RefinementFixture::rule(lhs, fx.c0()))
            .expect("compile top(c1(c0))");
        let subj = fx.top(RefinementFixture::app(&fx.k, vec![fx.c0()]));
        assert!(matches!(fx.vm(&prog, &subj), VmExec::Fallback));
    }

    #[test]
    fn vm_injective_nested_head_decides() {
        let fx = RefinementFixture::new();
        let lhs = fx.top(RefinementFixture::app(&fx.g, vec![fx.c0()]));
        let prog = RuleProgram::compile(&RefinementFixture::rule(lhs.clone(), fx.c0()))
            .expect("compile top(g(c0))");
        let subj = fx.top(RefinementFixture::app(
            &fx.g,
            vec![RefinementFixture::app(&fx.c1, vec![fx.c0()])],
        ));
        assert!(matches!(fx.vm(&prog, &subj), VmExec::NoMatch));
        assert!(fx.tree(&lhs, &subj).is_empty());
    }

    #[test]
    fn vm_matches_tree_walker_on_hook_bottom_and_held_invalid_dv() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(1));
        let s_int = table.intern_sort("SortInt").id();
        let f_sym = table.intern_symbol(
            "LblF",
            &[s_int, s_int],
            s_int,
            SymbolFlags::FUNCTION,
            None,
        );
        let div_hook = lookup_hook("INT.tdiv").expect("INT.tdiv");
        let div_sym = table.intern_symbol(
            "LblDiv",
            &[s_int, s_int],
            s_int,
            SymbolFlags::FUNCTION,
            Some(div_hook.id),
        );
        let x = Term::element_variable(1, s_int);
        let y = Term::element_variable(2, s_int);
        let lhs = Term::application(f_sym.clone(), vec![x.clone(), y.clone()]);
        let rhs = Term::application(div_sym, vec![x, y]);
        let rule = CompiledRule::new(RuleId::new(0), TheoryKind::Function, lhs, rhs);
        let prog = RuleProgram::compile(&rule).expect("compile rule");

        // 1. Concrete division: VM evaluates inline hook to 5.
        let subj_ok = Term::application(
            f_sym.clone(),
            vec![Term::int_literal(s_int, 10), Term::int_literal(s_int, 2)],
        );
        let mut polls = PollTracker::new(ExecutionBudget::default());
        let mut cov = CoverageCollector::new(CoverageConfig::default());
        match prog.try_execute(&subj_ok, true, &table, None, &mut polls, &mut cov) {
            VmExec::Matched { term, guards } => {
                assert_eq!(term, Term::int_literal(s_int, 5));
                assert!(guards.is_empty());
            }
            other => panic!("expected Matched(5), got {other:?}"),
        }

        // 2. Division by zero: VM collapses cleanly to Bottom(s_int).
        let subj_div0 = Term::application(
            f_sym.clone(),
            vec![Term::int_literal(s_int, 10), Term::int_literal(s_int, 0)],
        );
        match prog.try_execute(&subj_div0, true, &table, None, &mut polls, &mut cov) {
            VmExec::Bottom(sort) => assert_eq!(sort, s_int),
            other => panic!("expected Bottom, got {other:?}"),
        }

        // 3. Symbolic variable argument: VM preserves symbolic residual identically to tree-walker.
        let z = Term::element_variable(99, s_int);
        let subj_sym = Term::application(
            f_sym.clone(),
            vec![z.clone(), Term::int_literal(s_int, 2)],
        );
        let vm_out = match prog.try_execute(&subj_sym, true, &table, None, &mut polls, &mut cov) {
            VmExec::Matched { term, .. } => term,
            other => panic!("expected symbolic residual, got {other:?}"),
        };
        let tree_out = match match_term_tracked(&rule.lhs, &subj_sym, &table, &mut polls)
            .expect("match")
        {
            MatchOutcome::Matched { substitution, .. } => {
                apply_substitution(&rule.rhs, &substitution, &table)
            }
            other => panic!("expected tree match, got {other:?}"),
        };
        assert_eq!(vm_out, tree_out);

        // 4. Held-invalid DV argument must NOT be silently evaluated by CallHook (falls back or preserves residual).
        let invalid_dv = Term::held_invalid_domain_value(s_int, "not-an-int");
        let subj_invalid = Term::application(f_sym, vec![invalid_dv, Term::int_literal(s_int, 2)]);
        match prog.try_execute(&subj_invalid, true, &table, None, &mut polls, &mut cov) {
            VmExec::Fallback => {}
            VmExec::Matched { term, .. } => {
                assert!(
                    term.may_contain_held_invalid_dv(),
                    "held-invalid DV must remain preserved in residual"
                );
            }
            other => panic!("expected Fallback or preserved held-invalid DV residual, got {other:?}"),
        }
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "constructs full Collatz-300 and storage-loop-256 symbolic theories for VM throughput check"
    )]
    fn collatz_300_and_storage_loop_256_vm_throughput() {
        use crate::native::predicate::PatternState;
        use crate::native::rewrite::{NativeTheory, RewriteEngine};
        use crate::request::{CoverageConfig, ExecutionBudget, ReadingPolicy};
        use kayo_kore::ContentDigest;
        use std::sync::Arc;
        use std::time::Instant;

        let mut table = SymbolTable::new(DefinitionEpoch::new(2));
        let s_int = table.intern_sort("SortInt").id();
        let s_bool = table.intern_sort("SortBool").id();
        let s_map = table.intern_sort("SortMap").id();
        let s_cfg = table.intern_sort("SortCfg").id();

        let cfg_collatz = table.intern_symbol(
            "LblCollatz",
            &[s_int, s_int],
            s_cfg,
            SymbolFlags::CONSTRUCTOR,
            None,
        );
        let step_fn = table.intern_symbol(
            "LblStep",
            &[s_int],
            s_int,
            SymbolFlags::FUNCTION,
            None,
        );
        let ite_sym = table.intern_symbol(
            "LblIte",
            &[s_bool, s_int, s_int],
            s_int,
            SymbolFlags::FUNCTION,
            None,
        );
        let eq_int = table.intern_symbol(
            "LblEqInt",
            &[s_int, s_int],
            s_bool,
            SymbolFlags::FUNCTION,
            Some(lookup_hook("INT.eq").expect("INT.eq").id),
        );
        let add_int = table.intern_symbol(
            "LblAddInt",
            &[s_int, s_int],
            s_int,
            SymbolFlags::FUNCTION,
            Some(lookup_hook("INT.add").expect("INT.add").id),
        );
        let sub_int = table.intern_symbol(
            "LblSubInt",
            &[s_int, s_int],
            s_int,
            SymbolFlags::FUNCTION,
            Some(lookup_hook("INT.sub").expect("INT.sub").id),
        );
        let mul_int = table.intern_symbol(
            "LblMulInt",
            &[s_int, s_int],
            s_int,
            SymbolFlags::FUNCTION,
            Some(lookup_hook("INT.mul").expect("INT.mul").id),
        );
        let div_int = table.intern_symbol(
            "LblDivInt",
            &[s_int, s_int],
            s_int,
            SymbolFlags::FUNCTION,
            Some(lookup_hook("INT.tdiv").expect("INT.tdiv").id),
        );
        let mod_int = table.intern_symbol(
            "LblModInt",
            &[s_int, s_int],
            s_int,
            SymbolFlags::FUNCTION,
            Some(lookup_hook("INT.tmod").expect("INT.tmod").id),
        );
        let map_upd = table.intern_symbol(
            "LblMapUpd",
            &[s_map, s_int, s_int],
            s_map,
            SymbolFlags::FUNCTION,
            Some(lookup_hook("MAP.update").expect("MAP.update").id),
        );
        let storage_cfg = table.intern_symbol(
            "LblStoreLoop",
            &[s_int, s_map],
            s_cfg,
            SymbolFlags::CONSTRUCTOR,
            None,
        );

        let var_n = Term::element_variable(1, s_int);
        let var_k = Term::element_variable(2, s_int);
        let var_a = Term::element_variable(3, s_int);
        let var_b = Term::element_variable(4, s_int);
        let var_m = Term::element_variable(5, s_map);

        let r_ite_t = CompiledRule::new(
            RuleId::new(0),
            TheoryKind::Function,
            Term::application(ite_sym.clone(), vec![Term::bool_literal(s_bool, true), var_a.clone(), var_b.clone()]),
            var_a.clone(),
        );
        let r_ite_f = CompiledRule::new(
            RuleId::new(1),
            TheoryKind::Function,
            Term::application(ite_sym.clone(), vec![Term::bool_literal(s_bool, false), var_a, var_b.clone()]),
            var_b,
        );
        let is_even = Term::application(
            eq_int,
            vec![
                Term::application(mod_int, vec![var_n.clone(), Term::int_literal(s_int, 2)]),
                Term::int_literal(s_int, 0),
            ],
        );
        let even_val = Term::application(div_int, vec![var_n.clone(), Term::int_literal(s_int, 2)]);
        let odd_val = Term::application(
            add_int.clone(),
            vec![
                Term::application(mul_int, vec![Term::int_literal(s_int, 3), var_n.clone()]),
                Term::int_literal(s_int, 1),
            ],
        );
        let r_step_eq = CompiledRule::new(
            RuleId::new(2),
            TheoryKind::Function,
            Term::application(step_fn.clone(), vec![var_n.clone()]),
            Term::application(ite_sym, vec![is_even, even_val, odd_val]),
        );
        // Collatz rewrite: Collatz(N, 0) stops; Collatz(N, K) => Collatz(Step(N), K - 1) [owise]
        let r_collatz_step = CompiledRule::new(
            RuleId::new(3),
            TheoryKind::Rewrite,
            Term::application(cfg_collatz.clone(), vec![var_n.clone(), var_k.clone()]),
            Term::application(
                cfg_collatz.clone(),
                vec![
                    Term::application(step_fn, vec![var_n.clone()]),
                    Term::application(sub_int.clone(), vec![var_k.clone(), Term::int_literal(s_int, 1)]),
                ],
            ),
        )
        .with_otherwise(true);
        let r_collatz_done = CompiledRule::new(
            RuleId::new(4),
            TheoryKind::Rewrite,
            Term::application(cfg_collatz.clone(), vec![var_n.clone(), Term::int_literal(s_int, 0)]),
            Term::application(cfg_collatz.clone(), vec![var_n, Term::int_literal(s_int, 0)]),
        );
        // Storage loop rewrite: StoreLoop(K, M) => StoreLoop(K - 1, Map::update(M, K, K + 1)) [owise]
        let r_store_step = CompiledRule::new(
            RuleId::new(5),
            TheoryKind::Rewrite,
            Term::application(storage_cfg.clone(), vec![var_k.clone(), var_m.clone()]),
            Term::application(
                storage_cfg.clone(),
                vec![
                    Term::application(sub_int, vec![var_k.clone(), Term::int_literal(s_int, 1)]),
                    Term::application(
                        map_upd,
                        vec![
                            var_m,
                            var_k.clone(),
                            Term::application(add_int, vec![var_k, Term::int_literal(s_int, 1)]),
                        ],
                    ),
                ],
            ),
        )
        .with_otherwise(true);

        let theory = Arc::new(NativeTheory::new(
            Arc::new(table),
            vec![r_ite_t, r_ite_f, r_step_eq, r_collatz_step, r_collatz_done, r_store_step],
            ContentDigest::from_bytes([0; 32]),
        ));
        assert!(theory.rules.iter().all(|r| r.bytecode.is_some()), "all benchmark rules must compile to VM bytecode");
        let engine = RewriteEngine::new(Arc::clone(&theory));

        // 1. Collatz-300
        let budget = ExecutionBudget {
            max_steps: Some(300),
            max_polls: Some(500_000),
            ..ExecutionBudget::default()
        };
        let t0 = Instant::now();
        let start_collatz = PatternState::from_term(Term::application(
            cfg_collatz,
            vec![Term::int_literal(s_int, 27), Term::int_literal(s_int, 300)],
        ));
        let out_c = engine
            .execute_single_path(
                start_collatz,
                ReadingPolicy::strict(),
                budget,
                CoverageConfig::default(),
            )
            .expect("collatz-300");
        let collatz_ms = t0.elapsed().as_secs_f64() * 1000.0;
        assert_eq!(out_c.steps, 300);

        // 2. KEVM-style storage-loop-256
        let budget2 = ExecutionBudget {
            max_steps: Some(256),
            max_polls: Some(500_000),
            ..ExecutionBudget::default()
        };
        let t1 = Instant::now();
        let start_store = PatternState::from_term(Term::application(
            storage_cfg,
            vec![Term::int_literal(s_int, 256), Term::builtin_map(s_map, vec![])],
        ));
        let out_s = engine
            .execute_single_path(
                start_store,
                ReadingPolicy::strict(),
                budget2,
                CoverageConfig::default(),
            )
            .expect("storage-loop-256");
        let store_ms = t1.elapsed().as_secs_f64() * 1000.0;
        assert_eq!(out_s.steps, 256);
        eprintln!("WB-01 VM bench: collatz-300={collatz_ms:.2}ms, storage-loop-256={store_ms:.2}ms");
    }

    #[test]
    fn vm_construct_inj_collapses_nested_injection_before_inline_kequal() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(3));
        let s_id = table.intern_sort("SortId").id();
        let s_sort = table.intern_sort("SortKoreSort").id();
        let s_kitem = table.intern_sort("SortKItem").id();
        let s_bool = table.intern_sort("SortBool").id();

        let f_sym = table.intern_symbol("LblCheckEq", &[s_sort], s_bool, SymbolFlags::FUNCTION, None);
        let keq = table.intern_symbol(
            "LblKeq",
            &[s_kitem, s_kitem],
            s_bool,
            SymbolFlags::FUNCTION,
            Some(lookup_hook("KEQUAL.eq").expect("KEQUAL.eq").id),
        );
        let id_c = table.intern_symbol("LblConstId", &[], s_id, SymbolFlags::CONSTRUCTOR, None);

        let x = Term::element_variable(1, s_sort);
        let c_term = Term::application(id_c, vec![]);
        let rule = CompiledRule::new(
            RuleId::new(10),
            TheoryKind::Function,
            Term::application(f_sym.clone(), vec![x.clone()]),
            Term::application(
                keq,
                vec![
                    Term::injection(s_sort, s_kitem, x),
                    Term::injection(s_id, s_kitem, c_term.clone()),
                ],
            ),
        );
        let prog = RuleProgram::compile(&rule).expect("rule compiles to VM bytecode");
        assert!(table.inj_collapse_enabled());

        let subj = Term::application(f_sym, vec![Term::injection(s_id, s_sort, c_term)]);
        let mut polls = PollTracker::new(ExecutionBudget::default());
        let mut cov = CoverageCollector::new(CoverageConfig::default());
        match prog.try_execute(&subj, true, &table, None, &mut polls, &mut cov) {
            VmExec::Matched { term, .. } => {
                assert_eq!(
                    term,
                    Term::bool_literal(s_bool, true),
                    "nested ConstructInj must collapse inj{{SortKoreSort,SortKItem}}(inj{{SortId,SortKoreSort}}(c)) before inline KEQUAL.eq"
                );
            }
            other => panic!("expected Matched(true), got {other:?}"),
        }
    }

    #[test]
    fn vm_split_register_files_never_clobber_bindings() {
        let fx = RefinementFixture::new();
        let x = fx.var(1);
        let y = fx.var(2);
        let lhs = fx.top(RefinementFixture::app(&fx.p2, vec![x.clone(), y.clone()]));
        let rhs = RefinementFixture::app(
            &fx.p2,
            vec![
                RefinementFixture::app(&fx.c1, vec![y.clone()]),
                RefinementFixture::app(
                    &fx.p2,
                    vec![RefinementFixture::app(&fx.c1, vec![x.clone()]), y.clone()],
                ),
            ],
        );
        let rule = RefinementFixture::rule(lhs.clone(), rhs.clone());
        let prog = RuleProgram::compile(&rule).expect("compile split-file rule");
        let (match_regs, build_regs) = prog.register_files();
        assert_eq!(match_regs, 4, "root + p2 slot + two children");
        assert_eq!(build_regs, 4, "c1(Y), c1(X), inner p2, outer p2");

        let a = fx.c0();
        let b = RefinementFixture::app(&fx.c1, vec![fx.c0()]);
        let subj = fx.top(RefinementFixture::app(&fx.p2, vec![a, b]));
        let VmExec::Matched { term, guards } = fx.vm(&prog, &subj) else {
            panic!("split-file program must match");
        };
        assert!(guards.is_empty());
        let tree = fx.tree(&lhs, &subj);
        let [MatchOutcome::Matched { substitution, .. }] = tree.as_slice() else {
            panic!("tree must match");
        };
        assert_eq!(term, apply_substitution(&rhs, substitution, &fx.table));
    }

    #[test]
    fn vm_bare_variable_rhs_reads_match_file() {
        let fx = RefinementFixture::new();
        let x = fx.var(1);
        let lhs = fx.top(RefinementFixture::app(&fx.c1, vec![x.clone()]));
        let prog = RuleProgram::compile(&RefinementFixture::rule(lhs, x)).expect("compile");
        assert_eq!(prog.register_files().1, 0, "bare variable RHS needs no build registers");
        let inner = RefinementFixture::app(&fx.c1, vec![fx.c0()]);
        let subj = fx.top(RefinementFixture::app(&fx.c1, vec![inner.clone()]));
        let VmExec::Matched { term, .. } = fx.vm(&prog, &subj) else {
            panic!("must match");
        };
        assert!(term.ptr_eq(&inner), "match-file binding is returned without rebuilding");
    }

    #[test]
    fn vm_wide_rule_spills_registers_beyond_inline_capacity() {
        let mut table = SymbolTable::new(DefinitionEpoch::new(9));
        let s = table.intern_sort("SortS").id();
        let arity = MATCH_REGS_INLINE + 4;
        let c0 = table.intern_symbol("Lblc0", &[], s, SymbolFlags::CONSTRUCTOR, None);
        let c1 = table.intern_symbol("Lblc1", &[s], s, SymbolFlags::CONSTRUCTOR, None);
        let wide_sorts = vec![s; arity];
        let wide = table.intern_symbol("Lblwide", &wide_sorts, s, SymbolFlags::CONSTRUCTOR, None);
        let f = table.intern_symbol("Lblf", &wide_sorts, s, SymbolFlags::FUNCTION, None);
        let vars: Vec<Term> = (0..arity)
            .map(|i| Term::element_variable(u32::try_from(i).expect("small") + 1, s))
            .collect();
        let mut reversed = vars.clone();
        reversed.reverse();
        let rule = CompiledRule::new(
            RuleId::new(0),
            TheoryKind::Function,
            Term::application(f.clone(), vars),
            Term::application(wide, reversed),
        );
        let prog = RuleProgram::compile(&rule).expect("compile wide rule");
        let mut args: Vec<Term> = Vec::with_capacity(arity);
        let mut next = Term::application(c0, Vec::new());
        for _ in 0..arity {
            args.push(next.clone());
            next = Term::application(c1.clone(), vec![next]);
        }
        let subj = Term::application(f, args.clone());
        let mut polls = PollTracker::new(ExecutionBudget::default());
        let mut cov = CoverageCollector::new(CoverageConfig::default());
        let VmExec::Matched { term, .. } =
            prog.try_execute(&subj, false, &table, None, &mut polls, &mut cov)
        else {
            panic!("wide rule must match");
        };
        let TermKind::Application { args: out, .. } = term.kind() else {
            panic!("wide application");
        };
        for (i, got) in out.iter().enumerate() {
            assert_eq!(got, &args[arity - 1 - i]);
        }
    }
}
