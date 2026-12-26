//! Proof modules over the executable Lean rules of a sealed machine.

use super::{lean_ident, lean_type};
use crate::lang::{
    LangError,
    core_eval::{EvalOutcome, Val, eval_program},
    core_ir::for_each_child,
    core_ir::{
        BinOp, BinaryMode, Expr, LawBody, Pat, RuleDecl, TestDecl, TypeExpr, UnOp, VariantKind,
        WhereClause,
    },
    core_ir::{CoreMachine, CoreProgram},
    core_ir::{CoreTy as T, IntWidth, MachineRef, VarId},
    stdlib_pure::checked_int,
    val::EvalFlow,
};
use crate::lang::val::StepVal;
use std::{collections::BTreeSet, fmt::Write as _};

/// Property to prove or refute.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MetaKind {
    /// Ordered dispatch and the unordered union of rules.
    Determinism,
    /// Inductive preservation and progress to a final configuration.
    InvariantProgress,
    /// Local diamonds and confluence of the unordered union.
    Confluence,
    /// Public state and event trace equality up to disclosure.
    NonInterference,
    /// `KayoPrelude.Refines impl spec` for a standalone `refinement` (named by the `machine`
    /// argument): the generated `KayoRefineChallenge` followed by its tactic-mode proof scaffold.
    Refinement,
}

/// Conclusion stated by the theorems of a generated module.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MetaVerdict {
    /// The generator supplied proof terms for the requested property. Compilation and audit are separate.
    Proof,
    /// The module states a witness that refutes the requested property.
    Counterexample,
    /// The module states evidence that neither proves nor refutes the requested property.
    /// A pair of rules that fails to commute in one step is inconclusive for confluence.
    Inconclusive,
}

impl MetaVerdict {
    /// Suffix that distinguishes the Lean module name of each conclusion.
    #[must_use]
    pub const fn module_suffix(self) -> &'static str {
        match self {
            Self::Proof => "",
            Self::Counterexample => "Counterexample",
            Self::Inconclusive => "Inconclusive",
        }
    }
}

/// Whether an explored run reaches the start of a one-step counterexample.
///
/// Runs start from the `init` and `run` expressions of the specification's tests.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Reachability {
    /// A concrete run reaches every start configuration of the witness.
    /// The specification or implementation violates the property.
    Reached,
    /// No explored run reaches some start configuration of the witness.
    /// The configuration can be unreachable, so the property can need a stronger invariant.
    Unreached,
}

impl Reachability {
    /// One-line description with the declaration to correct.
    #[must_use]
    pub const fn describe(self) -> &'static str {
        match self {
            Self::Reached => {
                "reached: a run from a test `init` reaches this step; correct the specification or implementation"
            }
            Self::Unreached => {
                "unreached: no explored run from a test `init` reaches this step; the property may need a stronger invariant"
            }
        }
    }
}

/// Generated Lean source together with the conclusion its theorems state.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MetaModule {
    /// Lean source importing the modular `Spec` package.
    pub source: String,
    /// Conclusion stated by the module once Lean accepts it.
    pub verdict: MetaVerdict,
    /// Reachability of an invariant or noninterference counterexample, `None` otherwise.
    pub reachability: Option<Reachability>,
}

/// Predicate expressions use Kayo operators and tape names.
#[derive(Debug, Clone, Default)]
pub struct MetaConfig {
    /// Inductive assertion, e.g. `balance + reserve == 10 && reserve >= 0`.
    /// When omitted, extract a conserved sum from a step law.
    pub invariant: Option<String>,
    /// Final configurations. Defaults to dispatch returning no rule.
    pub final_predicate: Option<String>,
    /// Tapes visible to the observer, in projection order.
    pub public_tapes: Vec<String>,
    /// Complement of the public tapes when omitted.
    pub secret_tapes: Vec<String>,
    /// A public Bool tape authorizing disclosure of the secret projection.
    pub disclosure: Option<String>,
}

fn error(detail: impl Into<String>) -> LangError {
    LangError::Backend {
        backend: "lean",
        detail: detail.into(),
    }
}

struct Rule<'a> {
    decl: &'a RuleDecl,
    name: String,
    reads: BTreeSet<String>,
    writes: BTreeSet<String>,
}

fn reads(e: &Expr, vars: &mut BTreeSet<String>, all: &BTreeSet<String>) {
    match e {
        Expr::Var(n, _) => {
            vars.insert(n.name_hint.clone());
        }
        Expr::Let { value, body, .. }
        | Expr::Binary {
            lhs: value,
            rhs: body,
            ..
        }
        | Expr::Tuple(value, body, _) => {
            reads(value, vars, all);
            reads(body, vars, all);
        }
        Expr::Field { base, .. }
        | Expr::Unary { expr: base, .. }
        | Expr::Some(base, _)
        | Expr::Coerce { value: base, .. }
        | Expr::Try(base, _, _) => reads(base, vars, all),
        Expr::Call { args, .. }
        | Expr::QualCall {
            args: Some(args), ..
        }
        | Expr::List(args, _) => {
            for v in args {
                reads(v, vars, all);
            }
        }
        Expr::If {
            cond,
            then_br,
            else_br,
            ..
        } => {
            for v in [cond, then_br, else_br] {
                reads(v, vars, all);
            }
        }
        Expr::StructLit {
            name, base, fields, ..
        } => {
            // The initial frame is a copy. Only updated fields feed committed projections.
            if let Some(b) = base
                && !name.ends_with("__Frame")
            {
                reads(b, vars, all);
            }
            for (_, v) in fields {
                reads(v, vars, all);
            }
        }
        Expr::Int(..)
        | Expr::Bool(..)
        | Expr::Unit(_)
        | Expr::Str(..)
        | Expr::None(_)
        | Expr::QualCall { args: None, .. } => {}
        _ => vars.extend(all.iter().cloned()),
    }
}

fn rules(m: &CoreMachine, callable: bool) -> Vec<Rule<'_>> {
    let all = m.tapes.iter().map(|t| t.name.clone()).collect();
    m.rules
        .iter()
        .enumerate()
        .filter(|(_, r)| r.input.is_none() && (callable || !r.has_input_parens))
        .map(|(i, r)| {
            let mut vars = BTreeSet::new();
            let mut writes = BTreeSet::new();
            for d in &r.diffs {
                if let Some(e) = &d.after {
                    writes.insert(d.tape.clone());
                    reads(e, &mut vars, &all);
                }
            }
            for c in &r.where_clauses {
                let (WhereClause::Requires(e) | WhereClause::Emit(e) | WhereClause::Let(_, e)) = c;
                reads(e, &mut vars, &all);
            }
            let mut inputs = BTreeSet::new();
            for t in &m.tapes {
                if vars.contains(&t.name) {
                    inputs.insert(t.name.clone());
                }
            }
            let mut bound = BTreeSet::new();
            for d in &r.diffs {
                match &d.pat {
                    Pat::Wild => (),
                    Pat::Bind(v) if bound.insert(v) && !vars.contains(&v.name_hint) => (),
                    _ => {
                        inputs.insert(d.tape.clone());
                    }
                }
            }
            if r.state_trans.is_some() {
                writes.insert(".state".to_owned());
                inputs.extend(all.iter().cloned());
            }
            Rule {
                decl: r,
                name: format!("{}_rule_{}_{i}", m.name, r.name),
                reads: inputs,
                writes,
            }
        })
        .collect()
}

fn independent(a: &Rule<'_>, b: &Rule<'_>) -> bool {
    a.writes.is_disjoint(&b.writes)
        && a.writes.is_disjoint(&b.reads)
        && b.writes.is_disjoint(&a.reads)
}

fn predicate(m: &CoreMachine, src: &str) -> Result<(Expr, String), LangError> {
    let params = m
        .tapes
        .iter()
        .map(|t| format!("{}: {:?}", t.name, t.ty))
        .collect::<Vec<_>>()
        .join(",");
    let parsed =
        crate::lang::elaborate_spec(&format!("fn predicate({params}) -> Bool {{ {src} }}"))?;
    let [test] = parsed.fns.as_slice() else {
        return Err(error("expected one predicate"));
    };
    let mut guards = Vec::new();
    let (term, sort) = predicate_term(m, &test.body, &mut guards)?;
    if sort != Sort::Bool {
        return Err(error("expected a boolean predicate"));
    }
    guards.push(term);
    Ok((test.body.clone(), guards.join(" ∧ ")))
}

/// Sort of a predicate subterm. Integer terms are Lean `Int` values that carry the width
/// at which the type checker evaluates them.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Sort {
    Bool,
    Int(IntWidth),
}

/// Range of a checked arithmetic result at `width`. A value outside it is a Kayo refusal.
fn guard_range(width: IntWidth, term: &str, guards: &mut Vec<String>) {
    let (min, max) = match width {
        IntWidth::Int => return,
        IntWidth::I64 => ("-9223372036854775808", "9223372036854775807"),
        IntWidth::U8 => ("0", "255"),
        IntWidth::U16 => ("0", "65535"),
        IntWidth::U32 => ("0", "4294967295"),
        IntWidth::U64 => ("0", "18446744073709551615"),
        IntWidth::U256 => ("0", "(Int.ofNat KAYO_U256_MAX)"),
    };
    guards.push(format!("({min} ≤ {term} ∧ {term} ≤ {max})"));
}

fn tape_term(machine: &CoreMachine, name: &VarId) -> Result<(String, Sort), LangError> {
    let tape = machine
        .tapes
        .iter()
        .find(|tape| tape.name == name.name_hint)
        .ok_or_else(|| error(format!("unknown tape {name}")))?;
    let field = format!("c.tapes.{}", lean_ident(name));
    Ok(match tape.ty {
        TypeExpr::Bool => (format!("({field} = true)"), Sort::Bool),
        TypeExpr::Int => (field, Sort::Int(IntWidth::Int)),
        TypeExpr::I64 => (format!("{field}.toInt"), Sort::Int(IntWidth::I64)),
        TypeExpr::U8 | TypeExpr::U16 | TypeExpr::U32 | TypeExpr::U64 => (
            format!("(Int.ofNat {field}.toNat)"),
            Sort::Int(IntWidth::from_type(&tape.ty)),
        ),
        TypeExpr::U256 => (
            format!("(Int.ofNat {field}.val)"),
            Sort::Int(IntWidth::U256),
        ),
        _ => return Err(error("expected a scalar tape")),
    })
}

fn predicate_term(
    machine: &CoreMachine,
    expr: &Expr,
    guards: &mut Vec<String>,
) -> Result<(String, Sort), LangError> {
    Ok(match expr {
        Expr::Var(name, _) => tape_term(machine, name)?,
        Expr::Int(n, T::Int(width)) => (format!("({n} : Int)"), Sort::Int(*width)),
        Expr::BigInt(digits, T::Int(width)) => (format!("({digits} : Int)"), Sort::Int(*width)),
        Expr::Bool(b, _) => (if *b { "True" } else { "False" }.to_owned(), Sort::Bool),
        Expr::Unary {
            op: UnOp::Not,
            expr,
            ..
        } => {
            let (arg, sort) = predicate_term(machine, expr, guards)?;
            if sort != Sort::Bool {
                return Err(error("expected boolean negation"));
            }
            (format!("(¬{arg})"), Sort::Bool)
        }
        Expr::Unary {
            op: UnOp::Neg,
            expr,
            result_ty,
        } => {
            let T::Int(width) = result_ty else {
                return Err(error("expected integer arithmetic"));
            };
            let (arg, _) = predicate_term(machine, expr, guards)?;
            let term = format!("(-{arg})");
            guard_range(*width, &term, guards);
            (term, Sort::Int(*width))
        }
        Expr::Binary {
            op, mode, lhs, rhs, ..
        } => binary_term(machine, *op, *mode, lhs, rhs, guards)?,
        _ => return Err(error("expected a scalar predicate over machine tapes")),
    })
}

/// Translate a binary operation. Arithmetic is guarded at the width the type checker
/// recorded in `mode`, including arithmetic whose operands are both literals.
fn binary_term(
    machine: &CoreMachine,
    op: BinOp,
    mode: BinaryMode,
    lhs: &Expr,
    rhs: &Expr,
    guards: &mut Vec<String>,
) -> Result<(String, Sort), LangError> {
    let (left, left_sort) = predicate_term(machine, lhs, guards)?;
    let mut rhs_guards = Vec::new();
    let (right, _) = predicate_term(machine, rhs, &mut rhs_guards)?;
    let symbol = match op {
        BinOp::Eq | BinOp::Ne if left_sort == Sort::Bool => "↔",
        BinOp::Eq => "=",
        BinOp::Ne => "≠",
        BinOp::Lt => "<",
        BinOp::Gt => ">",
        BinOp::Le => "≤",
        BinOp::Ge => "≥",
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::And => "∧",
        BinOp::Or => "∨",
        BinOp::Implies => "→",
        _ => return Err(error("unsupported predicate operator")),
    };
    if matches!(op, BinOp::And | BinOp::Or | BinOp::Implies) && !rhs_guards.is_empty() {
        let condition = if matches!(op, BinOp::Or) {
            format!("¬{left}")
        } else {
            left.clone()
        };
        guards.push(format!("({condition} → {})", rhs_guards.join(" ∧ ")));
    } else {
        guards.extend(rhs_guards);
    }
    let term = format!("({left} {symbol} {right})");
    Ok(match op {
        BinOp::Ne if left_sort == Sort::Bool => (format!("(¬{term})"), Sort::Bool),
        BinOp::Add | BinOp::Sub | BinOp::Mul => {
            let BinaryMode::Numeric(width) = mode else {
                return Err(error("expected integer arithmetic"));
            };
            guard_range(width, &term, guards);
            (term, Sort::Int(width))
        }
        _ => (term, Sort::Bool),
    })
}

// CoreEval selects candidate counterexamples. Only the generated kernel proof establishes a witness.
struct Search {
    core: CoreProgram,
    seeds: Vec<Seed>,
    machine: usize,
    /// Probes that exhausted an evaluation bound and were not compared.
    incomplete: usize,
    /// First soundness fault of a probe. No module is emitted from a search that has one.
    fault: Option<String>,
}

struct Seed {
    init: Expr,
    cfg: String,
    state: usize,
    reachability: Reachability,
}

impl Seed {
    fn new(
        m: &CoreMachine,
        fields: Vec<(String, Expr)>,
        state: usize,
        reachability: Reachability,
    ) -> Option<Self> {
        let values = fields
            .iter()
            .map(|(_, v)| match v {
                Expr::Int(n, _) => Some(n.to_string()),
                Expr::Bool(b, _) => Some(b.to_string()),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?
            .join(", ");
        let name = m
            .states
            .get(state)
            .map_or_else(|| "()".to_owned(), |s| format!(".{}", s.name));
        Some(Self {
            init: Expr::MachineInit {
                generic_args: Vec::new(),
                machine: m.name.clone(),
                fields,
                hook_binds: vec![],
                result_ty: T::Trace(MachineRef::plain(m.name.clone())),
            },
            state,
            cfg: format!("⟨⟨{values}⟩, {name}⟩"),
            reachability,
        })
    }

    fn reached(m: &CoreMachine, step: &Val) -> Option<Self> {
        let Val::Step(step) = step else {
            return None;
        };
        let StepVal { machine, tapes, state, .. } = &**step;
        if *machine != m.name {
            return None;
        }
        let state = match state {
            Val::Unit => 0,
            Val::Ctor(cv) if cv.args.is_empty() => {
                m.states.iter().position(|s| s.name == cv.variant)?
            }
            _ => return None,
        };
        let fields = m
            .tapes
            .iter()
            .map(|t| {
                let value = match tapes.get(&t.name)? {
                    Val::Bool(b) => Expr::Bool(*b, T::Bool),
                    Val::Int(w, n) => Expr::Int(*n, T::Int(*w)),
                    Val::Z(n) => Expr::Int(n.to_string().parse().ok()?, T::Int(IntWidth::Int)),
                    _ => return None,
                };
                Some((t.name.clone(), value))
            })
            .collect::<Option<Vec<_>>>()?;
        Self::new(m, fields, state, Reachability::Reached)
    }
}

/// Tape assignments tried per machine state.
const MAX_ROWS: usize = 512;
/// Reached configurations explored from the runs in the tests.
const REACHED_STATES: usize = 64;

/// Rows of value indices, one index per tape: the full product up to [`MAX_ROWS`] rows, and a
/// pairwise covering array beyond it.
///
/// Two runs are comparable for noninterference only when their public tapes agree, which a
/// covering array rarely provides. Each covering row is therefore followed by a copy that takes
/// the `secrets` columns from another row.
fn tape_rows(domains: &[usize], secrets: &[usize]) -> Vec<Vec<usize>> {
    let product = domains.iter().try_fold(1usize, |n, &d| n.checked_mul(d));
    if let Some(product) = product.filter(|&n| n <= MAX_ROWS) {
        return (0..product)
            .map(|mut n| {
                let mut row = vec![0; domains.len()];
                for (value, &size) in row.iter_mut().zip(domains).rev() {
                    *value = n % size;
                    n /= size;
                }
                row
            })
            .collect();
    }
    if secrets.is_empty() {
        return pairwise_rows(domains, MAX_ROWS);
    }
    let rows = pairwise_rows(domains, MAX_ROWS / 2);
    let mut paired = Vec::with_capacity(rows.len() * 2);
    for (i, row) in rows.iter().enumerate() {
        paired.push(row.clone());
        if let Some(other) = rows[i + 1..]
            .iter()
            .chain(&rows[..i])
            .find(|other| secrets.iter().any(|&k| other[k] != row[k]))
        {
            let mut partner = row.clone();
            for &k in secrets {
                partner[k] = other[k];
            }
            paired.push(partner);
        }
    }
    paired
}

/// Greedy strength-2 covering array: every pair of values of two tapes occurs in some row,
/// unless `cap` rows are reached first. Each row starts from the value with the most uncovered
/// pairs, so all tapes vary from the first rows on.
fn pairwise_rows(domains: &[usize], cap: usize) -> Vec<Vec<usize>> {
    if let &[size] = domains {
        return (0..size.min(cap)).map(|value| vec![value]).collect();
    }
    let total: usize = domains.iter().sum();
    let mut next = 0;
    let columns: Vec<std::ops::Range<usize>> = domains
        .iter()
        .map(|&size| {
            next += size;
            next - size..next
        })
        .collect();
    let mut covered = vec![false; total * total];
    let mut open: Vec<usize> = domains
        .iter()
        .flat_map(|&size| std::iter::repeat_n(total - size, size))
        .collect();
    let mut rows = Vec::new();
    while rows.len() < cap {
        let Some(lead) = (0..total).rev().max_by_key(|&v| open[v]) else {
            break;
        };
        if open[lead] == 0 {
            break;
        }
        let mut chosen = vec![lead];
        for column in columns.iter().filter(|c| !c.contains(&lead)) {
            let best = column.clone().rev().max_by_key(|&v| {
                let gain = chosen.iter().filter(|&&u| !covered[u * total + v]).count();
                (gain, open[v])
            });
            chosen.extend(best);
        }
        chosen.sort_unstable();
        for &u in &chosen {
            for &v in chosen.iter().filter(|&&v| v != u) {
                if !std::mem::replace(&mut covered[u * total + v], true) {
                    open[u] -= 1;
                }
            }
        }
        rows.push(chosen.iter().zip(&columns).map(|(v, c)| v - c.start).collect());
    }
    rows
}

/// Whether `e` evaluates without local variables, mock hooks or `handle` arms.
fn is_closed(e: &Expr) -> bool {
    match e {
        Expr::Var(..) => return false,
        Expr::MachineInit { hook_binds, .. } if !hook_binds.is_empty() => return false,
        Expr::MachineRun {
            hook_binds,
            handle_arms,
            ..
        } if !hook_binds.is_empty() || !handle_arms.is_empty() => return false,
        _ => (),
    }
    let mut closed = true;
    for_each_child(e, &mut |child| closed &= is_closed(child));
    closed
}

/// Largest closed `Trace<machine>` expressions in `e`.
fn closed_traces(e: &Expr, machine: &str, out: &mut Vec<Expr>) {
    if matches!(e.ty(), T::Trace(m) if m.name == machine) && is_closed(e) {
        out.push(e.clone());
    } else {
        for_each_child(e, &mut |child| closed_traces(child, machine, out));
    }
}

fn literals(e: &Expr, out: &mut BTreeSet<i128>) {
    match e {
        Expr::Int(n, _) => {
            out.insert(*n);
        }
        Expr::Binary { lhs, rhs, .. } => {
            literals(lhs, out);
            literals(rhs, out);
        }
        _ => (),
    }
}

/// Outcome of one labeled step. A refusal, a disabled label and an exhausted bound stay
/// distinct, because only `Ok` is a transition of the step relation.
#[derive(Clone, Debug, PartialEq, Eq)]
enum ProbeOutcome {
    Ok(Val),
    Refused(String),
    Timeout,
    Skipped,
    /// Soundness fault, recorded in [`Search::fault`].
    Fault,
}

/// Evaluation of a predicate at one configuration.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Truth {
    Holds,
    Fails,
    /// Evaluation refused with this code instead of producing a Boolean.
    Refused(String),
    Unknown,
}

impl Truth {
    /// Whether the emitted Lean predicate is false here. The Lean predicate conjoins the range
    /// guard of every checked operation, so an arithmetic refusal falsifies it as `Fails` does.
    fn refutes(&self) -> bool {
        match self {
            Self::Fails => true,
            Self::Refused(code) => matches!(code.as_str(), "int-overflow" | "int-underflow"),
            Self::Holds | Self::Unknown => false,
        }
    }
}

/// Seed at which two rules fire and reach different configurations.
struct Peak {
    seed: usize,
    left: usize,
    right: usize,
}

fn sample_input_args(r: &RuleDecl) -> Option<Vec<(Vec<Expr>, String)>> {
    let params: Vec<&TypeExpr> = r
        .input
        .iter()
        .chain(&r.extra_inputs)
        .map(|(_, ty)| ty)
        .collect();
    if params.is_empty() {
        return Some(vec![(Vec::new(), String::new())]);
    }
    let mut rows: Vec<(Vec<Expr>, String)> = vec![(Vec::new(), String::new())];
    for ty in params {
        let choices: Vec<(Expr, String)> = match ty {
            TypeExpr::Bool => vec![
                (Expr::Bool(false, T::Bool), " false".to_owned()),
                (Expr::Bool(true, T::Bool), " true".to_owned()),
            ],
            TypeExpr::Int => vec![
                (Expr::Int(0, T::Int(IntWidth::Int)), " (0 : Int)".to_owned()),
                (Expr::Int(1, T::Int(IntWidth::Int)), " (1 : Int)".to_owned()),
            ],
            TypeExpr::I64 => vec![
                (Expr::Int(0, T::Int(IntWidth::I64)), " (Int64.ofInt 0)".to_owned()),
                (Expr::Int(1, T::Int(IntWidth::I64)), " (Int64.ofInt 1)".to_owned()),
            ],
            TypeExpr::U8 | TypeExpr::U16 | TypeExpr::U32 | TypeExpr::U64 => {
                let lt = match ty {
                    TypeExpr::U8 => "UInt8",
                    TypeExpr::U16 => "UInt16",
                    TypeExpr::U32 => "UInt32",
                    _ => "UInt64",
                };
                let w = IntWidth::from_type(ty);
                vec![
                    (Expr::Int(0, T::Int(w)), format!(" (0 : {lt})")),
                    (Expr::Int(1, T::Int(w)), format!(" (1 : {lt})")),
                ]
            }
            _ => return None,
        };
        rows = rows
            .into_iter()
            .flat_map(|(exprs, lean_s)| {
                choices.iter().map(move |(e, ls)| {
                    let mut next = exprs.clone();
                    next.push(e.clone());
                    (next, format!("{lean_s}{ls}"))
                })
            })
            .take(4)
            .collect();
    }
    Some(rows)
}

fn input_rule_entries(m: &CoreMachine) -> Vec<(String, &RuleDecl)> {
    m.rules
        .iter()
        .enumerate()
        .filter(|(_, r)| r.has_input_parens || r.input.is_some())
        .map(|(i, r)| (format!("{}_{i}", r.name), r))
        .collect()
}

impl Search {
    fn new(
        core: &CoreProgram,
        m: &CoreMachine,
        inv: Option<&Expr>,
        secrets: &[usize],
    ) -> Option<Self> {
        let mut constants = BTreeSet::from([0, 1, 2]);
        if let Some(e) = inv {
            literals(e, &mut constants);
        }
        for r in &m.rules {
            for d in &r.diffs {
                if let Pat::Int(n) = d.pat {
                    constants.insert(n);
                }
            }
            for wc in &r.where_clauses {
                if let WhereClause::Requires(e) = wc {
                    literals(e, &mut constants);
                }
            }
        }
        let states: Vec<usize> = if m.states.is_empty() {
            vec![0]
        } else {
            m.states
                .iter()
                .enumerate()
                .filter(|(_, s)| matches!(s.kind, VariantKind::Unit))
                .map(|(i, _)| i)
                .collect()
        };

        let mut values: Vec<Vec<Expr>> = vec![];
        for t in &m.tapes {
            values.push(match t.ty {
                TypeExpr::Bool => vec![Expr::Bool(false, T::Bool), Expr::Bool(true, T::Bool)],
                TypeExpr::Int
                | TypeExpr::I64
                | TypeExpr::U8
                | TypeExpr::U16
                | TypeExpr::U32
                | TypeExpr::U64 => {
                    let width = IntWidth::from_type(&t.ty);
                    constants
                        .iter()
                        .flat_map(|&n| [n, n.saturating_add(1), n.saturating_sub(1)])
                        .filter(|&n| {
                            width == IntWidth::Int
                                || matches!(checked_int(width, n), EvalFlow::Ok(_))
                        })
                        .collect::<BTreeSet<_>>()
                        .into_iter()
                        .map(|n| Expr::Int(n, T::Int(width)))
                        .collect()
                }
                _ => return None,
            });
        }
        let domains: Vec<usize> = values.iter().map(Vec::len).collect();
        let mut seeds = vec![];
        for row in tape_rows(&domains, secrets) {
            let fields: Vec<(String, Expr)> = row
                .iter()
                .zip(&values)
                .zip(&m.tapes)
                .map(|((&i, vals), t)| (t.name.clone(), vals[i].clone()))
                .collect();
            for &state in &states {
                seeds.push(Seed::new(m, fields.clone(), state, Reachability::Unreached)?);
            }
        }
        let machine = core.machines.iter().position(|item| item.name == m.name)?;
        let core = core
            .try_reseal(|draft| {
                for r in &mut draft.machines[machine].rules {
                    r.has_input_parens = true;
                }
                draft.tests = vec![TestDecl {
                    name: "probe".to_owned(),
                    body: Expr::Unit(T::Unit),
                    hook_binds: vec![],
                }];
            })
            .ok()?;
        Some(Self {
            core,
            seeds,
            machine,
            incomplete: 0,
            fault: None,
        })
    }

    fn eval(&mut self, probe: &CoreProgram) -> EvalOutcome {
        let outcome = eval_program(probe);
        if let EvalOutcome::SoundnessFault { reason } = &outcome {
            self.fault.get_or_insert_with(|| reason.clone());
        }
        outcome
    }

    /// Fails when a probe had a soundness fault, whatever the search found besides it.
    fn reject_fault(&self) -> Result<(), LangError> {
        match &self.fault {
            Some(reason) => Err(error(format!("a search probe has a soundness fault: {reason}"))),
            None => Ok(()),
        }
    }

    /// Marks the configurations on runs from the tests of `core` as reached, adds those missing
    /// from the seeds, and moves the reached seeds first so that witnesses prefer them.
    fn explore_reached(&mut self, core: &CoreProgram, m: &CoreMachine, rs: &[Rule<'_>]) {
        let mut traces = vec![];
        for test in core.tests.iter().filter(|t| t.hook_binds.is_empty()) {
            closed_traces(&test.body, &m.name, &mut traces);
        }
        let mut queue = vec![];
        for body in traces {
            if let Ok(probe_core) = core.with_tests(vec![TestDecl {
                name: "probe".to_owned(),
                body,
                hook_binds: vec![],
            }]) && let EvalOutcome::Finished(Val::List(steps)) = self.eval(&probe_core)
            {
                for step in &steps {
                    self.mark_reached(m, step, &mut queue);
                }
            }
        }
        let inputs = input_rule_entries(m);
        let mut at = 0;
        while let Some(&seed) = queue.get(at) {
            at += 1;
            if let ProbeOutcome::Ok(next) = self.probe_auto(seed, rs) {
                self.mark_reached(m, &next, &mut queue);
            }
            for (_, rule) in &inputs {
                for (args, _) in sample_input_args(rule).unwrap_or_default() {
                    if let ProbeOutcome::Ok(next) = self.probe_input(seed, &rule.name, &args) {
                        self.mark_reached(m, &next, &mut queue);
                    }
                }
            }
        }
        self.seeds.sort_by_key(|seed| seed.reachability);
    }

    fn mark_reached(&mut self, m: &CoreMachine, step: &Val, queue: &mut Vec<usize>) {
        if queue.len() >= REACHED_STATES {
            return;
        }
        let Some(seed) = Seed::reached(m, step) else {
            return;
        };
        let index = self
            .seeds
            .iter()
            .position(|known| known.cfg == seed.cfg)
            .unwrap_or(self.seeds.len());
        if index == self.seeds.len() {
            self.seeds.push(seed);
        } else if self.seeds[index].reachability == Reachability::Reached {
            return;
        } else {
            self.seeds[index].reachability = Reachability::Reached;
        }
        queue.push(index);
    }

    fn evaluate(&mut self, seed: usize, rs: &[&Rule<'_>]) -> EvalOutcome {
        let seed = &self.seeds[seed];
        let mut body = seed.init.clone();
        for r in rs {
            body = Expr::MethodCall {
                base: Box::new(body),
                method: r.decl.name.clone(),
                args: vec![],
                result_ty: seed.init.ty().clone(),
            };
        }
        let test_body = Expr::Field {
            base: Box::new(body),
            field: "last".to_owned(),
            result_ty: T::Step(MachineRef::plain(self.core.machines[self.machine].name.clone())),
        };
        // CoreEval initializes from the first state. Witnesses quantify over all configurations.
        let Ok(probe_core) = self.core.try_reseal(|draft| {
            draft.tests[0].body = test_body;
            if seed.state != 0 {
                draft.machines[self.machine].states.swap(0, seed.state);
            }
        }) else {
            return EvalOutcome::Refused("invalid-core".to_owned());
        };
        self.eval(&probe_core)
    }

    fn evaluate_input(&mut self, seed: usize, rule_name: &str, args: &[Expr]) -> EvalOutcome {
        let seed = &self.seeds[seed];
        let body = Expr::MethodCall {
            base: Box::new(seed.init.clone()),
            method: rule_name.to_owned(),
            args: args.to_vec(),
            result_ty: seed.init.ty().clone(),
        };
        let test_body = Expr::Field {
            base: Box::new(body),
            field: "last".to_owned(),
            result_ty: T::Step(MachineRef::plain(self.core.machines[self.machine].name.clone())),
        };
        let Ok(probe_core) = self.core.try_reseal(|draft| {
            draft.tests[0].body = test_body;
            if seed.state != 0 {
                draft.machines[self.machine].states.swap(0, seed.state);
            }
        }) else {
            return EvalOutcome::Refused("invalid-core".to_owned());
        };
        self.eval(&probe_core)
    }

    fn probe_auto(&mut self, seed: usize, rs: &[Rule<'_>]) -> ProbeOutcome {
        for r in rs {
            match self.evaluate(seed, &[r]) {
                EvalOutcome::Finished(v) => return ProbeOutcome::Ok(v),
                EvalOutcome::Refused(reason) if reason == "input-rule-not-enabled" => (),
                EvalOutcome::Refused(code) => return ProbeOutcome::Refused(code),
                EvalOutcome::Incomplete { .. } => {
                    self.incomplete += 1;
                    return ProbeOutcome::Timeout;
                }
                EvalOutcome::SoundnessFault { .. } => return ProbeOutcome::Fault,
            }
        }
        ProbeOutcome::Skipped
    }

    fn probe_input(&mut self, seed: usize, rule_name: &str, args: &[Expr]) -> ProbeOutcome {
        match self.evaluate_input(seed, rule_name, args) {
            EvalOutcome::Finished(v) => ProbeOutcome::Ok(v),
            EvalOutcome::Refused(reason) if reason == "input-rule-not-enabled" => {
                ProbeOutcome::Skipped
            }
            EvalOutcome::Refused(code) => ProbeOutcome::Refused(code),
            EvalOutcome::Incomplete { .. } => {
                self.incomplete += 1;
                ProbeOutcome::Timeout
            }
            EvalOutcome::SoundnessFault { .. } => ProbeOutcome::Fault,
        }
    }

    fn run(&mut self, seed: usize, rs: &[&Rule<'_>]) -> Option<Val> {
        if let EvalOutcome::Finished(v) = self.evaluate(seed, rs) {
            Some(v)
        } else {
            None
        }
    }

    /// Whether the one-step peak `first`/`second` at `seed` closes within one further step.
    fn closes(
        &mut self,
        seed: usize,
        (first, second): (&Rule<'_>, &Rule<'_>),
        (after_first, after_second): (&Val, &Val),
    ) -> bool {
        let first_then_second = self.run(seed, &[first, second]);
        let second_then_first = self.run(seed, &[second, first]);
        first_then_second
            .as_ref()
            .is_some_and(|v| same_cfg(v, after_second))
            || second_then_first
                .as_ref()
                .is_some_and(|v| same_cfg(v, after_first))
            || matches!(
                (&first_then_second, &second_then_first),
                (Some(v), Some(w)) if same_cfg(v, w)
            )
    }

    /// Two rule paths from `seed` that end in distinct configurations where no rule fires.
    /// The search is bounded and only proposes a witness for the kernel to check.
    fn divergence(&mut self, seed: usize, rs: &[Rule<'_>]) -> Option<(Vec<usize>, Vec<usize>)> {
        let start = self.run(seed, &[])?;
        let mut visited = vec![start.clone()];
        let mut stuck: Vec<(Vec<usize>, Val)> = Vec::new();
        let mut frontier = vec![(Vec::new(), start)];
        for _ in 0..=DIVERGENCE_DEPTH {
            let mut next = Vec::new();
            for (path, state) in frontier {
                let mut fired = false;
                for index in 0..rs.len() {
                    let mut extended = path.clone();
                    extended.push(index);
                    let steps: Vec<&Rule<'_>> = extended.iter().map(|&step| &rs[step]).collect();
                    match self.evaluate(seed, &steps) {
                        EvalOutcome::Finished(reached) => {
                            fired = true;
                            if visited.len() < DIVERGENCE_STATES
                                && !visited.iter().any(|known| same_cfg(known, &reached))
                            {
                                visited.push(reached.clone());
                                next.push((extended, reached));
                            }
                        }
                        EvalOutcome::Refused(_) => {}
                        EvalOutcome::Incomplete { .. } | EvalOutcome::SoundnessFault { .. } => {
                            return None;
                        }
                    }
                }
                if !fired {
                    if let Some((other, _)) = stuck.iter().find(|(_, end)| !same_cfg(end, &state))
                    {
                        return Some((other.clone(), path));
                    }
                    stuck.push((path, state));
                }
            }
            frontier = next;
        }
        None
    }

    fn holds(&mut self, v: &Val, e: &Expr) -> Truth {
        let Some(body) = self.bind_tapes(v, e) else {
            return Truth::Unknown;
        };
        let Ok(probe_core) = self.core.with_tests(vec![TestDecl {
            name: "probe".to_owned(),
            body,
            hook_binds: vec![],
        }]) else {
            return Truth::Unknown;
        };
        match self.eval(&probe_core) {
            EvalOutcome::Finished(Val::Bool(true)) => Truth::Holds,
            EvalOutcome::Finished(Val::Bool(false)) => Truth::Fails,
            EvalOutcome::Refused(code) => Truth::Refused(code),
            EvalOutcome::Finished(_)
            | EvalOutcome::Incomplete { .. }
            | EvalOutcome::SoundnessFault { .. } => Truth::Unknown,
        }
    }

    fn bind_tapes(&self, v: &Val, e: &Expr) -> Option<Expr> {
        let Val::Step(step) = v else {
            return None;
        };
        let tapes = &step.tapes;

        let mut body = e.clone();
        for (k, v) in tapes {
            let expr = match v {
                Val::Z(n) => Expr::BigInt(n.to_string(), T::Int(IntWidth::Int)),
                Val::Int(w, n) => Expr::Int(*n, T::Int(*w)),
                Val::Bool(b) => Expr::Bool(*b, T::Bool),
                _ => return None,
            };
            body = Expr::Let {
                pat: Pat::Bind(VarId {
                    id: u32::try_from(
                        self.core.machines[self.machine]
                            .tapes
                            .iter()
                            .position(|t| t.name == *k)?,
                    )
                    .ok()?,
                    name_hint: k.clone(),
                }),
                ty: self.core.machines[self.machine]
                    .tapes
                    .iter()
                    .find(|t| t.name == *k)
                    .map(|t| Box::new(t.ty.clone())),
                value: Box::new(expr),
                body: Box::new(body),
                result_ty: T::Bool,
            };
        }
        Some(body)
    }
}

/// Rule applications explored from one seed while searching for divergent terminal states.
const DIVERGENCE_DEPTH: usize = 6;
/// Distinct configurations explored from one seed.
const DIVERGENCE_STATES: usize = 48;
/// Seeds with a peak that does not close in one step from which divergence is searched.
const DIVERGENCE_SEEDS: usize = 8;

fn same_cfg(x: &Val, y: &Val) -> bool {
    matches!((x, y), (Val::Step(step), Val::Step(step2)) if step.tapes == step2.tapes && step.state == step2.state)
}

/// Up to `limit` seeds where two rules reach different configurations.
/// With `conflict`, a peak that closes within one further step is skipped.
fn peaks(search: &mut Search, rs: &[Rule<'_>], conflict: bool, limit: usize) -> Vec<Peak> {
    let mut found = Vec::new();
    for (left, first) in rs.iter().enumerate() {
        for (right, second) in rs.iter().enumerate().skip(left + 1) {
            if conflict && independent(first, second) {
                continue;
            }
            for seed in 0..search.seeds.len() {
                if found.len() >= limit {
                    return found;
                }
                let (Some(after_first), Some(after_second)) =
                    (search.run(seed, &[first]), search.run(seed, &[second]))
                else {
                    continue;
                };
                if same_cfg(&after_first, &after_second)
                    || (conflict
                        && search.closes(seed, (first, second), (&after_first, &after_second)))
                {
                    continue;
                }
                found.push(Peak { seed, left, right });
            }
        }
    }
    found
}

const REDUCE: &str = "Bind.bind, Pure.pure, KayoLift.kLift, KayoInt.kAdd, KayoInt.kSub, KayoInt.kMul, KayoInt.kDiv, KayoInt.kRem, KayoInt.kTruncDiv, KayoInt.kTruncRem, KayoInt.kNeg, kayoCheckInt, KayoRes.bind, KayoStepOut.toRule";

fn unordered(out: &mut String, n: &str, rs: &[Rule<'_>]) {
    for (i, r) in rs.iter().enumerate() {
        let _ = writeln!(
            out,
            "def R{i} (h : __KayoHooks) (a b : {n}Cfg) : Prop := ∃ e, {} h a = .ok (b,e)",
            r.name
        );
    }
    let _ = writeln!(
        out,
        "inductive UnorderedStep (h : __KayoHooks) : {n}Cfg → {n}Cfg → Prop where"
    );
    for i in 0..rs.len() {
        let _ = writeln!(out, "  | r{i} {{a b}} : R{i} h a b → UnorderedStep h a b");
    }
}

fn unique(out: &mut String, n: &str, rel: &str, proof: &str) {
    let _ = writeln!(
        out,
        r"
theorem {proof}_terminal_unique (h : __KayoHooks) {{a b c : {n}Cfg}}
    (ab : Star ({rel} h) a b) (ac : Star ({rel} h) a c)
    (hb : Terminal ({rel} h) b) (hc : Terminal ({rel} h) c) : b = c :=
  ({proof} h).terminal_unique ab ac hb hc"
    );
}

fn determinism(
    out: &mut String,
    n: &str,
    rs: &[Rule<'_>],
    search: Option<&mut Search>,
) -> MetaVerdict {
    let _ = writeln!(
        out,
        "theorem ordered (h : __KayoHooks) : Deterministic ({n}StepRel h) := {n}_deterministic h"
    );
    unique(out, n, &format!("{n}StepRel"), "ordered");
    unordered(out, n, rs);
    if let Some(search) = search
        && let Some(peak) = peaks(search, rs, false, 1).into_iter().next()
    {
        let _ = writeln!(
            out,
            r"
theorem overlap : OverlapWitness (UnorderedStep __KayoHooks.empty) := by
  refine ⟨{}, _, _, .r{} ⟨_, rfl⟩, .r{} ⟨_, rfl⟩, ?_⟩
  intro eq
  simp at eq",
            search.seeds[peak.seed].cfg, peak.left, peak.right
        );
        return MetaVerdict::Counterexample;
    }
    out.push_str("\ntheorem unordered (h : __KayoHooks) : Deterministic (UnorderedStep h) := by\n  intro a b c left right\n");
    if rs.is_empty() {
        out.push_str("  cases left\n");
    } else {
        out.push_str("  cases left with\n");
    }
    for (i, r) in rs.iter().enumerate() {
        let _ = writeln!(
            out,
            "  | r{i} p =>\n    obtain ⟨_, p⟩ := p\n    cases right with"
        );
        for (j, s) in rs.iter().enumerate() {
            let _ = writeln!(out, "    | r{j} q =>\n      obtain ⟨_, q⟩ := q");
            if i == j {
                out.push_str("      exact (Prod.mk.inj (KayoRule.ok.inj (p.symm.trans q))).1\n");
            } else {
                let _ = writeln!(
                    out,
                    r"      simp [{}, {}, {REDUCE}] at p q
      repeat' first | contradiction | split at p | split at q
      all_goals grind",
                    r.name, s.name
                );
            }
        }
    }
    unique(out, n, "UnorderedStep", "unordered");
    MetaVerdict::Proof
}

/// Kernel-checked failure of one pair of rules to commute in one step.
/// The union of all rules can still be confluent, so this theorem refutes nothing.
fn noncommuting(out: &mut String, rs: &[Rule<'_>], seed: &str, peak: &Peak) {
    let (i, j) = (peak.left, peak.right);
    let _ = writeln!(
        out,
        r"
theorem conflict : ∃ a b c, R{i} __KayoHooks.empty a b ∧ R{j} __KayoHooks.empty a c ∧
    ¬ ∃ d, (b = d ∨ R{j} __KayoHooks.empty b d) ∧ (c = d ∨ R{i} __KayoHooks.empty c d) := by
  refine ⟨{seed}, _, _, ⟨_, rfl⟩, ⟨_, rfl⟩, ?_⟩
  rintro ⟨d, x, y⟩
  simp [R{i}, R{j}, {}, {}, {REDUCE}] at x y <;> grind

theorem noncommuting : ¬ Commutes (R{i} __KayoHooks.empty) (R{j} __KayoHooks.empty) := by
  obtain ⟨_, _, _, p, q, noJoin⟩ := conflict
  exact fun comm => noJoin (comm p q)",
        rs[i].name, rs[j].name
    );
}

fn star_chain(path: &[usize]) -> String {
    path.iter().rev().fold(".refl".to_owned(), |rest, rule| {
        format!(".step (.r{rule} ⟨_, rfl⟩) ({rest})")
    })
}

/// Kernel-checked refutation of confluence: two runs from one configuration that end in
/// distinct terminal configurations, which therefore have no common reduct.
fn nonconfluent(out: &mut String, rs: &[Rule<'_>], seed: &str, left: &[usize], right: &[usize]) {
    let mut stuck = String::from("  · intro _ step\n    cases step with\n");
    let mut rules = String::new();
    for (index, rule) in rs.iter().enumerate() {
        let _ = writeln!(
            stuck,
            "    | r{index} p =>\n      obtain ⟨_, p⟩ := p\n      simp [{}, {REDUCE}] at p <;> (repeat' first | contradiction | split at p) <;> grind",
            rule.name
        );
        let _ = write!(rules, "{}, ", rule.name);
    }
    let _ = writeln!(
        out,
        r"
theorem divergent : ∃ a b c, Star (UnorderedStep __KayoHooks.empty) a b ∧
    Star (UnorderedStep __KayoHooks.empty) a c ∧
    Terminal (UnorderedStep __KayoHooks.empty) b ∧ Terminal (UnorderedStep __KayoHooks.empty) c ∧
    b ≠ c := by
  refine ⟨{seed}, _, _, {}, {}, ?_, ?_, ?_⟩
{stuck}{stuck}  · intro same
    first | (simp at same <;> grind) | (simp [{rules}{REDUCE}] at same <;> grind)

theorem nonconfluent : ¬ Confluent (UnorderedStep __KayoHooks.empty) := by
  obtain ⟨_, _, _, left, right, stuckLeft, stuckRight, distinct⟩ := divergent
  exact fun conf => distinct (conf.terminal_unique left right stuckLeft stuckRight)",
        star_chain(left),
        star_chain(right)
    );
}

fn confluence(
    out: &mut String,
    n: &str,
    rs: &[Rule<'_>],
    search: Option<&mut Search>,
) -> MetaVerdict {
    unordered(out, n, rs);
    if let Some(search) = search {
        let found = peaks(search, rs, true, DIVERGENCE_SEEDS);
        let mut explored = BTreeSet::new();
        for peak in &found {
            if explored.insert(peak.seed)
                && let Some((left, right)) = search.divergence(peak.seed, rs)
            {
                nonconfluent(out, rs, &search.seeds[peak.seed].cfg, &left, &right);
                return MetaVerdict::Counterexample;
            }
        }
        if let Some(peak) = found.first() {
            noncommuting(out, rs, &search.seeds[peak.seed].cfg, peak);
            return MetaVerdict::Inconclusive;
        }
    }
    commuting(out, n, rs);
    MetaVerdict::Proof
}

/// Confluence from pairwise one-step commutation of every pair of rules.
fn commuting(out: &mut String, n: &str, rs: &[Rule<'_>]) {
    for (i, r) in rs.iter().enumerate() {
        for (j, s) in rs.iter().enumerate().skip(i + 1) {
            let _ = writeln!(
                out,
                r"
theorem commute_{i}_{j} (h : __KayoHooks) : Commutes (R{i} h) (R{j} h) := by
  rintro a b c ⟨x, p⟩ ⟨y, q⟩
  simp [{}, {}, {REDUCE}] at p q
  repeat' first | contradiction | split at p | split at q",
                r.name, s.name
            );
            if independent(r, s) {
                let mut join = "b".to_owned();
                for field in &s.writes {
                    let path = if field == ".state" {
                        "state".to_owned()
                    } else {
                        format!("tapes.{}", lean_ident(field))
                    };
                    join = format!("{{ {join} with {path} := c.{path} }}");
                }
                let _ = writeln!(
                    out,
                    r"  all_goals
    refine ⟨{join}, .inr ⟨y, ?_⟩, .inr ⟨x, ?_⟩⟩
    all_goals simp [{}, {}, {REDUCE}] at * <;> grind",
                    r.name, s.name
                );
            } else {
                let _ = writeln!(
                    out,
                    r"  all_goals
    first
    | grind
    | (suffices ∃ d, {} h b = .ok (d,y) ∧ {} h c = .ok (d,x) by
         obtain ⟨d,u,v⟩ := this
         exact ⟨d, .inr ⟨y,u⟩, .inr ⟨x,v⟩⟩
       simp [{}, {}, {REDUCE}] at *
       all_goals repeat' (split at * <;> simp_all)
       all_goals grind)",
                    s.name, r.name, r.name, s.name
                );
            }
        }
    }
    out.push_str("\ntheorem diamond (h : __KayoHooks) : Diamond (UnorderedStep h) := by\n  intro a b c left right\n");
    if rs.is_empty() {
        out.push_str("  cases left\n");
    } else {
        out.push_str("  cases left with\n");
    }
    for i in 0..rs.len() {
        let _ = writeln!(out, "  | r{i} p =>\n    cases right with");
        for j in 0..rs.len() {
            let _ = writeln!(out, "    | r{j} q =>");
            if i == j {
                out.push_str("      obtain ⟨_, p⟩ := p\n      obtain ⟨_, q⟩ := q\n      exact ⟨_, .inl (Prod.mk.inj (KayoRule.ok.inj (p.symm.trans q))).1, .inl rfl⟩\n");
            } else {
                let (x, y, args) = if i < j {
                    ("u", "v", "p q")
                } else {
                    ("v", "u", "q p")
                };
                let _ = writeln!(
                    out,
                    "      obtain ⟨d, {x}, {y}⟩ := commute_{}_{} h {args}\n      exact ⟨d, u.imp_right .r{j}, v.imp_right .r{i}⟩",
                    i.min(j),
                    i.max(j)
                );
            }
        }
    }
    out.push_str("\ntheorem confluent (h : __KayoHooks) : Confluent (UnorderedStep h) := (diamond h).confluent\n");
    unique(out, n, "UnorderedStep", "confluent");
}

fn ordered_simp(n: &str, rs: &[Rule<'_>]) -> String {
    let mut names = format!("{n}_step_fn, {n}_step_from, kayoDispatch, {REDUCE}");
    for r in rs {
        let _ = write!(names, ", {}", r.name);
    }
    names
}

fn sum_terms<'a>(e: &'a Expr, state: &str, terms: &mut Vec<&'a str>) -> bool {
    match e {
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
            ..
        } => sum_terms(lhs, state, terms) && sum_terms(rhs, state, terms),
        Expr::Field { base, field, .. }
            if matches!(&**base,Expr::Field{base,field,..}
            if field=="tapes" && matches!(&**base,Expr::Var(name,_) if name.as_str()==state)) =>
        {
            terms.push(field);
            true
        }
        _ => false,
    }
}

fn conserved_sum<'a>(e: &'a Expr, pre: &str, post: &str) -> Option<Vec<&'a str>> {
    let Expr::Binary { op, lhs, rhs, .. } = e else {
        return None;
    };
    if *op == BinOp::And {
        return conserved_sum(lhs, pre, post).or_else(|| conserved_sum(rhs, pre, post));
    }
    let (mut left, mut right) = (vec![], vec![]);
    (*op == BinOp::Eq
        && sum_terms(lhs, pre, &mut left)
        && sum_terms(rhs, post, &mut right)
        && left == right)
        .then_some(left)
}

fn supply_predicate(core: &CoreProgram, m: &CoreMachine) -> Result<(String, String), LangError> {
    for law in &core.laws {
        let LawBody::Steps {
            machine,
            s1,
            s2,
            body,
            ..
        } = &law.body
        else {
            continue;
        };
        if *machine != m.name {
            continue;
        }
        let Some(terms) = conserved_sum(body, s1, s2) else {
            continue;
        };
        let Some(first) = m.tapes.iter().find(|t| t.name == terms[0]) else {
            continue;
        };
        let widen = match first.ty {
            TypeExpr::Int => "",
            TypeExpr::U8 | TypeExpr::U16 | TypeExpr::U32 | TypeExpr::U64 => ".toNat",
            _ => continue,
        };
        if terms
            .iter()
            .all(|k| m.tapes.iter().any(|t| t.name == *k && t.ty == first.ty))
        {
            let sum = terms
                .iter()
                .map(|k| format!("c.tapes.{}{widen}", lean_ident(k)))
                .collect::<Vec<_>>()
                .join(" + ");
            let ty_name = match first.ty {
                TypeExpr::Int => "Int",
                TypeExpr::U8 => "UInt8",
                TypeExpr::U16 => "UInt16",
                TypeExpr::U32 => "UInt32",
                _ => "UInt64",
            };
            return Ok((ty_name.to_owned(), format!("{sum} = supply{widen}")));
        }
    }
    Err(error(
        "provide --invariant or a step law equating the same sum of integer tapes before and after a step",
    ))
}

/// Witness of a labeled step from a configuration where `expr` holds to one where the emitted
/// predicate is false. Only an `Ok` step is a transition: a refused or disabled label has no
/// successor and cannot violate preservation.
fn violation(
    search: &mut Search,
    m: &CoreMachine,
    rs: &[Rule<'_>],
    expr: &Expr,
) -> Option<(String, Reachability)> {
    let n = &m.name;
    let inputs = input_rule_entries(m);
    for seed in 0..search.seeds.len() {
        let Some(start) = search.run(seed, &[]) else {
            continue;
        };
        if search.holds(&start, expr) != Truth::Holds {
            continue;
        }
        let cfg = search.seeds[seed].cfg.clone();
        let reachability = search.seeds[seed].reachability;
        if let ProbeOutcome::Ok(next) = search.probe_auto(seed, rs)
            && search.holds(&next, expr).refutes()
        {
            return Some((
                format!("⟨{cfg}, _, ⟨_, .auto, {n}_step_sound rfl⟩, ?_, ?_⟩"),
                reachability,
            ));
        }
        for (rn, rule) in &inputs {
            let Some(arg_sets) = sample_input_args(rule) else {
                continue;
            };
            for (arg_exprs, lean_args) in arg_sets {
                if let ProbeOutcome::Ok(next) = search.probe_input(seed, &rule.name, &arg_exprs)
                    && search.holds(&next, expr).refutes()
                {
                    return Some((
                        format!(
                            "⟨{cfg}, _, ⟨_, .input_{rn}{lean_args}, .input_{rn}{lean_args} rfl⟩, ?_, ?_⟩"
                        ),
                        reachability,
                    ));
                }
            }
        }
    }
    None
}

fn invariant(
    out: &mut String,
    m: &CoreMachine,
    rs: &[Rule<'_>],
    cfg: &MetaConfig,
    core: &CoreProgram,
) -> Result<(MetaVerdict, Option<Reachability>), LangError> {
    let n = &m.name;
    let inputs = input_rule_entries(m);
    let (assertion, parameter) = if let Some(src) = &cfg.invariant {
        let (expr, inv) = predicate(m, src)?;
        let _ = writeln!(out, "def I (c : {n}Cfg) : Prop := {inv}");
        let mut found = None;
        if let Some(mut search) = Search::new(core, m, Some(&expr), &[]) {
            search.explore_reached(core, m, rs);
            found = violation(&mut search, m, rs, &expr);
            search.reject_fault()?;
        }
        if let Some((witness, reachability)) = found {
            let _ = writeln!(
                out,
                r"
-- {}
theorem violation : ∃ a b, {n}HandledStepRel __KayoHooks.empty a b ∧ I a ∧ ¬ I b := by
  refine {witness} <;> unfold I <;> decide",
                reachability.describe()
            );
            return Ok((MetaVerdict::Counterexample, Some(reachability)));
        }
        ("I", "")
    } else {
        let (ty, inv) = supply_predicate(core, m)?;
        let _ = writeln!(
            out,
            "variable (supply : {ty})\ndef I (c : {n}Cfg) : Prop := {inv}"
        );
        ("(I supply)", "supply ")
    };
    let term = if let Some(src) = &cfg.final_predicate {
        predicate(m, src)?.1
    } else {
        format!("{n}_step_fn h c = .propNone")
    };
    let simp = ordered_simp(n, rs);
    let mut input_arms = String::new();
    for (rn, r) in &inputs {
        let mut binders = String::new();
        for k in 0..r.input.iter().chain(&r.extra_inputs).count() {
            let _ = write!(binders, " arg{k}");
        }
        let _ = writeln!(
            input_arms,
            "  | input_{rn}{binders} =>\n    simp [I, {n}_eval_label, {n}_rule_{rn}, {REDUCE}] at p hi ⊢\n    repeat' split at p\n    all_goals grind"
        );
    }
    let _ = writeln!(
        out,
        r"
def Final (h : __KayoHooks) (c : {n}Cfg) : Prop := {term}

theorem preserved_labeled (h : __KayoHooks) {{a b : {n}Cfg}} {{lbl : {n}Label}} {{ev}}
    (step : {n}Step h a lbl (.ok b ev)) (hi : {assertion} a) : {assertion} b := by
  have p := {n}_labeled_step_complete step
  cases lbl with
  | auto =>
    simp [I, {n}_eval_label, {simp}] at p hi ⊢
    repeat' split at p
    all_goals grind
{input_arms}
theorem preserved (h : __KayoHooks) : Preserved ({n}StepRel h) {assertion} := by
  rintro a b ⟨_, step⟩ hi
  exact preserved_labeled {parameter}h step hi

theorem preserved_handled (h : __KayoHooks) : Preserved ({n}HandledStepRel h) {assertion} := by
  rintro a b ⟨_, _, step⟩ hi
  exact preserved_labeled {parameter}h step hi

theorem reachable (h : __KayoHooks) {{a b}} (ab : {n}Star h a b) (ha : {assertion} a) : {assertion} b :=
  ab.preserved (preserved {parameter}h) ha

theorem reachable_handled (h : __KayoHooks) {{a b}} (ab : {n}HandledStar h a b) (ha : {assertion} a) : {assertion} b :=
  ab.preserved (preserved_handled {parameter}h) ha

theorem progress (h : __KayoHooks) : Progress ({n}StepRel h) {assertion} (Final h) := by
  intro a hi
  by_cases hf : Final h a
  · exact .inl hf
  right
  suffices ∃ b ev, {n}_step_fn h a = .ok (b, ev) by
    obtain ⟨b,ev,p⟩ := this
    exact ⟨b,ev,{n}_step_sound p⟩
  simp [I, Final, {simp}] at *
  repeat' split
  all_goals (try simp_all) <;> grind

theorem final_of_terminal (h : __KayoHooks) {{a b}} (ha : {assertion} a)
    (ab : {n}Star h a b) (hb : Terminal ({n}StepRel h) b) : Final h b :=
  (progress {parameter}h).final_of_terminal (preserved {parameter}h) ha ab hb"
    );
    Ok((MetaVerdict::Proof, None))
}

fn public_equal(a: &Val, b: &Val, cfg: &MetaConfig) -> bool {
    let (Val::Step(step), Val::Step(step2)) = (a, b) else {
        return false;
    };
    let StepVal { tapes: x, state: first, .. } = &**step;
    let StepVal { tapes: y, state: second, .. } = &**step2;
    first == second
        && cfg.public_tapes.iter().all(|k| x.get(k) == y.get(k))
        && (cfg
            .disclosure
            .as_ref()
            .is_none_or(|k| x.get(k) != Some(&Val::Bool(true)))
            || x == y)
}

/// Whether the observer sees equal outcomes, or `None` when either run is incomplete.
fn public_outcome_equal(a: &ProbeOutcome, b: &ProbeOutcome, cfg: &MetaConfig) -> Option<bool> {
    match (a, b) {
        (ProbeOutcome::Timeout | ProbeOutcome::Fault, _)
        | (_, ProbeOutcome::Timeout | ProbeOutcome::Fault) => None,
        (ProbeOutcome::Ok(x), ProbeOutcome::Ok(y)) => Some(
            public_equal(x, y, cfg)
                && matches!(
                    (x, y),
                    (Val::Step(step), Val::Step(step2)) if step.event == step2.event
                ),
        ),
        (ProbeOutcome::Refused(c1), ProbeOutcome::Refused(c2)) => Some(c1 == c2),
        (ProbeOutcome::Skipped, ProbeOutcome::Skipped) => Some(true),
        _ => Some(false),
    }
}

/// Two configurations with equal public projections whose step under `label` differs publicly.
struct Leak {
    left: String,
    right: String,
    label: String,
    reachability: Reachability,
}

/// First leak between two reached configurations, else the first leak between any two seeds.
fn leak(
    search: &mut Search,
    machine: &CoreMachine,
    rs: &[Rule<'_>],
    cfg: &MetaConfig,
) -> Option<Leak> {
    let reached = search
        .seeds
        .iter()
        .take_while(|s| s.reachability == Reachability::Reached)
        .count();
    let mut labels = vec![(".auto".to_owned(), None)];
    for (rn, rule) in input_rule_entries(machine) {
        for (args, lean_args) in sample_input_args(rule).unwrap_or_default() {
            labels.push((
                format!("{}Label.input_{rn}{lean_args}", machine.name),
                Some((rule.name.as_str(), args)),
            ));
        }
    }
    for limit in [reached, search.seeds.len()] {
        for (label, input) in &labels {
            let mut seen: Vec<(usize, Val, ProbeOutcome)> = vec![];
            for idx in 0..limit {
                let Some(start) = search.run(idx, &[]) else {
                    continue;
                };
                let outcome = match input {
                    None => search.probe_auto(idx, rs),
                    Some((rule, args)) => search.probe_input(idx, rule, args),
                };
                if let Some((other, ..)) = seen.iter().find(|(_, other_start, other_outcome)| {
                    public_equal(&start, other_start, cfg)
                        && public_outcome_equal(&outcome, other_outcome, cfg) == Some(false)
                }) {
                    let (left, right) = (&search.seeds[idx], &search.seeds[*other]);
                    return Some(Leak {
                        left: left.cfg.clone(),
                        right: right.cfg.clone(),
                        label: label.clone(),
                        reachability: left.reachability.max(right.reachability),
                    });
                }
                seen.push((idx, start, outcome));
            }
        }
    }
    None
}

fn projection(m: &CoreMachine, cfg: &MetaConfig) -> Result<String, LangError> {
    let mut partition = BTreeSet::new();
    for k in cfg.public_tapes.iter().chain(&cfg.secret_tapes) {
        if !m.tapes.iter().any(|t| t.name == *k) || !partition.insert(k) {
            return Err(error(format!("unknown or repeated tape {k}")));
        }
    }
    if cfg.public_tapes.is_empty()
        || (!cfg.secret_tapes.is_empty() && partition.len() != m.tapes.len())
    {
        return Err(error(
            "provide public tapes and an optional complete secret complement",
        ));
    }
    let mut obs = "c.state".to_owned();
    for t in &cfg.public_tapes {
        let _ = write!(obs, ", c.tapes.{}", lean_ident(t));
    }
    if let Some(g) = &cfg.disclosure {
        if !cfg.public_tapes.contains(g)
            || !m
                .tapes
                .iter()
                .any(|t| t.name == *g && t.ty == TypeExpr::Bool)
        {
            return Err(error("disclosure must name a public Bool tape"));
        }
        for t in &m.tapes {
            if !cfg.public_tapes.contains(&t.name) {
                let _ = write!(
                    obs,
                    ", (if c.tapes.{} then some c.tapes.{} else none)",
                    lean_ident(g),
                    lean_ident(&t.name)
                );
            }
        }
    }
    Ok(obs)
}

#[expect(
    clippy::too_many_lines,
    reason = "emits labeled noninterference proof and interference witness modules"
)]
fn privacy(
    out: &mut String,
    m: &CoreMachine,
    rs: &[Rule<'_>],
    cfg: &MetaConfig,
    core: &CoreProgram,
) -> Result<(MetaVerdict, Option<Reachability>), LangError> {
    let n = &m.name;
    let ev = m
        .emits
        .as_ref()
        .map_or_else(|| "Unit".to_owned(), |t| lean_type(core, t));
    let obs = projection(m, cfg)?;
    let inputs = input_rule_entries(m);
    let simp = ordered_simp(n, rs);
    let mut all_simp = simp.clone();
    for (rn, _) in &inputs {
        let _ = write!(all_simp, ", {n}_rule_{rn}");
    }
    let _ = writeln!(
        out,
        r"
def Public (c : {n}Cfg) := ({obs})
def EqPub (a b : {n}Cfg) := Public a = Public b
abbrev Logged := {n}Cfg × List {ev}
def Obs (a : Logged) := (Public a.1, a.2)
def LoggedStep (h : __KayoHooks) (a b : Logged) : Prop :=
  ∃ e, {n}AutoStep h a.1 e b.1 ∧ b.2 = a.2 ++ e.toList
def view (r : KayoRule ({n}Cfg × Option {ev})) := match r with
  | .ok (c, e) => some (KayoStepOut.ok (Public c) e)
  | .refused code => some (KayoStepOut.refused code)
  | .timeout => some KayoStepOut.timeout
  | .propNone => none
def ObsStepOut (out : KayoStepOut {n}Cfg {ev}) := match out with
  | .ok c e => KayoStepOut.ok (Public c) e
  | .refused code => KayoStepOut.refused code
  | .timeout => KayoStepOut.timeout"
    );
    let secrets: Vec<usize> = (0..m.tapes.len())
        .filter(|&i| !cfg.public_tapes.contains(&m.tapes[i].name))
        .collect();
    let mut search = Search::new(core, m, None, &secrets);
    let found = search.as_mut().and_then(|s| {
        s.explore_reached(core, m, rs);
        leak(s, m, rs, cfg)
    });
    if let Some(search) = &search {
        search.reject_fault()?;
    }
    let verdict = if let Some(Leak {
        left,
        right,
        label,
        reachability,
    }) = found
    {
        let _ = writeln!(
            out,
            r"
-- {}
theorem interference : ∃ a b lbl, EqPub a b ∧
    view ({n}_eval_label __KayoHooks.empty a lbl) ≠ view ({n}_eval_label __KayoHooks.empty b lbl) := by
  refine ⟨{left}, {right}, {label}, by simp [EqPub, Public], ?_⟩
  simp [view, {n}_eval_label, {all_simp}, Public]",
            reachability.describe()
        );
        (MetaVerdict::Counterexample, Some(reachability))
    } else {
        if let Some(incomplete) = search.map(|s| s.incomplete).filter(|&n| n > 0) {
            let _ = writeln!(
                out,
                "-- incomplete: {incomplete} probes exhausted an evaluation bound and were not compared"
            );
        }
        let mut input_arms = String::new();
        for (rn, r) in &inputs {
            let mut binders = String::new();
            for k in 0..r.input.iter().chain(&r.extra_inputs).count() {
                let _ = write!(binders, " arg{k}");
            }
            let _ = writeln!(
                input_arms,
                "  | input_{rn}{binders} =>\n    simp [EqPub, Public, view, {n}_eval_label, {n}_rule_{rn}, {REDUCE}] at *\n    all_goals grind"
            );
        }
        let _ = writeln!(
            out,
            r"
theorem agree (h : __KayoHooks) (a b : {n}Cfg) (lbl : {n}Label) (eq : EqPub a b) :
    view ({n}_eval_label h a lbl) = view ({n}_eval_label h b lbl) := by
  cases lbl with
  | auto =>
    simp [EqPub, Public, view, {n}_eval_label, {simp}] at *
    all_goals grind
{input_arms}
theorem forward_labeled (h : __KayoHooks) {{a b : {n}Cfg}} {{lbl : {n}Label}} {{out : KayoStepOut {n}Cfg {ev}}}
    (eq : EqPub a b) (p : {n}Step h a lbl out) :
    ∃ out', {n}Step h b lbl out' ∧ ObsStepOut out = ObsStepOut out' := by
  have v := agree h a b lbl eq
  have hp := {n}_labeled_step_complete p
  cases out with
  | ok x e =>
    rw [hp] at v
    cases q : {n}_eval_label h b lbl with
    | ok z =>
      obtain ⟨y, f⟩ := z
      rw [q] at v
      simp [view] at v
      exact ⟨.ok y f, {n}_labeled_step_sound q, by simp [ObsStepOut, v]⟩
    | _ => rw [q] at v; simp [view] at v
  | refused code =>
    rw [hp] at v
    cases q : {n}_eval_label h b lbl with
    | refused c' =>
      rw [q] at v
      simp [view] at v
      exact ⟨.refused c', {n}_labeled_step_sound q, by simp [ObsStepOut, v]⟩
    | _ => rw [q] at v; simp [view] at v
  | timeout =>
    rw [hp] at v
    cases q : {n}_eval_label h b lbl with
    | timeout =>
      rw [q] at v
      exact ⟨.timeout, {n}_labeled_step_sound q, rfl⟩
    | _ => rw [q] at v; simp [view] at v

theorem forward (h : __KayoHooks) {{a b x e}} (eq : EqPub a b) (p : {n}AutoStep h a e x) :
    ∃ y, {n}AutoStep h b e y ∧ EqPub x y := by
  obtain ⟨out', q, hobs⟩ := forward_labeled h eq p
  cases out' with
  | ok y f =>
    simp [ObsStepOut] at hobs
    obtain ⟨he, rfl⟩ := hobs
    exact ⟨y, q, he⟩
  | refused _ => simp [ObsStepOut] at hobs
  | timeout => simp [ObsStepOut] at hobs

theorem one_step (h : __KayoHooks) {{a b x y e f}} (eq : EqPub a b)
    (p : {n}AutoStep h a e x) (q : {n}AutoStep h b f y) : EqPub x y ∧ e = f := by
  have v := agree h a b .auto eq
  rw [{n}_labeled_step_complete p, {n}_labeled_step_complete q] at v
  simp [view] at v
  exact v

theorem secure_labeled (h : __KayoHooks) {{a b : {n}Cfg}} {{lbl : {n}Label}}
    {{out₁ out₂ : KayoStepOut {n}Cfg {ev}}} (eq : EqPub a b)
    (p : {n}Step h a lbl out₁) (q : {n}Step h b lbl out₂) :
    ObsStepOut out₁ = ObsStepOut out₂ := by
  obtain ⟨out', q', hobs⟩ := forward_labeled h eq p
  have eq_out := {n}_labeled_deterministic q' q
  exact eq_out ▸ hobs

theorem liftStar {{σ ω : Type}} {{R : σ → σ → Prop}} {{obs : σ → ω}}
    (sim : ∀ {{a b x}}, obs a = obs b → R a x → ∃ y, R b y ∧ obs x = obs y)
    (det : Deterministic R) : NonInterferent R obs (fun a b => obs a = obs b) := by
  intro a b x y eq p q tx ty
  induction p generalizing b with
  | refl =>
    cases q with
    | refl => exact eq
    | step s _ =>
      obtain ⟨_, r, _⟩ := sim eq.symm s
      exact False.elim (tx r)
  | step s _ ih =>
    obtain ⟨b', t, he⟩ := sim eq s
    cases q with
    | refl => exact False.elim (ty t)
    | step u rest =>
      cases det t u
      exact ih he rest tx

theorem secure (h : __KayoHooks) : NonInterferent ({n}StepRel h) Public EqPub := by
  apply liftStar _ ({n}_deterministic h)
  rintro a b x eq ⟨e, p⟩
  obtain ⟨y, q, he⟩ := forward h eq p
  exact ⟨y, ⟨e, q⟩, he⟩

theorem secure_events (h : __KayoHooks) :
    NonInterferent (LoggedStep h) Obs (fun a b => Obs a = Obs b) := by
  apply liftStar
  · rintro a b x eq ⟨e, p, hx⟩
    obtain ⟨ha, hb⟩ := Prod.mk.inj eq
    obtain ⟨y, q, he⟩ := forward h ha p
    exact ⟨(y, b.2 ++ e.toList), ⟨e, q, rfl⟩, Prod.ext he (hx.trans (by rw [hb]; rfl))⟩
  · rintro a b c ⟨e, p, hb⟩ ⟨f, q, hc⟩
    obtain ⟨he, rfl⟩ := {n}_step_deterministic p q
    exact Prod.ext he (hb.trans hc.symm)
"
        );
        (MetaVerdict::Proof, None)
    };
    Ok(verdict)
}

/// Package root of the `kayo2lean v2` modules a refinement meta module refers to.
pub const REFINEMENT_PACKAGE: &str = "Pkg";

/// `KayoRefineChallenge` of refinement `name`: the frozen `Pkg.Challenge` module, then the
/// `Pkg.Proofs` scaffold that states the same goal in tactic mode.
fn refinement_module(core: &CoreProgram, name: &str) -> Result<MetaModule, LangError> {
    let (challenge, scaffold) =
        super::v2::refinement_challenge(core, REFINEMENT_PACKAGE, name)?;
    Ok(MetaModule {
        source: format!(
            "-- kayo:file {REFINEMENT_PACKAGE}/Challenge.lean\n{challenge}\n-- kayo:file {REFINEMENT_PACKAGE}/Proofs.lean\n{scaffold}"
        ),
        verdict: MetaVerdict::Inconclusive,
        reachability: None,
    })
}

/// Generate the Lean source of [`emit_meta_module`] without its verdict.
///
/// # Errors
/// Returns the errors of [`emit_meta_module`].
pub fn emit_meta(
    core: &CoreProgram,
    machine: &str,
    kind: MetaKind,
    cfg: &MetaConfig,
) -> Result<String, LangError> {
    emit_meta_module(core, machine, kind, cfg).map(|module| module.source)
}

/// Generate a Lean module importing the modular `Spec` package, with the conclusion it states.
/// Ordered properties use automatic steps. Unordered relations include all nullary rules,
/// including callable compose steps. Counterexample search probes up to 512 scalar tape
/// assignments per payload-free state using literals and adjacent values: every combination
/// when at most 512 exist, and otherwise rows that cover every pair of values of two tapes.
/// Invariant and noninterference search also probes the configurations that runs in the tests
/// reach, and [`MetaModule::reachability`] states whether a counterexample starts from them.
/// Build and audit the module before relying on the result. Search is bounded,
/// and an unsuccessful proof attempt is a Lean build error.
///
/// A confluence module is a [`MetaVerdict::Counterexample`] only when it states
/// `¬ Confluent` from two runs that end in distinct terminal configurations.
/// A pair of rules that fails to commute in one step yields [`MetaVerdict::Inconclusive`].
///
/// # Errors
/// Returns an error for unknown machines, input-rule machines on autonomous properties,
/// invalid predicates or invalid partitions, or when a search probe has a soundness fault.
pub fn emit_meta_module(
    core: &CoreProgram,
    machine: &str,
    kind: MetaKind,
    cfg: &MetaConfig,
) -> Result<MetaModule, LangError> {
    if kind == MetaKind::Refinement {
        return refinement_module(core, machine);
    }
    let m = core
        .machines
        .iter()
        .find(|m| m.name == machine)
        .ok_or_else(|| error(format!("unknown machine {machine}")))?;
    let callable = matches!(kind, MetaKind::Confluence | MetaKind::Determinism);
    let rs = rules(m, callable);
    let has_any_rules = !rs.is_empty()
        || (matches!(kind, MetaKind::InvariantProgress | MetaKind::NonInterference)
            && !m.rules.is_empty());
    if !has_any_rules && kind != MetaKind::Determinism {
        return Err(error("no applicable rules for this property"));
    }
    let mut out = format!(
        "import KayoPrelude\nimport Spec\nopen KayoSpec\nset_option autoImplicit false\nset_option linter.unusedSimpArgs false\nset_option linter.unusedVariables false\nset_option maxHeartbeats 2000000\nnamespace {machine}Meta{kind:?}\n"
    );
    let mut search = callable.then(|| Search::new(core, m, None, &[])).flatten();
    let (verdict, reachability) = match kind {
        MetaKind::Determinism => (determinism(&mut out, machine, &rs, search.as_mut()), None),
        MetaKind::InvariantProgress => invariant(&mut out, m, &rs, cfg, core)?,
        MetaKind::Confluence => (confluence(&mut out, machine, &rs, search.as_mut()), None),
        MetaKind::NonInterference => privacy(&mut out, m, &rs, cfg, core)?,
        MetaKind::Refinement => return refinement_module(core, machine),
    };
    if let Some(search) = &search {
        search.reject_fault()?;
    }
    let _ = writeln!(out, "end {machine}Meta{kind:?}");
    Ok(MetaModule {
        source: out,
        verdict,
        reachability,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::elaborate_spec;
    use std::collections::BTreeMap;

    fn seed(search: &Search, cfg: &str) -> usize {
        search
            .seeds
            .iter()
            .position(|seed| seed.cfg == cfg)
            .expect("seed configuration")
    }

    #[test]
    fn literal_arithmetic_keeps_its_checked_width() {
        let core = elaborate_spec("machine Byte { tapes { x: U8, } rule stay { x: v => v, } }")
            .expect("byte");
        let machine = &core.machines[0];
        let byte = T::Int(IntWidth::U8);
        let sum = Expr::Binary {
            op: BinOp::Add,
            mode: BinaryMode::Numeric(IntWidth::U8),
            lhs: Box::new(Expr::Int(255, byte.clone())),
            rhs: Box::new(Expr::Int(1, byte.clone())),
            result_ty: byte.clone(),
        };
        let tape = Expr::Var(
            VarId {
                id: 0,
                name_hint: "x".to_owned(),
            },
            byte,
        );
        let below = Expr::Binary {
            op: BinOp::Lt,
            mode: BinaryMode::Comparison,
            lhs: Box::new(tape),
            rhs: Box::new(sum),
            result_ty: T::Bool,
        };
        let mut guards = Vec::new();
        let (term, sort) = predicate_term(machine, &below, &mut guards).expect("predicate");
        assert!(sort == Sort::Bool);
        assert_eq!(
            term,
            "((Int.ofNat c.tapes.x.toNat) < ((255 : Int) + (1 : Int)))"
        );
        assert_eq!(
            guards,
            ["(0 ≤ ((255 : Int) + (1 : Int)) ∧ ((255 : Int) + (1 : Int)) ≤ 255)"]
        );

        for (width, bound) in [
            (IntWidth::U16, "≤ 65535)"),
            (IntWidth::U32, "≤ 4294967295)"),
            (IntWidth::U64, "≤ 18446744073709551615)"),
            (IntWidth::I64, "≤ 9223372036854775807)"),
            (IntWidth::U256, "≤ (Int.ofNat KAYO_U256_MAX))"),
        ] {
            let mut guards = Vec::new();
            guard_range(width, "t", &mut guards);
            assert!(guards[0].ends_with(bound), "{guards:?}");
        }
        let mut unbounded = Vec::new();
        guard_range(IntWidth::Int, "t", &mut unbounded);
        assert!(unbounded.is_empty());
    }

    #[test]
    fn overflowing_predicate_is_a_refusal_and_not_a_false_invariant() {
        let core = elaborate_spec("machine Byte { tapes { x: U8, } rule stay { x: v => v, } }")
            .expect("byte");
        let machine = &core.machines[0];
        let (expr, lean) = predicate(machine, "x + 1 == 0").expect("predicate");
        assert!(lean.contains("≤ 255)"), "{lean}");
        let mut search = Search::new(&core, machine, Some(&expr), &[]).expect("search");
        let at = |x: i128| Val::step(StepVal {
            machine: "Byte".to_owned(),
            tapes: BTreeMap::from([("x".to_owned(), Val::Int(IntWidth::U8, x))]),
            state: Val::Unit,
            event: Val::None,
        });
        let overflow = search.holds(&at(255), &expr);
        assert_eq!(overflow, Truth::Refused("int-overflow".to_owned()));
        assert!(overflow.refutes());
        let unequal = search.holds(&at(1), &expr);
        assert_eq!(unequal, Truth::Fails);
        assert!(unequal.refutes());
        assert!(!Truth::Refused("div-by-zero".to_owned()).refutes());
        assert!(!Truth::Unknown.refutes());
        assert!(!Truth::Holds.refutes());
    }

    #[test]
    fn automatic_probe_preserves_refusal_skip_and_step() {
        let core = elaborate_spec(
            "machine Byte { tapes { x: U8, } rule dec { x: v => v - 1, } where { requires v != 2; } }",
        )
        .expect("byte");
        let machine = &core.machines[0];
        let rs = rules(machine, false);
        let mut search = Search::new(&core, machine, None, &[]).expect("search");
        let refused = seed(&search, "⟨⟨0⟩, ()⟩");
        let stepped = seed(&search, "⟨⟨1⟩, ()⟩");
        let skipped = seed(&search, "⟨⟨2⟩, ()⟩");
        assert_eq!(
            search.probe_auto(refused, &rs),
            ProbeOutcome::Refused("int-underflow".to_owned())
        );
        assert!(matches!(
            search.probe_auto(stepped, &rs),
            ProbeOutcome::Ok(Val::Step(_))
        ));
        assert_eq!(search.probe_auto(skipped, &rs), ProbeOutcome::Skipped);

        let invariant = MetaConfig {
            invariant: Some("x <= 3".to_owned()),
            ..MetaConfig::default()
        };
        let module = emit_meta_module(&core, "Byte", MetaKind::InvariantProgress, &invariant)
            .expect("invariant");
        assert_eq!(module.verdict, MetaVerdict::Proof);
        assert!(!module.source.contains("theorem violation"));
    }

    const SQUARE: &str = r"
machine Square {
    tapes { node: Int, }
    rule fork_a { node: 0 => 1, }
    rule fork_b { node: 0 => 2, }
    rule close_a { node: 1 => 3, }
    rule close_b { node: 2 => 3, }
}";

    #[test]
    fn a_fault_of_a_probe_emits_no_module() {
        use crate::lang::compare::soundness_fault_tests::{FAULTY, with_fault};
        let core = elaborate_spec(&format!(
            "{FAULTY}machine Word {{ tapes {{ x: U64, }} rule up {{ x: 0 => touch(1), }} rule down {{ x: 1 => touch(0), }} }}
             test t {{ Word::init({{ x: 0 }}) }}"
        ))
        .expect("word");
        let bad = with_fault(&core);
        for kind in [MetaKind::Confluence, MetaKind::Determinism, MetaKind::InvariantProgress] {
            let emit = |core| {
                let config = MetaConfig {
                    invariant: (kind == MetaKind::InvariantProgress).then(|| "x <= 3".to_owned()),
                    ..MetaConfig::default()
                };
                emit_meta_module(core, "Word", kind, &config)
            };
            emit(&core).unwrap_or_else(|e| panic!("{kind:?}: {e}"));
            let err = emit(&bad).map(|m| m.verdict).expect_err("a fault");
            assert!(err.to_string().contains("soundness fault"), "{kind:?}: {err}");
        }
    }

    #[test]
    fn confluent_square_that_does_not_commute_is_inconclusive() {
        let core = elaborate_spec(SQUARE).expect("square");
        let module =
            emit_meta_module(&core, "Square", MetaKind::Confluence, &MetaConfig::default())
                .expect("confluence");
        assert_eq!(module.verdict, MetaVerdict::Inconclusive);
        assert_eq!(module.verdict.module_suffix(), "Inconclusive");
        assert!(module.source.contains("\ntheorem noncommuting "));
        assert!(!module.source.contains("Confluent"), "{}", module.source);
    }

    #[test]
    fn distinct_terminal_states_refute_confluence() {
        let core = elaborate_spec(&SQUARE.replace("node: 2 => 3", "node: 2 => 4")).expect("fork");
        let module =
            emit_meta_module(&core, "Square", MetaKind::Confluence, &MetaConfig::default())
                .expect("confluence");
        assert_eq!(module.verdict, MetaVerdict::Counterexample);
        assert!(module.source.contains(
            "\ntheorem nonconfluent : ¬ Confluent (UnorderedStep __KayoHooks.empty)"
        ));
        assert!(module.source.contains(
            "refine ⟨⟨⟨0⟩, ()⟩, _, _, .step (.r0 ⟨_, rfl⟩) (.step (.r2 ⟨_, rfl⟩) (.refl)), \
             .step (.r1 ⟨_, rfl⟩) (.step (.r3 ⟨_, rfl⟩) (.refl)), ?_, ?_, ?_⟩"
        ));
        assert!(!module.source.contains("theorem noncommuting"));
    }

    #[test]
    fn commuting_rules_and_overlaps_keep_their_verdicts() {
        let core = elaborate_spec(
            "machine Pair { tapes { a: Int, b: Int, } rule bump_a { a: x => x + 1, } rule bump_b { b: y => y + 1, } }",
        )
        .expect("pair");
        let config = MetaConfig::default();
        let confluent =
            emit_meta_module(&core, "Pair", MetaKind::Confluence, &config).expect("confluence");
        assert_eq!(confluent.verdict, MetaVerdict::Proof);
        assert!(confluent.source.contains("\ntheorem confluent "));
        let overlap =
            emit_meta_module(&core, "Pair", MetaKind::Determinism, &config).expect("determinism");
        assert_eq!(overlap.verdict, MetaVerdict::Counterexample);
        assert_eq!(
            emit_meta(&core, "Pair", MetaKind::Determinism, &config).expect("source"),
            overlap.source
        );
    }

    fn wide(rule: &str, tests: &str) -> CoreProgram {
        elaborate_spec(&format!(
            "machine Wide {{ tapes {{ a: U8, b: U8, c: U8, d: U8, e: U8, }} {rule} }}\n{tests}"
        ))
        .expect("wide")
    }

    fn emit(core: &CoreProgram, kind: MetaKind, cfg: &MetaConfig) -> MetaModule {
        emit_meta_module(core, &core.machines[0].name, kind, cfg).expect("module")
    }

    fn invariant_of(src: &str) -> MetaConfig {
        MetaConfig {
            invariant: Some(src.to_owned()),
            ..MetaConfig::default()
        }
    }

    #[test]
    fn small_products_stay_exhaustive() {
        let rows = tape_rows(&[2, 3], &[]);
        assert_eq!(
            rows,
            [[0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2]].map(|r| r.to_vec())
        );
        assert_eq!(tape_rows(&[8, 8, 8], &[]).len(), 512);
        assert_eq!(tape_rows(&[], &[]), [Vec::<usize>::new()]);
        assert_eq!(tape_rows(&[600], &[]).len(), 512);
    }

    #[test]
    fn pairwise_rows_cover_every_pair_that_a_product_prefix_misses() {
        let prefix_reaches = (0..512).any(|n| n / 1296 == 5 && n / 216 % 6 == 5);
        assert!(!prefix_reaches);
        let rows = tape_rows(&[6; 5], &[]);
        assert!(rows.len() <= 60, "{} rows", rows.len());
        assert_eq!(rows, tape_rows(&[6; 5], &[]));
        for i in 0..5 {
            for j in i + 1..5 {
                let pairs: BTreeSet<_> = rows.iter().map(|r| (r[i], r[j])).collect();
                assert_eq!(pairs.len(), 36, "tapes {i} and {j}");
            }
        }
        let capped = tape_rows(&[60; 6], &[]);
        assert_eq!(capped.len(), 512);
        let first: BTreeSet<_> = capped[..60].iter().map(|r| r[0]).collect();
        assert!(first.len() > 30, "first tape takes {} values", first.len());
    }

    #[test]
    fn pairwise_search_finds_a_violation_on_the_first_two_tapes() {
        let core = wide("rule trip { a: 4 => 5, b: 4 => 5, }", "");
        let search = Search::new(&core, &core.machines[0], None, &[]).expect("search");
        assert!(search.seeds.len() <= 60, "{} seeds", search.seeds.len());
        let module = emit(&core, MetaKind::InvariantProgress, &invariant_of("a <= 4"));
        assert_eq!(module.verdict, MetaVerdict::Counterexample);
        assert_eq!(module.reachability, Some(Reachability::Unreached));
    }

    #[test]
    fn pairwise_search_finds_a_leak_behind_a_public_guard() {
        let core = wide("rule leak { a: 4, b: _ => k, e: k, }", "");
        let cfg = MetaConfig {
            public_tapes: ["a", "b", "c", "d"].map(str::to_owned).to_vec(),
            ..MetaConfig::default()
        };
        let module = emit(&core, MetaKind::NonInterference, &cfg);
        assert_eq!(module.verdict, MetaVerdict::Counterexample);
        let safe = wide("rule keep { a: 4, b: v => v, e: k => k, }", "");
        let module = emit(&safe, MetaKind::NonInterference, &cfg);
        assert_eq!(module.verdict, MetaVerdict::Proof);
        assert_eq!(module.reachability, None);
    }

    #[test]
    fn invariant_counterexamples_state_whether_a_run_reaches_them() {
        let counter = |start: u8| {
            elaborate_spec(&format!(
                "machine Count {{ tapes {{ x: Int, }} rule jump {{ x: 5 => 9, }} rule up {{ x: 1 => 5, }} }}\n\
                 test t {{ Count::init({{ x: {start} }}).last.tapes.x }}"
            ))
            .expect("count")
        };
        let cfg = invariant_of("x <= 5");
        for (start, expected, label) in [
            (1, Reachability::Reached, "-- reached: "),
            (0, Reachability::Unreached, "-- unreached: "),
        ] {
            let module = emit(&counter(start), MetaKind::InvariantProgress, &cfg);
            assert_eq!(module.verdict, MetaVerdict::Counterexample);
            assert_eq!(module.reachability, Some(expected));
            assert!(module.source.contains(label), "{}", module.source);
            assert!(module.source.contains("theorem violation"));
        }
    }

    #[test]
    fn reached_values_outside_the_literals_are_searched() {
        let core = elaborate_spec(
            "machine Far { tapes { x: Int, } rule up { x: v => v + 1, } where { requires v % 70 == 69; } }\n\
             test t { Far::init({ x: 139 }).last.tapes.x }",
        )
        .expect("far");
        let module = emit(&core, MetaKind::InvariantProgress, &invariant_of("x != 140"));
        assert_eq!(module.reachability, Some(Reachability::Reached));
    }

    #[test]
    fn interference_is_reached_only_when_runs_reach_both_configurations() {
        let machine = "machine Leak { tapes { out: Int, key: Int, } rule leak { out: 0 => k, key: k, } }\n";
        let cfg = MetaConfig {
            public_tapes: vec!["out".to_owned()],
            ..MetaConfig::default()
        };
        let one = "test one { Leak::init({ out: 0, key: 1 }).last.tapes.out }\n";
        let two = "test two { Leak::init({ out: 0, key: 2 }).last.tapes.out }\n";
        for (tests, expected) in [
            (one.to_owned(), Reachability::Unreached),
            (format!("{one}{two}"), Reachability::Reached),
        ] {
            let core = elaborate_spec(&format!("{machine}{tests}")).expect("leak");
            let module = emit(&core, MetaKind::NonInterference, &cfg);
            assert_eq!(module.verdict, MetaVerdict::Counterexample);
            assert_eq!(module.reachability, Some(expected));
            assert!(module.source.contains(expected.describe()));
        }
    }

    #[test]
    fn incomplete_outcomes_are_never_compared() {
        let cfg = MetaConfig::default();
        let refused = |code: &str| ProbeOutcome::Refused(code.to_owned());
        for other in [
            ProbeOutcome::Timeout,
            ProbeOutcome::Skipped,
            refused("div-by-zero"),
            ProbeOutcome::Ok(Val::Unit),
        ] {
            assert_eq!(public_outcome_equal(&ProbeOutcome::Timeout, &other, &cfg), None);
            assert_eq!(public_outcome_equal(&other, &ProbeOutcome::Timeout, &cfg), None);
        }
        let skipped = ProbeOutcome::Skipped;
        assert_eq!(public_outcome_equal(&skipped, &skipped, &cfg), Some(true));
        assert_eq!(public_outcome_equal(&refused("a"), &refused("a"), &cfg), Some(true));
        assert_eq!(public_outcome_equal(&refused("a"), &refused("b"), &cfg), Some(false));
        assert_eq!(public_outcome_equal(&refused("a"), &skipped, &cfg), Some(false));
    }

    #[test]
    fn an_exhausted_bound_is_reported_and_is_not_interference() {
        let emit_step = |after: &str| {
            let core = elaborate_spec(&format!(
                "partial fn depth(n: Int) -> Int {{ if n <= 0 {{ 0 }} else {{ 1 + depth(n - 1) }} }}\n\
                 machine Deep {{ tapes {{ out: Int, key: Int, }} \
                 rule walk {{ out: p => {after}, key: k, }} where {{ requires k <= 1000 || k > 1000; }} }}"
            ))
            .expect("deep");
            let cfg = MetaConfig {
                public_tapes: vec!["out".to_owned()],
                ..MetaConfig::default()
            };
            emit(&core, MetaKind::NonInterference, &cfg)
        };
        let safe = emit_step("p + depth(k) * 0");
        assert_eq!(safe.verdict, MetaVerdict::Proof);
        assert!(safe.source.contains("\n-- incomplete: "));
        let leaking = emit_step("depth(k)");
        assert_eq!(leaking.verdict, MetaVerdict::Counterexample);
    }
}
