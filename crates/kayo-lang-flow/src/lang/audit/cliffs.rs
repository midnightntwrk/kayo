//! Complexity cliff detector: cost growth of `gen(n)` and a search for inputs of maximal cost.
//!
//! [`measure_scaling_cliffs`] evaluates one entry function at sizes `n, 2n, 4n, 8n`.
//! [`maximize_costs`] mutates seed inputs to raise each branch hit count and each total cost.
//!
//! Call fuel counts function calls and `List::fold` elements.
//! The time of list builtins and the LR parser is visible in the wall time alone,
//! which is the time of the whole evaluation.
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
use std::time::Instant;

use serde::{Deserialize, Serialize};

use crate::lang::LangError;
use crate::lang::canonical::canonicalize_val_for;
use crate::lang::core_eval::{
    EvalOutcome, NormativeLimits, eval_test_with_coverage_and_limits, eval_test_with_limits,
    eval_test_with_schema_and_limits,
};
use crate::lang::core_ir::{
    CalleeTarget, CoreProgram, CoreTy, Expr, QualTarget, TestDecl, for_each_child,
    for_each_child_mut,
};
use crate::lang::coverage::{CoverageSchema, RichCaseCoverage};
use crate::lang::flow::KayoFlowEntryBudget;
use crate::lang::lower::verify_core_with_tests;
use crate::lang::val::{Val, mask_width};

/// Limits that let a cliff be measured before the evaluation stops.
pub const RAISED_LIMITS: NormativeLimits = NormativeLimits {
    machine_steps: 5_000_000,
    call_depth: 8192,
    call_fuel: 5_000_000,
};

/// Factor by which a call-fuel budget exceeds linear growth from the smallest size.
const LINEAR_BUDGET_SLACK: u64 = 2;

/// Settings of [`measure_scaling_cliffs`] and [`maximize_costs`].
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct CliffConfig {
    /// Smallest size passed to `gen`.
    pub initial_size: usize,
    /// Number of times the size doubles.
    pub doublings: u32,
    /// Growth exponent from which a cost is a cliff.
    pub exponent_threshold: f64,
    /// Wall time in microseconds below which a wall-time exponent is noise and never a cliff.
    pub min_wall_micros: u64,
    /// Rounds that evaluate every size; the smallest wall time of a size counts.
    ///
    /// A period of high machine load then slows samples of every size, not all samples of one.
    /// Only the first round runs when the largest size stays below `min_wall_micros` in it.
    pub repeats: u32,
    /// Time in microseconds for which one round repeats the evaluation of one size.
    pub min_sample_micros: u64,
    /// Limits of the scaling evaluations.
    pub scaling_limits: NormativeLimits,
    /// Limits of the search evaluations.
    pub search_limits: NormativeLimits,
    /// Mutated inputs that the search evaluates.
    pub iterations: usize,
    /// Largest input size the search tries, in literals and characters.
    pub max_input_size: usize,
    /// Seed of the mutations.
    pub seed: u64,
}

/// Default deterministic seed for complexity cliff search.
pub const DEFAULT_CLIFFS_SEED: u64 = 0x5EED_CAFE_1234_5678;

impl Default for CliffConfig {
    fn default() -> Self {
        Self {
            initial_size: 16,
            doublings: 3,
            exponent_threshold: 1.75,
            min_wall_micros: 1000,
            repeats: 5,
            min_sample_micros: 5000,
            scaling_limits: RAISED_LIMITS,
            search_limits: NormativeLimits {
                call_depth: RAISED_LIMITS.call_depth,
                ..NormativeLimits::DEFAULT
            },
            iterations: 256,
            max_input_size: 256,
            seed: DEFAULT_CLIFFS_SEED,
        }
    }
}

/// A cost of one evaluation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CostMetric {
    /// Function calls, tail-call iterations and `List::fold` elements, the unit of `call_fuel`.
    CallFuel,
    /// Machine rules fired.
    MachineSteps,
    /// Grammar productions reduced.
    GrammarReductions,
    /// Wall time, the only metric that includes list builtins and LR parser work.
    WallMicros,
}

impl CostMetric {
    /// Every metric in report order.
    pub const ALL: [Self; 4] = [
        Self::CallFuel,
        Self::MachineSteps,
        Self::GrammarReductions,
        Self::WallMicros,
    ];
}

/// Costs of one evaluation.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize)]
pub struct Cost {
    /// [`CostMetric::CallFuel`].
    pub call_fuel: u64,
    /// [`CostMetric::MachineSteps`].
    pub machine_steps: u64,
    /// [`CostMetric::GrammarReductions`].
    pub grammar_reductions: u64,
    /// [`CostMetric::WallMicros`].
    pub wall_micros: u64,
}

impl Cost {
    /// The cost under `metric`.
    #[must_use]
    pub const fn get(&self, metric: CostMetric) -> u64 {
        match metric {
            CostMetric::CallFuel => self.call_fuel,
            CostMetric::MachineSteps => self.machine_steps,
            CostMetric::GrammarReductions => self.grammar_reductions,
            CostMetric::WallMicros => self.wall_micros,
        }
    }
}

/// Costs at one input size.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct ScalingPoint {
    /// Size passed to `gen`.
    pub size: usize,
    /// Measured costs.
    pub cost: Cost,
}

/// Growth class of one metric.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Growth {
    /// Below the exponent threshold.
    BelowThreshold,
    /// Exponent near 2.
    Quadratic,
    /// Any other exponent at or above the threshold.
    Superlinear,
    /// The exponent itself grows with the size.
    Exponential,
}

/// Growth of one metric over the doubling sizes.
#[derive(Debug, Clone, PartialEq, Serialize)]
pub struct ScalingTrend {
    /// The metric.
    pub metric: CostMetric,
    /// `log2(cost(2n) / cost(n))` for each doubling.
    pub exponents: Vec<f64>,
    /// Class of the last exponent; for wall time, of the mean of the last two.
    pub growth: Growth,
}

/// Limit that an evaluation reached.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ExhaustedLimit {
    /// Size passed to `gen`.
    pub size: usize,
    /// Canonical reason, for example `call-fuel-exhausted`.
    pub reason: String,
    /// Costs until the evaluation stopped.
    pub cost: Cost,
}

/// Scaling table of one entry function.
#[derive(Debug, Clone, PartialEq, Serialize)]
pub struct ScalingReport {
    /// Completed evaluations by increasing size.
    pub points: Vec<ScalingPoint>,
    /// Growth of every [`CostMetric`].
    pub trends: Vec<ScalingTrend>,
    /// The limit that ended the measurement early.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub exhausted: Option<ExhaustedLimit>,
    /// Whether every size returned `Result::Err` or `Option::None` without a cliff and without
    /// growth of a counted cost, so that the points say nothing about accepted inputs.
    pub vacuous_rejection: bool,
    /// Builtins and grammar operations the entry reaches, whose work call fuel does not count.
    pub uncounted_operations: BTreeSet<String>,
    /// Call fuel that linear growth from the smallest size stays within at the largest size.
    pub linear_call_fuel: u64,
    /// `linear_call_fuel` as a `hillclimb.toml` field.
    pub budget_snippet: String,
}

impl ScalingReport {
    /// The metrics whose growth reaches the threshold.
    pub fn cliffs(&self) -> impl Iterator<Item = &ScalingTrend> {
        self.trends
            .iter()
            .filter(|t| t.growth != Growth::BelowThreshold)
    }

    /// Whether a metric reaches the threshold or an evaluation reached a limit.
    #[must_use]
    pub fn has_cliff(&self) -> bool {
        self.exhausted.is_some() || self.cliffs().next().is_some()
    }

    /// The growth of `metric`.
    #[must_use]
    pub fn trend(&self, metric: CostMetric) -> Option<&ScalingTrend> {
        self.trends.iter().find(|t| t.metric == metric)
    }
}

/// What the search maximizes.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CostObjective {
    /// Hits of one branch in [`RichCaseCoverage::branch_hits`].
    Branch(String),
    /// A total cost.
    Total(CostMetric),
}

/// The most expensive input found for one objective.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CostMaximum {
    /// The objective.
    pub objective: CostObjective,
    /// Largest value among the seed inputs.
    pub seed_value: u64,
    /// Largest value found.
    pub value: u64,
    /// Canonical argument values of the witness.
    pub inputs: Vec<String>,
    /// Canonical outcome of the witness.
    pub outcome: String,
}

/// Growth check and cost search of one entry function.
#[derive(Debug, Clone, PartialEq, Serialize)]
pub struct CliffsReport {
    /// Entry function.
    pub entry: String,
    /// Scaling table.
    pub scaling: ScalingReport,
    /// Most expensive input per branch.
    pub branches: Vec<CostMaximum>,
    /// Most expensive input per total cost.
    pub worst_cases: Vec<CostMaximum>,
}

struct Probe<'a> {
    core: &'a CoreProgram,
    entry: &'a str,
    result_ty: CoreTy,
}

struct Measured {
    cost: Cost,
    outcome: EvalOutcome,
}

fn error(detail: impl Into<String>) -> LangError {
    LangError::Backend {
        backend: "cliffs",
        detail: detail.into(),
    }
}

fn total(hits: &BTreeMap<String, usize>) -> u64 {
    hits.values()
        .fold(0, |sum, &n| sum.saturating_add(u64::try_from(n).unwrap_or(u64::MAX)))
}

impl<'a> Probe<'a> {
    fn new(core: &'a CoreProgram, entry: &'a str) -> Result<Self, LangError> {
        let f = core
            .fns
            .iter()
            .find(|f| f.name == entry)
            .ok_or_else(|| error(format!("unknown entry function `{entry}`")))?;
        Ok(Self {
            core,
            entry,
            result_ty: f.body.ty().clone(),
        })
    }

    fn test(&self, args: &[Expr]) -> TestDecl {
        TestDecl {
            name: "cliffs".to_owned(),
            hook_binds: Vec::new(),
            body: Expr::Call {
                builtin: None,
                target: CalleeTarget::Fn(self.entry.to_owned()),
                callee: self.entry.to_owned(),
                generic_args: Vec::new(),
                args: args.to_vec(),
                result_ty: self.result_ty.clone(),
            },
        }
    }

    /// Checks that the call of the entry function on `args` is well-formed Core-IR.
    fn verify(&self, args: &[Expr]) -> Result<(), LangError> {
        verify_core_with_tests(self.core, &[self.test(args)])
    }

    /// Evaluates the entry function on `args`, which [`Self::verify`] accepts.
    fn measure(
        &self,
        args: &[Expr],
        limits: NormativeLimits,
        repeats: u32,
        min_sample_micros: u64,
    ) -> Result<Measured, LangError> {
        let test = self.test(args);
        let hooks = BTreeMap::new();
        let mut best: Option<Measured> = None;
        let mut runs = 0;
        let mut sampled_micros = 0_u64;
        while runs < repeats.max(1) || sampled_micros < min_sample_micros {
            let start = Instant::now();
            let ((outcome, rules, _, grammars), call_fuel) =
                eval_test_with_coverage_and_limits(self.core, &test, &hooks, limits);
            let wall_micros = u64::try_from(start.elapsed().as_micros()).unwrap_or(u64::MAX);
            if let EvalOutcome::SoundnessFault { reason } = outcome {
                return Err(error(format!("a probe has a soundness fault: {reason}")));
            }
            runs += 1;
            sampled_micros = sampled_micros.saturating_add(wall_micros.max(1));
            let incomplete = matches!(outcome, EvalOutcome::Incomplete { .. });
            if best.as_ref().is_none_or(|b| wall_micros < b.cost.wall_micros) {
                best = Some(Measured {
                    cost: Cost {
                        call_fuel,
                        machine_steps: total(&rules),
                        grammar_reductions: total(&grammars),
                        wall_micros,
                    },
                    outcome,
                });
            }
            if incomplete {
                break;
            }
        }
        best.ok_or_else(|| error("no evaluation ran"))
    }

    fn render_outcome(&self, outcome: &EvalOutcome) -> String {
        match outcome {
            EvalOutcome::Finished(v) => format!("ok:{}", canonicalize_val_for(v, Some(self.core))),
            EvalOutcome::Refused(code) => format!("refused:{code}"),
            EvalOutcome::Incomplete { reason } => format!("incomplete:{reason}"),
            EvalOutcome::SoundnessFault { reason } => format!("soundness-fault:{reason}"),
        }
    }

    fn render_input(&self, arg: &Expr) -> String {
        let test = TestDecl {
            name: "input".to_owned(),
            hook_binds: Vec::new(),
            body: arg.clone(),
        };
        match eval_test_with_limits(self.core, &test, &BTreeMap::new(), RAISED_LIMITS) {
            EvalOutcome::Finished(v) => canonicalize_val_for(&v, Some(self.core)),
            other => self.render_outcome(&other),
        }
    }
}

fn uncounted_operations(core: &CoreProgram, entry: &str) -> BTreeSet<String> {
    fn visit(e: &Expr, calls: &mut Vec<String>, ops: &mut BTreeSet<String>) {
        match e {
            Expr::Call { target: CalleeTarget::Fn(name), .. } => calls.push(name.clone()),
            Expr::Call {
                target: CalleeTarget::Grammar { .. } | CalleeTarget::Builtin(_),
                callee,
                ..
            } => {
                ops.insert(callee.clone());
            }
            Expr::QualCall { target: QualTarget::Builtin(_), ns, op, .. } => {
                ops.insert(format!("{ns}::{op}"));
            }
            _ => {}
        }
        for_each_child(e, &mut |c| visit(c, calls, ops));
    }
    let mut ops = BTreeSet::new();
    let mut seen = BTreeSet::new();
    let mut pending = vec![entry.to_owned()];
    while let Some(name) = pending.pop() {
        if let Some(f) = core.fns.iter().find(|f| f.name == name)
            && seen.insert(name)
        {
            visit(&f.body, &mut pending, &mut ops);
        }
    }
    ops
}

#[expect(clippy::cast_precision_loss, reason = "a growth exponent needs two digits")]
fn exponent(small: u64, large: u64) -> f64 {
    (large.max(1) as f64 / small.max(1) as f64).log2()
}

fn classify(metric: CostMetric, exponents: &[f64], threshold: f64) -> Growth {
    let judged = match exponents {
        [.., prev, last] if *last >= threshold.max(3.0) && *last >= prev * 1.5 => {
            return Growth::Exponential;
        }
        [.., prev, last] if metric == CostMetric::WallMicros => f64::midpoint(*prev, *last),
        [.., last] => *last,
        [] => return Growth::BelowThreshold,
    };
    if judged < threshold {
        Growth::BelowThreshold
    } else if (1.75..2.5).contains(&judged) {
        Growth::Quadratic
    } else {
        Growth::Superlinear
    }
}

fn trend(metric: CostMetric, points: &[ScalingPoint], config: &CliffConfig) -> ScalingTrend {
    let costs: Vec<_> = points.iter().map(|p| p.cost.get(metric)).collect();
    let exponents: Vec<_> = costs.windows(2).map(|w| exponent(w[0], w[1])).collect();
    let noise = metric == CostMetric::WallMicros
        && costs.last().is_none_or(|&last| last < config.min_wall_micros);
    let growth = if noise {
        Growth::BelowThreshold
    } else {
        classify(metric, &exponents, config.exponent_threshold)
    };
    ScalingTrend { metric, exponents, growth }
}

/// Whether no counted cost is higher at the largest size than at the smallest.
fn is_constant_cost(points: &[ScalingPoint]) -> bool {
    let [first, .., last] = points else {
        return false;
    };
    [
        CostMetric::CallFuel,
        CostMetric::MachineSteps,
        CostMetric::GrammarReductions,
    ]
    .into_iter()
    .all(|metric| last.cost.get(metric) <= first.cost.get(metric))
}

/// Measures the cost of `entry(generate(n)...)` at `n, 2n, 4n, ...` and its growth exponents.
///
/// `generate` returns one literal Core-IR expression per parameter of `entry`.
/// The measurement ends at the first size that reaches a limit.
///
/// # Errors
/// Returns [`LangError`] when `entry` is unknown, the configuration has no doubling,
/// or an input is ill-typed or refused.
pub fn measure_scaling_cliffs(
    core: &CoreProgram,
    entry: &str,
    generate: impl Fn(usize) -> Vec<Expr>,
    config: &CliffConfig,
) -> Result<ScalingReport, LangError> {
    if config.initial_size == 0 || config.doublings == 0 {
        return Err(error("a growth exponent needs a nonzero size and one doubling"));
    }
    let probe = Probe::new(core, entry)?;
    let mut points: Vec<ScalingPoint> = Vec::new();
    let mut inputs = Vec::new();
    let mut exhausted = None;
    let mut all_rejected = true;
    let mut size = config.initial_size;
    for step in 0..=config.doublings {
        if step > 0 {
            size = size.checked_mul(2).ok_or_else(|| error("input size overflow"))?;
        }
        let args = generate(size);
        probe.verify(&args)?;
        let run = probe.measure(&args, config.scaling_limits, 1, config.min_sample_micros)?;
        match run.outcome {
            EvalOutcome::Finished(value) => {
                all_rejected &= matches!(value, Val::Err(_) | Val::None);
                points.push(ScalingPoint { size, cost: run.cost });
                inputs.push(args);
            }
            EvalOutcome::Refused(reason) => {
                return Err(error(format!("`{entry}` refuses the input of size {size}: {reason}")));
            }
            EvalOutcome::SoundnessFault { reason } => {
                return Err(error(format!("`{entry}` has a soundness fault: {reason}")));
            }
            EvalOutcome::Incomplete { reason } => {
                exhausted = Some(ExhaustedLimit { size, reason, cost: run.cost });
                break;
            }
        }
    }
    let is_noise = points
        .last()
        .is_none_or(|p| p.cost.wall_micros < config.min_wall_micros);
    let rounds = if is_noise { 1 } else { config.repeats };
    for _ in 1..rounds {
        for (point, args) in points.iter_mut().zip(&inputs) {
            let run = probe.measure(args, config.scaling_limits, 1, config.min_sample_micros)?;
            point.cost.wall_micros = point.cost.wall_micros.min(run.cost.wall_micros);
        }
    }
    let smallest = points
        .first()
        .map(|p| p.cost)
        .or_else(|| exhausted.as_ref().map(|e| e.cost))
        .map_or(1, |c| c.call_fuel.max(1));
    let linear_call_fuel = smallest
        .saturating_mul(2_u64.saturating_pow(config.doublings))
        .saturating_mul(LINEAR_BUDGET_SLACK);
    let mut report = ScalingReport {
        trends: CostMetric::ALL
            .into_iter()
            .map(|metric| trend(metric, &points, config))
            .collect(),
        points,
        exhausted,
        vacuous_rejection: false,
        uncounted_operations: uncounted_operations(core, entry),
        linear_call_fuel,
        budget_snippet: render_budget_snippet(linear_call_fuel),
    };
    report.vacuous_rejection =
        all_rejected && !report.has_cliff() && is_constant_cost(&report.points);
    Ok(report)
}

/// The `budget` field of a `[[case]]` or `[[corpus]]` entry in `hillclimb.toml`.
#[must_use]
pub fn render_budget_snippet(call_fuel: u64) -> String {
    format!("budget = {{ call_fuel = {call_fuel} }}")
}

/// Evaluates `entry(args...)` under the `budget` field `snippet`, resolved over `base`.
///
/// # Errors
/// Returns [`LangError`] when `snippet` is not a valid `budget` field,
/// or the evaluation does not finish within it.
pub fn check_budget(
    core: &CoreProgram,
    entry: &str,
    args: &[Expr],
    snippet: &str,
    base: NormativeLimits,
) -> Result<Cost, LangError> {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Entry {
        budget: KayoFlowEntryBudget,
    }
    let parsed: Entry = toml::from_str(snippet).map_err(|e| error(e.to_string()))?;
    let probe = Probe::new(core, entry)?;
    probe.verify(args)?;
    let run = probe.measure(args, parsed.budget.resolve_over(base), 1, 0)?;
    match run.outcome {
        EvalOutcome::Finished(_) => Ok(run.cost),
        other => Err(error(format!(
            "`{entry}` under `{snippet}`: {}",
            probe.render_outcome(&other)
        ))),
    }
}

struct Rng(u64);

impl Rng {
    fn below(&mut self, upper: usize) -> usize {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^= z >> 31;
        usize::try_from(z % u64::try_from(upper.max(1)).unwrap_or(1)).unwrap_or(0)
    }
}

fn input_size(e: &Expr) -> usize {
    let mut size = match e {
        Expr::Str(s, _) => 1 + s.chars().count(),
        _ => 1,
    };
    for_each_child(e, &mut |c| size += input_size(c));
    size
}

fn mutate_sequence<T: Clone>(items: &mut Vec<T>, rng: &mut Rng) {
    if items.is_empty() {
        return;
    }
    let (i, j) = (rng.below(items.len()), rng.below(items.len()));
    match rng.below(5) {
        0 => items.swap(i, j),
        1 => items[i] = items[j].clone(),
        2 => {
            items.remove(i);
        }
        _ => {
            let copy = items[i.min(j)..=i.max(j)].to_vec();
            items.splice(i..i, copy);
        }
    }
}

fn mutate_literal(e: &mut Expr, rng: &mut Rng) {
    match e {
        Expr::List(items, _) => mutate_sequence(items, rng),
        Expr::Str(s, _) => {
            let mut chars: Vec<_> = s.chars().collect();
            mutate_sequence(&mut chars, rng);
            *s = chars.into_iter().collect();
        }
        Expr::Bool(b, _) => *b = !*b,
        Expr::Int(n, CoreTy::Int(width)) => {
            let next = match rng.below(4) {
                0 => 0,
                1 => n.saturating_add(1),
                2 => n.saturating_sub(1),
                _ => n.saturating_mul(2),
            };
            *n = mask_width(*width, next);
        }
        _ => {}
    }
}

fn mutate(args: &mut [Expr], rng: &mut Rng) {
    fn visit(e: &mut Expr, sequences: bool, f: &mut dyn FnMut(&mut Expr)) {
        let selected = if sequences {
            matches!(e, Expr::List(..) | Expr::Str(..))
        } else {
            matches!(e, Expr::Int(..) | Expr::Bool(..))
        };
        for_each_child_mut(e, &mut |c| visit(c, sequences, &mut *f));
        if selected {
            f(e);
        }
    }
    let sequences = rng.below(2) == 0;
    let mut count = 0;
    for arg in &mut *args {
        visit(arg, sequences, &mut |_| count += 1);
    }
    let target = rng.below(count);
    let mut index = 0;
    for arg in args {
        visit(arg, sequences, &mut |e| {
            if index == target {
                mutate_literal(e, rng);
            }
            index += 1;
        });
    }
}

struct Best {
    seed_value: u64,
    value: u64,
    args: Arc<[Expr]>,
    outcome: String,
}

fn objectives(coverage: &RichCaseCoverage, cost: Cost) -> Vec<(CostObjective, u64)> {
    let branches = coverage
        .branch_hits
        .iter()
        .map(|(id, &n)| (CostObjective::Branch(id.clone()), u64::from(n)));
    let totals = CostMetric::ALL
        .into_iter()
        .map(|m| (CostObjective::Total(m), cost.get(m)));
    branches.chain(totals).filter(|(_, value)| *value > 0).collect()
}

/// Mutates `seeds` for `config.iterations` steps
/// and keeps the most expensive input per branch and per total cost.
///
/// Wall time replaces a maximum only when a repeated evaluation confirms the increase.
///
/// # Errors
/// Returns [`LangError`] when `entry` is unknown or a seed is ill-typed.
pub fn maximize_costs(
    core: &CoreProgram,
    entry: &str,
    seeds: &[Vec<Expr>],
    config: &CliffConfig,
) -> Result<Vec<CostMaximum>, LangError> {
    let probe = Probe::new(core, entry)?;
    let schema = Arc::new(CoverageSchema::from_program(core));
    let mut corpus: BTreeMap<CostObjective, Best> = BTreeMap::new();
    let mut rng = Rng(config.seed);
    for step in 0..seeds.len().saturating_add(config.iterations) {
        let is_seed = step < seeds.len();
        let args: Arc<[Expr]> = if let Some(seed) = seeds.get(step) {
            probe.verify(seed)?;
            seed.as_slice().into()
        } else {
            let Some(parent) = corpus.values().nth(rng.below(corpus.len())) else {
                break;
            };
            let mut args = parent.args.to_vec();
            for _ in 0..=rng.below(4) {
                mutate(&mut args, &mut rng);
            }
            if args.iter().map(input_size).sum::<usize>() > config.max_input_size {
                continue;
            }
            args.into()
        };
        let run = probe.measure(&args, config.search_limits, 1, 0)?;
        let (_, coverage) = eval_test_with_schema_and_limits(
            core,
            &probe.test(&args),
            &schema,
            &BTreeMap::new(),
            config.search_limits,
        );
        for (objective, mut value) in objectives(&coverage, run.cost) {
            let previous = corpus.get(&objective).map_or(0, |b| b.value);
            if value > previous && objective == CostObjective::Total(CostMetric::WallMicros) {
                let again = probe.measure(&args, config.search_limits, config.repeats, 0)?;
                value = value.min(again.cost.wall_micros);
            }
            if value > previous {
                let seed_value = if is_seed {
                    value
                } else {
                    corpus.get(&objective).map_or(0, |b| b.seed_value)
                };
                corpus.insert(
                    objective,
                    Best {
                        seed_value,
                        value,
                        args: Arc::clone(&args),
                        outcome: probe.render_outcome(&run.outcome),
                    },
                );
            }
        }
    }
    Ok(corpus
        .into_iter()
        .map(|(objective, best)| CostMaximum {
            objective,
            seed_value: best.seed_value,
            value: best.value,
            inputs: best.args.iter().map(|a| probe.render_input(a)).collect(),
            outcome: best.outcome,
        })
        .collect())
}

/// Runs [`measure_scaling_cliffs`],
/// then [`maximize_costs`] from the input `generate(config.initial_size)`.
///
/// # Errors
/// Returns the errors of both steps.
pub fn detect_cliffs(
    core: &CoreProgram,
    entry: &str,
    generate: impl Fn(usize) -> Vec<Expr>,
    config: &CliffConfig,
) -> Result<CliffsReport, LangError> {
    let seed = generate(config.initial_size);
    let scaling = measure_scaling_cliffs(core, entry, generate, config)?;
    let (branches, worst_cases) = maximize_costs(core, entry, &[seed], config)?
        .into_iter()
        .partition(|m| matches!(m.objective, CostObjective::Branch(_)));
    Ok(CliffsReport {
        entry: entry.to_owned(),
        scaling,
        branches,
        worst_cases,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lang::core_ir::IntWidth;

    const SPEC: &str = r#"
partial fn count(xs: List<Int>) -> Int {
    match xs { [] => 0, [_, rest @ ..] => 1 + count(rest) }
}
partial fn pairs(xs: List<Int>, all: List<Int>) -> Int {
    match xs { [] => 0, [_, rest @ ..] => count(all) + pairs(rest, all) }
}
fn quadratic(xs: List<Int>) -> Int { pairs(xs, xs) }
partial fn tree(n: Int) -> Int { if n <= 0 { 1 } else { tree(n - 1) + tree(n - 1) } }
partial fn tail(n: Int, acc: Int) -> Int { if n <= 0 { acc } else { tail(n - 1, acc + 1) } }
fn sum(xs: List<Int>) -> Int { List::fold(xs, 0, |a, x| a + x) }
fn folds(xs: List<Int>) -> Int {
    List::fold(xs, 0, |a, x| a + List::fold(xs, 0, |b, y| b + x * y))
}
partial fn zeros(xs: List<Int>) -> Int {
    match xs { [] => 0, [x, rest @ ..] => if x == 0 { count(rest) + zeros(rest) } else { zeros(rest) } }
}
fn strict(xs: List<Int>) -> Int requires false { 0 }
enum E { Num(Int), Add(E, E) }
tokens Lex { Num: Int = "[0-9]+", }
grammar G: Lex <-> E {
    E {
        Num(n) <-> E::Num(n);
        a:E "+" b:E <-> E::Add(a, b);
        precedence { left E::Add; }
    }
}
fn parses(s: Str) -> Bool { G_parse_str(s) is Option::Some(_) }
fn err_const(xs: List<Int>) -> Result<Int, Str> { Result::Err("parse-error") }
fn none_const(xs: List<Int>) -> Option<Int> { Option::None }
fn ok_const(xs: List<Int>) -> Result<Int, Str> { Result::Ok(0) }
fn err_linear(xs: List<Int>) -> Result<Int, Int> { Result::Err(count(xs)) }
fn err_quadratic(xs: List<Int>) -> Result<Int, Int> { Result::Err(quadratic(xs)) }
fn err_then_ok(n: Int) -> Result<Int, Str> { if n < 100 { Result::Err("small") } else { Result::Ok(n) } }
fn parse(s: Str) -> Option<E> { G_parse_str(s) }
"#;

    fn spec() -> CoreProgram {
        crate::lang::elaborate_spec(SPEC).expect("valid spec")
    }

    fn int(n: usize) -> Expr {
        Expr::Int(i128::try_from(n).expect("small"), CoreTy::Int(IntWidth::Int))
    }

    fn ints(n: usize) -> Vec<Expr> {
        let ty = CoreTy::List(Box::new(CoreTy::Int(IntWidth::Int)));
        vec![Expr::List((1..=n).map(int).collect(), ty)]
    }

    fn scale(entry: &str, generate: impl Fn(usize) -> Vec<Expr>, config: &CliffConfig) -> ScalingReport {
        measure_scaling_cliffs(&spec(), entry, generate, config).expect("measured")
    }

    fn last(report: &ScalingReport, metric: CostMetric) -> f64 {
        *report.trend(metric).and_then(|t| t.exponents.last()).expect("exponent")
    }

    fn growth(report: &ScalingReport, metric: CostMetric) -> Growth {
        report.trend(metric).expect("trend").growth
    }

    #[test]
    fn linear_spec_passes_and_meets_its_budget() {
        let report = scale("count", ints, &CliffConfig::default());
        let sizes: Vec<_> = report.points.iter().map(|p| p.size).collect();
        assert_eq!(sizes, [16, 32, 64, 128]);
        assert!((last(&report, CostMetric::CallFuel) - 1.0).abs() < 0.05, "{report:?}");
        assert_eq!(growth(&report, CostMetric::CallFuel), Growth::BelowThreshold);
        assert!(report.exhausted.is_none());
        check_budget(&spec(), "count", &ints(128), &report.budget_snippet, RAISED_LIMITS)
            .expect("linear growth fits the budget");
    }

    #[test]
    fn quadratic_spec_is_a_cliff_and_fails_its_linear_budget() {
        let report = scale("quadratic", ints, &CliffConfig::default());
        assert!((last(&report, CostMetric::CallFuel) - 2.0).abs() < 0.1, "{report:?}");
        assert_eq!(growth(&report, CostMetric::CallFuel), Growth::Quadratic);
        assert!(report.has_cliff());

        let core = spec();
        let check = |snippet: &str| {
            check_budget(&core, "quadratic", &ints(128), snippet, RAISED_LIMITS)
        };
        let err = check(&report.budget_snippet).expect_err("over budget").to_string();
        assert!(err.contains("call-fuel-exhausted"), "{err}");
        let needed = report.points.last().expect("point").cost.call_fuel;
        check(&render_budget_snippet(needed)).expect("the measured cost is enough");
        check(&render_budget_snippet(needed - 1)).expect_err("one call short");
    }

    #[test]
    fn budget_snippet_is_a_manifest_budget() {
        assert_eq!(render_budget_snippet(7), "budget = { call_fuel = 7 }");
        let core = spec();
        let err = check_budget(&core, "count", &ints(1), "budget = { fuel = 7 }", RAISED_LIMITS)
            .expect_err("unknown field");
        assert!(err.to_string().contains("unknown field `fuel`"), "{err}");
    }

    #[test]
    fn exponential_growth_is_classified_or_reaches_the_limit() {
        let config = CliffConfig { initial_size: 2, repeats: 1, ..CliffConfig::default() };
        let report = scale("tree", |n| vec![int(n)], &config);
        assert_eq!(growth(&report, CostMetric::CallFuel), Growth::Exponential, "{report:?}");

        let limits = NormativeLimits { call_fuel: 1000, ..RAISED_LIMITS };
        let report = scale("tree", |n| vec![int(n)], &CliffConfig { scaling_limits: limits, ..config });
        let exhausted = report.exhausted.as_ref().expect("limit");
        assert_eq!((exhausted.size, exhausted.reason.as_str()), (16, "call-fuel-exhausted"));
        assert!(report.has_cliff());
    }

    #[test]
    fn tail_calls_count_as_call_fuel() {
        let report = scale("tail", |n| vec![int(n), int(0)], &CliffConfig::default());
        assert_eq!(report.points[0].cost.call_fuel, 17);
    }

    #[test]
    fn nested_folds_are_a_quadratic_call_fuel_cliff() {
        let config = CliffConfig { initial_size: 128, ..CliffConfig::default() };
        let report = scale("folds", ints, &config);
        assert!(report.exhausted.is_none(), "{report:?}");
        for p in &report.points {
            let n = p.size as u64;
            assert_eq!(p.cost.call_fuel, 1 + n + n * n);
        }
        assert_eq!(growth(&report, CostMetric::CallFuel), Growth::Quadratic);
        assert!(report.has_cliff());
        assert!(!report.uncounted_operations.contains("List::fold"));
    }

    #[test]
    fn linear_fold_passes_and_meets_its_budget() {
        let report = scale("sum", ints, &CliffConfig::default());
        let costs: Vec<_> = report.points.iter().map(|p| (p.size, p.cost.call_fuel)).collect();
        assert_eq!(costs, [(16, 17), (32, 33), (64, 65), (128, 129)]);
        assert_eq!(growth(&report, CostMetric::CallFuel), Growth::BelowThreshold);

        let core = spec();
        let check = |snippet: &str| check_budget(&core, "sum", &ints(128), snippet, RAISED_LIMITS);
        check(&report.budget_snippet).expect("linear growth fits the budget");
        check(&render_budget_snippet(129)).expect("the measured cost is enough");
        check(&render_budget_snippet(128)).expect_err("one element short");
    }

    #[test]
    fn lr_parser_work_is_reported() {
        let sum = |n: usize| vec![Expr::Str(vec!["1"; n].join("+"), CoreTy::Str)];
        let report = scale("parses", sum, &CliffConfig::default());
        assert!((last(&report, CostMetric::GrammarReductions) - 1.0).abs() < 0.1, "{report:?}");
        assert!(report.points.iter().all(|p| p.cost.wall_micros > 0));
        assert!(report.uncounted_operations.contains("G_parse_str"));
    }

    #[test]
    fn constant_cost_rejection_of_every_size_is_vacuous() {
        let config = CliffConfig::default();
        for entry in ["err_const", "none_const"] {
            let report = scale(entry, ints, &config);
            assert!(report.vacuous_rejection && !report.has_cliff(), "{entry}: {report:?}");
        }
        let text = |n: usize| vec![Expr::Str("a".repeat(n), CoreTy::Str)];
        let report = scale("parse", text, &config);
        assert!(report.vacuous_rejection, "{report:?}");
    }

    #[test]
    fn accepted_or_input_dependent_results_are_not_vacuous() {
        let config = CliffConfig::default();
        for entry in ["ok_const", "err_linear"] {
            let report = scale(entry, ints, &config);
            assert!(!report.vacuous_rejection && !report.has_cliff(), "{entry}: {report:?}");
        }
        let report = scale("err_then_ok", |n| vec![int(n)], &config);
        assert!(!report.vacuous_rejection, "{report:?}");
    }

    #[test]
    fn superlinear_or_exhausted_rejection_is_a_cliff_and_not_vacuous() {
        let config = CliffConfig::default();
        let report = scale("err_quadratic", ints, &config);
        assert_eq!(growth(&report, CostMetric::CallFuel), Growth::Quadratic);
        assert!(report.has_cliff() && !report.vacuous_rejection, "{report:?}");

        let limits = NormativeLimits { call_fuel: 50, ..RAISED_LIMITS };
        let report = scale("err_linear", ints, &CliffConfig { scaling_limits: limits, ..config });
        assert!(report.exhausted.is_some() && !report.vacuous_rejection, "{report:?}");
    }

    #[test]
    fn wall_time_below_the_noise_floor_is_no_cliff() {
        let point = |size, wall_micros| ScalingPoint {
            size,
            cost: Cost { wall_micros, ..Cost::default() },
        };
        let points = [point(1, 10), point(2, 100)];
        let config = CliffConfig::default();
        assert_eq!(trend(CostMetric::WallMicros, &points, &config).growth, Growth::BelowThreshold);
        let config = CliffConfig { min_wall_micros: 100, ..config };
        assert_eq!(trend(CostMetric::WallMicros, &points, &config).growth, Growth::Superlinear);
    }

    #[test]
    fn one_noisy_wall_sample_does_not_hide_a_quadratic() {
        let growth = |metric| classify(metric, &[2.0, 2.05, 1.7], 1.75);
        assert_eq!(growth(CostMetric::WallMicros), Growth::Quadratic);
        assert_eq!(growth(CostMetric::CallFuel), Growth::BelowThreshold);
        assert_eq!(classify(CostMetric::WallMicros, &[1.0, 1.0, 1.9], 1.75), Growth::BelowThreshold);
    }

    #[test]
    fn malformed_calls_are_refused_before_an_evaluation() {
        let core = spec();
        let config = CliffConfig::default();
        let refused = |result: Result<(), LangError>| {
            let error = result.expect_err("arity").to_string();
            assert!(!error.contains("cliffs"), "{error}");
        };
        refused(measure_scaling_cliffs(&core, "count", |_| Vec::new(), &config).map(drop));
        refused(maximize_costs(&core, "count", &[Vec::new()], &config).map(drop));
        let budget = render_budget_snippet(7);
        refused(check_budget(&core, "count", &[], &budget, RAISED_LIMITS).map(drop));
    }

    #[test]
    fn invalid_measurements_are_errors() {
        let core = spec();
        let run = |entry, generate: fn(usize) -> Vec<Expr>, config: &CliffConfig| {
            measure_scaling_cliffs(&core, entry, generate, config)
                .expect_err("rejected")
                .to_string()
        };
        let config = CliffConfig::default();
        assert!(run("absent", ints, &config).contains("unknown entry function"));
        assert!(run("strict", ints, &config).contains("fn-requires-failed"));
        run("count", |_| vec![Expr::Str(String::new(), CoreTy::Str)], &config);
        run("count", ints, &CliffConfig { doublings: 0, ..config });
    }

    #[test]
    fn search_raises_branch_hits_and_total_cost_over_the_seed() {
        let config = CliffConfig { initial_size: 8, max_input_size: 32, ..CliffConfig::default() };
        let report = detect_cliffs(&spec(), "zeros", ints, &config).expect("report");
        let calls = report
            .worst_cases
            .iter()
            .find(|m| m.objective == CostObjective::Total(CostMetric::CallFuel))
            .expect("call fuel");
        assert_eq!(calls.seed_value, 9);
        assert!(calls.value > 5 * calls.seed_value, "{calls:?}");
        assert!(calls.inputs[0].contains('0'), "{calls:?}");
        assert!(
            report.branches.iter().any(|m| m.seed_value == 0 && m.value > 1),
            "the zero branch is not reached by the seed: {:?}",
            report.branches
        );
        assert!(report.branches.iter().all(|m| m.value >= m.seed_value));
        let json = serde_json::to_value(&report).expect("json");
        assert_eq!(json["scaling"]["trends"][0]["metric"], "call_fuel");
    }

    #[test]
    fn search_without_iterations_returns_the_seed_costs() {
        let config = CliffConfig { iterations: 0, ..CliffConfig::default() };
        let found = maximize_costs(&spec(), "count", &[ints(4)], &config).expect("search");
        assert!(!found.is_empty());
        assert!(found.iter().all(|m| m.value == m.seed_value));
    }
}
