//! Encode closed queries only. Checks carry their path condition so an untaken
//! branch cannot invalidate a law or hide a counterexample.
use super::{E, Mode, Query, SmtArithOp, SmtBoolOp, SmtCmpOp, SmtOption, W};
use std::fmt::Write as _;
const U256_MAX_DEC: &str =
    "115792089237316195423570985008687907853269984665640564039457584007913129639935";
const U256_MOD_DEC: &str =
    "115792089237316195423570985008687907853269984665640564039457584007913129639936";
fn fmt_smt_int(n: i128) -> String {
    if n < 0 {
        format!("(- {})", n.unsigned_abs())
    } else {
        n.to_string()
    }
}

fn arithmetic(op: SmtArithOp, a: &str, b: &str) -> String {
    match op {
        SmtArithOp::Add => format!("(+ {a} {b})"),
        SmtArithOp::Sub => format!("(- {a} {b})"),
        SmtArithOp::Mul => format!("(* {a} {b})"),
        SmtArithOp::Div => format!("(div {a} {b})"),
        SmtArithOp::Rem => format!("(mod {a} {b})"),
        SmtArithOp::TruncDiv | SmtArithOp::TruncRem => {
            let result = if op == SmtArithOp::TruncDiv {
                "q"
            } else {
                "(- n (* d q))"
            };
            format!(
                "(let ((n {a}) (d {b})) (let ((m (div (abs n) (abs d)))) (let ((q (ite (= (< n 0) (< d 0)) m (- m)))) {result})))"
            )
        }
    }
}

fn refusal_code(w: W, op: SmtArithOp, val: &str, rhs: &str) -> String {
    let min = if w == W::I64 {
        fmt_smt_int(i64::MIN.into())
    } else {
        "0".into()
    };
    let direction = format!("(ite (< {val} {min}) 3 4)");
    match op {
        SmtArithOp::Div | SmtArithOp::Rem | SmtArithOp::TruncDiv | SmtArithOp::TruncRem => {
            format!("(ite (= {rhs} 0) 2 {direction})")
        }
        _ => direction,
    }
}

fn mask_smt(width: W, value: &str) -> String {
    match width {
        W::Int => value.to_owned(),
        W::I64 => format!(
            "(- (mod (+ {value} 9223372036854775808) 18446744073709551616) 9223372036854775808)"
        ),
        W::U256 => format!("(mod {value} {U256_MOD_DEC})"),
        w => format!(
            "(mod {value} {})",
            1_u128 << w.bit_width().unwrap_or_default()
        ),
    }
}

fn range(w: W, x: &str) -> String {
    let (lo, hi) = match w {
        W::Int => return "true".into(),
        W::I64 => (fmt_smt_int(i64::MIN.into()), i64::MAX.to_string()),
        W::U256 => ("0".into(), U256_MAX_DEC.into()),
        W::U8 | W::U16 | W::U32 | W::U64 => (
            "0".into(),
            ((1_u128 << w.bit_width().unwrap_or_default()) - 1).to_string(),
        ),
    };
    format!("(<= {lo} {x} {hi})")
}

#[derive(Default)]
struct Encoder {
    text: String,
    checks: Vec<(W, String, String, String)>,
}

/// Default Z3 resource limit folded into deterministic SMT scripts and Z3 CAS keys.
pub(crate) const Z3_DEFAULT_RLIMIT: u64 = 5_000_000;

/// Schema version of the SMT-LIB2 encoder folded into Z3 CAS keys.
pub(crate) const Z3_ENC_VERSION: u32 = 2;

impl Encoder {
    fn new(q: &Query) -> Self {
        let mut enc = Self {
            text: format!(
                "(set-logic ALL)\n(set-option :timeout 5000)\n(set-option :smt.random_seed 0)\n(set-option :rlimit {Z3_DEFAULT_RLIMIT})\n(declare-datatype Opt ((none) (some (payload Int))))\n"
            ),
            checks: vec![],
        };
        let sort = |w: &Option<W>| if w.is_some() { "Int" } else { "Bool" };
        for (id, (_, args, ret)) in q.functions.iter().enumerate() {
            let params = args.iter().map(sort).collect::<Vec<_>>().join(" ");
            let _ = writeln!(enc.text, "(declare-fun uf{id} ({params}) {})", sort(ret));
        }
        let strings = q
            .functions
            .iter()
            .enumerate()
            .filter(|(_, (name, ..))| name.starts_with("str:"))
            .map(|(id, _)| format!("uf{id}"))
            .collect::<Vec<_>>();
        if strings.len() > 1 {
            let _ = writeln!(enc.text, "(assert (distinct {}))", strings.join(" "));
        }
        for (id, width) in &q.inputs {
            let x = format!("v{}", id.0);
            let bounds = width.map_or_else(|| format!("(<= 0 {x} 1)"), |w| range(w, &x));
            let _ = writeln!(enc.text, "(declare-const {x} Int)");
            if bounds != "true" {
                let _ = writeln!(enc.text, "(assert {bounds})");
            }
        }
        for guard in &q.guards {
            let g = enc.expr(guard, "true");
            enc.require_defined();
            let _ = writeln!(enc.text, "(assert {g})");
        }
        enc
    }

    fn require_defined(&mut self) {
        for (_, _, check, _) in self.checks.drain(..) {
            let _ = writeln!(self.text, "(assert {check})");
        }
    }

    fn property_term(&mut self, e: &E, path: &str) -> String {
        match e {
            E::Outcome(stages) => {
                // 0 permits fallback, 1 commits, 2..4 abort dispatch with the first runtime error.
                let mut next = "1".to_owned();
                for stage in stages.iter().rev() {
                    let start = self.checks.len();
                    let test = self.expr(stage, "true");
                    next = format!("(ite {test} {next} 0)");
                    for (_, _, check, refusal) in self.checks.drain(start..).rev() {
                        next = format!("(ite {check} {next} {refusal})");
                    }
                }
                next
            }
            E::Exists(vars, e) => {
                let mut names = String::new();
                let mut guards = String::new();
                for (id, width) in vars {
                    let x = format!("v{}", id.0);
                    let bounds = width.map_or_else(|| format!("(<= 0 {x} 1)"), |w| range(w, &x));
                    let _ = write!(names, "({x} Int)");
                    let _ = write!(guards, "{bounds} ");
                }
                format!("(exists ({names}) (and {guards}{}))", self.expr(e, path))
            }
            E::Bits(op, width, lhs, rhs) => {
                let name = match op {
                    super::BinOp::BitAnd => "bvand",
                    super::BinOp::BitOr => "bvor",
                    super::BinOp::BitXor => "bvxor",
                    _ => unreachable!(),
                };
                let w = if *width == W::U256 {
                    256
                } else {
                    width.bit_width().expect("sized")
                };
                let (a, b) = (self.expr(lhs, path), self.expr(rhs, path));
                format!("(bv2int ({name} ((_ int2bv {w}) {a}) ((_ int2bv {w}) {b})))")
            }
            _ => unreachable!(),
        }
    }

    fn expr(&mut self, e: &E, path: &str) -> String {
        match e {
            E::Apply(id, _, args) => {
                if args.is_empty() {
                    return format!("uf{id}");
                }
                let values = args
                    .iter()
                    .map(|a| self.expr(a, path))
                    .collect::<Vec<_>>()
                    .join(" ");
                format!("(uf{id} {values})")
            }
            E::Outcome(_) | E::Exists(..) | E::Bits(..) => self.property_term(e, path),
            E::Var(id, _) => format!("v{}", id.0),
            E::IntLit(n, _) => n
                .strip_prefix('-')
                .map_or_else(|| n.clone(), |m| format!("(- {m})")),
            E::BoolLit(b) => b.to_string(),
            E::Not(a) => format!("(not {})", self.expr(a, path)),
            E::BoolBin(op, a, b) => {
                let lhs = self.expr(a, path);
                let (op, condition) = match op {
                    SmtBoolOp::And => ("and", lhs.clone()),
                    SmtBoolOp::Implies => ("=>", lhs.clone()),
                    SmtBoolOp::Or => ("or", format!("(not {lhs})")),
                };
                let rhs = self.expr(b, &format!("(and {path} {condition})"));
                format!("({op} {lhs} {rhs})")
            }
            E::Cmp(op, a, b) => {
                let op = match op {
                    SmtCmpOp::Eq => "=",
                    SmtCmpOp::Ne => "distinct",
                    SmtCmpOp::Lt => "<",
                    SmtCmpOp::Le => "<=",
                    SmtCmpOp::Gt => ">",
                    SmtCmpOp::Ge => ">=",
                };
                format!("({op} {} {})", self.expr(a, path), self.expr(b, path))
            }
            E::Optional(SmtOption::None(_)) => "none".into(),
            E::Optional(SmtOption::Some(x)) => format!("(some {})", self.expr(x, path)),
            E::Optional(SmtOption::Payload(x)) => format!("(payload {})", self.expr(x, path)),
            E::Arith(mode, op, w, a, b) => {
                let (lhs, rhs) = (self.expr(a, path), self.expr(b, path));
                let val = arithmetic(*op, &lhs, &rhs);
                let bounds = range(*w, &val);
                let defined = match op {
                    SmtArithOp::Div
                    | SmtArithOp::Rem
                    | SmtArithOp::TruncDiv
                    | SmtArithOp::TruncRem => {
                        if *w == W::Int {
                            format!("(distinct {rhs} 0)")
                        } else {
                            format!("(and (distinct {rhs} 0) {bounds})")
                        }
                    }
                    SmtArithOp::Add | SmtArithOp::Sub | SmtArithOp::Mul => bounds,
                };
                match mode {
                    Mode::Wrapping => mask_smt(*w, &val),
                    Mode::Optional => format!("(ite {defined} (some {val}) none)"),
                    Mode::Checked => {
                        if defined == "true" {
                            return val;
                        }
                        let refusal = refusal_code(*w, *op, &val, &rhs);
                        self.checks.push((
                            *w,
                            format!("{w:?}::{op:?}"),
                            format!("(=> {path} {defined})"),
                            refusal,
                        ));
                        val
                    }
                }
            }
            E::Coerce(src, dst, a) => {
                // UF applications have unbounded SMT Int sort. Interpret the
                // value at the declared source width before converting it.
                let x = mask_smt(*src, &self.expr(a, path));
                mask_smt(*dst, &x)
            }
            E::Ite(c, a, b) => {
                let c = self.expr(c, path);
                let lhs = self.expr(a, &format!("(and {path} {c})"));
                let rhs = self.expr(b, &format!("(and {path} (not {c}))"));
                format!("(ite {c} {lhs} {rhs})")
            }
            E::Let(id, _, a, b) => {
                let lhs = self.expr(a, path);
                let bind = |body: &str| format!("(let ((v{} {lhs})) {body})", id.0);
                let first = self.checks.len();
                let rhs = self.expr(b, path);
                for (_, _, check, refusal) in &mut self.checks[first..] {
                    *refusal = bind(refusal);
                    *check = bind(check);
                }
                bind(&rhs)
            }
        }
    }
}

impl Query {
    pub(crate) fn script(&self) -> String {
        let mut enc = Encoder::new(self);
        let mut post = Vec::new();
        for (target, expr) in &self.updates {
            let val = enc.expr(expr, "true");
            if let Some(var) = target {
                let lhs = enc.expr(var, "true");
                post.push(format!("(= {lhs} {val})"));
            }
            enc.require_defined();
        }
        for eq in post {
            let _ = writeln!(enc.text, "(assert {eq})");
        }
        if let Some(goal) = &self.goal {
            let val = enc.expr(goal, "true");
            let _ = write!(enc.text, "(assert (not (and {val}");
            for (_, _, check, _) in enc.checks {
                let _ = write!(enc.text, " {check}");
            }
            enc.text.push_str(")))\n");
        }
        enc.text
    }

    /// Ordered SMT variable names (`v{id}`) matching the query's declared inputs.
    pub(crate) fn input_names(&self) -> Vec<String> {
        self.inputs.iter().map(|(id, _)| format!("v{}", id.0)).collect()
    }

    /// Emits a premises-only SMT script for vacuity detection.
    ///
    /// Returns `Some(script)` when the query has explicit preconditions (`guards`, or a top-level
    /// `lhs ==> rhs` implication goal) whose joint satisfiability should be verified before
    /// accepting an `unsat` proof as non-vacuous.
    pub(crate) fn premises_only_script(&self) -> Option<String> {
        let antecedent = match &self.goal {
            Some(E::BoolBin(SmtBoolOp::Implies, lhs, _)) => Some(lhs.as_ref()),
            _ => None,
        };
        if self.guards.is_empty() && antecedent.is_none() {
            return None;
        }
        let mut enc = Encoder::new(self);
        let mut post = vec![];
        for (target, expr) in &self.updates {
            let val = enc.expr(expr, "true");
            if let Some(var) = target {
                let lhs = enc.expr(var, "true");
                post.push(format!("(= {lhs} {val})"));
            }
            enc.require_defined();
        }
        for eq in post {
            let _ = writeln!(enc.text, "(assert {eq})");
        }
        if let Some(ant) = antecedent {
            let val = enc.expr(ant, "true");
            enc.require_defined();
            let _ = writeln!(enc.text, "(assert {val})");
        }
        Some(enc.text)
    }

    pub(crate) fn bounds(&self) -> Vec<(String, String)> {
        let mut enc = Encoder::new(&Query {
            guards: vec![],
            ..self.clone()
        });
        let mut out = vec![];
        for (e, guard) in self
            .guards
            .iter()
            .map(|g| (g, true))
            .chain(self.updates.iter().map(|(_, e)| (e, false)))
        {
            let value = enc.expr(e, "true");
            for (_width, op, check, _) in enc.checks.drain(..) {
                out.push((op, format!("{}(assert (not {check}))\n", enc.text)));
                let _ = writeln!(enc.text, "(assert {check})");
            }
            if guard {
                let _ = writeln!(enc.text, "(assert {value})");
            }
        }
        out
    }

    // Top-level checked writes constrain the successful transition relation.
    // Do not prove laws by assuming that a narrower intermediate (for example,
    // U8 addition widened into an Int tape) silently succeeded.
    pub(crate) fn intermediate_safety(&self) -> Option<String> {
        let mut enc = Encoder::new(self);
        for (target, e) in &self.updates {
            enc.expr(e, "true");
            let outer_pushes_check = matches!(
                e,
                E::Arith(Mode::Checked, op, w, _, _)
                    if *w != W::Int
                        || matches!(
                            op,
                            SmtArithOp::Div
                                | SmtArithOp::Rem
                                | SmtArithOp::TruncDiv
                                | SmtArithOp::TruncRem
                        )
            );
            if target.is_some() && outer_pushes_check {
                enc.checks.pop();
            }
        }
        if enc.checks.is_empty() {
            return None;
        }
        enc.text.push_str("(assert (not (and");
        for (_, _, check, _) in enc.checks {
            let _ = write!(enc.text, " {check}");
        }
        enc.text.push_str(")))\n");
        Some(enc.text)
    }
}
