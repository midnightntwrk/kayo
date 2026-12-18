//! Encode closed queries only. Checks carry their path condition so an untaken
//! branch cannot invalidate a law or hide a counterexample.
use super::{E, Mode, Query, SmtArithOp, SmtBoolOp, SmtCmpOp, SmtDivOp, W};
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

/// Total truncating division (runtime `/`): rounds toward zero, and `l / 0 == 0`.
/// SMT-LIB `div` is Euclidean, so negative operands are folded onto non-negative ones.
fn smt_total_tdiv(lhs: &str, rhs: &str, depth: usize) -> String {
    let (n, d) = (format!("tdl_{depth}"), format!("tdr_{depth}"));
    format!(
        "(let (({n} {lhs}) ({d} {rhs})) (ite (= {d} 0) 0 (ite (>= {n} 0) \
         (ite (> {d} 0) (div {n} {d}) (- (div {n} (- {d})))) \
         (ite (> {d} 0) (- (div (- {n}) {d})) (div (- {n}) (- {d}))))))"
    )
}

/// Total truncating remainder (runtime `%`): takes the sign of the dividend, and `l % 0 == l`.
fn smt_total_trem(lhs: &str, rhs: &str, depth: usize) -> String {
    let (n, d) = (format!("trl_{depth}"), format!("trr_{depth}"));
    let quot = smt_total_tdiv(&n, &d, depth);
    format!("(let (({n} {lhs}) ({d} {rhs})) (ite (= {d} 0) {n} (- {n} (* {d} {quot}))))")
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
        W::Int => (fmt_smt_int(i128::MIN), i128::MAX.to_string()),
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
    checks: Vec<(W, String, String)>,
}

impl Encoder {
    fn new(q: &Query) -> Self {
        let mut enc = Self {
            text: "(set-logic ALL)\n(set-option :timeout 5000)\n".into(),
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
            let _ = writeln!(enc.text, "(declare-const {x} Int)\n(assert {bounds})");
        }
        for guard in &q.guards {
            let g = enc.expr(guard, "true");
            enc.require_defined();
            let _ = writeln!(enc.text, "(assert {g})");
        }
        enc
    }

    fn require_defined(&mut self) {
        for (_, _, check) in self.checks.drain(..) {
            let _ = writeln!(self.text, "(assert {check})");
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
            E::Var(id, _) => format!("v{}", id.0),
            E::IntLit(n, _) => fmt_smt_int(*n),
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
            E::Arith(mode, op, w, a, b) => {
                let symbol = match op {
                    SmtArithOp::Add => "+",
                    SmtArithOp::Sub => "-",
                    SmtArithOp::Mul => "*",
                };
                let val = format!("({symbol} {} {})", self.expr(a, path), self.expr(b, path));
                if *mode == Mode::Wrapping {
                    return mask_smt(*w, &val);
                }
                self.checks.push((
                    *w,
                    format!("{w:?}::{op:?}"),
                    format!("(=> {path} {})", range(*w, &val)),
                ));
                val
            }
            E::TotalDivRem(op, w, a, b) => {
                let (lhs, rhs) = (self.expr(a, path), self.expr(b, path));
                match op {
                    SmtDivOp::Div => {
                        let val = smt_total_tdiv(&lhs, &rhs, 0);
                        self.checks.push((
                            *w,
                            format!("{w:?}::Div"),
                            format!("(=> {path} {})", range(*w, &val)),
                        ));
                        val
                    }
                    SmtDivOp::Rem => mask_smt(*w, &smt_total_trem(&lhs, &rhs, 0)),
                }
            }
            E::Coerce(src, dst, a) => {
                // UF applications have unbounded SMT Int sort. Interpret the
                // value at the declared source width before converting it.
                let x = mask_smt(*src, &self.expr(a, path));
                if (*src, *dst) == (W::U256, W::Int) {
                    format!(
                        "(- (mod (+ {x} 170141183460469231731687303715884105728) 340282366920938463463374607431768211456) 170141183460469231731687303715884105728)"
                    )
                } else {
                    mask_smt(*dst, &x)
                }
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
                for (_, _, check) in &mut self.checks[first..] {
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
            for (_, _, check) in enc.checks {
                let _ = write!(enc.text, " {check}");
            }
            enc.text.push_str(")))\n");
        }
        enc.text
    }

    pub(crate) fn bounds(&self) -> Vec<(String, String)> {
        let mut enc = Encoder::new(self);
        let mut out = vec![];
        for (_, e) in &self.updates {
            enc.expr(e, "true");
            for (width, op, check) in enc.checks.drain(..) {
                if width != W::Int {
                    out.push((op, format!("{}(assert (not {check}))\n", enc.text)));
                }
                let _ = writeln!(enc.text, "(assert {check})");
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
            if target.is_some()
                && matches!(
                    e,
                    E::Arith(Mode::Checked, ..) | E::TotalDivRem(SmtDivOp::Div, ..)
                )
            {
                enc.checks.pop();
            }
        }
        if enc.checks.is_empty() {
            return None;
        }
        enc.text.push_str("(assert (not (and");
        for (_, _, check) in enc.checks {
            let _ = write!(enc.text, " {check}");
        }
        enc.text.push_str(")))\n");
        Some(enc.text)
    }
}
