#![forbid(unsafe_code)]
//! Dense, opt-in semantic coverage schema and collector for `core_eval` and `kayo hillclimb`.
//!
//! Design invariants:
//! - Zero overhead when disabled (`World::rich_cov == None`).
//! - Shared static universe derived purely from sealed World-1 IR (never World-2 `query`/`test`/`format`/`law`).
//! - Depth monotonicity: `obligations(depth = 1) ⊆ obligations(depth = 2)`.
//! - Rollback purity: rolled-back `rule where` never records `fired`, `rule_windows`, or `effect_edges`.
//! - Per-invocation `rule_windows`: tracked via a local variable per machine loop, never by machine name.
//! - Deterministic `BTreeMap`/`BTreeSet` outputs for order-independent parallel merging.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt;
use std::sync::Arc;

use serde::{Deserialize, Serialize};

use crate::lang::ast::{BinOp, UnOp};
use crate::lang::core_ir::{
    BinaryMode, BuiltinOp, CalleeTarget, CoreMachine, CoreProgram, CovSite, Expr, FnDecl, FnOrigin,
    GrammarItem, GrammarRhs, MappingDir, Pat, QualTarget, RuleDecl, StatePat, TypeExpr, WhereClause,
    for_each_child,
};
use crate::lang::instantiate::InstantiationSpec;
use crate::lang::val::{EvalFlow, KayoOut, Val, prims};

/// The declaration of a source program behind every instance in its closed form
/// ([`CoreProgram::executable`]).
///
/// Coverage, hit counts and dependencies name declarations of the source program, because only
/// those have digests and obligations.
#[derive(Debug, Clone, Default)]
pub struct InstanceNames(BTreeMap<String, String>);

impl InstanceNames {
    /// The instances that `closed`, the closed form of `source`, declares.
    #[must_use]
    pub fn new(source: &CoreProgram, closed: &CoreProgram) -> Self {
        if std::ptr::eq(source, closed) {
            return Self::default();
        }
        let mut out: BTreeMap<String, String> = closed
            .machines
            .iter()
            .filter_map(|m| Some((m.name.clone(), m.template.as_ref()?.name.clone())))
            .collect();
        // The first `__` of an instance name ends the escaped name of its template.
        let head = |name: &str| name.split_once("__").map(|(head, _)| head.to_owned());
        let templates: BTreeMap<String, &str> = source
            .fns
            .iter()
            .filter(|f| !f.generic_params.is_empty())
            .filter_map(|f| {
                let spec = InstantiationSpec::function(&f.name, vec![TypeExpr::Unit]);
                Some((head(&spec.mangled_name())?, f.name.as_str()))
            })
            .collect();
        let declared: BTreeSet<&str> = source.fns.iter().map(|f| f.name.as_str()).collect();
        for f in closed.fns.iter().filter(|f| !declared.contains(f.name.as_str())) {
            if let Some(template) = head(&f.name).and_then(|h| templates.get(&h)) {
                out.insert(f.name.clone(), (*template).to_owned());
            }
        }
        Self(out)
    }

    /// The declaration behind `name`, or `name` when it is not an instance.
    #[must_use]
    pub fn source<'n>(&'n self, name: &'n str) -> &'n str {
        self.0.get(name).map_or(name, String::as_str)
    }

    /// `path`, a declaration name or `<machine>::<rule>`, with the declaration behind its instance.
    #[must_use]
    pub fn source_path<'p>(&self, path: &'p str) -> Cow<'p, str> {
        if self.0.is_empty() {
            return Cow::Borrowed(path);
        }
        let ends = path.match_indices(['#', ':']).map(|(i, _)| i);
        ends.chain([path.len()])
            .find_map(|end| {
                let source = self.0.get(&path[..end])?;
                Some(Cow::Owned(format!("{source}{}", &path[end..])))
            })
            .unwrap_or(Cow::Borrowed(path))
    }

    /// `key`, a `<family>::<path>` such as an [`ObligationId`] or a guard key, with
    /// [`Self::source_path`] applied to its path.
    #[must_use]
    pub fn source_key<'k>(&self, key: &'k str) -> Cow<'k, str> {
        match key.split_once("::") {
            Some((family, path)) if let Cow::Owned(path) = self.source_path(path) => {
                Cow::Owned(format!("{family}::{path}"))
            }
            _ => Cow::Borrowed(key),
        }
    }
}

/// Declaration that owns a branch (`fn::<name>` or `rule::<M>::<r>`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BranchOwner<'a> {
    /// World-1 function.
    Fn {
        /// Function name.
        name: &'a str,
    },
    /// Machine rule.
    Rule {
        /// Machine name.
        machine: &'a str,
        /// Rule name.
        rule: &'a str,
    },
}

impl fmt::Display for BranchOwner<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Fn { name } => write!(f, "fn::{name}"),
            Self::Rule { machine, rule } => write!(f, "rule::{machine}::{rule}"),
        }
    }
}

impl<'a> BranchOwner<'a> {
    fn parse(owner: &'a str) -> Option<Self> {
        match ObligationId::parse(owner)? {
            ObligationId::Fn { name } => Some(Self::Fn { name }),
            ObligationId::Rule { machine, rule } => Some(Self::Rule { machine, rule }),
            _ => None,
        }
    }
}

/// Guarded primitive whose precondition splits it into an `ok` and a `trap` outcome.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PrimOp {
    /// `/`.
    Div,
    /// `%`.
    Rem,
    /// `<<`.
    Shl,
    /// `>>`.
    Shr,
    /// `W::trunc_div`.
    TruncDiv,
    /// `W::trunc_rem`.
    TruncRem,
    /// `W::div_s`.
    DivS,
    /// `W::rem_s`.
    RemS,
    /// `W::checked_add`.
    CheckedAdd,
    /// `W::checked_sub`.
    CheckedSub,
    /// `W::checked_mul`.
    CheckedMul,
    /// `W::checked_div`.
    CheckedDiv,
    /// `W::checked_rem`.
    CheckedRem,
    /// `W::checked_div_s`.
    CheckedDivS,
    /// `W::checked_rem_s`.
    CheckedRemS,
    /// `W::saturating_add`.
    SaturatingAdd,
    /// `W::saturating_sub`.
    SaturatingSub,
    /// `W::saturating_mul`.
    SaturatingMul,
    /// `List::get`.
    ListGet,
    /// `Bytes::get`.
    BytesGet,
    /// `Str::byte_at`.
    StrByteAt,
}

/// How a [`PrimOp`] reports that its precondition failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PrimSignal {
    /// Evaluation refuses.
    Refusal,
    /// The result is `None`.
    OptionNone,
    /// The shift count is at least the width of the shifted operand.
    ShiftCount,
    /// The exact result is out of range, so the result is clamped.
    Clamp,
}

impl PrimOp {
    const ALL: [Self; 21] = [
        Self::Div,
        Self::Rem,
        Self::Shl,
        Self::Shr,
        Self::TruncDiv,
        Self::TruncRem,
        Self::DivS,
        Self::RemS,
        Self::CheckedAdd,
        Self::CheckedSub,
        Self::CheckedMul,
        Self::CheckedDiv,
        Self::CheckedRem,
        Self::CheckedDivS,
        Self::CheckedRemS,
        Self::SaturatingAdd,
        Self::SaturatingSub,
        Self::SaturatingMul,
        Self::ListGet,
        Self::BytesGet,
        Self::StrByteAt,
    ];

    const fn from_bin_op(op: BinOp) -> Option<Self> {
        match op {
            BinOp::Div => Some(Self::Div),
            BinOp::Rem => Some(Self::Rem),
            BinOp::Shl => Some(Self::Shl),
            BinOp::Shr => Some(Self::Shr),
            _ => None,
        }
    }

    const fn from_builtin(op: BuiltinOp) -> Option<Self> {
        Some(match op {
            BuiltinOp::IntTruncDiv(_) => Self::TruncDiv,
            BuiltinOp::IntTruncRem(_) => Self::TruncRem,
            BuiltinOp::IntDivS(_) => Self::DivS,
            BuiltinOp::IntRemS(_) => Self::RemS,
            BuiltinOp::IntCheckedAdd(_) => Self::CheckedAdd,
            BuiltinOp::IntCheckedSub(_) => Self::CheckedSub,
            BuiltinOp::IntCheckedMul(_) => Self::CheckedMul,
            BuiltinOp::IntCheckedDiv(_) => Self::CheckedDiv,
            BuiltinOp::IntCheckedRem(_) => Self::CheckedRem,
            BuiltinOp::IntCheckedDivS(_) => Self::CheckedDivS,
            BuiltinOp::IntCheckedRemS(_) => Self::CheckedRemS,
            BuiltinOp::IntSaturatingAdd(_) => Self::SaturatingAdd,
            BuiltinOp::IntSaturatingSub(_) => Self::SaturatingSub,
            BuiltinOp::IntSaturatingMul(_) => Self::SaturatingMul,
            BuiltinOp::ListGet => Self::ListGet,
            BuiltinOp::BytesGet => Self::BytesGet,
            BuiltinOp::StrByteAt => Self::StrByteAt,
            _ => return None,
        })
    }

    /// The primitive that `e` applies and its second operand.
    fn of_expr(e: &Expr) -> Option<(Self, &Expr)> {
        match e {
            Expr::Binary {
                op,
                mode: BinaryMode::Numeric(_),
                rhs,
                ..
            } => Some((Self::from_bin_op(*op)?, rhs)),
            Expr::QualCall {
                target: QualTarget::Builtin(op),
                args: Some(args),
                ..
            } => Some((Self::from_builtin(*op)?, args.get(1)?)),
            _ => None,
        }
    }

    const fn name(self) -> &'static str {
        match self {
            Self::Div => "div",
            Self::Rem => "rem",
            Self::Shl => "shl",
            Self::Shr => "shr",
            Self::TruncDiv => "trunc_div",
            Self::TruncRem => "trunc_rem",
            Self::DivS => "div_s",
            Self::RemS => "rem_s",
            Self::CheckedAdd => "checked_add",
            Self::CheckedSub => "checked_sub",
            Self::CheckedMul => "checked_mul",
            Self::CheckedDiv => "checked_div",
            Self::CheckedRem => "checked_rem",
            Self::CheckedDivS => "checked_div_s",
            Self::CheckedRemS => "checked_rem_s",
            Self::SaturatingAdd => "saturating_add",
            Self::SaturatingSub => "saturating_sub",
            Self::SaturatingMul => "saturating_mul",
            Self::ListGet => "list_get",
            Self::BytesGet => "bytes_get",
            Self::StrByteAt => "str_byte_at",
        }
    }

    const fn trap_condition(self) -> &'static str {
        match self {
            Self::Div
            | Self::Rem
            | Self::TruncDiv
            | Self::TruncRem
            | Self::DivS
            | Self::RemS
            | Self::CheckedDiv
            | Self::CheckedRem
            | Self::CheckedDivS
            | Self::CheckedRemS => "divisor == 0 || signed overflow",
            Self::Shl | Self::Shr => "shift >= width",
            Self::CheckedAdd
            | Self::CheckedSub
            | Self::CheckedMul
            | Self::SaturatingAdd
            | Self::SaturatingSub
            | Self::SaturatingMul => "result out of range",
            Self::ListGet | Self::BytesGet | Self::StrByteAt => "index >= length",
        }
    }

    /// How a failed precondition shows.
    #[must_use]
    pub const fn signal(self) -> PrimSignal {
        match self {
            Self::Div
            | Self::Rem
            | Self::TruncDiv
            | Self::TruncRem
            | Self::DivS
            | Self::RemS => PrimSignal::Refusal,
            Self::Shl | Self::Shr => PrimSignal::ShiftCount,
            Self::CheckedAdd
            | Self::CheckedSub
            | Self::CheckedMul
            | Self::CheckedDiv
            | Self::CheckedRem
            | Self::CheckedDivS
            | Self::CheckedRemS
            | Self::ListGet
            | Self::BytesGet
            | Self::StrByteAt => PrimSignal::OptionNone,
            Self::SaturatingAdd | Self::SaturatingSub | Self::SaturatingMul => PrimSignal::Clamp,
        }
    }

    /// Whether the operands alone decide that the precondition failed.
    ///
    /// `None` when the result decides, as [`PrimOp::result_traps`] reports.
    #[must_use]
    pub fn operands_trap(self, args: &[Val]) -> Option<bool> {
        let [lhs, rhs] = args else { return None };
        match self.signal() {
            PrimSignal::Refusal | PrimSignal::OptionNone => None,
            PrimSignal::ShiftCount => {
                let bits = match lhs {
                    Val::Int(w, _) => w.bit_width()?,
                    Val::U256(_) => 256,
                    _ => return None,
                };
                Some(match rhs {
                    Val::Int(_, n) => *n >= i128::from(bits),
                    Val::U256(n) => n.to_u128().is_none_or(|n| n >= u128::from(bits)),
                    _ => return None,
                })
            }
            PrimSignal::Clamp => {
                let exact = match self {
                    Self::SaturatingAdd => BinOp::Add,
                    Self::SaturatingSub => BinOp::Sub,
                    _ => BinOp::Mul,
                };
                Some(!matches!(prims::eval_binop(exact, lhs, rhs)?, KayoOut::Ok(_)))
            }
        }
    }

    /// Whether result `out` shows that the precondition failed.
    #[must_use]
    pub fn result_traps(self, out: &EvalFlow) -> bool {
        match self.signal() {
            PrimSignal::Refusal => matches!(out, EvalFlow::Refused(_)),
            PrimSignal::OptionNone => matches!(out, EvalFlow::Ok(Val::None)),
            PrimSignal::ShiftCount | PrimSignal::Clamp => false,
        }
    }
}

/// Typed representation of every canonical World-1, grammar, and formatter obligation ID.
///
/// [`fmt::Display`] writes the canonical string and [`ObligationId::parse`] reads it back.
/// The mode prefix of a mode-qualified `fmt_2d` ID is the only part that parsing drops.
///
/// Single source of truth for obligation ID syntax shared by coverage enumeration,
/// hub-waiver matching, waiver target resolution, and diagnostic BNF enrichment.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ObligationId<'a> {
    /// Machine rule that commits (`rule::<M>::<r>`).
    Rule {
        /// Machine name.
        machine: &'a str,
        /// Rule name.
        rule: &'a str,
    },
    /// Machine rule that matches but whose `requires` guard fails (`rule::<M>::<r>::reject`).
    RuleReject {
        /// Machine name.
        machine: &'a str,
        /// Rule name.
        rule: &'a str,
    },
    /// Machine rule window (`rule_win::<M>::<r1>-><r2>`).
    RuleWindow {
        /// Machine name.
        machine: &'a str,
        /// Preceding rule name.
        from: &'a str,
        /// Following rule name.
        to: &'a str,
    },
    /// Rule-to-effect edge (`effect_edge::<M>::<r>-><Eff>::<op>`).
    EffectEdge {
        /// Machine name.
        machine: &'a str,
        /// Rule name.
        rule: &'a str,
        /// Effect name.
        effect: &'a str,
        /// Operation name.
        op: &'a str,
    },
    /// Machine pool coverage (`pool::<M>::<kind>`).
    Pool {
        /// Machine name.
        machine: &'a str,
        /// Pool obligation suffix.
        kind: &'a str,
    },
    /// Function execution (`fn::<name>`).
    Fn {
        /// Function name.
        name: &'a str,
    },
    /// Function match arm (`fn_arm::<fn>#<site>::<arm>_<label>`).
    FnArm {
        /// Function name.
        fn_name: &'a str,
        /// Coverage pre-order site index within the function.
        site: u32,
        /// Arm index.
        arm: u32,
        /// Pattern label.
        label: &'a str,
    },
    /// Function if branch (`fn_if::<fn>#<site>::then|else`).
    FnIf {
        /// Function name.
        fn_name: &'a str,
        /// Coverage pre-order site index within the function.
        site: u32,
        /// `true` for the then-branch.
        then: bool,
    },
    /// Match arm at a site without a [`CovSite`], such as a rule body (`arm::<owner>#<site>::<arm>`).
    Arm {
        /// Owning declaration.
        owner: BranchOwner<'a>,
        /// Index among the owner's sites without a [`CovSite`].
        site: u32,
        /// Arm index.
        arm: u32,
    },
    /// If branch at a site without a [`CovSite`], such as a rule body (`if::<owner>#<site>::then|else`).
    If {
        /// Owning declaration.
        owner: BranchOwner<'a>,
        /// Index among the owner's sites without a [`CovSite`].
        site: u32,
        /// `true` for the then-branch.
        then: bool,
    },
    /// Guarded primitive outcome (`prim::<owner>#<index>::<op>::ok|trap`).
    Prim {
        /// Owning declaration.
        owner: BranchOwner<'a>,
        /// Index among the owner's guarded primitives.
        index: u32,
        /// Primitive.
        op: PrimOp,
        /// `true` when the precondition fails.
        trap: bool,
    },
    /// Bit-pattern branch (`bits::<fn>#<rest>`).
    Bits {
        /// Function name.
        fn_name: &'a str,
        /// Bit-pattern suffix.
        rest: &'a str,
    },
    /// Function call edge (`call_edge::<caller>-><callee>`).
    CallEdge {
        /// Calling function name.
        caller: &'a str,
        /// Called function name.
        callee: &'a str,
    },
    /// Function guard MC/DC atom (`mcdc::fn::<fn>::<rest>`).
    McdcFn {
        /// Function name.
        fn_name: &'a str,
        /// Guard and atom suffix.
        rest: &'a str,
    },
    /// Machine rule guard MC/DC atom (`mcdc::rule::<M>::<rest>`).
    McdcRule {
        /// Machine name.
        machine: &'a str,
        /// Rule, guard, and atom suffix.
        rest: &'a str,
    },
    /// Function guard non-vacuity (`non_vacuous::fn::<fn>`).
    NonVacuousFn {
        /// Function name.
        fn_name: &'a str,
    },
    /// Machine rule guard non-vacuity (`non_vacuous::rule::<M>::<rest>`).
    NonVacuousRule {
        /// Machine name.
        machine: &'a str,
        /// Rule and guard suffix.
        rest: &'a str,
    },
    /// Effect operation (`effect::<Eff>::<op>`).
    Effect {
        /// Effect name.
        effect: &'a str,
        /// Operation name.
        op: &'a str,
    },
    /// Law antecedent witness (`law_antecedent::<law>`).
    LawAntecedent {
        /// Law name.
        law: &'a str,
    },
    /// Grammar production parse (`grammar_parse::<G>::<prod>`).
    GrammarParse {
        /// Grammar name.
        grammar: &'a str,
        /// Production key (`Enum::Variant`).
        prod: &'a str,
    },
    /// Grammar production unparse (`grammar_unparse::<G>::<prod>`).
    GrammarUnparse {
        /// Grammar name.
        grammar: &'a str,
        /// Production key (`Enum::Variant`).
        prod: &'a str,
    },
    /// Depth-2 syntax path (`syntax_path::<parent>-><child>`).
    SyntaxPath {
        /// Parent production key (`G::Enum::Variant` or shorthand `NT`).
        parent: &'a str,
        /// Child production key (`G::Enum::Variant` or shorthand `NT`).
        child: &'a str,
    },
    /// Slot-aware depth-2 syntax slot (`syntax_slot::<parent>#<slot>-><child>`).
    SyntaxSlot {
        /// Parent production key (`G::Enum::Variant`).
        parent: &'a str,
        /// 0-based nonterminal slot index.
        slot: usize,
        /// Child production key (`G::Enum::Variant`).
        child: &'a str,
    },
    /// Non-associativity refusal class (`lr_non_assoc::<G>::<op>`).
    LrNonAssoc {
        /// Grammar name.
        grammar: &'a str,
        /// Operator constructor class (`Enum::Variant`).
        op: &'a str,
    },
    /// LR(1) syntax-error nonterminal class (`lr_error::<G>::<NT>`).
    LrError {
        /// Grammar name.
        grammar: &'a str,
        /// Owner user nonterminal name.
        nonterm: &'a str,
    },
    /// Non-accepting lexer prefix class (`lex_prefix::<G>::<tok_or_comment>`).
    LexPrefix {
        /// Grammar name.
        grammar: &'a str,
        /// Token name or `comment_<idx>`.
        token: &'a str,
    },
    /// Lexer DFA boundary obligation (`tok_boundary::<G>::<rest>`).
    TokBoundary {
        /// Grammar name.
        grammar: &'a str,
        /// Boundary kind and target suffix.
        rest: &'a str,
    },
    /// 2D formatter interaction obligation (`fmt_2d::<directive>::<rest>`).
    Fmt2d {
        /// Formatter directive name.
        directive: &'a str,
        /// Interaction suffix.
        rest: &'a str,
    },
    /// Formatter LR conflict-edge obligation (`fmt-lr:<key>`).
    FmtLr {
        /// Conflict key payload.
        key: &'a str,
    },
}

impl fmt::Display for ObligationId<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let polarity = |then: bool| if then { "then" } else { "else" };
        match *self {
            Self::Rule { machine, rule } => write!(f, "rule::{machine}::{rule}"),
            Self::RuleReject { machine, rule } => write!(f, "rule::{machine}::{rule}::reject"),
            Self::RuleWindow { machine, from, to } => {
                write!(f, "rule_win::{machine}::{from}->{to}")
            }
            Self::EffectEdge {
                machine,
                rule,
                effect,
                op,
            } => write!(f, "effect_edge::{machine}::{rule}->{effect}::{op}"),
            Self::Pool { machine, kind } => write!(f, "pool::{machine}::{kind}"),
            Self::Fn { name } => write!(f, "fn::{name}"),
            Self::FnArm {
                fn_name,
                site,
                arm,
                label,
            } => write!(f, "fn_arm::{fn_name}#{site}::{arm}_{label}"),
            Self::FnIf {
                fn_name,
                site,
                then,
            } => write!(f, "fn_if::{fn_name}#{site}::{}", polarity(then)),
            Self::Arm { owner, site, arm } => write!(f, "arm::{owner}#{site}::{arm}"),
            Self::If { owner, site, then } => {
                write!(f, "if::{owner}#{site}::{}", polarity(then))
            }
            Self::Prim {
                owner,
                index,
                op,
                trap,
            } => write!(
                f,
                "prim::{owner}#{index}::{}::{}",
                op.name(),
                if trap { "trap" } else { "ok" }
            ),
            Self::Bits { fn_name, rest } => write!(f, "bits::{fn_name}#{rest}"),
            Self::CallEdge { caller, callee } => write!(f, "call_edge::{caller}->{callee}"),
            Self::McdcFn { fn_name, rest } => write!(f, "mcdc::fn::{fn_name}::{rest}"),
            Self::McdcRule { machine, rest } => write!(f, "mcdc::rule::{machine}::{rest}"),
            Self::NonVacuousFn { fn_name } => write!(f, "non_vacuous::fn::{fn_name}"),
            Self::NonVacuousRule { machine, rest } => {
                write!(f, "non_vacuous::rule::{machine}::{rest}")
            }
            Self::Effect { effect, op } => write!(f, "effect::{effect}::{op}"),
            Self::LawAntecedent { law } => write!(f, "law_antecedent::{law}"),
            Self::GrammarParse { grammar, prod } => {
                write!(f, "grammar_parse::{grammar}::{prod}")
            }
            Self::GrammarUnparse { grammar, prod } => {
                write!(f, "grammar_unparse::{grammar}::{prod}")
            }
            Self::SyntaxPath { parent, child } => write!(f, "syntax_path::{parent}->{child}"),
            Self::SyntaxSlot {
                parent,
                slot,
                child,
            } => write!(f, "syntax_slot::{parent}#{slot}->{child}"),
            Self::LrNonAssoc { grammar, op } => write!(f, "lr_non_assoc::{grammar}::{op}"),
            Self::LrError { grammar, nonterm } => write!(f, "lr_error::{grammar}::{nonterm}"),
            Self::LexPrefix { grammar, token } => write!(f, "lex_prefix::{grammar}::{token}"),
            Self::TokBoundary { grammar, rest } => {
                write!(f, "tok_boundary::{grammar}::{rest}")
            }
            Self::Fmt2d { directive, rest } => write!(f, "fmt_2d::{directive}::{rest}"),
            Self::FmtLr { key } => write!(f, "fmt-lr:{key}"),
        }
    }
}

/// Non-vacuity obligation ID of a guard key (`non_vacuous::<key>`).
#[must_use]
pub fn guard_non_vacuous_id(guard_key: &str) -> String {
    format!("non_vacuous::{guard_key}")
}

/// MC/DC obligation ID of one atom of a guard key (`mcdc::<key>::atom_<i>`).
#[must_use]
pub fn guard_mcdc_id(guard_key: &str, atom: usize) -> String {
    format!("mcdc::{guard_key}::atom_{atom}")
}

/// Parses a decimal index in the only form that formatting produces.
fn parse_index(s: &str) -> Option<u32> {
    let canonical = s == "0" || (s.bytes().all(|b| b.is_ascii_digit()) && !s.starts_with('0'));
    canonical.then(|| s.parse().ok()).flatten()
}

fn parse_polarity(s: &str) -> Option<bool> {
    match s {
        "then" => Some(true),
        "else" => Some(false),
        _ => None,
    }
}

/// Splits `<head>#<index>::<tail>`.
fn parse_site(rest: &str) -> Option<(&str, u32, &str)> {
    let (head, after) = rest.split_once('#')?;
    let (index, tail) = after.split_once("::")?;
    (!head.is_empty() && !tail.is_empty()).then_some((head, parse_index(index)?, tail))
}

impl<'a> ObligationId<'a> {
    /// Parses a canonical obligation ID into its typed representation.
    #[must_use]
    #[expect(
        clippy::too_many_lines,
        reason = "flat exhaustive dispatch over every canonical obligation ID prefixes"
    )]
    pub fn parse(id: &'a str) -> Option<Self> {
        if let Some(key) = id.strip_prefix("fmt-lr:") {
            return (!key.is_empty()).then_some(Self::FmtLr { key });
        }
        let (prefix, rest) = id.split_once("::")?;
        if rest.is_empty() {
            return None;
        }
        match prefix {
            "rule" => {
                let (machine, tail) = rest.split_once("::")?;
                let (rule, outcome) = tail
                    .split_once("::")
                    .map_or((tail, None), |(rule, outcome)| (rule, Some(outcome)));
                if machine.is_empty() || rule.is_empty() {
                    return None;
                }
                match outcome {
                    None => Some(Self::Rule { machine, rule }),
                    Some("reject") => Some(Self::RuleReject { machine, rule }),
                    Some(_) => None,
                }
            }
            "rule_win" => {
                let (lhs, to) = rest.split_once("->")?;
                let (machine, from) = lhs.split_once("::")?;
                (!machine.is_empty() && !from.is_empty() && !to.is_empty())
                    .then_some(Self::RuleWindow { machine, from, to })
            }
            "effect_edge" => {
                let (lhs, rhs) = rest.split_once("->")?;
                let (machine, rule) = lhs.split_once("::")?;
                let (effect, op) = rhs.split_once("::")?;
                (!machine.is_empty() && !rule.is_empty() && !effect.is_empty() && !op.is_empty())
                    .then_some(Self::EffectEdge {
                        machine,
                        rule,
                        effect,
                        op,
                    })
            }
            "pool" => {
                let (machine, kind) = rest.split_once("::")?;
                (!machine.is_empty() && !kind.is_empty()).then_some(Self::Pool { machine, kind })
            }
            "fn" => Some(Self::Fn { name: rest }),
            "fn_arm" => {
                let (fn_name, site, tail) = parse_site(rest)?;
                let (arm, label) = tail.split_once('_')?;
                (!label.is_empty()).then_some(Self::FnArm {
                    fn_name,
                    site,
                    arm: parse_index(arm)?,
                    label,
                })
            }
            "fn_if" => {
                let (fn_name, site, tail) = parse_site(rest)?;
                Some(Self::FnIf {
                    fn_name,
                    site,
                    then: parse_polarity(tail)?,
                })
            }
            "arm" => {
                let (owner, site, tail) = parse_site(rest)?;
                Some(Self::Arm {
                    owner: BranchOwner::parse(owner)?,
                    site,
                    arm: parse_index(tail)?,
                })
            }
            "if" => {
                let (owner, site, tail) = parse_site(rest)?;
                Some(Self::If {
                    owner: BranchOwner::parse(owner)?,
                    site,
                    then: parse_polarity(tail)?,
                })
            }
            "prim" => {
                let (owner, index, tail) = parse_site(rest)?;
                let (op, outcome) = tail.split_once("::")?;
                Some(Self::Prim {
                    owner: BranchOwner::parse(owner)?,
                    index,
                    op: PrimOp::ALL.into_iter().find(|p| p.name() == op)?,
                    trap: match outcome {
                        "ok" => false,
                        "trap" => true,
                        _ => return None,
                    },
                })
            }
            "bits" => {
                let (fn_name, tail) = rest.split_once('#')?;
                (!fn_name.is_empty() && !tail.is_empty())
                    .then_some(Self::Bits { fn_name, rest: tail })
            }
            "call_edge" => {
                let (src_fn, dst_fn) = rest.split_once("->")?;
                (!src_fn.is_empty() && !dst_fn.is_empty()).then_some(Self::CallEdge {
                    caller: src_fn,
                    callee: dst_fn,
                })
            }
            "mcdc" => {
                if let Some(fn_rest) = rest.strip_prefix("fn::") {
                    let (fn_name, tail) = fn_rest.split_once("::")?;
                    (!fn_name.is_empty() && !tail.is_empty())
                        .then_some(Self::McdcFn { fn_name, rest: tail })
                } else if let Some(rule_rest) = rest.strip_prefix("rule::") {
                    let (machine, tail) = rule_rest.split_once("::")?;
                    (!machine.is_empty() && !tail.is_empty())
                        .then_some(Self::McdcRule { machine, rest: tail })
                } else {
                    None
                }
            }
            "non_vacuous" => {
                if let Some(fn_name) = rest.strip_prefix("fn::") {
                    (!fn_name.is_empty()).then_some(Self::NonVacuousFn { fn_name })
                } else if let Some(rule_rest) = rest.strip_prefix("rule::") {
                    let (machine, tail) = rule_rest.split_once("::")?;
                    (!machine.is_empty() && !tail.is_empty())
                        .then_some(Self::NonVacuousRule { machine, rest: tail })
                } else {
                    None
                }
            }
            "effect" => {
                let (effect, op) = rest.split_once("::")?;
                (!effect.is_empty() && !op.is_empty()).then_some(Self::Effect { effect, op })
            }
            "law_antecedent" => Some(Self::LawAntecedent { law: rest }),
            "grammar_parse" => {
                let (grammar, prod) = rest.split_once("::")?;
                (!grammar.is_empty() && !prod.is_empty())
                    .then_some(Self::GrammarParse { grammar, prod })
            }
            "grammar_unparse" => {
                let (grammar, prod) = rest.split_once("::")?;
                (!grammar.is_empty() && !prod.is_empty())
                    .then_some(Self::GrammarUnparse { grammar, prod })
            }
            "syntax_path" => {
                let (parent, child) = rest.split_once("->")?;
                (!parent.is_empty() && !child.is_empty())
                    .then_some(Self::SyntaxPath { parent, child })
            }
            "syntax_slot" => {
                let (lhs, child) = rest.split_once("->")?;
                let (parent, slot_s) = lhs.rsplit_once('#')?;
                let slot = slot_s.parse::<usize>().ok()?;
                (!parent.is_empty() && !child.is_empty()).then_some(Self::SyntaxSlot {
                    parent,
                    slot,
                    child,
                })
            }
            "lr_non_assoc" => {
                let (grammar, op) = rest.split_once("::")?;
                (!grammar.is_empty() && !op.is_empty()).then_some(Self::LrNonAssoc { grammar, op })
            }
            "lr_error" => {
                let (grammar, nonterm) = rest.split_once("::")?;
                (!grammar.is_empty() && !nonterm.is_empty())
                    .then_some(Self::LrError { grammar, nonterm })
            }
            "lex_prefix" => {
                let (grammar, token) = rest.split_once("::")?;
                (!grammar.is_empty() && !token.is_empty())
                    .then_some(Self::LexPrefix { grammar, token })
            }
            "tok_boundary" => {
                let (grammar, tail) = rest.split_once("::")?;
                (!grammar.is_empty() && !tail.is_empty())
                    .then_some(Self::TokBoundary { grammar, rest: tail })
            }
            "fmt_2d" => {
                let (directive, tail) = rest.split_once("::")?;
                (!directive.is_empty() && !tail.is_empty())
                    .then_some(Self::Fmt2d { directive, rest: tail })
            }
            _ => {
                // Multi-projection formatter mode-qualified `fmt_2d` obligation IDs:
                // `<mode>::fmt_2d::<directive>::<trivia_shape>`.
                let (mode_prefix, after) = id.split_once("::fmt_2d::")?;
                if mode_prefix != "kayo-dsl-fmt" && !mode_prefix.starts_with("grammar:") {
                    return None;
                }
                let (directive, tail) = after.split_once("::")?;
                (!directive.is_empty() && !tail.is_empty())
                    .then_some(Self::Fmt2d { directive, rest: tail })
            }
        }
    }

    /// Splits a grammar production key (`"G::Enum::Variant"`, `"G::NT"`, or `"NT"`) into
    /// `(grammar_or_head, ast_enum_or_nt, variant)`.
    #[must_use]
    pub fn split_grammar_prod(side: &'a str) -> (&'a str, Option<&'a str>, Option<&'a str>) {
        if let Some((g, after)) = side.split_once("::") {
            if let Some((ty, var)) = after.split_once("::") {
                (g, Some(ty), Some(var))
            } else {
                (g, Some(after), None)
            }
        } else {
            (side, None, None)
        }
    }
}

/// Controls whether intra-function `match` arms & `if` branches are advisory, strict, or disabled.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum FnBranchMode {
    /// Reported on the scorecard and `--next`, non-blocking for `--gate`.
    #[default]
    Advisory,
    /// Blocks `--gate` when uncovered (unless waived).
    Strict,
    /// Disabled.
    Off,
}

/// Per-family `[coverage.<family>]` settings in `hillclimb.toml`.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct CoverageFamilyConfig {
    /// Override depth for this family (`None` inherits `[coverage].depth`).
    pub depth: Option<u8>,
    /// Optional allowlist of target names (machine/fn/grammar); empty means all World-1 items.
    pub scope: Vec<String>,
    /// Optional explicit budget cap on generated obligations for this family.
    pub max_obligations: Option<usize>,
}

impl CoverageFamilyConfig {
    /// Effective depth for this family given the global `[coverage].depth`.
    #[must_use]
    pub fn effective_depth(&self, global_depth: u8) -> u8 {
        self.depth.unwrap_or(global_depth)
    }

    /// Returns `true` if `target` is included by `self.scope` (empty scope = include all).
    #[must_use]
    pub fn includes_target(&self, target: &str) -> bool {
        self.scope.is_empty() || self.scope.iter().any(|s| s == target)
    }
}

/// `[coverage]` manifest configuration in `hillclimb.toml`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct CoverageConfig {
    /// Global coverage depth (`1` = default depth-1; `2` = enables depth-2 families).
    pub depth: u8,
    /// Policy for intra-function `match` arms & `if` branches.
    pub fn_branches: FnBranchMode,
    /// Policy for scoped Guard MC/DC over compound boolean predicates in `requires` / `where`.
    pub guard_mcdc: FnBranchMode,
    /// Policy for guard & law antecedent non-vacuity (`cover!` / `sometimes`) obligations.
    pub non_vacuous: FnBranchMode,
    /// Consecutive machine rule pairs `(M::r1 -> M::r2)`.
    pub rule_windows: CoverageFamilyConfig,
    /// Inter-procedural function call edges `(caller -> callee)`.
    pub call_edges: CoverageFamilyConfig,
    /// Effect invocation edges `(caller_rule -> Eff::op)`.
    pub effect_edges: CoverageFamilyConfig,
    /// Depth-2 grammar nonterminal/production nesting `(G::parent -> G::child)`.
    pub syntax_paths: CoverageFamilyConfig,
    /// Slot-aware Tribble grammar nesting `(G::parent#<slot> -> G::child)`.
    pub grammar_slots: CoverageFamilyConfig,
    /// Equivalence-classed grammar & lexer negative obligations (`lr_non_assoc::`, `lr_error::`, `lex_prefix::`).
    pub grammar_negatives: CoverageFamilyConfig,
    /// Lexer DFA boundary obligations (`nullable_empty`, `ws_comment_overlap`, `merge_hazard`).
    pub lexer_boundaries: CoverageFamilyConfig,
    /// Co-occurring `bits!` decode/encode field obligations.
    pub bits_pairs: CoverageFamilyConfig,
}

impl Default for CoverageConfig {
    fn default() -> Self {
        Self {
            depth: 1,
            fn_branches: FnBranchMode::Advisory,
            guard_mcdc: FnBranchMode::Advisory,
            non_vacuous: FnBranchMode::Advisory,
            rule_windows: CoverageFamilyConfig::default(),
            call_edges: CoverageFamilyConfig::default(),
            effect_edges: CoverageFamilyConfig::default(),
            syntax_paths: CoverageFamilyConfig::default(),
            grammar_slots: CoverageFamilyConfig::default(),
            grammar_negatives: CoverageFamilyConfig::default(),
            lexer_boundaries: CoverageFamilyConfig::default(),
            bits_pairs: CoverageFamilyConfig::default(),
        }
    }
}

/// Maximum number of atomic boolean conditions tracked per guard for MC/DC (fits in `u64`:
/// bit 0 = decision, bits `1..=32` = 2-bit tri-state per atom, bits `56..64` = atom count).
pub const MAX_MCDC_ATOMS: usize = 16;

/// Dense static entry for one World-1 boolean guard (`fn requires` or `rule where requires`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GuardSchemaEntry {
    /// Dense guard ID.
    pub id: u32,
    /// Canonical guard key (`fn::<name>` or `rule::<M>::<r>#<clause_idx>`).
    pub key: String,
    /// Concise human-readable snippets for each atomic boolean condition (1..=16).
    pub atoms: Vec<String>,
    /// Non-vacuity obligation ID (`non_vacuous::<key>`).
    pub non_vacuous_id: String,
    /// Scoped MC/DC obligation IDs (`mcdc::<key>::atom_<i>`, empty when `atoms.len() < 2`).
    pub mcdc_ids: Vec<String>,
}

/// Dense static entry for one machine rule.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuleSchemaEntry {
    /// Dense rule ID.
    pub id: u32,
    /// Owning machine name.
    pub machine: String,
    /// Rule name.
    pub rule: String,
    /// Legacy `Machine::rule` key.
    pub key: String,
    /// Uniform obligation ID (`rule::Machine::rule`).
    pub obligation_id: String,
    /// `true` if callable via input parameters.
    pub is_callable: bool,
    /// Required pre-state variant name, if constrained by typestate.
    pub from_state: Option<String>,
    /// Static target post-state variant names (`None` = unconstrained/dynamic).
    pub to_states: Option<Vec<String>>,
}

/// Dense static entry for one World-1 function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FnSchemaEntry {
    /// Dense function ID.
    pub id: u32,
    /// Function name.
    pub name: String,
    /// Uniform obligation ID (`fn::name`).
    pub obligation_id: String,
    /// `true` if synthesized `mapping` decode function.
    pub is_mapping_decode: bool,
    /// `true` if synthesized `mapping` encode function.
    pub is_mapping_encode: bool,
}

/// Kind of a branch.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum BranchKind {
    /// `if` then-branch.
    IfThen,
    /// `if` else-branch.
    IfElse,
    /// `match` arm.
    MatchArm,
    /// A rule commits.
    RuleFire,
    /// A rule matches but a `requires` guard rejects it.
    RuleReject,
    /// A guarded primitive's precondition holds.
    PrimOk,
    /// A guarded primitive's precondition fails.
    PrimTrap,
}

/// Expression-level fact on the path to a branch.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum PathFact {
    /// The condition evaluated to the given polarity.
    Holds(Expr, bool),
    /// The pattern was bound to the value.
    Binds(Pat, Expr),
    /// The scrutinee matched the pattern.
    Matches(Expr, Pat),
    /// At least one of the guards evaluated to `false`.
    Rejects(Vec<Expr>),
}

/// One branch with the path condition leading to it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct BranchRecord {
    /// Canonical [`ObligationId`] string.
    pub id: String,
    /// Owning declaration ([`BranchOwner`] string).
    pub owner: String,
    /// Kind.
    pub kind: BranchKind,
    /// Conjunction of guard literals (Kayo syntax) on the path to this branch.
    pub path_condition: Vec<String>,
    /// Expression-level facts on the path, in evaluation order.
    pub facts: Vec<PathFact>,
}

/// Dense static entry for one intra-function `match` arm or `if` branch.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BranchSchemaEntry {
    /// Dense branch ID.
    pub id: u32,
    /// Owning World-1 function name.
    pub fn_name: String,
    /// Branch kind.
    pub kind: BranchKind,
    /// Uniform obligation ID (`fn_arm::<fn>#<site>::<label>` or `fn_if::<fn>#<site>::then|else`).
    pub obligation_id: String,
}

/// Dense static entry for one declared `effect` operation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EffectOpSchemaEntry {
    /// Dense effect-op ID.
    pub id: u32,
    /// Effect name.
    pub effect: String,
    /// Operation name.
    pub op: String,
    /// Uniform obligation ID (`effect::Eff::op`).
    pub obligation_id: String,
}

/// Branch obligations of one dense coverage site, indexed by [`CovSite`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SiteEntry {
    /// `if`: then and else branch IDs.
    If {
        /// Then-branch ID.
        then_id: u32,
        /// Else-branch ID.
        else_id: u32,
    },
    /// `match`: per-arm branch ID (`None` = forwarding arm) and per-arm `bits::` obligation.
    Match {
        /// Per-arm optional branch ID.
        arms: Vec<Option<u32>>,
        /// Per-arm optional `bits::...` obligation ID, when any arm has one.
        bits: Option<Vec<Option<String>>>,
    },
}

macro_rules! define_cov_site_walk {
    ($name:ident $(, $m:tt)?) => {
        /// Visits every coverage site (`if` / `match`) under `e` in coverage pre-order:
        /// a site before its children, children in source order.
        fn $name(e: &$($m)? Expr, f: &mut dyn FnMut(&$($m)? Expr)) {
            if matches!(e, Expr::If { .. } | Expr::Match { .. }) {
                f(&$($m)? *e);
            }
            match e {
                Expr::If {
                    cond,
                    then_br,
                    else_br,
                    ..
                } => {
                    $name(cond, f);
                    $name(then_br, f);
                    $name(else_br, f);
                }
                Expr::Match {
                    scrutinee, arms, ..
                } => {
                    $name(scrutinee, f);
                    for (_, body) in arms {
                        $name(body, f);
                    }
                }
                Expr::Let { value, body, .. } => {
                    $name(value, f);
                    $name(body, f);
                }
                Expr::Try(x, _, _)
                | Expr::Some(x, _)
                | Expr::Ok(x, _)
                | Expr::Err(x, _)
                | Expr::Unary { expr: x, .. }
                | Expr::Field { base: x, .. }
                | Expr::Coerce { value: x, .. }
                | Expr::IsPat { expr: x, .. }
                | Expr::Quantifier { pred: x, .. } => $name(x, f),
                Expr::Tuple(a, b, _)
                | Expr::Binary { lhs: a, rhs: b, .. }
                | Expr::ListCons { head: a, tail: b, .. } => {
                    $name(a, f);
                    $name(b, f);
                }
                Expr::List(es, _)
                | Expr::Call { args: es, .. }
                | Expr::QualCall { args: Some(es), .. } => {
                    for x in es {
                        $name(x, f);
                    }
                }
                Expr::MethodCall { base, args, .. } => {
                    $name(base, f);
                    for x in args {
                        $name(x, f);
                    }
                }
                Expr::StructLit { base, fields, .. } => {
                    if let Some(b) = base {
                        $name(b, f);
                    }
                    for (_, x) in fields {
                        $name(x, f);
                    }
                }
                Expr::CtorStruct { fields, .. } => {
                    for (_, x) in fields {
                        $name(x, f);
                    }
                }
                Expr::ListFold {
                    list, init, body, ..
                } => {
                    $name(list, f);
                    $name(init, f);
                    $name(body, f);
                }
                Expr::Assert { cond, rest, .. } => {
                    $name(cond, f);
                    if let Some(r) = rest {
                        $name(r, f);
                    }
                }
                _ => {}
            }
        }
    };
}

define_cov_site_walk!(walk_cov_sites);
define_cov_site_walk!(walk_cov_sites_mut, mut);

/// Whether `f` contributes coverage sites.
fn fn_has_cov_sites(f: &crate::lang::core_ir::FnDecl) -> bool {
    f.origin != FnOrigin::Synthesized
}

fn site_digest_step(h: &mut blake3::Hasher, fn_name: &str, ordinal: u32, e: &Expr) {
    h.update(&(fn_name.len() as u64).to_le_bytes());
    h.update(fn_name.as_bytes());
    h.update(&ordinal.to_le_bytes());
    match e {
        Expr::If { .. } => {
            h.update(&[0]);
        }
        Expr::Match { arms, .. } => {
            h.update(&[1]);
            h.update(&(arms.len() as u64).to_le_bytes());
        }
        _ => {}
    }
}

/// Numbers every coverage site of `fns` densely in coverage pre-order and returns the layout digest.
///
/// Sites outside World-1 functions are reset to [`CovSite::UNASSIGNED`] first,
/// so an expression moved by an edit never keeps a stale site.
pub(crate) fn assign_cov_sites(fns: &mut [crate::lang::core_ir::FnDecl]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(b"kayo-cov-sites-v1");
    let mut next = 0u32;
    for f in fns.iter_mut() {
        clear_cov_sites(&mut f.body);
        if !fn_has_cov_sites(f) {
            continue;
        }
        let mut ordinal = 0u32;
        let name = f.name.as_str();
        walk_cov_sites_mut(&mut f.body, &mut |e| {
            site_digest_step(&mut h, name, ordinal, e);
            if let Expr::If { site, .. } | Expr::Match { site, .. } = e {
                *site = CovSite(next);
            }
            next = next.saturating_add(1);
            ordinal = ordinal.saturating_add(1);
        });
    }
    *h.finalize().as_bytes()
}

fn clear_cov_sites(e: &mut Expr) {
    if let Expr::If { site, .. } | Expr::Match { site, .. } = e {
        *site = CovSite::UNASSIGNED;
    }
    crate::lang::core_ir::for_each_child_mut(e, &mut clear_cov_sites);
}

/// Kind of a [`LocalSite`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LocalSiteKind {
    /// `if` without a [`CovSite`]; outcomes are then, else.
    If,
    /// `match` without a [`CovSite`]; outcomes are its arms.
    Match,
    /// Guarded primitive; outcomes are ok, trap.
    Prim(PrimOp),
}

/// Branch site that an owner numbers itself instead of through a [`CovSite`].
///
/// Outcome `k` has the ID `CoverageSchema::local_branches[first + k]`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LocalSite {
    /// Kind.
    pub kind: LocalSiteKind,
    /// Index of the first outcome in [`CoverageSchema::local_branches`].
    pub first: u32,
}

impl LocalSite {
    /// Branch index of outcome `k`.
    #[must_use]
    pub const fn outcome(self, k: u32) -> usize {
        self.first as usize + k as usize
    }
}

/// Local sites of one owner, keyed by [`expr_addr`].
pub type LocalSites = HashMap<usize, LocalSite>;

/// Identity of an expression node that stays borrowed.
#[must_use]
pub fn expr_addr(e: &Expr) -> usize {
    std::ptr::from_ref(e).addr()
}

/// Visits the local sites under `e` in evaluation order: a site after its operands and before its
/// branches.
fn walk_local_sites(e: &Expr, f: &mut dyn FnMut(&Expr, LocalSiteKind)) {
    match e {
        Expr::If {
            cond,
            then_br,
            else_br,
            site,
            ..
        } => {
            walk_local_sites(cond, f);
            if site.index().is_none() {
                f(e, LocalSiteKind::If);
            }
            walk_local_sites(then_br, f);
            walk_local_sites(else_br, f);
        }
        Expr::Match {
            scrutinee,
            arms,
            site,
            ..
        } => {
            walk_local_sites(scrutinee, f);
            if site.index().is_none() {
                f(e, LocalSiteKind::Match);
            }
            for (_, body) in arms {
                walk_local_sites(body, f);
            }
        }
        _ => {
            for_each_child(e, &mut |c| walk_local_sites(c, f));
            if let Some((op, _)) = PrimOp::of_expr(e) {
                f(e, LocalSiteKind::Prim(op));
            }
        }
    }
}

/// Expressions of a rule in the order that numbers their local sites.
fn rule_roots(r: &RuleDecl) -> Vec<&Expr> {
    let clauses = r.where_clauses.iter().map(|wc| match wc {
        WhereClause::Requires(e) | WhereClause::Let(_, e) | WhereClause::Emit(e) => e,
    });
    let after = r.diffs.iter().filter_map(|d| d.after.as_ref());
    let to = r.state_trans.iter().map(|st| &st.to);
    clauses.chain(after).chain(to).chain(&r.ret_expr).collect()
}

/// Appends the branch IDs of the local sites under `roots` to `out`.
fn push_local_branches(owner: BranchOwner<'_>, roots: &[&Expr], out: &mut Vec<String>) {
    let (mut sites, mut prims) = (0u32, 0u32);
    for root in roots {
        walk_local_sites(root, &mut |e, kind| {
            let counter = match kind {
                LocalSiteKind::Prim(_) => &mut prims,
                LocalSiteKind::If | LocalSiteKind::Match => &mut sites,
            };
            let index = *counter;
            *counter += 1;
            match kind {
                LocalSiteKind::If => out.extend([true, false].map(|then| {
                    ObligationId::If {
                        owner,
                        site: index,
                        then,
                    }
                    .to_string()
                })),
                LocalSiteKind::Match => out.extend((0..local_outcomes(e)).map(|arm| {
                    ObligationId::Arm {
                        owner,
                        site: index,
                        arm,
                    }
                    .to_string()
                })),
                LocalSiteKind::Prim(op) => out.extend([false, true].map(|trap| {
                    ObligationId::Prim {
                        owner,
                        index,
                        op,
                        trap,
                    }
                    .to_string()
                })),
            }
        });
    }
}

/// Number of outcomes of the local site `e`.
fn local_outcomes(e: &Expr) -> u32 {
    match e {
        Expr::Match { arms, .. } => u32::try_from(arms.len()).unwrap_or(u32::MAX),
        _ => 2,
    }
}

/// Static World-1 coverage schema built once per sealed [`CoreProgram`].
#[derive(Debug, Clone)]
pub struct CoverageSchema {
    /// Dense machine rules.
    pub rules: Vec<RuleSchemaEntry>,
    /// `(machine, rule)` -> dense `RuleId`.
    pub rule_index: BTreeMap<(String, String), u32>,
    /// Dense World-1 functions.
    pub fns: Vec<FnSchemaEntry>,
    /// `fn_name` -> dense `FnId`.
    pub fn_index: BTreeMap<String, u32>,
    /// Dense intra-function `match` arm and `if` branch obligations (skipping `?` and identity arms).
    pub branches: Vec<BranchSchemaEntry>,
    /// Branch IDs of every [`LocalSite`], grouped by owner.
    ///
    /// They are recorded but are not obligations.
    pub local_branches: Vec<String>,
    /// [`BranchOwner`] string -> its first index in `local_branches`.
    pub local_index: BTreeMap<String, u32>,
    /// Dense `effect` operations.
    pub effect_ops: Vec<EffectOpSchemaEntry>,
    /// `(effect, op)` -> dense `EffectOpId`.
    pub effect_op_index: BTreeMap<(String, String), u32>,
    /// `Pool<M>` obligations (`pool::M::size_0`, `size_1`, `size_ge2`, `mixed_fate`).
    pub pool_obligations: Vec<String>,
    /// Static grammar production parse/unparse obligations (`grammar_parse::...`, `grammar_unparse::...`).
    pub grammar_parse_obligations: Vec<String>,
    /// Static depth-2 rule windows `(r1, r2)` where `r1` can transition into `r2`'s pre-state.
    pub static_rule_windows: Vec<(u32, u32)>,
    /// Static depth-2 World-1 function call edges `(caller_fn, callee_fn)`.
    pub static_call_edges: Vec<(u32, u32)>,
    /// Static depth-2 effect invocation edges `(caller_rule, effect_op)`.
    pub static_effect_edges: Vec<(u32, u32)>,
    /// Static depth-2 grammar nesting paths `(parent_prod, child_prod)`.
    pub static_syntax_paths: Vec<(String, String)>,
    /// Static slot-aware Tribble grammar nesting `(parent_prod, rhs_slot, child_prod)`.
    pub static_syntax_slots: Vec<(String, usize, String)>,
    /// Static equivalence-classed negative grammar & lexer obligations (`lr_non_assoc::`, `lr_error::`, `lex_prefix::`).
    pub static_grammar_negatives: Vec<String>,
    /// Static lexer DFA boundary obligations (`tok_boundary::...`).
    pub static_lexer_boundaries: Vec<String>,
    /// Static World-1 boolean guards for non-vacuity (`non_vacuous::`) & scoped MC/DC (`mcdc::`).
    pub guards: Vec<GuardSchemaEntry>,
    /// `guard_key` -> dense `GuardId`.
    pub guard_index: BTreeMap<String, u32>,
    /// Static `bits!` decode/encode field pattern obligations.
    pub static_bits_pairs: Vec<String>,
    /// Branch obligations per dense [`CovSite`].
    pub sites: Vec<SiteEntry>,
    /// Coverage site layout digest of the source program (`CoreProgramData::cov_site_digest`).
    pub site_digest: [u8; 32],
    dense: std::sync::OnceLock<DenseLayout>,
    /// Declarations behind the instances of the program that records, see [`Self::for_closed`].
    instances: InstanceNames,
    /// Site of the source program behind every site of the program that records; `None` when both
    /// are the same program.
    closed_sites: Option<Vec<CovSite>>,
}

/// Families of [`RichCaseCoverage`], in dense counter order.
const FAMILY_RULE_MATCHED: u16 = 0;
const FAMILY_RULE_FIRED: u16 = 1;
const FAMILY_FN: u16 = 2;
const FAMILY_BRANCH: u16 = 3;
const FAMILY_EFFECT_OP: u16 = 4;
const FAMILY_POOL: u16 = 5;
const FAMILY_BITS: u16 = 6;
const FAMILY_GRAMMAR_PARSE: u16 = 7;
const FAMILY_GRAMMAR_LABEL: u16 = 8;
const FAMILY_GRAMMAR_UNPARSE: u16 = 9;
const FAMILY_RULE_WINDOW: u16 = 10;
const FAMILY_CALL_EDGE: u16 = 11;
const FAMILY_EFFECT_EDGE: u16 = 12;
const FAMILY_SYNTAX_PATH: u16 = 13;
const FAMILY_SYNTAX_SLOT: u16 = 14;
const FAMILY_GRAMMAR_NEGATIVE: u16 = 15;
const FAMILY_LEXER_BOUNDARY: u16 = 16;
const FAMILY_COUNT: usize = 17;

/// Positional counter layout of a [`CoverageSchema`] universe.
#[derive(Debug, Clone)]
struct DenseLayout {
    slots: Vec<(u16, String)>,
    index: Vec<BTreeMap<String, u32>>,
    digest: [u8; 32],
}

impl DenseLayout {
    fn new(schema: &CoverageSchema) -> Self {
        let mut slots: Vec<(u16, String)> = Vec::new();
        for r in &schema.rules {
            slots.push((FAMILY_RULE_MATCHED, r.key.clone()));
        }
        for r in &schema.rules {
            slots.push((FAMILY_RULE_FIRED, r.key.clone()));
        }
        slots.extend(schema.fns.iter().map(|f| (FAMILY_FN, f.name.clone())));
        slots.extend(
            schema
                .branches
                .iter()
                .map(|b| (FAMILY_BRANCH, b.obligation_id.clone())),
        );
        slots.extend(
            schema
                .local_branches
                .iter()
                .map(|id| (FAMILY_BRANCH, id.clone())),
        );
        slots.extend(
            schema
                .effect_ops
                .iter()
                .map(|e| (FAMILY_EFFECT_OP, e.obligation_id.clone())),
        );
        slots.extend(schema.pool_obligations.iter().map(|p| (FAMILY_POOL, p.clone())));
        slots.extend(schema.static_bits_pairs.iter().map(|b| (FAMILY_BITS, b.clone())));
        let prods: Vec<&str> = schema
            .grammar_parse_obligations
            .iter()
            .filter_map(|o| o.strip_prefix("grammar_parse::"))
            .collect();
        slots.extend(prods.iter().map(|p| (FAMILY_GRAMMAR_PARSE, (*p).to_owned())));
        slots.extend(prods.iter().map(|p| (FAMILY_GRAMMAR_UNPARSE, (*p).to_owned())));
        slots.extend(
            schema
                .static_rule_windows
                .iter()
                .map(|&(a, b)| (FAMILY_RULE_WINDOW, schema.rule_window_id(a, b))),
        );
        slots.extend(
            schema
                .static_call_edges
                .iter()
                .map(|&(a, b)| (FAMILY_CALL_EDGE, schema.call_edge_id(a, b))),
        );
        slots.extend(
            schema
                .static_effect_edges
                .iter()
                .map(|&(a, b)| (FAMILY_EFFECT_EDGE, schema.effect_edge_id(a, b))),
        );
        slots.extend(
            schema
                .static_syntax_paths
                .iter()
                .map(|(p, c)| (FAMILY_SYNTAX_PATH, CoverageSchema::syntax_path_id(p, c))),
        );
        slots.extend(schema.static_syntax_slots.iter().map(|(p, s, c)| {
            (
                FAMILY_SYNTAX_SLOT,
                CoverageSchema::syntax_slot_id(p, *s, c),
            )
        }));
        slots.extend(
            schema
                .static_grammar_negatives
                .iter()
                .map(|n| (FAMILY_GRAMMAR_NEGATIVE, n.clone())),
        );
        slots.extend(
            schema
                .static_lexer_boundaries
                .iter()
                .map(|b| (FAMILY_LEXER_BOUNDARY, b.clone())),
        );
        let mut index = vec![BTreeMap::new(); FAMILY_COUNT];
        let mut h = blake3::Hasher::new();
        h.update(b"kayo-dense-case-coverage-v3");
        for g in &schema.guards {
            h.update(b"guard:");
            h.update(&(g.key.len() as u64).to_le_bytes());
            h.update(g.key.as_bytes());
            h.update(&(g.atoms.len() as u64).to_le_bytes());
        }
        for (i, (fam, key)) in slots.iter().enumerate() {
            h.update(&fam.to_le_bytes());
            h.update(&(key.len() as u64).to_le_bytes());
            h.update(key.as_bytes());
            index[usize::from(*fam)]
                .entry(key.clone())
                .or_insert_with(|| u32::try_from(i).unwrap_or(u32::MAX));
        }
        Self {
            slots,
            index,
            digest: *h.finalize().as_bytes(),
        }
    }
}

/// Persisted per-case coverage: positional counters over a [`CoverageSchema`] universe.
///
/// `counters` follow the schema layout
/// `[rule_matched | rule_fired | fn | branch | local branch | effect_op | pool | bits | grammar_parse |
/// grammar_unparse | static rule windows | static call edges | static effect edges |
/// static syntax paths | static syntax slots | static grammar negatives | static lexer boundaries]`.
/// `extra` holds `(family, key, count)` entries outside that universe
/// (grammar labels, dynamic edges, explicit zero counts).
/// `guard_mcdc` holds `(guard_key, packed_vectors)` for scoped Guard MC/DC & non-vacuity.
/// A payload decodes only against a schema with the same `schema_digest`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DenseCaseCoverage {
    /// Digest of the counter layout this payload was written against.
    pub schema_digest: [u8; 32],
    /// Positional counters (`0` = not hit).
    pub counters: Vec<u32>,
    /// Entries without a static counter slot.
    pub extra: Vec<(u16, String, u32)>,
    /// Observed packed MC/DC & non-vacuity guard evaluation vectors (`guard_key`, sorted `u64`s).
    #[serde(default)]
    pub guard_mcdc: Vec<(String, Vec<u64>)>,
}

impl DenseCaseCoverage {
    /// Encodes this payload with postcard.
    ///
    /// # Errors
    /// Returns the postcard error if serialization fails.
    pub fn to_postcard(&self) -> Result<Vec<u8>, postcard::Error> {
        postcard::to_stdvec(self)
    }

    /// Decodes a postcard payload.
    ///
    /// # Errors
    /// Returns the postcard error if `bytes` is not a valid payload.
    pub fn from_postcard(bytes: &[u8]) -> Result<Self, postcard::Error> {
        postcard::from_bytes(bytes)
    }
}

impl CoverageSchema {
    /// Builds the deterministic World-1 coverage schema from a sealed [`CoreProgram`].
    ///
    /// Strictly excludes World-2 `queries`, `tests`, `laws`, and `CoreGrammar.format` (Invariant I-2).
    #[must_use]
    #[expect(
        clippy::too_many_lines,
        clippy::large_stack_frames,
        reason = "extracts all World-1 coverage families in one deterministic pass"
    )]
    pub fn from_program(program: &CoreProgram) -> Self {
        let mut rules = Vec::new();
        let mut rule_index = BTreeMap::new();
        for m in &program.machines {
            if m.name.contains("__") {
                continue;
            }
            for r in &m.rules {
                if !rule_has_obligation(r) {
                    continue;
                }
                let id = u32::try_from(rules.len()).unwrap_or(u32::MAX);
                let from_state = r.state_trans.as_ref().map(|st| state_pat_name(&st.from));
                let to_states = r
                    .state_trans
                    .as_ref()
                    .map(|st| collect_state_expr_targets(&st.to))
                    .or_else(|| from_state.as_ref().map(|s| vec![s.clone()]));
                let key = format!("{}::{}", m.name, r.name);
                let obligation_id = ObligationId::Rule {
                    machine: &m.name,
                    rule: &r.name,
                }
                .to_string();
                rule_index.insert((m.name.clone(), r.name.clone()), id);
                rules.push(RuleSchemaEntry {
                    id,
                    machine: m.name.clone(),
                    rule: r.name.clone(),
                    key,
                    obligation_id,
                    is_callable: r.has_input_parens || r.input.is_some(),
                    from_state,
                    to_states,
                });
            }
        }

        let mut fns = Vec::new();
        let mut fn_index = BTreeMap::new();
        let mut branches = Vec::new();
        let mut sites = Vec::new();
        let mut site_hasher = blake3::Hasher::new();
        site_hasher.update(b"kayo-cov-sites-v1");
        let mut bits_pairs_set = BTreeSet::new();

        for f in &program.fns {
            if !fn_has_cov_sites(f) {
                continue;
            }
            let id = u32::try_from(fns.len()).unwrap_or(u32::MAX);
            let is_mapping_decode = matches!(
                f.origin,
                FnOrigin::Mapping {
                    dir: MappingDir::Decode,
                    ..
                }
            );
            let is_mapping_encode = matches!(
                f.origin,
                FnOrigin::Mapping {
                    dir: MappingDir::Encode,
                    ..
                }
            );
            fn_index.insert(f.name.clone(), id);
            fns.push(FnSchemaEntry {
                id,
                name: f.name.clone(),
                obligation_id: ObligationId::Fn { name: &f.name }.to_string(),
                is_mapping_decode,
                is_mapping_encode,
            });
            let mut ordinal = 0u32;
            let name = f.name.as_str();
            walk_cov_sites(&f.body, &mut |e| {
                site_digest_step(&mut site_hasher, name, ordinal, e);
                sites.push(site_entry(name, e, ordinal, &mut branches, &mut bits_pairs_set));
                ordinal = ordinal.saturating_add(1);
            });
        }
        let site_digest = *site_hasher.finalize().as_bytes();

        let mut local_branches = Vec::new();
        let mut local_index = BTreeMap::new();
        let mut add_owner = |owner: BranchOwner<'_>, roots: &[&Expr]| {
            let first = u32::try_from(local_branches.len()).unwrap_or(u32::MAX);
            local_index.insert(owner.to_string(), first);
            push_local_branches(owner, roots, &mut local_branches);
        };
        for f in program.fns.iter().filter(|f| fn_has_cov_sites(f)) {
            add_owner(BranchOwner::Fn { name: &f.name }, &[&f.body]);
        }
        for m in program.machines.iter().filter(|m| !m.name.contains("__")) {
            for r in m.rules.iter().filter(|r| rule_has_obligation(r)) {
                let owner = BranchOwner::Rule {
                    machine: &m.name,
                    rule: &r.name,
                };
                add_owner(owner, &rule_roots(r));
            }
        }

        let mut effect_ops = Vec::new();
        let mut effect_op_index = BTreeMap::new();
        for h in &program.hooks {
            for op in &h.fns {
                let id = u32::try_from(effect_ops.len()).unwrap_or(u32::MAX);
                effect_op_index.insert((h.name.clone(), op.name.clone()), id);
                effect_ops.push(EffectOpSchemaEntry {
                    id,
                    effect: h.name.clone(),
                    op: op.name.clone(),
                    obligation_id: ObligationId::Effect {
                        effect: &h.name,
                        op: &op.name,
                    }
                    .to_string(),
                });
            }
        }

        // Pool obligations for every machine referenced in `Pool<M>` in World-1 declarations.
        let mut pool_machines = BTreeSet::new();
        collect_pool_machines_in_program(program, &mut pool_machines);
        let mut pool_obligations = Vec::new();
        for m in pool_machines {
            for kind in ["size_0", "size_1", "size_ge2", "mixed_fate"] {
                pool_obligations.push(ObligationId::Pool { machine: &m, kind }.to_string());
            }
        }

        // Static grammar production obligations, depth-2 syntax paths, slot-aware Tribble paths,
        // equivalence-classed grammar/lexer negatives, and DFA lexer boundary obligations.
        let mut grammar_parse_obligations = Vec::new();
        let mut syntax_paths_set = BTreeSet::new();
        let mut syntax_slots_set = BTreeSet::new();
        let mut grammar_negatives_set = BTreeSet::new();
        let mut lexer_boundaries_set = BTreeSet::new();
        for g in &program.grammars {
            let mut nt_prods: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
            let mut nt_passthroughs: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
            for nt in &g.nonterms {
                for r in &nt.rules {
                    match &r.rhs {
                        GrammarRhs::Ctor { .. } | GrammarRhs::UnitCtor { .. } => {
                            let prod = grammar_rule_key(&g.name, &nt.name, r);
                            nt_prods
                                .entry(nt.name.clone())
                                .or_default()
                                .insert(prod.clone());
                            grammar_parse_obligations.push(format!("grammar_parse::{prod}"));
                        }
                        GrammarRhs::BracketVar(v) => {
                            for item in &r.items {
                                let bound = matches!(
                                    item,
                                    GrammarItem::NonTerm(var) | GrammarItem::TypedNonTerm { var, .. }
                                        if var == v
                                );
                                if bound
                                    && let Some(child_nt) = grammar_item_nonterm(item, &nt.name)
                                    && child_nt != nt.name
                                {
                                    nt_passthroughs
                                        .entry(nt.name.clone())
                                        .or_default()
                                        .insert(child_nt.to_owned());
                                }
                            }
                        }
                    }
                }
            }
            // Transitively close `nt_prods` through pass-through / bracket rules (e.g.
            // `KTopItem -> KPubDecl`, `KPat -> KPatAtom`) so both `static_syntax_paths` and
            // `static_syntax_slots` include every AST constructor reachable at each slot.
            loop {
                let mut changed = false;
                let snapshot = nt_prods.clone();
                for (parent_nt, sub_nts) in &nt_passthroughs {
                    for sub_nt in sub_nts {
                        if let Some(sub_prods) = snapshot.get(sub_nt) {
                            let entry = nt_prods.entry(parent_nt.clone()).or_default();
                            for sp in sub_prods {
                                if entry.insert(sp.clone()) {
                                    changed = true;
                                }
                            }
                        }
                    }
                }
                if !changed {
                    break;
                }
            }
            let nt_names: BTreeSet<&str> = g.nonterms.iter().map(|n| n.name.as_str()).collect();
            let prec_prods: BTreeSet<String> = g
                .nonterms
                .iter()
                .flat_map(|nt| {
                    nt.rules
                        .iter()
                        .filter(|r| !matches!(r.rhs, GrammarRhs::BracketVar(_)) && r.level > 0)
                        .map(move |r| grammar_rule_key(&g.name, &nt.name, r))
                })
                .collect();
            for nt in &g.nonterms {
                for r in &nt.rules {
                    // Skip `BracketVar` (`::pass`) rules: they are transitively collapsed into
                    // parent `Ctor` slots via `nt_passthroughs` and never record direct hits.
                    if matches!(r.rhs, GrammarRhs::BracketVar(_)) {
                        continue;
                    }
                    let parent_prod = grammar_rule_key(&g.name, &nt.name, r);
                    let mut nt_slot = 0usize;
                    let mut slot_children: Vec<(usize, &BTreeSet<String>)> = Vec::new();
                    for item in &r.items {
                        let lowers_to_nt = match item {
                            GrammarItem::NonTerm(_) => true,
                            GrammarItem::TypedNonTerm {
                                nonterm, repeat, ..
                            } => {
                                nt_names.contains(nonterm.as_str())
                                    || *repeat != crate::lang::core_ir::GrammarRepeat::One
                            }
                            _ => false,
                        };
                        if !lowers_to_nt {
                            continue;
                        }
                        if let Some(child_nt) = grammar_item_nonterm(item, &nt.name)
                            && let Some(children) = nt_prods.get(child_nt)
                        {
                            for child_prod in children {
                                syntax_paths_set
                                    .insert((parent_prod.clone(), child_prod.clone()));
                            }
                            slot_children.push((nt_slot, children));
                        }
                        nt_slot += 1;
                    }
                    // Emit `syntax_slot` ONLY for genuinely disambiguating multi-slot pairs where
                    // ≥ 2 distinct slots of `parent_prod` can produce `child_prod` (single-slot
                    // and disjoint-slot pairs are already uniquely identified by `syntax_path`).
                    // For precedence-bearing parents (`r.level > 0`), focus on precedence-
                    // interaction children (`prec_prods`) to prevent quadratic atomic-leaf blowup.
                    if slot_children.len() >= 2 {
                        let mut child_slot_counts: BTreeMap<&str, usize> = BTreeMap::new();
                        for (_, children) in &slot_children {
                            for child_prod in *children {
                                *child_slot_counts.entry(child_prod.as_str()).or_default() += 1;
                            }
                        }
                        for (slot_idx, children) in slot_children {
                            for child_prod in children {
                                let ambiguous = child_slot_counts
                                    .get(child_prod.as_str())
                                    .copied()
                                    .unwrap_or(0)
                                    >= 2;
                                let prec_ok = r.level == 0 || prec_prods.contains(child_prod);
                                if ambiguous && prec_ok {
                                    syntax_slots_set.insert((
                                        parent_prod.clone(),
                                        slot_idx,
                                        child_prod.clone(),
                                    ));
                                }
                            }
                        }
                    }
                }
            }
            if !g.is_data_dependent() && g.scanner_machine().is_none() {
                let rt = g.runtime_cache.runtime(g);
                for key in rt.non_assoc_conflict_keys() {
                    grammar_negatives_set.insert(format!("lr_non_assoc::{}::{key}", g.name));
                }
                for nt_name in rt.reachable_lr_error_nt_classes() {
                    grammar_negatives_set.insert(format!("lr_error::{}::{nt_name}", g.name));
                }
                for tok_name in rt.non_accepting_prefix_tokens() {
                    grammar_negatives_set.insert(format!("lex_prefix::{}::{tok_name}", g.name));
                }
                for bkey in rt.lexer_boundary_keys(&g.name) {
                    lexer_boundaries_set.insert(bkey);
                }
            }
        }
        grammar_parse_obligations.sort();
        grammar_parse_obligations.dedup();

        // Static World-1 boolean guards for non-vacuity (`non_vacuous::`) & scoped MC/DC (`mcdc::`).
        let mut guards = Vec::new();
        let mut guard_index = BTreeMap::new();
        let mut push_guard = |key: String, expr: &Expr| {
            let atoms = extract_guard_atoms(expr);
            if atoms.is_empty() {
                return;
            }
            let id = u32::try_from(guards.len()).unwrap_or(u32::MAX);
            let non_vacuous_id = guard_non_vacuous_id(&key);
            let mcdc_ids = if atoms.len() >= 2 && atoms.len() <= MAX_MCDC_ATOMS {
                (0..atoms.len())
                    .map(|i| guard_mcdc_id(&key, i))
                    .collect()
            } else {
                Vec::new()
            };
            guard_index.insert(key.clone(), id);
            guards.push(GuardSchemaEntry {
                id,
                key,
                atoms,
                non_vacuous_id,
                mcdc_ids,
            });
        };
        for f in &program.fns {
            if !fn_has_cov_sites(f) {
                continue;
            }
            if let Some(req) = &f.requires {
                push_guard(BranchOwner::Fn { name: &f.name }.to_string(), req);
            }
        }
        for m in &program.machines {
            if m.name.contains("__") {
                continue;
            }
            for r in &m.rules {
                // Skip internal `__` rules and synthesized else-twins (their parent rule already
                // carries the primary user-authored guard expression).
                if r.name.contains("__") || r.else_of.is_some() {
                    continue;
                }
                for (wi, wc) in r.where_clauses.iter().enumerate() {
                    if let WhereClause::Requires(cond) = wc {
                        let owner = BranchOwner::Rule {
                            machine: &m.name,
                            rule: &r.name,
                        };
                        push_guard(format!("{owner}#{wi}"), cond);
                    }
                }
            }
        }

        // Depth-2 static rule windows (state-transition compatible pairs within each machine).
        let mut static_rule_windows = Vec::new();
        for r1 in &rules {
            for r2 in &rules {
                if r1.machine != r2.machine {
                    continue;
                }
                if rule_pair_state_compatible(r1, r2) {
                    static_rule_windows.push((r1.id, r2.id));
                }
            }
        }

        // Depth-2 static World-1 call edges `(caller_fn, callee_fn)`.
        let mut call_edges_set = BTreeSet::new();
        for f in &program.fns {
            if let Some(&caller_id) = fn_index.get(&f.name) {
                let mut callees = BTreeSet::new();
                collect_expr_callees(&f.body, &mut callees);
                for callee_name in callees {
                    if let Some(&callee_id) = fn_index.get(&callee_name) {
                        call_edges_set.insert((caller_id, callee_id));
                    }
                }
            }
        }

        // Precompute exact transitive `(effect, op)` hook sets per World-1 function.
        let mut fn_hook_ops: BTreeMap<String, BTreeSet<(String, String)>> = BTreeMap::new();
        let mut fn_direct_callees: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for f in &program.fns {
            let mut ops = BTreeSet::new();
            let mut cs = BTreeSet::new();
            collect_expr_hooks(&f.body, &mut ops);
            collect_expr_callees(&f.body, &mut cs);
            fn_hook_ops.insert(f.name.clone(), ops);
            fn_direct_callees.insert(f.name.clone(), cs);
        }
        loop {
            let mut changed = false;
            for (fname, cs) in &fn_direct_callees {
                let mut added = Vec::new();
                for callee in cs {
                    if let Some(cops) = fn_hook_ops.get(callee) {
                        for op in cops {
                            if !fn_hook_ops.get(fname).is_some_and(|s| s.contains(op)) {
                                added.push(op.clone());
                            }
                        }
                    }
                }
                if !added.is_empty() {
                    changed = true;
                    fn_hook_ops.entry(fname.clone()).or_default().extend(added);
                }
            }
            if !changed {
                break;
            }
        }

        // Depth-2 static effect edges `(caller_rule, effect_op)`.
        let mut effect_edges_set = BTreeSet::new();
        for m in &program.machines {
            for r in &m.rules {
                if let Some(&rid) = rule_index.get(&(m.name.clone(), r.name.clone())) {
                    let mut direct_ops = BTreeSet::new();
                    let mut called_fns = BTreeSet::new();
                    for wc in &r.where_clauses {
                        match wc {
                            WhereClause::Requires(e) | WhereClause::Let(_, e) | WhereClause::Emit(e) => {
                                collect_expr_hooks(e, &mut direct_ops);
                                collect_expr_callees(e, &mut called_fns);
                            }
                        }
                    }
                    for d in &r.diffs {
                        if let Some(e) = &d.after {
                            collect_expr_hooks(e, &mut direct_ops);
                            collect_expr_callees(e, &mut called_fns);
                        }
                    }
                    if let Some(st) = &r.state_trans {
                        collect_expr_hooks(&st.to, &mut direct_ops);
                        collect_expr_callees(&st.to, &mut called_fns);
                    }
                    for fn_name in called_fns {
                        if let Some(ops) = fn_hook_ops.get(&fn_name) {
                            direct_ops.extend(ops.iter().cloned());
                        }
                    }
                    for (eff, op) in direct_ops {
                        if let Some(&eop_id) = effect_op_index.get(&(eff, op)) {
                            effect_edges_set.insert((rid, eop_id));
                        }
                    }
                }
            }
        }

        Self {
            rules,
            rule_index,
            fns,
            fn_index,
            branches,
            local_branches,
            local_index,
            effect_ops,
            effect_op_index,
            pool_obligations,
            grammar_parse_obligations,
            static_rule_windows,
            static_call_edges: call_edges_set.into_iter().collect(),
            static_effect_edges: effect_edges_set.into_iter().collect(),
            static_syntax_paths: syntax_paths_set.into_iter().collect(),
            static_syntax_slots: syntax_slots_set.into_iter().collect(),
            static_grammar_negatives: grammar_negatives_set.into_iter().collect(),
            static_lexer_boundaries: lexer_boundaries_set.into_iter().collect(),
            guards,
            guard_index,
            static_bits_pairs: bits_pairs_set.into_iter().collect(),
            sites,
            site_digest,
            dense: std::sync::OnceLock::new(),
            instances: InstanceNames::default(),
            closed_sites: None,
        }
    }

    /// This schema of `source`, recording the evaluation of its closed form `closed`.
    ///
    /// The universe is unchanged: a hit in an instance counts for the function or machine that it
    /// instantiates.
    #[must_use]
    pub fn for_closed(&self, source: &CoreProgram, closed: &CoreProgram) -> Self {
        let mut out = self.clone();
        if std::ptr::eq(source, closed) {
            return out;
        }
        out.instances = InstanceNames::new(source, closed);
        let count = |f: &FnDecl| {
            let mut n = 0u32;
            walk_cov_sites(&f.body, &mut |_| n = n.saturating_add(1));
            n
        };
        let mut next = 0u32;
        let mut first = BTreeMap::new();
        for f in source.fns.iter().filter(|f| fn_has_cov_sites(f)) {
            let n = count(f);
            first.insert(f.name.as_str(), (next, n));
            next = next.saturating_add(n);
        }
        let mut sites = Vec::new();
        for f in closed.fns.iter().filter(|f| fn_has_cov_sites(f)) {
            let n = count(f);
            let source = first.get(out.instances.source(&f.name)).filter(|(_, m)| *m == n);
            debug_assert!(source.is_some(), "`{}` has the sites of its source", f.name);
            sites.extend((0..n).map(|k| source.map_or(CovSite::UNASSIGNED, |(at, _)| CovSite(at + k))));
        }
        out.closed_sites = Some(sites);
        out
    }

    /// The site of the source program behind `site`.
    fn source_site(&self, site: CovSite) -> Option<usize> {
        let at = site.index()?;
        match &self.closed_sites {
            Some(sites) => sites.get(at)?.index(),
            None => Some(at),
        }
    }

    /// Declarations behind the instances of the program that records.
    #[must_use]
    pub const fn instances(&self) -> &InstanceNames {
        &self.instances
    }

    /// Dense `FnId` of the function `name` of the program that records.
    #[must_use]
    pub fn fn_id(&self, name: &str) -> Option<u32> {
        self.fn_index.get(self.instances.source(name)).copied()
    }

    /// Dense `RuleId` of a rule of the program that records.
    #[must_use]
    pub fn rule_id(&self, machine: &str, rule: &str) -> Option<u32> {
        let machine = self.instances.source(machine);
        self.rule_index
            .get(&(machine.to_owned(), rule.to_owned()))
            .copied()
    }

    fn dense_layout(&self) -> &DenseLayout {
        self.dense.get_or_init(|| DenseLayout::new(self))
    }

    /// Digest of this schema's dense counter layout ([`DenseCaseCoverage::schema_digest`]).
    #[must_use]
    pub fn dense_digest(&self) -> [u8; 32] {
        self.dense_layout().digest
    }

    /// Whether this schema's site layout belongs to `program`.
    ///
    /// A schema must only record coverage for a program it matches;
    /// otherwise dense site IDs would name another program's branches.
    #[must_use]
    pub fn matches_program(&self, program: &CoreProgram) -> bool {
        self.site_digest == program.cov_site_digest
    }

    fn local_sites(&self, owner: BranchOwner<'_>, roots: &[&Expr]) -> LocalSites {
        let mut out = LocalSites::new();
        let Some(&first) = self.local_index.get(&*self.instances.source_key(&owner.to_string()))
        else {
            return out;
        };
        let mut next = first;
        for root in roots {
            walk_local_sites(root, &mut |e, kind| {
                out.insert(expr_addr(e), LocalSite { kind, first: next });
                next = next.saturating_add(local_outcomes(e));
            });
        }
        out
    }

    /// Local sites of `f`; empty when `f` owns no branches.
    #[must_use]
    pub fn fn_local_sites(&self, f: &FnDecl) -> LocalSites {
        self.local_sites(BranchOwner::Fn { name: &f.name }, &[&f.body])
    }

    /// Local sites of rule `r` of `machine`; empty when `r` owns no branches.
    #[must_use]
    pub fn rule_local_sites(&self, machine: &str, r: &RuleDecl) -> LocalSites {
        let owner = BranchOwner::Rule {
            machine,
            rule: &r.name,
        };
        self.local_sites(owner, &rule_roots(r))
    }

    /// Returns the then/else branch IDs of an `if` site.
    #[must_use]
    pub fn if_site(&self, site: CovSite) -> Option<(u32, u32)> {
        match self.sites.get(self.source_site(site)?)? {
            SiteEntry::If { then_id, else_id } => Some((*then_id, *else_id)),
            SiteEntry::Match { .. } => None,
        }
    }

    /// Returns the optional branch and bits obligations for arm `index` of a `match` site.
    #[must_use]
    pub fn match_site(&self, site: CovSite, index: usize) -> (Option<u32>, Option<&str>) {
        let Some(SiteEntry::Match { arms, bits }) = self.source_site(site).and_then(|i| self.sites.get(i))
        else {
            return (None, None);
        };
        let branch = arms.get(index).copied().flatten();
        let bits = bits
            .as_ref()
            .and_then(|b| b.get(index))
            .and_then(Option::as_deref);
        (branch, bits)
    }

    /// Formats a depth-2 rule window obligation ID (`rule_win::M::r1->r2`).
    #[must_use]
    pub fn rule_window_id(&self, r1: u32, r2: u32) -> String {
        let a = &self.rules[r1 as usize];
        let b = &self.rules[r2 as usize];
        ObligationId::RuleWindow {
            machine: &a.machine,
            from: &a.rule,
            to: &b.rule,
        }
        .to_string()
    }

    /// Formats a depth-2 call edge obligation ID (`call_edge::caller->callee`).
    #[must_use]
    pub fn call_edge_id(&self, src_fn: u32, dst_fn: u32) -> String {
        ObligationId::CallEdge {
            caller: &self.fns[src_fn as usize].name,
            callee: &self.fns[dst_fn as usize].name,
        }
        .to_string()
    }

    /// Formats a depth-2 effect edge obligation ID (`effect_edge::M::r->Eff::op`).
    #[must_use]
    pub fn effect_edge_id(&self, rule_id: u32, effect_op_id: u32) -> String {
        let r = &self.rules[rule_id as usize];
        let e = &self.effect_ops[effect_op_id as usize];
        ObligationId::EffectEdge {
            machine: &r.machine,
            rule: &r.rule,
            effect: &e.effect,
            op: &e.op,
        }
        .to_string()
    }

    /// Formats a depth-2 syntax path obligation ID (`syntax_path::parent->child`).
    #[must_use]
    pub fn syntax_path_id(parent: &str, child: &str) -> String {
        ObligationId::SyntaxPath { parent, child }.to_string()
    }

    /// Formats a slot-aware Tribble grammar nesting obligation ID (`syntax_slot::parent#slot->child`).
    #[must_use]
    pub fn syntax_slot_id(parent: &str, slot: usize, child: &str) -> String {
        ObligationId::SyntaxSlot {
            parent,
            slot,
            child,
        }
        .to_string()
    }

    /// Enumerates all active obligation IDs under `cfg` in deterministic order.
    ///
    /// Strictly obeys depth monotonicity (I-3): `obligations_for_config(d=1) ⊆ obligations_for_config(d=2)`.
    #[must_use]
    #[expect(
        clippy::too_many_lines,
        reason = "enumerates all World-1 depth-1 and depth-2 coverage families in one flat pass"
    )]
    pub fn obligations_for_config(&self, cfg: &CoverageConfig) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        for r in &self.rules {
            out.insert(r.obligation_id.clone());
        }
        for f in &self.fns {
            out.insert(f.obligation_id.clone());
        }
        if cfg.fn_branches != FnBranchMode::Off {
            for b in &self.branches {
                out.insert(b.obligation_id.clone());
            }
        }
        if cfg.non_vacuous != FnBranchMode::Off {
            for g in &self.guards {
                out.insert(g.non_vacuous_id.clone());
            }
        }
        if cfg.guard_mcdc != FnBranchMode::Off {
            for g in &self.guards {
                for mid in &g.mcdc_ids {
                    out.insert(mid.clone());
                }
            }
        }
        for e in &self.effect_ops {
            out.insert(e.obligation_id.clone());
        }
        for p in &self.pool_obligations {
            out.insert(p.clone());
        }
        for gp in &self.grammar_parse_obligations {
            out.insert(gp.clone());
        }
        if cfg.rule_windows.effective_depth(cfg.depth) >= 2 {
            let mut count = 0usize;
            for &(r1, r2) in &self.static_rule_windows {
                let m = &self.rules[r1 as usize].machine;
                if !cfg.rule_windows.includes_target(m) {
                    continue;
                }
                if cfg.rule_windows.max_obligations.is_some_and(|cap| count >= cap) {
                    break;
                }
                out.insert(self.rule_window_id(r1, r2));
                count += 1;
            }
        }
        if cfg.call_edges.effective_depth(cfg.depth) >= 2 {
            let mut count = 0usize;
            for &(c1, c2) in &self.static_call_edges {
                let caller = &self.fns[c1 as usize].name;
                if !cfg.call_edges.includes_target(caller) {
                    continue;
                }
                if cfg.call_edges.max_obligations.is_some_and(|cap| count >= cap) {
                    break;
                }
                out.insert(self.call_edge_id(c1, c2));
                count += 1;
            }
        }
        if cfg.effect_edges.effective_depth(cfg.depth) >= 2 {
            let mut count = 0usize;
            for &(rid, eid) in &self.static_effect_edges {
                let m = &self.rules[rid as usize].machine;
                if !cfg.effect_edges.includes_target(m) {
                    continue;
                }
                if cfg.effect_edges.max_obligations.is_some_and(|cap| count >= cap) {
                    break;
                }
                out.insert(self.effect_edge_id(rid, eid));
                count += 1;
            }
        }
        if cfg.syntax_paths.effective_depth(cfg.depth) >= 2 {
            let mut count = 0usize;
            for (parent, child) in &self.static_syntax_paths {
                let gname = parent.split("::").next().unwrap_or(parent.as_str());
                if !cfg.syntax_paths.includes_target(gname) {
                    continue;
                }
                if cfg.syntax_paths.max_obligations.is_some_and(|cap| count >= cap) {
                    break;
                }
                out.insert(Self::syntax_path_id(parent, child));
                count += 1;
            }
        }
        if cfg.grammar_slots.effective_depth(cfg.depth) >= 2 {
            let mut count = 0usize;
            for (parent, slot, child) in &self.static_syntax_slots {
                let gname = parent.split("::").next().unwrap_or(parent.as_str());
                if !cfg.grammar_slots.includes_target(gname) {
                    continue;
                }
                if cfg.grammar_slots.max_obligations.is_some_and(|cap| count >= cap) {
                    break;
                }
                out.insert(Self::syntax_slot_id(parent, *slot, child));
                count += 1;
            }
        }
        if cfg.grammar_negatives.effective_depth(cfg.depth) >= 2 {
            let mut count = 0usize;
            for neg in &self.static_grammar_negatives {
                let gname = neg
                    .split_once("::")
                    .and_then(|(_, rest)| rest.split("::").next())
                    .unwrap_or(neg.as_str());
                if !cfg.grammar_negatives.includes_target(gname) {
                    continue;
                }
                if cfg
                    .grammar_negatives
                    .max_obligations
                    .is_some_and(|cap| count >= cap)
                {
                    break;
                }
                out.insert(neg.clone());
                count += 1;
            }
        }
        if cfg.lexer_boundaries.effective_depth(cfg.depth) >= 2 {
            let mut count = 0usize;
            for bnd in &self.static_lexer_boundaries {
                let gname = bnd
                    .split_once("::")
                    .and_then(|(_, rest)| rest.split("::").next())
                    .unwrap_or(bnd.as_str());
                if !cfg.lexer_boundaries.includes_target(gname) {
                    continue;
                }
                if cfg
                    .lexer_boundaries
                    .max_obligations
                    .is_some_and(|cap| count >= cap)
                {
                    break;
                }
                out.insert(bnd.clone());
                count += 1;
            }
        }
        if cfg.bits_pairs.effective_depth(cfg.depth) >= 2 {
            let mut count = 0usize;
            for bp in &self.static_bits_pairs {
                let fn_name = bp
                    .strip_prefix("bits::")
                    .and_then(|rest| rest.split('#').next())
                    .unwrap_or(bp.as_str());
                if !cfg.bits_pairs.includes_target(fn_name) {
                    continue;
                }
                if cfg
                    .bits_pairs
                    .max_obligations
                    .is_some_and(|cap| count >= cap)
                {
                    break;
                }
                out.insert(bp.clone());
                count += 1;
            }
        }
        out
    }
}

#[derive(Debug, Clone)]
struct ActiveRuleFrame {
    rule_id: u32,
    pending_effect_edges: Vec<(u32, u32)>,
}

/// Opt-in runtime dense coverage collector attached to `core_eval::World`.
#[derive(Debug, Clone)]
pub struct RichCoverageCollector {
    pub(crate) schema: Arc<CoverageSchema>,
    pub(crate) rule_matched: Vec<u32>,
    pub(crate) rule_fired: Vec<u32>,
    pub(crate) fn_hits: Vec<u32>,
    pub(crate) branch_hits: Vec<u32>,
    local_hits: Vec<u32>,
    local_sites: LocalSites,
    /// Addresses of the functions and rules whose local sites are indexed.
    indexed: BTreeSet<usize>,
    pub(crate) effect_op_hits: Vec<u32>,
    pub(crate) pool_hits: BTreeSet<String>,
    pub(crate) bits_hits: BTreeSet<String>,
    pub(crate) grammar_parse_hits: BTreeMap<String, u32>,
    pub(crate) grammar_unparse_hits: BTreeMap<String, u32>,
    pub(crate) rule_windows_hit: BTreeSet<(u32, u32)>,
    pub(crate) call_edges_hit: BTreeSet<(u32, u32)>,
    pub(crate) effect_edges_hit: BTreeSet<(u32, u32)>,
    pub(crate) syntax_paths_hit: BTreeSet<(String, String)>,
    pub(crate) syntax_slots_hit: BTreeSet<(String, usize, String)>,
    pub(crate) grammar_negatives_hit: BTreeSet<String>,
    pub(crate) lexer_boundaries_hit: BTreeSet<String>,
    pub(crate) guard_mcdc: Vec<BTreeSet<u64>>,
    fn_stack: Vec<u32>,
    rule_stack: Vec<ActiveRuleFrame>,
}

impl RichCoverageCollector {
    /// Creates a new zeroed collector for an owned `schema`.
    #[must_use]
    pub fn new(schema: CoverageSchema) -> Self {
        Self::from_shared(Arc::new(schema))
    }

    /// Creates a new zeroed collector sharing a prebuilt `Arc<CoverageSchema>` (O(1) per vector!).
    #[must_use]
    pub fn from_shared(schema: Arc<CoverageSchema>) -> Self {
        let nr = schema.rules.len();
        let nf = schema.fns.len();
        let nb = schema.branches.len();
        let nl = schema.local_branches.len();
        let ne = schema.effect_ops.len();
        let ng = schema.guards.len();
        Self {
            schema,
            rule_matched: vec![0; nr],
            rule_fired: vec![0; nr],
            fn_hits: vec![0; nf],
            branch_hits: vec![0; nb],
            local_hits: vec![0; nl],
            local_sites: LocalSites::new(),
            indexed: BTreeSet::new(),
            effect_op_hits: vec![0; ne],
            pool_hits: BTreeSet::new(),
            bits_hits: BTreeSet::new(),
            grammar_parse_hits: BTreeMap::new(),
            grammar_unparse_hits: BTreeMap::new(),
            rule_windows_hit: BTreeSet::new(),
            call_edges_hit: BTreeSet::new(),
            effect_edges_hit: BTreeSet::new(),
            syntax_paths_hit: BTreeSet::new(),
            syntax_slots_hit: BTreeSet::new(),
            grammar_negatives_hit: BTreeSet::new(),
            lexer_boundaries_hit: BTreeSet::new(),
            guard_mcdc: vec![BTreeSet::new(); ng],
            fn_stack: Vec::with_capacity(16),
            rule_stack: Vec::with_capacity(8),
        }
    }

    /// Looks up the dense `GuardId` for a World-1 guard key (`fn::<name>` or `rule::<M>::<r>#<idx>`).
    #[must_use]
    pub fn guard_id(&self, key: &str) -> Option<u32> {
        self.schema
            .guard_index
            .get(&*self.schema.instances.source_key(key))
            .copied()
    }

    /// Records a packed guard evaluation vector (decision bit + 2-bit tri-state per atom + atom count).
    pub fn record_guard_vec(&mut self, gid: u32, packed: u64) {
        if let Some(slot) = self.guard_mcdc.get_mut(gid as usize) {
            slot.insert(packed);
        }
    }

    /// Looks up the dense `RuleId` for `(machine, rule)`.
    #[must_use]
    pub fn rule_id(&self, machine: &str, rule: &str) -> Option<u32> {
        self.schema.rule_id(machine, rule)
    }

    /// Records that `(machine, rule)` matched its state + tape patterns and starts a tentative
    /// frame (must be paired with either `commit_rule` or `abort_rule`).
    pub fn begin_rule_match(&mut self, machine: &str, rule: &str) -> Option<u32> {
        let rid = self.rule_id(machine, rule)?;
        self.rule_matched[rid as usize] = self.rule_matched[rid as usize].saturating_add(1);
        self.rule_stack.push(ActiveRuleFrame {
            rule_id: rid,
            pending_effect_edges: Vec::new(),
        });
        Some(rid)
    }

    /// Commits the active rule frame: increments `rule_fired` and flushes tentative effect edges.
    pub fn commit_rule(&mut self, expected_rid: Option<u32>) -> Option<u32> {
        let rid = expected_rid?;
        let frame = self.rule_stack.pop()?;
        debug_assert_eq!(frame.rule_id, rid);
        self.rule_fired[rid as usize] = self.rule_fired[rid as usize].saturating_add(1);
        for edge in frame.pending_effect_edges {
            self.effect_edges_hit.insert(edge);
        }
        Some(rid)
    }

    /// Aborts a rolled-back rule frame (I-6 rollback purity: drops pending effect edges and does
    /// NOT increment `rule_fired`).
    pub fn abort_rule(&mut self, expected_rid: Option<u32>) {
        if let Some(rid) = expected_rid
            && let Some(frame) = self.rule_stack.pop()
        {
            debug_assert_eq!(frame.rule_id, rid);
        }
    }

    /// Records a consecutive committed rule pair `(prev_rid, cur_rid)` within a single machine run.
    pub fn record_rule_window(&mut self, prev_rid: u32, cur_rid: u32) {
        self.rule_windows_hit.insert((prev_rid, cur_rid));
    }

    /// Enters a World-1 function call, recording `fn_hits` and `(caller, callee)` call edges.
    pub fn enter_fn(&mut self, name: &str) -> Option<u32> {
        let fid = self.schema.fn_id(name)?;
        self.fn_hits[fid as usize] = self.fn_hits[fid as usize].saturating_add(1);
        if let Some(&caller) = self.fn_stack.last() {
            self.call_edges_hit.insert((caller, fid));
        }
        self.fn_stack.push(fid);
        Some(fid)
    }

    /// Exits a World-1 function call.
    pub fn exit_fn(&mut self, fid: Option<u32>) {
        if let Some(expected) = fid
            && let Some(popped) = self.fn_stack.pop()
        {
            debug_assert_eq!(popped, expected);
        }
    }

    /// Makes the local sites of `f` recordable; `fid` is the result of [`Self::enter_fn`].
    ///
    /// `f` must stay borrowed while this collector records.
    pub fn index_fn(&mut self, fid: Option<u32>, f: &FnDecl) {
        if fid.is_some() && self.indexed.insert(std::ptr::from_ref(f).addr()) {
            self.local_sites.extend(self.schema.fn_local_sites(f));
        }
    }

    /// Makes the local sites of `rule` recordable; `rid` is the result of
    /// [`Self::begin_rule_match`].
    ///
    /// `rule` must stay borrowed while this collector records.
    pub fn index_rule(&mut self, rid: Option<u32>, machine: &str, rule: &RuleDecl) {
        if rid.is_some() && self.indexed.insert(std::ptr::from_ref(rule).addr()) {
            self.local_sites
                .extend(self.schema.rule_local_sites(machine, rule));
        }
    }

    fn record_local(&mut self, e: &Expr, outcome: u32) {
        if let Some(site) = self.local_sites.get(&expr_addr(e)) {
            let hits = &mut self.local_hits[site.outcome(outcome)];
            *hits = hits.saturating_add(1);
        }
    }

    /// The guarded primitive that `e` applies, when `e` is an indexed local site.
    #[must_use]
    pub fn prim_at(&self, e: &Expr) -> Option<PrimOp> {
        match self.local_sites.get(&expr_addr(e))?.kind {
            LocalSiteKind::Prim(op) => Some(op),
            LocalSiteKind::If | LocalSiteKind::Match => None,
        }
    }

    /// Records the outcome of the guarded primitive `e`.
    pub fn record_prim(&mut self, e: &Expr, trap: bool) {
        self.record_local(e, u32::from(trap));
    }

    /// Records the branch that the `if` expression `e` took.
    pub fn record_if_branch(&mut self, e: &Expr, took_then: bool) {
        if let Some((then_id, else_id)) = self.schema.if_site(e.cov_site()) {
            let bid = if took_then { then_id } else { else_id };
            self.branch_hits[bid as usize] = self.branch_hits[bid as usize].saturating_add(1);
        } else {
            self.record_local(e, u32::from(!took_then));
        }
    }

    /// Records the arm that the `match` expression `e` took and any associated multi-field
    /// `Pat::Bits` (`bits::...`) obligation.
    ///
    /// Forwarding arms at a [`CovSite`] have no branch ID and are skipped.
    pub fn record_match_arm(&mut self, e: &Expr, arm_idx: usize) {
        let (branch, bits) = self.schema.match_site(e.cov_site(), arm_idx);
        if let Some(bid) = branch {
            self.branch_hits[bid as usize] = self.branch_hits[bid as usize].saturating_add(1);
        }
        if let Some(bits_id) = bits {
            self.bits_hits.insert(bits_id.to_owned());
        }
        if let Ok(arm) = u32::try_from(arm_idx) {
            self.record_local(e, arm);
        }
    }

    /// Records an `effect` operation invocation, buffering `(active_rule, eff_op)` inside the
    /// active rule frame if called within a rule (flushed ONLY on commit — I-6!).
    pub fn record_effect_op(&mut self, effect: &str, op: &str) {
        if let Some(&eid) = self
            .schema
            .effect_op_index
            .get(&(effect.to_owned(), op.to_owned()))
        {
            self.effect_op_hits[eid as usize] = self.effect_op_hits[eid as usize].saturating_add(1);
            if let Some(frame) = self.rule_stack.last_mut() {
                frame.pending_effect_edges.push((frame.rule_id, eid));
            }
        }
    }

    /// Records a `Pool<M>` cardinality or mixed-fate obligation hit.
    pub fn record_pool_event(&mut self, machine: &str, event: &str) {
        self.pool_hits.insert(
            ObligationId::Pool {
                machine: self.schema.instances.source(machine),
                kind: event,
            }
            .to_string(),
        );
    }

    /// Records a grammar production parse hit.
    pub fn record_grammar_parse(&mut self, prod_key: &str) {
        *self
            .grammar_parse_hits
            .entry(prod_key.to_owned())
            .or_default() += 1;
    }

    /// Records a grammar production unparse hit.
    pub fn record_grammar_unparse(&mut self, prod_key: &str) {
        *self
            .grammar_unparse_hits
            .entry(prod_key.to_owned())
            .or_default() += 1;
    }

    /// Records a depth-2 grammar syntax path `(parent_prod, child_prod)`.
    pub fn record_syntax_path(&mut self, parent_prod: String, child_prod: String) {
        self.syntax_paths_hit.insert((parent_prod, child_prod));
    }

    /// Records a slot-aware Tribble grammar nesting `(parent_prod, rhs_slot, child_prod)`
    /// iff it belongs to `schema.static_syntax_slots` (preserving exact `CoreEval` == Native parity).
    pub fn record_syntax_slot(&mut self, parent_prod: String, rhs_slot: usize, child_prod: String) {
        let key = (parent_prod, rhs_slot, child_prod);
        if self.schema.static_syntax_slots.binary_search(&key).is_ok() {
            self.syntax_slots_hit.insert(key);
        }
    }

    /// Records a grammar/lexer negative obligation hit (`lr_non_assoc::`, `lr_error::`, `lex_prefix::`)
    /// iff it belongs to `schema.static_grammar_negatives` (preserving exact `CoreEval` == Native parity).
    pub fn record_grammar_negative(&mut self, obligation_id: String) {
        if self
            .schema
            .static_grammar_negatives
            .binary_search(&obligation_id)
            .is_ok()
        {
            self.grammar_negatives_hit.insert(obligation_id);
        }
    }

    /// Records a lexer DFA boundary obligation hit (`tok_boundary::...`)
    /// iff it belongs to `schema.static_lexer_boundaries` (preserving exact `CoreEval` == Native parity).
    pub fn record_lexer_boundary(&mut self, obligation_id: String) {
        if self
            .schema
            .static_lexer_boundaries
            .binary_search(&obligation_id)
            .is_ok()
        {
            self.lexer_boundaries_hit.insert(obligation_id);
        }
    }

    /// Materializes a pure, `Send + Sync + Serialize + Deserialize` [`RichCaseCoverage`] snapshot.
    #[must_use]
    pub fn into_summary(&self) -> RichCaseCoverage {
        let mut rule_matched = BTreeMap::new();
        let mut rule_fired = BTreeMap::new();
        for (idx, entry) in self.schema.rules.iter().enumerate() {
            if self.rule_matched[idx] > 0 {
                rule_matched.insert(entry.key.clone(), self.rule_matched[idx]);
            }
            if self.rule_fired[idx] > 0 {
                rule_fired.insert(entry.key.clone(), self.rule_fired[idx]);
            }
        }

        let mut fn_hits = BTreeMap::new();
        for (idx, entry) in self.schema.fns.iter().enumerate() {
            if self.fn_hits[idx] > 0 {
                fn_hits.insert(entry.name.clone(), self.fn_hits[idx]);
            }
        }

        let mut branch_hits = BTreeMap::new();
        for (idx, entry) in self.schema.branches.iter().enumerate() {
            if self.branch_hits[idx] > 0 {
                branch_hits.insert(entry.obligation_id.clone(), self.branch_hits[idx]);
            }
        }
        for (id, &hits) in self.schema.local_branches.iter().zip(&self.local_hits) {
            if hits > 0 {
                branch_hits.insert(id.clone(), hits);
            }
        }

        let mut effect_op_hits = BTreeMap::new();
        for (idx, entry) in self.schema.effect_ops.iter().enumerate() {
            if self.effect_op_hits[idx] > 0 {
                effect_op_hits.insert(entry.obligation_id.clone(), self.effect_op_hits[idx]);
            }
        }

        let rule_windows_hit: BTreeSet<String> = self
            .rule_windows_hit
            .iter()
            .map(|&(r1, r2)| self.schema.rule_window_id(r1, r2))
            .collect();
        let call_edges_hit: BTreeSet<String> = self
            .call_edges_hit
            .iter()
            .map(|&(c1, c2)| self.schema.call_edge_id(c1, c2))
            .collect();
        let effect_edges_hit: BTreeSet<String> = self
            .effect_edges_hit
            .iter()
            .map(|&(rid, eid)| self.schema.effect_edge_id(rid, eid))
            .collect();
        let syntax_paths_hit: BTreeSet<String> = self
            .syntax_paths_hit
            .iter()
            .map(|(p, c)| CoverageSchema::syntax_path_id(p, c))
            .collect();
        let syntax_slots_hit: BTreeSet<String> = self
            .syntax_slots_hit
            .iter()
            .map(|(p, s, c)| CoverageSchema::syntax_slot_id(p, *s, c))
            .collect();
        let mut guard_mcdc_vectors = BTreeMap::new();
        for (idx, entry) in self.schema.guards.iter().enumerate() {
            if !self.guard_mcdc[idx].is_empty() {
                guard_mcdc_vectors.insert(entry.key.clone(), self.guard_mcdc[idx].clone());
            }
        }

        RichCaseCoverage {
            rule_matched,
            rule_fired,
            fn_hits,
            branch_hits,
            effect_op_hits,
            pool_hits: self.pool_hits.clone(),
            bits_hits: self.bits_hits.clone(),
            grammar_parse_hits: self.grammar_parse_hits.clone(),
            grammar_label_hits: BTreeMap::new(),
            grammar_unparse_hits: self.grammar_unparse_hits.clone(),
            rule_windows_hit,
            call_edges_hit,
            effect_edges_hit,
            syntax_paths_hit,
            syntax_slots_hit,
            grammar_negatives_hit: self.grammar_negatives_hit.clone(),
            lexer_boundaries_hit: self.lexer_boundaries_hit.clone(),
            guard_mcdc_vectors,
        }
    }
}

/// Serializable, deterministic, `Send + Sync` per-case (or merged corpus) semantic coverage summary.
///
/// Serves both as the `CaseCoverage` CAS payload AND as the coverage-guided fuzzing feedback signal.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct RichCaseCoverage {
    /// Machine rules whose state + tape patterns matched (`Machine::rule` -> count).
    #[serde(default)]
    pub rule_matched: BTreeMap<String, u32>,
    /// Machine rules that fully committed (never incremented on `where` rollback).
    #[serde(default)]
    pub rule_fired: BTreeMap<String, u32>,
    /// World-1 function hits (`fn_name` -> count).
    #[serde(default)]
    pub fn_hits: BTreeMap<String, u32>,
    /// Branch hits (`fn_arm::...` / `fn_if::...` / `arm::...` / `if::...` / `prim::...` -> count).
    #[serde(default)]
    pub branch_hits: BTreeMap<String, u32>,
    /// Effect operation hits (`effect::Eff::op` -> count).
    #[serde(default)]
    pub effect_op_hits: BTreeMap<String, u32>,
    /// Pool cardinality & mixed-fate hits (`pool::M::size_0`, etc.).
    #[serde(default)]
    pub pool_hits: BTreeSet<String>,
    /// Multi-field `Pat::Bits` pattern hits (`bits::<fn>#<site>::arm_<idx>`).
    #[serde(default)]
    pub bits_hits: BTreeSet<String>,
    /// Grammar parse production hits (`G::Enum::Variant` -> count).
    #[serde(default)]
    pub grammar_parse_hits: BTreeMap<String, u32>,
    /// Legacy LR production label hits (`grammar::G::label` -> count).
    #[serde(default)]
    pub grammar_label_hits: BTreeMap<String, u32>,
    /// Grammar unparse production hits.
    #[serde(default)]
    pub grammar_unparse_hits: BTreeMap<String, u32>,
    /// Depth-2 consecutive rule windows (`rule_win::M::r1->r2`).
    #[serde(default)]
    pub rule_windows_hit: BTreeSet<String>,
    /// Depth-2 World-1 function call edges (`call_edge::caller->callee`).
    #[serde(default)]
    pub call_edges_hit: BTreeSet<String>,
    /// Depth-2 effect invocation edges (`effect_edge::M::r->Eff::op`).
    #[serde(default)]
    pub effect_edges_hit: BTreeSet<String>,
    /// Depth-2 grammar nesting paths (`syntax_path::parent->child`).
    #[serde(default)]
    pub syntax_paths_hit: BTreeSet<String>,
    /// Slot-aware Tribble grammar nesting (`syntax_slot::parent#slot->child`).
    #[serde(default)]
    pub syntax_slots_hit: BTreeSet<String>,
    /// Equivalence-classed grammar & lexer negative hits (`lr_non_assoc::`, `lr_error::`, `lex_prefix::`).
    #[serde(default)]
    pub grammar_negatives_hit: BTreeSet<String>,
    /// Lexer DFA boundary hits (`tok_boundary::...`).
    #[serde(default)]
    pub lexer_boundaries_hit: BTreeSet<String>,
    /// Packed World-1 guard evaluation vectors (`guard_key` -> set of packed `u64` vectors)
    /// powering both `non_vacuous::<guard_key>` and scoped `mcdc::<guard_key>::atom_<i>`.
    #[serde(default)]
    pub guard_mcdc_vectors: BTreeMap<String, BTreeSet<u64>>,
}

impl RichCaseCoverage {
    /// Commutative, associative deterministic merge (Invariant I-5: order-independent across workers).
    pub fn merge(&mut self, other: &Self) {
        for (k, &v) in &other.rule_matched {
            *self.rule_matched.entry(k.clone()).or_default() =
                self.rule_matched.get(k).copied().unwrap_or(0).saturating_add(v);
        }
        for (k, &v) in &other.rule_fired {
            *self.rule_fired.entry(k.clone()).or_default() =
                self.rule_fired.get(k).copied().unwrap_or(0).saturating_add(v);
        }
        for (k, &v) in &other.fn_hits {
            *self.fn_hits.entry(k.clone()).or_default() =
                self.fn_hits.get(k).copied().unwrap_or(0).saturating_add(v);
        }
        for (k, &v) in &other.branch_hits {
            *self.branch_hits.entry(k.clone()).or_default() =
                self.branch_hits.get(k).copied().unwrap_or(0).saturating_add(v);
        }
        for (k, &v) in &other.effect_op_hits {
            *self.effect_op_hits.entry(k.clone()).or_default() =
                self.effect_op_hits.get(k).copied().unwrap_or(0).saturating_add(v);
        }
        self.pool_hits.extend(other.pool_hits.iter().cloned());
        self.bits_hits.extend(other.bits_hits.iter().cloned());
        for (k, &v) in &other.grammar_parse_hits {
            *self.grammar_parse_hits.entry(k.clone()).or_default() = self
                .grammar_parse_hits
                .get(k)
                .copied()
                .unwrap_or(0)
                .saturating_add(v);
        }
        for (k, &v) in &other.grammar_label_hits {
            *self.grammar_label_hits.entry(k.clone()).or_default() = self
                .grammar_label_hits
                .get(k)
                .copied()
                .unwrap_or(0)
                .saturating_add(v);
        }
        for (k, &v) in &other.grammar_unparse_hits {
            *self.grammar_unparse_hits.entry(k.clone()).or_default() = self
                .grammar_unparse_hits
                .get(k)
                .copied()
                .unwrap_or(0)
                .saturating_add(v);
        }
        self.rule_windows_hit
            .extend(other.rule_windows_hit.iter().cloned());
        self.call_edges_hit
            .extend(other.call_edges_hit.iter().cloned());
        self.effect_edges_hit
            .extend(other.effect_edges_hit.iter().cloned());
        self.syntax_paths_hit
            .extend(other.syntax_paths_hit.iter().cloned());
        self.syntax_slots_hit
            .extend(other.syntax_slots_hit.iter().cloned());
        self.grammar_negatives_hit
            .extend(other.grammar_negatives_hit.iter().cloned());
        self.lexer_boundaries_hit
            .extend(other.lexer_boundaries_hit.iter().cloned());
        for (k, vs) in &other.guard_mcdc_vectors {
            self.guard_mcdc_vectors
                .entry(k.clone())
                .or_default()
                .extend(vs.iter().copied());
        }
    }

    /// IDs of the matched rules whose `(fired, matched)` counts satisfy `select`.
    fn rule_ids<'a>(
        &'a self,
        select: impl Fn(u32, u32) -> bool,
        id: impl Fn(&'a str, &'a str) -> ObligationId<'a>,
    ) -> BTreeSet<String> {
        let count = |m: &BTreeMap<String, u32>, k: &str| m.get(k).copied().unwrap_or(0);
        self.rule_fired
            .keys()
            .chain(self.rule_matched.keys())
            .filter(|k| select(count(&self.rule_fired, k), count(&self.rule_matched, k)))
            .filter_map(|k| k.split_once("::"))
            .map(|(machine, rule)| id(machine, rule).to_string())
            .collect()
    }

    /// Returns the [`BranchRecord`] IDs hit in this coverage snapshot.
    ///
    /// `branch_hits` credits every `if`, `match`, and primitive outcome under its canonical ID.
    /// A rule reject is a match that did not commit.
    #[must_use]
    pub fn hit_branch_ids(&self) -> BTreeSet<String> {
        let mut out: BTreeSet<String> = self
            .branch_hits
            .iter()
            .filter(|&(_, &v)| v > 0)
            .map(|(k, _)| k.clone())
            .collect();
        out.extend(self.rule_ids(|fired, _| fired > 0, |machine, rule| {
            ObligationId::Rule { machine, rule }
        }));
        out.extend(self.rule_ids(|fired, matched| matched > fired, |machine, rule| {
            ObligationId::RuleReject { machine, rule }
        }));
        out
    }

    /// Returns the uniform set of all obligation IDs hit in this coverage snapshot.
    #[must_use]
    pub fn hit_obligation_ids(&self) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        out.extend(self.rule_ids(|fired, _| fired > 0, |machine, rule| {
            ObligationId::Rule { machine, rule }
        }));
        for (k, &v) in &self.fn_hits {
            if v > 0 {
                out.insert(ObligationId::Fn { name: k }.to_string());
            }
        }
        for (k, &v) in &self.branch_hits {
            if v > 0 {
                out.insert(k.clone());
            }
        }
        for (k, &v) in &self.effect_op_hits {
            if v > 0 {
                out.insert(k.clone());
            }
        }
        out.extend(self.pool_hits.iter().cloned());
        out.extend(self.bits_hits.iter().cloned());
        for (k, &v) in &self.grammar_parse_hits {
            if v > 0 {
                out.insert(format!("grammar_parse::{k}"));
            }
        }
        for (k, &v) in &self.grammar_unparse_hits {
            if v > 0 {
                out.insert(format!("grammar_unparse::{k}"));
            }
        }
        out.extend(self.rule_windows_hit.iter().cloned());
        out.extend(self.call_edges_hit.iter().cloned());
        out.extend(self.effect_edges_hit.iter().cloned());
        out.extend(self.syntax_paths_hit.iter().cloned());
        out.extend(self.syntax_slots_hit.iter().cloned());
        out.extend(self.grammar_negatives_hit.iter().cloned());
        out.extend(self.lexer_boundaries_hit.iter().cloned());
        for (gkey, vecs) in &self.guard_mcdc_vectors {
            if guard_decision_true_observed(vecs) {
                out.insert(guard_non_vacuous_id(gkey));
            }
            let atom_count = vecs
                .iter()
                .map(|&v| usize::try_from(v >> 56).unwrap_or(0))
                .max()
                .unwrap_or(0)
                .min(MAX_MCDC_ATOMS);
            if atom_count >= 2 {
                for atom_idx in 0..atom_count {
                    if mcdc_atom_covered(vecs, atom_count, atom_idx) {
                        out.insert(guard_mcdc_id(gkey, atom_idx));
                    }
                }
            }
        }
        out
    }

    /// Coverage-guided fuzzing feedback hook: returns the deterministic list of active
    /// obligations in `schema` (under `cfg`) that are NOT yet hit by this coverage snapshot.
    #[must_use]
    pub fn uncovered_obligations(
        &self,
        schema: &CoverageSchema,
        cfg: &CoverageConfig,
    ) -> Vec<String> {
        let hits = self.hit_obligation_ids();
        schema
            .obligations_for_config(cfg)
            .into_iter()
            .filter(|id| !hits.contains(id))
            .collect()
    }

    /// Encodes this coverage as positional counters over `schema`'s universe.
    ///
    /// Lossless: `RichCaseCoverage::from_dense(&self.to_dense(schema), schema) == Some(self)`.
    #[must_use]
    pub fn to_dense(&self, schema: &CoverageSchema) -> DenseCaseCoverage {
        let layout = schema.dense_layout();
        let mut counters = vec![0u32; layout.slots.len()];
        let mut extra = Vec::new();
        let mut put = |fam: u16, key: &str, v: u32| {
            match layout.index[usize::from(fam)].get(key) {
                Some(&i) if v > 0 => counters[i as usize] = v,
                _ => extra.push((fam, key.to_owned(), v)),
            }
        };
        let maps = [
            (FAMILY_RULE_MATCHED, &self.rule_matched),
            (FAMILY_RULE_FIRED, &self.rule_fired),
            (FAMILY_FN, &self.fn_hits),
            (FAMILY_BRANCH, &self.branch_hits),
            (FAMILY_EFFECT_OP, &self.effect_op_hits),
            (FAMILY_GRAMMAR_PARSE, &self.grammar_parse_hits),
            (FAMILY_GRAMMAR_LABEL, &self.grammar_label_hits),
            (FAMILY_GRAMMAR_UNPARSE, &self.grammar_unparse_hits),
        ];
        for (fam, m) in maps {
            for (k, &v) in m {
                put(fam, k, v);
            }
        }
        let sets = [
            (FAMILY_POOL, &self.pool_hits),
            (FAMILY_BITS, &self.bits_hits),
            (FAMILY_RULE_WINDOW, &self.rule_windows_hit),
            (FAMILY_CALL_EDGE, &self.call_edges_hit),
            (FAMILY_EFFECT_EDGE, &self.effect_edges_hit),
            (FAMILY_SYNTAX_PATH, &self.syntax_paths_hit),
            (FAMILY_SYNTAX_SLOT, &self.syntax_slots_hit),
            (FAMILY_GRAMMAR_NEGATIVE, &self.grammar_negatives_hit),
            (FAMILY_LEXER_BOUNDARY, &self.lexer_boundaries_hit),
        ];
        for (fam, s) in sets {
            for k in s {
                put(fam, k, 1);
            }
        }
        let guard_mcdc: Vec<(String, Vec<u64>)> = self
            .guard_mcdc_vectors
            .iter()
            .filter(|(_, vs)| !vs.is_empty())
            .map(|(k, vs)| (k.clone(), vs.iter().copied().collect()))
            .collect();
        DenseCaseCoverage {
            schema_digest: layout.digest,
            counters,
            extra,
            guard_mcdc,
        }
    }

    /// Decodes positional counters written by [`RichCaseCoverage::to_dense`] against `schema`.
    ///
    /// Returns `None` when `dense` was written against a different universe
    /// or names an unknown family, so a stale payload is a cache miss rather than misattributed coverage.
    #[must_use]
    pub fn from_dense(dense: &DenseCaseCoverage, schema: &CoverageSchema) -> Option<Self> {
        let layout = schema.dense_layout();
        if dense.schema_digest != layout.digest || dense.counters.len() != layout.slots.len() {
            return None;
        }
        let mut out = Self::default();
        for ((fam, key), &v) in layout.slots.iter().zip(&dense.counters) {
            if v > 0 {
                out.insert_family(*fam, key.clone(), v)?;
            }
        }
        for (fam, key, v) in &dense.extra {
            out.insert_family(*fam, key.clone(), *v)?;
        }
        for (gkey, vecs) in &dense.guard_mcdc {
            if !vecs.is_empty() {
                out.guard_mcdc_vectors
                    .entry(gkey.clone())
                    .or_default()
                    .extend(vecs.iter().copied());
            }
        }
        Some(out)
    }

    fn insert_family(&mut self, fam: u16, key: String, v: u32) -> Option<()> {
        let map = match fam {
            FAMILY_RULE_MATCHED => &mut self.rule_matched,
            FAMILY_RULE_FIRED => &mut self.rule_fired,
            FAMILY_FN => &mut self.fn_hits,
            FAMILY_BRANCH => &mut self.branch_hits,
            FAMILY_EFFECT_OP => &mut self.effect_op_hits,
            FAMILY_GRAMMAR_PARSE => &mut self.grammar_parse_hits,
            FAMILY_GRAMMAR_LABEL => &mut self.grammar_label_hits,
            FAMILY_GRAMMAR_UNPARSE => &mut self.grammar_unparse_hits,
            _ => {
                let set = match fam {
                    FAMILY_POOL => &mut self.pool_hits,
                    FAMILY_BITS => &mut self.bits_hits,
                    FAMILY_RULE_WINDOW => &mut self.rule_windows_hit,
                    FAMILY_CALL_EDGE => &mut self.call_edges_hit,
                    FAMILY_EFFECT_EDGE => &mut self.effect_edges_hit,
                    FAMILY_SYNTAX_PATH => &mut self.syntax_paths_hit,
                    FAMILY_SYNTAX_SLOT => &mut self.syntax_slots_hit,
                    FAMILY_GRAMMAR_NEGATIVE => &mut self.grammar_negatives_hit,
                    FAMILY_LEXER_BOUNDARY => &mut self.lexer_boundaries_hit,
                    _ => return None,
                };
                set.insert(key);
                return Some(());
            }
        };
        map.insert(key, v);
        Some(())
    }
}

/// Counts atomic boolean conditions in a guard expression (recursing through `&&`, `||`, `==>`, `!`).
#[must_use]
pub fn count_guard_atoms(e: &Expr) -> usize {
    match e {
        Expr::Binary {
            op: BinOp::And | BinOp::Or | BinOp::Implies,
            lhs,
            rhs,
            ..
        } => count_guard_atoms(lhs) + count_guard_atoms(rhs),
        Expr::Unary {
            op: UnOp::Not,
            expr,
            ..
        } => count_guard_atoms(expr),
        _ => 1,
    }
}

/// Extracts concise human-readable atomic condition labels for a boolean guard expression
/// (left-to-right short-circuit order, recursing through `&&`, `||`, `==>`, `!`).
#[must_use]
pub fn extract_guard_atoms(e: &Expr) -> Vec<String> {
    fn walk(e: &Expr, out: &mut Vec<String>) {
        match e {
            Expr::Binary {
                op: BinOp::And | BinOp::Or | BinOp::Implies,
                lhs,
                rhs,
                ..
            } => {
                walk(lhs, out);
                walk(rhs, out);
            }
            Expr::Unary {
                op: UnOp::Not,
                expr,
                ..
            } => walk(expr, out),
            leaf => out.push(short_guard_atom_label(leaf)),
        }
    }
    let mut out = Vec::new();
    walk(e, &mut out);
    out
}

fn short_guard_atom_label(e: &Expr) -> String {
    match e {
        Expr::Binary { op, lhs, rhs, .. } => {
            format!(
                "{} {} {}",
                short_guard_atom_label(lhs),
                bin_op_sym(*op),
                short_guard_atom_label(rhs)
            )
        }
        Expr::Unary { op, expr, .. } => {
            let sym = match op {
                UnOp::Not => "!",
                UnOp::Neg => "-",
            };
            format!("{sym}{}", short_guard_atom_label(expr))
        }
        Expr::Var(v, _) => v.name_hint.clone(),
        Expr::Int(n, _) => n.to_string(),
        Expr::Bool(b, _) => b.to_string(),
        Expr::Str(s, _) => format!("{s:?}"),
        Expr::Field { base, field, .. } => format!("{}.{field}", short_guard_atom_label(base)),
        Expr::Call { callee, .. } => format!("{callee}(..)"),
        Expr::QualCall { ns, op, .. } => format!("{ns}::{op}(..)"),
        Expr::IsPat { expr, .. } => format!("{} is <pat>", short_guard_atom_label(expr)),
        _ => "<expr>".to_owned(),
    }
}

const fn bin_op_sym(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Rem => "%",
        BinOp::BitAnd => "&",
        BinOp::BitOr => "|",
        BinOp::BitXor => "^",
        BinOp::Shl => "<<",
        BinOp::Shr => ">>",
        BinOp::Concat => "++",
        BinOp::Eq => "==",
        BinOp::Ne => "!=",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        BinOp::And => "&&",
        BinOp::Or => "||",
        BinOp::Implies => "==>",
    }
}

/// Bit flag in packed guard MC/DC vectors marking a vacuous top-level implication evaluation
/// (`false ==> ...`), which evaluates to `true` for control flow and MC/DC but does NOT satisfy
/// `non_vacuous::`.
pub const GUARD_VACUOUS_BIT: u64 = 1u64 << 33;

/// Packs `(atom_count, atom_bits, decision)` into one lossless `u64` observation vector.
///
/// Layout:
/// - Bit `0`: overall guard decision (`1` = `true`, `0` = `false`).
/// - Bits `1 + 2*i ..= 2 + 2*i` (`0 <= i < 16`): tri-state for atom `i` (`0` = short-circuited `X`,
///   `1` = `false`, `2` = `true`).
/// - Bit `33`: [`GUARD_VACUOUS_BIT`] (`1` iff top-level implication vacuously short-circuited).
/// - Bits `56..64`: `atom_count` (`0..=16`; `0` for `> 16`-atom guards tracking non-vacuity only).
#[must_use]
pub const fn pack_guard_mcdc(atom_count: usize, atom_bits: u64, decision: bool) -> u64 {
    let capped = if atom_count > MAX_MCDC_ATOMS {
        0
    } else {
        atom_count
    };
    ((capped as u64) << 56) | (atom_bits & 0x00FF_FFFF_FFFF_FFFE) | (decision as u64)
}

/// Returns `true` iff at least one non-vacuous observed guard evaluation returned `true`.
#[must_use]
pub fn guard_decision_true_observed(vectors: &BTreeSet<u64>) -> bool {
    vectors
        .iter()
        .any(|&v| (v & 1) == 1 && (v & GUARD_VACUOUS_BIT) == 0)
}

/// Short-circuit masking / unique-cause MC/DC independence check (Hayhurst NASA TM-2001-210876 /
/// Returns a canonical independence pair `(v1, v2)` witnessing unique-cause/masking MC/DC
/// coverage of `atom_idx` (DO-178C / LLVM 18), or `None` if no pair exists in `vectors`:
/// 1. Overall decision flipped (`d1 != d2`),
/// 2. Atom `atom_idx` evaluated to opposite truth values in `v1` and `v2` (neither short-circuited),
/// 3. Every other atom `j != atom_idx` either took the same value or was short-circuited (`0`) in
///    at least one of the two evaluations.
#[must_use]
pub fn mcdc_atom_witness_vectors(
    vectors: &BTreeSet<u64>,
    atom_count: usize,
    atom_idx: usize,
) -> Option<(u64, u64)> {
    if atom_idx >= atom_count || atom_count > MAX_MCDC_ATOMS {
        return None;
    }
    let shift = 1 + 2 * atom_idx;
    for &v1 in vectors {
        let d1 = v1 & 1;
        let a1 = (v1 >> shift) & 0b11;
        if a1 == 0 {
            continue;
        }
        for &v2 in vectors {
            let d2 = v2 & 1;
            if d1 == d2 {
                continue;
            }
            let a2 = (v2 >> shift) & 0b11;
            if a2 == 0 || a1 == a2 {
                continue;
            }
            let mut compatible = true;
            for j in 0..atom_count {
                if j == atom_idx {
                    continue;
                }
                let s = 1 + 2 * j;
                let b1 = (v1 >> s) & 0b11;
                let b2 = (v2 >> s) & 0b11;
                if b1 != 0 && b2 != 0 && b1 != b2 {
                    compatible = false;
                    break;
                }
            }
            if compatible {
                return Some((v1, v2));
            }
        }
    }
    None
}

/// Checks whether a guard atom at `atom_idx` has achieved Unique-Cause / Masking MC/DC (standard
/// DO-178C / LLVM 18).
#[must_use]
pub fn mcdc_atom_covered(vectors: &BTreeSet<u64>, atom_count: usize, atom_idx: usize) -> bool {
    mcdc_atom_witness_vectors(vectors, atom_count, atom_idx).is_some()
}

fn state_pat_name(sp: &StatePat) -> String {
    match sp {
        StatePat::Unit(s) | StatePat::Tuple(s, _) | StatePat::Struct(s, _) => s.clone(),
    }
}

fn collect_state_expr_targets(e: &Expr) -> Vec<String> {
    let mut out = BTreeSet::new();
    collect_state_expr_targets_rec(e, &mut out);
    out.into_iter().collect()
}

fn collect_state_expr_targets_rec(e: &Expr, out: &mut BTreeSet<String>) {
    match e {
        Expr::QualCall { op, .. } => {
            out.insert(op.clone());
        }
        Expr::CtorStruct { variant, .. } => {
            out.insert(variant.clone());
        }
        Expr::If {
            then_br, else_br, ..
        } => {
            collect_state_expr_targets_rec(then_br, out);
            collect_state_expr_targets_rec(else_br, out);
        }
        Expr::Match { arms, .. } => {
            for (_, body) in arms {
                collect_state_expr_targets_rec(body, out);
            }
        }
        _ => {}
    }
}

fn rule_pair_state_compatible(r1: &RuleSchemaEntry, r2: &RuleSchemaEntry) -> bool {
    let Some(r2_from) = &r2.from_state else {
        return true;
    };
    let Some(r1_tos) = &r1.to_states else {
        return true;
    };
    r1_tos.is_empty() || r1_tos.iter().any(|s| s == r2_from)
}

/// Returns `true` if a `match` arm is a pure forwarding / identity wildcard (e.g. `other => other`,
/// `_ => None`, `Err(e) => Err(e)`) that should be excluded from intra-fn branch obligations.
fn is_forwarding_or_prop_arm(pat: &Pat, body: &Expr) -> bool {
    match (pat, body) {
        (Pat::Bind(v), Expr::Var(bv, _)) if v.id == bv.id => true,
        (Pat::Wild | Pat::Bind(_) | Pat::None, Expr::None(_)) => true,
        (Pat::Err(inner), Expr::Err(eb, _)) => match (inner.as_ref(), eb.as_ref()) {
            (Pat::Bind(v), Expr::Var(bv, _)) => v.id == bv.id,
            _ => false,
        },
        _ => false,
    }
}

fn pat_short_label(pat: &Pat, idx: usize) -> String {
    match pat {
        Pat::Wild => "wild".to_owned(),
        Pat::Bind(_) => "bind".to_owned(),
        Pat::Bool(b) => b.to_string(),
        Pat::Int(n) => n.to_string(),
        Pat::Str(_) => format!("str_{idx}"),
        Pat::None => "None".to_owned(),
        Pat::Some(_) => "Some".to_owned(),
        Pat::Ok(_) => "Ok".to_owned(),
        Pat::Err(_) => "Err".to_owned(),
        Pat::Ctor { variant, .. } | Pat::CtorStruct { variant, .. } => variant.clone(),
        Pat::ListEmpty => "empty".to_owned(),
        Pat::ListSingle(_) => "single".to_owned(),
        Pat::ListCons { .. } => "cons".to_owned(),
        Pat::Bits(_) => format!("bits_{idx}"),
        _ => format!("arm_{idx}"),
    }
}

/// Allocates the branch obligations of the `if` / `match` site `expr`,
/// the `site`-th site of `fn_name` in coverage pre-order.
fn site_entry(
    fn_name: &str,
    expr: &Expr,
    site: u32,
    branches: &mut Vec<BranchSchemaEntry>,
    bits_pairs: &mut BTreeSet<String>,
) -> SiteEntry {
    if let Expr::Match { arms, .. } = expr {
        let mut arm_ids = Vec::with_capacity(arms.len());
        let mut bits_ids = Vec::with_capacity(arms.len());
        let mut any_bits = false;
        for (idx, (pat, body)) in arms.iter().enumerate() {
            if let Pat::Bits(fields) = pat
                && fields.len() >= 2
            {
                let bid = ObligationId::Bits {
                    fn_name,
                    rest: &format!("{site}::arm_{idx}"),
                }
                .to_string();
                bits_pairs.insert(bid.clone());
                bits_ids.push(Some(bid));
                any_bits = true;
            } else {
                bits_ids.push(None);
            }
            if is_forwarding_or_prop_arm(pat, body) {
                arm_ids.push(None);
            } else {
                let bid = u32::try_from(branches.len()).unwrap_or(u32::MAX);
                let lbl = pat_short_label(pat, idx);
                branches.push(BranchSchemaEntry {
                    id: bid,
                    fn_name: fn_name.to_owned(),
                    kind: BranchKind::MatchArm,
                    obligation_id: ObligationId::FnArm {
                        fn_name,
                        site,
                        arm: u32::try_from(idx).unwrap_or(u32::MAX),
                        label: &lbl,
                    }
                    .to_string(),
                });
                arm_ids.push(Some(bid));
            }
        }
        SiteEntry::Match {
            arms: arm_ids,
            bits: any_bits.then_some(bits_ids),
        }
    } else {
        let then_id = u32::try_from(branches.len()).unwrap_or(u32::MAX);
        branches.push(BranchSchemaEntry {
            id: then_id,
            fn_name: fn_name.to_owned(),
            kind: BranchKind::IfThen,
            obligation_id: ObligationId::FnIf {
                fn_name,
                site,
                then: true,
            }
            .to_string(),
        });
        let else_id = u32::try_from(branches.len()).unwrap_or(u32::MAX);
        branches.push(BranchSchemaEntry {
            id: else_id,
            fn_name: fn_name.to_owned(),
            kind: BranchKind::IfElse,
            obligation_id: ObligationId::FnIf {
                fn_name,
                site,
                then: false,
            }
            .to_string(),
        });
        SiteEntry::If { then_id, else_id }
    }
}

/// Whether a rule carries its own obligations.
///
/// `__` rules are internal, except else twins (`R__else{k}`), which are user-visible.
fn rule_has_obligation(r: &RuleDecl) -> bool {
    !r.name.contains("__") || r.else_of.is_some()
}

fn guard_label(e: &Expr) -> String {
    extract_guard_atoms(e).join(" && ")
}

fn pat_label(p: &Pat) -> String {
    match p {
        Pat::Wild => "_".to_owned(),
        Pat::Bind(v) => v.name_hint.clone(),
        Pat::Bool(b) => b.to_string(),
        Pat::Int(n) => n.to_string(),
        Pat::None => "None".to_owned(),
        Pat::Some(_) => "Some(..)".to_owned(),
        Pat::Ok(_) => "Ok(..)".to_owned(),
        Pat::Err(_) => "Err(..)".to_owned(),
        Pat::Ctor { variant, .. } | Pat::CtorStruct { variant, .. } => variant.clone(),
        Pat::ListEmpty => "[]".to_owned(),
        _ => "<pattern>".to_owned(),
    }
}

struct BranchWalker<'a> {
    schema: &'a CoverageSchema,
    owner: BranchOwner<'a>,
    local: LocalSites,
    path: Vec<String>,
    facts: Vec<PathFact>,
    out: Vec<BranchRecord>,
}

impl<'a> BranchWalker<'a> {
    fn enter(&mut self, owner: BranchOwner<'a>, local: LocalSites) {
        self.owner = owner;
        self.local = local;
        self.path.clear();
        self.facts.clear();
    }

    fn push(&mut self, id: String, kind: BranchKind) {
        self.out.push(BranchRecord {
            id,
            owner: self.owner.to_string(),
            kind,
            path_condition: self.path.clone(),
            facts: self.facts.clone(),
        });
    }

    fn assume(&mut self, guard: &Expr) {
        self.path.push(guard_label(guard));
        self.facts.push(PathFact::Holds(guard.clone(), true));
    }

    fn local_id(&self, e: &Expr, outcome: u32) -> Option<String> {
        let site = self.local.get(&expr_addr(e))?;
        Some(self.schema.local_branches[site.outcome(outcome)].clone())
    }

    fn if_expr(&mut self, e: &Expr, cond: &Expr, then_br: &Expr, else_br: &Expr) {
        self.expr(cond);
        let label = guard_label(cond);
        for (then, body) in [(true, then_br), (false, else_br)] {
            let id = self
                .schema
                .if_site(e.cov_site())
                .map(|(then_id, else_id)| {
                    let bid = if then { then_id } else { else_id };
                    self.schema.branches[bid as usize].obligation_id.clone()
                })
                .or_else(|| self.local_id(e, u32::from(!then)));
            self.path.push(if then {
                label.clone()
            } else {
                format!("!({label})")
            });
            self.facts.push(PathFact::Holds(cond.clone(), then));
            let kind = if then {
                BranchKind::IfThen
            } else {
                BranchKind::IfElse
            };
            if let Some(id) = id {
                self.push(id, kind);
            }
            self.expr(body);
            self.facts.pop();
            self.path.pop();
        }
    }

    fn match_expr(&mut self, e: &Expr, scrutinee: &Expr, arms: &[(Pat, Expr)]) {
        self.expr(scrutinee);
        let label = guard_label(scrutinee);
        for (idx, (pat, body)) in arms.iter().enumerate() {
            self.path.push(format!("({label}) is {}", pat_label(pat)));
            self.facts
                .push(PathFact::Matches(scrutinee.clone(), pat.clone()));
            let (bid, _) = self.schema.match_site(e.cov_site(), idx);
            let id = bid
                .map(|b| self.schema.branches[b as usize].obligation_id.clone())
                .or_else(|| self.local_id(e, u32::try_from(idx).ok()?));
            if let Some(id) = id {
                self.push(id, BranchKind::MatchArm);
            }
            self.expr(body);
            self.facts.pop();
            self.path.pop();
        }
    }

    fn prim(&mut self, e: &Expr, op: PrimOp, rhs: &Expr) {
        let condition = op.trap_condition();
        let operand = guard_label(rhs);
        for (trap, kind) in [(false, BranchKind::PrimOk), (true, BranchKind::PrimTrap)] {
            self.path.push(if trap {
                format!("{condition} [rhs = {operand}]")
            } else {
                format!("!({condition}) [rhs = {operand}]")
            });
            if let Some(id) = self.local_id(e, u32::from(trap)) {
                self.push(id, kind);
            }
            self.path.pop();
        }
    }

    fn expr(&mut self, e: &Expr) {
        match e {
            Expr::Let {
                pat, value, body, ..
            } => {
                self.expr(value);
                self.facts
                    .push(PathFact::Binds(pat.clone(), (**value).clone()));
                self.expr(body);
                self.facts.pop();
            }
            Expr::If {
                cond,
                then_br,
                else_br,
                ..
            } => self.if_expr(e, cond, then_br, else_br),
            Expr::Binary {
                op: op @ (crate::lang::ast::BinOp::And | crate::lang::ast::BinOp::Or),
                lhs,
                rhs,
                ..
            } => {
                self.expr(lhs);
                let label = guard_label(lhs);
                let polarity = *op == crate::lang::ast::BinOp::And;
                self.path.push(if polarity {
                    label
                } else {
                    format!("!({label})")
                });
                self.facts.push(PathFact::Holds((**lhs).clone(), polarity));
                self.expr(rhs);
                self.facts.pop();
                self.path.pop();
            }
            Expr::Match {
                scrutinee, arms, ..
            } => self.match_expr(e, scrutinee, arms),
            _ => {
                for_each_child(e, &mut |c| self.expr(c));
                if let Some((op, rhs)) = PrimOp::of_expr(e) {
                    self.prim(e, op, rhs);
                }
            }
        }
    }

    fn rule(&mut self, machine: &'a str, r: &'a RuleDecl) {
        let rule = r.name.as_str();
        let local = self.schema.rule_local_sites(machine, r);
        self.enter(BranchOwner::Rule { machine, rule }, local);
        let mut guards = Vec::new();
        for wc in &r.where_clauses {
            match wc {
                WhereClause::Requires(c) => {
                    guards.push(c.clone());
                    self.assume(c);
                }
                WhereClause::Let(p, e) => self.facts.push(PathFact::Binds(p.clone(), e.clone())),
                WhereClause::Emit(_) => {}
            }
        }
        self.push(
            ObligationId::Rule { machine, rule }.to_string(),
            BranchKind::RuleFire,
        );
        if !guards.is_empty() {
            self.path = vec![format!("!({})", self.path.join(" && "))];
            self.facts.retain(|f| matches!(f, PathFact::Binds(..)));
            self.facts.push(PathFact::Rejects(guards));
            self.push(
                ObligationId::RuleReject { machine, rule }.to_string(),
                BranchKind::RuleReject,
            );
        }
        self.path.clear();
        self.facts.clear();
        for wc in &r.where_clauses {
            match wc {
                WhereClause::Requires(e) => {
                    self.expr(e);
                    self.assume(e);
                }
                WhereClause::Let(p, e) => {
                    self.expr(e);
                    self.facts.push(PathFact::Binds(p.clone(), e.clone()));
                }
                WhereClause::Emit(e) => self.expr(e),
            }
        }
        let after = r.diffs.iter().filter_map(|d| d.after.as_ref());
        let to = r.state_trans.iter().map(|st| &st.to);
        for e in after.chain(to).chain(&r.ret_expr) {
            self.expr(e);
        }
    }
}

/// Every branch of `program` with its canonical ID, path condition, and path facts, sorted by ID:
/// `if` / `match` branches, rule commits and rejects, and guarded primitive outcomes.
#[must_use]
pub fn branch_records(program: &CoreProgram) -> Vec<BranchRecord> {
    let schema = CoverageSchema::from_program(program);
    let mut w = BranchWalker {
        schema: &schema,
        owner: BranchOwner::Fn { name: "" },
        local: LocalSites::new(),
        path: Vec::new(),
        facts: Vec::new(),
        out: Vec::new(),
    };
    for f in program.fns.iter().filter(|f| fn_has_cov_sites(f)) {
        w.enter(BranchOwner::Fn { name: &f.name }, schema.fn_local_sites(f));
        if let Some(req) = &f.requires {
            w.assume(req);
        }
        w.expr(&f.body);
    }
    for m in program.machines.iter().filter(|m| !m.name.contains("__")) {
        for r in m.rules.iter().filter(|r| rule_has_obligation(r)) {
            w.rule(&m.name, r);
        }
    }
    let mut branches = w.out;
    branches.sort_by(|a, b| a.id.cmp(&b.id));
    branches.dedup_by(|a, b| a.id == b.id);
    branches
}


fn collect_pool_machines_in_program(program: &CoreProgram, out: &mut BTreeSet<String>) {
    for m in &program.machines {
        for t in &m.tapes {
            collect_pool_in_type(&t.ty, &program.origins, out);
        }
    }
    for s in &program.structs {
        for f in &s.fields {
            collect_pool_in_type(&f.ty, &program.origins, out);
        }
    }
    for f in &program.fns {
        for p in &f.params {
            collect_pool_in_type(&p.ty, &program.origins, out);
        }
        collect_pool_in_type(&f.ret_ty, &program.origins, out);
    }
}

fn collect_pool_in_type(
    ty: &TypeExpr,
    origins: &crate::lang::core_ir::CoreOrigins,
    out: &mut BTreeSet<String>,
) {
    match ty {
        TypeExpr::Pool(inner) => {
            if let TypeExpr::Named(m, _) = inner.unrestricted() {
                out.insert(m.clone());
            }
            collect_pool_in_type(inner, origins, out);
        }
        TypeExpr::Map(a, b) => {
            if let TypeExpr::Named(s, _) = b.as_ref()
                && let Some(m) = origins.machine_of_states(s)
            {
                out.insert(m.to_owned());
            }
            collect_pool_in_type(a, origins, out);
            collect_pool_in_type(b, origins, out);
        }
        TypeExpr::Option(a)
        | TypeExpr::List(a)
        | TypeExpr::Set(a)
        | TypeExpr::MachineStates(a, _) => collect_pool_in_type(a, origins, out),
        TypeExpr::Result(a, b) | TypeExpr::Tuple(a, b, _) => {
            collect_pool_in_type(a, origins, out);
            collect_pool_in_type(b, origins, out);
        }
        _ => {}
    }
}

fn grammar_rule_key(gname: &str, nt: &str, r: &crate::lang::core_ir::CoreGrammarRule) -> String {
    match &r.rhs {
        GrammarRhs::Ctor {
            enum_name, variant, ..
        }
        | GrammarRhs::UnitCtor { enum_name, variant } => format!("{gname}::{enum_name}::{variant}"),
        GrammarRhs::BracketVar(_) => format!("{gname}::{nt}::pass"),
    }
}

fn grammar_item_nonterm<'a>(item: &'a GrammarItem, enclosing_nt: &'a str) -> Option<&'a str> {
    match item {
        GrammarItem::NonTerm(_) => Some(enclosing_nt),
        GrammarItem::TypedNonTerm { nonterm, .. } => Some(nonterm.as_str()),
        _ => None,
    }
}

fn collect_expr_callees(expr: &Expr, out: &mut BTreeSet<String>) {
    if let Expr::Call { target, .. } = expr {
        match target {
            CalleeTarget::Fn(name) => {
                out.insert(name.clone());
            }
            CalleeTarget::Mapping { mapping, dir } => {
                out.insert(format!("{mapping}{}", dir.suffix()));
            }
            _ => {}
        }
    }
    crate::lang::core_ir::for_each_child(expr, &mut |child| collect_expr_callees(child, out));
}

fn collect_expr_hooks(expr: &Expr, out: &mut BTreeSet<(String, String)>) {
    if let Expr::QualCall {
        target: QualTarget::Hook { effect, op },
        ..
    } = expr
    {
        out.insert((effect.clone(), op.clone()));
    }
    crate::lang::core_ir::for_each_child(expr, &mut |child| collect_expr_hooks(child, out));
}

/// Checks whether a machine has any rule whose guards/updates touch non-scalar tapes, used by
/// Z3 reachability pruning.
#[must_use]
pub fn machine_has_rule(m: &CoreMachine, rule_name: &str) -> bool {
    m.rules.iter().any(|r| r.name == rule_name)
}

#[cfg(test)]
mod tests {
    use super::*;

    const SPEC: &str = r"
enum Op { Inc, Dec, Nop }
fn apply(op: Op, a: U8, b: U8) -> U8 requires b != 0 {
    match op {
        Op::Inc => if (a > b) { a / b } else { a % b },
        Op::Dec => a >> b,
        Op::Nop => 0,
    }
}
pub machine Gas {
    tapes { gas: U64 }
    rule burn(n: U64) {
        gas: g => if (g > 10) { g / n } else { g },
    } where {
        requires n != 0;
        requires g >= n;
    }
    rule refill() {
        gas: _ => 100,
    }
}
";

    fn records() -> (CoverageSchema, Vec<BranchRecord>) {
        let core = crate::lang::elaborate_spec(SPEC).expect("elaborate");
        (CoverageSchema::from_program(&core), branch_records(&core))
    }

    #[test]
    fn branch_ids_round_trip_and_cover_the_schema() {
        let (schema, records) = records();
        let ids: BTreeSet<&str> = records.iter().map(|b| b.id.as_str()).collect();
        for id in [
            "fn_if::apply#1::then",
            "fn_arm::apply#0::0_Inc",
            "prim::fn::apply#0::div::ok",
            "prim::fn::apply#1::rem::trap",
            "prim::fn::apply#2::shr::trap",
            "rule::Gas::burn",
            "rule::Gas::burn::reject",
            "rule::Gas::refill",
            "if::rule::Gas::burn#0::else",
            "prim::rule::Gas::burn#0::div::ok",
            "prim::rule::Gas::burn#0::div::trap",
        ] {
            assert!(ids.contains(id), "{id} missing from {ids:?}");
        }
        assert!(!ids.contains("rule::Gas::refill::reject"));
        for id in &ids {
            let parsed = ObligationId::parse(id).unwrap_or_else(|| panic!("{id} does not parse"));
            assert_eq!(parsed.to_string(), *id);
        }
        for b in &schema.branches {
            assert!(ids.contains(b.obligation_id.as_str()), "{b:?}");
        }
        for r in &schema.rules {
            assert!(ids.contains(r.obligation_id.as_str()), "{r:?}");
        }
        for id in schema.obligations_for_config(&CoverageConfig {
            depth: 2,
            ..CoverageConfig::default()
        }) {
            let parsed = ObligationId::parse(&id).unwrap_or_else(|| panic!("{id} does not parse"));
            assert_eq!(parsed.to_string(), id);
        }
    }

    #[test]
    fn local_branches_are_the_records_without_an_obligation() {
        let (schema, records) = records();
        let records: BTreeSet<&str> = records
            .iter()
            .filter(|b| !matches!(b.kind, BranchKind::RuleFire | BranchKind::RuleReject))
            .map(|b| b.id.as_str())
            .collect();
        let schema_ids: BTreeSet<&str> = schema
            .branches
            .iter()
            .map(|b| b.obligation_id.as_str())
            .chain(schema.local_branches.iter().map(String::as_str))
            .collect();
        assert_eq!(records, schema_ids);
        let obligations = schema.obligations_for_config(&CoverageConfig {
            depth: 2,
            ..CoverageConfig::default()
        });
        assert!(schema.local_branches.iter().all(|id| !obligations.contains(id)));
    }

    #[test]
    fn collector_records_local_sites_under_record_ids() {
        let core = crate::lang::elaborate_spec(SPEC).expect("elaborate");
        let ids: BTreeSet<String> = branch_records(&core).into_iter().map(|b| b.id).collect();
        let mut cov = RichCoverageCollector::new(CoverageSchema::from_program(&core));
        let burn = core.machines[0]
            .rules
            .iter()
            .find(|r| r.name == "burn")
            .expect("burn");
        let after = burn.diffs[0].after.as_ref().expect("after");
        let Expr::If { then_br, .. } = after else {
            panic!("{after:?}")
        };
        cov.record_if_branch(after, true);
        assert!(cov.into_summary().branch_hits.is_empty());
        let rid = cov.begin_rule_match("Gas", "burn");
        cov.index_rule(rid, "Gas", burn);
        assert_eq!(cov.prim_at(then_br), Some(PrimOp::Div));
        cov.record_if_branch(after, true);
        cov.record_prim(then_br, false);
        cov.record_prim(then_br, true);
        let hits = cov.into_summary().branch_hits;
        assert_eq!(
            hits.keys().map(String::as_str).collect::<Vec<_>>(),
            [
                "if::rule::Gas::burn#0::then",
                "prim::rule::Gas::burn#0::div::ok",
                "prim::rule::Gas::burn#0::div::trap",
            ]
        );
        assert!(hits.keys().all(|id| ids.contains(id)));
    }

    #[test]
    fn rule_reject_records_carry_facts() {
        let (_, records) = records();
        let reject = records
            .iter()
            .find(|b| b.kind == BranchKind::RuleReject)
            .expect("reject");
        assert!(
            matches!(reject.facts.as_slice(), [PathFact::Rejects(guards)] if guards.len() == 2),
            "{:?}",
            reject.facts
        );
    }

    #[test]
    fn parse_rejects_non_canonical_branch_ids() {
        for id in [
            "rule::Gas::burn::fire",
            "fn_if::f#0::maybe",
            "fn_if::f#00::then",
            "fn_if::f#+1::then",
            "fn_arm::f#0::Inc",
            "if::Gas::burn#0::then",
            "arm::rule::Gas::burn#0::x",
            "prim::fn::f#0::add::ok",
            "prim::fn::f#0::div",
            "prim::fn::f#0::div::fail",
            "prim::fn_if::f#0::div::ok",
        ] {
            assert_eq!(ObligationId::parse(id), None, "{id}");
        }
    }

    #[test]
    fn hit_branch_ids_separate_commits_rejects_and_primitive_outcomes() {
        let ok = "prim::fn::apply#0::div::ok";
        let rich = RichCaseCoverage {
            rule_matched: BTreeMap::from([("M::a".to_owned(), 2), ("M::b".to_owned(), 1)]),
            rule_fired: BTreeMap::from([("M::a".to_owned(), 2)]),
            branch_hits: BTreeMap::from([
                (ok.to_owned(), 1),
                ("prim::fn::apply#0::div::trap".to_owned(), 0),
            ]),
            ..RichCaseCoverage::default()
        };
        assert_eq!(
            rich.hit_branch_ids(),
            BTreeSet::from([
                ok.to_owned(),
                "rule::M::a".to_owned(),
                "rule::M::b::reject".to_owned()
            ])
        );
    }
}
