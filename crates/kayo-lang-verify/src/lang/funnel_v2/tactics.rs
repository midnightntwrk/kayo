//! `BV0`–`BV3` bit-vector tactic routing for per-rule refinement obligations.
//!
//! `bv_decide` and `native_decide` are never accepted as proofs: `bv_decide` may run only as an
//! untrusted SAT oracle whose LRAT certificate is replayed by the reflective `KayoLRAT` checker
//! under `decide +kernel`.

use std::fmt;

use serde::{Deserialize, Serialize};

/// Tactics and constants that must never appear in an accepted proof script.
pub const BANNED_PROOF_TACTICS: [&str; 6] = [
    "bv_decide",
    "native_decide",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
    "sorryAx",
    "implemented_by",
];

/// Bit-vector proof tier.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum BvTier {
    /// Finite input domain of at most [`BV0_MAX_INPUT_BITS`] bits: kernel `decide +kernel`.
    Bv0Decide,
    /// Linear arithmetic without bitwise operators: `bv_omega` (Presburger via `toNat`).
    Bv1Omega,
    /// Linear bitwise / shift reasoning up to 64 bits: `bv_normalize` rewriting then `omega`.
    Bv2Normalize,
    /// Nonlinear or wide obligations: untrusted SAT + `KayoLRAT` replay under `decide +kernel`.
    Bv3KayoLrat,
}

/// Largest total input width routed to [`BvTier::Bv0Decide`].
pub const BV0_MAX_INPUT_BITS: u32 = 8;

impl BvTier {
    /// Canonical tactic emitted for this tier.
    #[must_use]
    pub const fn tactic(self) -> &'static str {
        match self {
            Self::Bv0Decide => "decide +kernel",
            Self::Bv1Omega => "bv_omega",
            Self::Bv2Normalize => "bv_normalize <;> omega",
            Self::Bv3KayoLrat => "exact KayoLRAT.sound (prf := cert) (by decide +kernel)",
        }
    }
}

/// Bit-vector shape of one obligation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct BvProfile {
    /// Total width of all free inputs in bits.
    pub input_bits: u32,
    /// Widest bit-vector in the obligation.
    pub max_width: u32,
    /// Uses `*`, `/`, `%` between two non-constant operands.
    pub nonlinear: bool,
    /// Uses bitwise operators or shifts.
    pub bitwise: bool,
}

/// Routes an obligation to its tier.
#[must_use]
pub const fn route_bv_obligation(p: &BvProfile) -> BvTier {
    if p.input_bits <= BV0_MAX_INPUT_BITS {
        BvTier::Bv0Decide
    } else if !p.nonlinear && !p.bitwise {
        BvTier::Bv1Omega
    } else if !p.nonlinear && p.max_width <= 64 {
        BvTier::Bv2Normalize
    } else {
        BvTier::Bv3KayoLrat
    }
}

/// Proof term replaying an LRAT certificate `proof` of the CNF `cnf` through `KayoLRAT`.
#[must_use]
pub fn kayo_lrat_replay_term(cnf: &str, proof: &str) -> String {
    format!("KayoLRAT.sound (db := {cnf}) (prf := {proof}) (by decide +kernel)")
}

/// Why a tactic script is rejected.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum TacticViolation {
    /// A banned tactic or constant.
    Banned {
        /// Offending token.
        token: String,
    },
    /// `decide +native` (compiler-trusting evaluation).
    NativeDecide,
    /// A [`BvTier::Bv3KayoLrat`] obligation not closed by `KayoLRAT` replay under
    /// `decide +kernel`.
    MissingLratReplay,
}

impl fmt::Display for TacticViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Banned { token } => write!(f, "banned tactic/constant `{token}`"),
            Self::NativeDecide => f.write_str("banned `decide +native`"),
            Self::MissingLratReplay => f.write_str(
                "BV3 obligation must replay a SAT certificate via `KayoLRAT.sound` under `decide +kernel`",
            ),
        }
    }
}

fn strip_line_comments(script: &str) -> String {
    script
        .lines()
        .map(|l| l.split_once("--").map_or(l, |(code, _)| code))
        .collect::<Vec<_>>()
        .join("\n")
}

/// Checks `script` against the banned set and the tier's closing discipline.
///
/// # Errors
///
/// Returns the first violation.
pub fn check_tactic_script(script: &str, tier: BvTier) -> Result<(), TacticViolation> {
    let code = strip_line_comments(script);
    for tok in code
        .split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '.'))
        .filter(|t| !t.is_empty())
    {
        let leaf = tok.rsplit('.').next().unwrap_or(tok);
        if let Some(b) = BANNED_PROOF_TACTICS
            .iter()
            .find(|b| tok == **b || (!b.contains('.') && leaf == **b))
        {
            return Err(TacticViolation::Banned {
                token: (*b).to_owned(),
            });
        }
    }
    let squashed: String = code.split_whitespace().collect::<Vec<_>>().join(" ");
    if squashed.contains("decide +native") || squashed.contains("decide (config := { native") {
        return Err(TacticViolation::NativeDecide);
    }
    if tier == BvTier::Bv3KayoLrat
        && !(squashed.contains("KayoLRAT.sound") && squashed.contains("decide +kernel"))
    {
        return Err(TacticViolation::MissingLratReplay);
    }
    Ok(())
}
