//! Normative cross-leg limits and host budget limit values.

use std::fmt;

/// Reason string reported when call fuel is exhausted.
pub const CALL_FUEL_EXHAUSTED_REASON: &str = "call-fuel-exhausted";

/// Prefix of the reason string `fuel-exhausted:<machine_steps>`.
pub const FUEL_EXHAUSTED_REASON_PREFIX: &str = "fuel-exhausted:";

/// Prefix of the reason string `call-depth-limit:<call_depth>`.
pub const CALL_DEPTH_LIMIT_REASON_PREFIX: &str = "call-depth-limit:";

/// Semantic resource limits that every leg must enforce identically.
///
/// Exhausting one of these limits is an `Incomplete` outcome with a canonical reason string
/// ([`NormativeExhaustion`]); because every leg reports the same string, it can never cause a
/// cross-leg disagreement. These limits are keyed in cache digests ([`Self::canonical_bytes`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[cfg_attr(
    feature = "serde",
    derive(serde::Serialize, serde::Deserialize),
    serde(default, deny_unknown_fields)
)]
pub struct NormativeLimits {
    /// Maximum machine steps before `fuel-exhausted:<machine_steps>`.
    pub machine_steps: u64,
    /// Maximum non-tail call depth before `call-depth-limit:<call_depth>`.
    pub call_depth: usize,
    /// Maximum function calls and `List::fold` elements, one unit each, before `call-fuel-exhausted`.
    ///
    /// Each iteration of a self tail call is a function call.
    pub call_fuel: u64,
}

/// Name used by the cross-leg blueprints for [`NormativeLimits`].
pub type ResourceLimits = NormativeLimits;

impl NormativeLimits {
    /// Default [`Self::machine_steps`].
    pub const DEFAULT_MACHINE_STEPS: u64 = 200_000;
    /// Default [`Self::call_depth`].
    pub const DEFAULT_CALL_DEPTH: usize = 512;
    /// Default [`Self::call_fuel`].
    pub const DEFAULT_CALL_FUEL: u64 = 100_000;

    /// The normative defaults shared by every leg.
    pub const DEFAULT: Self = Self {
        machine_steps: Self::DEFAULT_MACHINE_STEPS,
        call_depth: Self::DEFAULT_CALL_DEPTH,
        call_fuel: Self::DEFAULT_CALL_FUEL,
    };

    /// Returns the canonical reason for machine-step exhaustion (`fuel-exhausted:<N>`).
    #[must_use]
    pub fn fuel_exhausted_reason(&self) -> String {
        NormativeExhaustion::MachineSteps(self.machine_steps).to_string()
    }

    /// Returns the canonical reason for call-depth exhaustion (`call-depth-limit:<N>`).
    #[must_use]
    pub fn call_depth_limit_reason(&self) -> String {
        NormativeExhaustion::CallDepth(self.call_depth).to_string()
    }

    /// Returns the canonical reason for call-fuel exhaustion (`call-fuel-exhausted`).
    #[must_use]
    pub const fn call_fuel_exhausted_reason(&self) -> &'static str {
        CALL_FUEL_EXHAUSTED_REASON
    }

    /// Returns the fixed-width little-endian encoding
    /// `machine_steps ‖ call_depth as u64 ‖ call_fuel` used when keying caches.
    #[must_use]
    pub fn canonical_bytes(&self) -> [u8; 24] {
        let depth = u64::try_from(self.call_depth).unwrap_or(u64::MAX);
        let mut out = [0_u8; 24];
        out[..8].copy_from_slice(&self.machine_steps.to_le_bytes());
        out[8..16].copy_from_slice(&depth.to_le_bytes());
        out[16..].copy_from_slice(&self.call_fuel.to_le_bytes());
        out
    }
}

impl Default for NormativeLimits {
    fn default() -> Self {
        Self::DEFAULT
    }
}

/// A normative limit that was exhausted, rendered with its canonical reason string.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NormativeExhaustion {
    /// `fuel-exhausted:<machine_steps>`.
    MachineSteps(u64),
    /// `call-depth-limit:<call_depth>`.
    CallDepth(usize),
    /// `call-fuel-exhausted`.
    CallFuel,
}

impl NormativeExhaustion {
    /// Parses a canonical reason string; returns `None` for any non-canonical spelling.
    #[must_use]
    pub fn parse(reason: &str) -> Option<Self> {
        if reason == CALL_FUEL_EXHAUSTED_REASON {
            return Some(Self::CallFuel);
        }
        if let Some(n) = reason.strip_prefix(FUEL_EXHAUSTED_REASON_PREFIX) {
            return parse_canonical_decimal(n).map(Self::MachineSteps);
        }
        if let Some(n) = reason.strip_prefix(CALL_DEPTH_LIMIT_REASON_PREFIX) {
            return parse_canonical_decimal(n)
                .and_then(|n| usize::try_from(n).ok())
                .map(Self::CallDepth);
        }
        None
    }
}

impl fmt::Display for NormativeExhaustion {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MachineSteps(n) => write!(f, "{FUEL_EXHAUSTED_REASON_PREFIX}{n}"),
            Self::CallDepth(n) => write!(f, "{CALL_DEPTH_LIMIT_REASON_PREFIX}{n}"),
            Self::CallFuel => f.write_str(CALL_FUEL_EXHAUSTED_REASON),
        }
    }
}

fn parse_canonical_decimal(text: &str) -> Option<u64> {
    let canonical = !text.is_empty()
        && text.bytes().all(|b| b.is_ascii_digit())
        && (text == "0" || !text.starts_with('0'));
    if canonical { text.parse().ok() } else { None }
}

/// Leg-local host protection limits.
///
/// Exhausting one of these limits grades `Incomplete(Budget(kind))`, which is inconclusive and
/// never a cross-leg disagreement. All fields except [`Self::wall_deadline_ms`] are
/// deterministic and keyed ([`Self::canonical_bytes`]); the wall deadline is never keyed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[cfg_attr(
    feature = "serde",
    derive(serde::Serialize, serde::Deserialize),
    serde(default, deny_unknown_fields)
)]
pub struct HostBudgetLimits {
    /// Maximum post-desugar AST nesting depth.
    pub ast_depth: usize,
    /// Maximum bytes charged for value and buffer growth.
    pub max_bytes: usize,
    /// Maximum 64-bit limbs of a single integer result.
    pub max_limbs: usize,
    /// Maximum constant-evaluation steps.
    pub const_steps: u64,
    /// Maximum host work units (limb arithmetic, expansion, search); separate from call fuel.
    pub work_steps: u64,
    /// Optional wall-clock deadline in milliseconds, measured from [`crate::Budget::new`].
    pub wall_deadline_ms: Option<u64>,
}

impl HostBudgetLimits {
    /// Default [`Self::ast_depth`], equal to the parser's `MAX_PARSE_DEPTH`.
    pub const DEFAULT_AST_DEPTH: usize = 256;
    /// Default [`Self::max_bytes`] (128 MiB).
    pub const DEFAULT_MAX_BYTES: usize = 128 * 1024 * 1024;
    /// Default [`Self::max_limbs`] (`2^24` bits, equal to the hooks' integer result bit limit).
    pub const DEFAULT_MAX_LIMBS: usize = 262_144;
    /// Default [`Self::const_steps`].
    pub const DEFAULT_CONST_STEPS: u64 = 100_000;
    /// Default [`Self::work_steps`].
    pub const DEFAULT_WORK_STEPS: u64 = 1_000_000;

    /// The default host budget, without a wall deadline.
    pub const DEFAULT: Self = Self {
        ast_depth: Self::DEFAULT_AST_DEPTH,
        max_bytes: Self::DEFAULT_MAX_BYTES,
        max_limbs: Self::DEFAULT_MAX_LIMBS,
        const_steps: Self::DEFAULT_CONST_STEPS,
        work_steps: Self::DEFAULT_WORK_STEPS,
        wall_deadline_ms: None,
    };

    /// Returns a copy with the given wall deadline.
    #[must_use]
    pub const fn with_wall_deadline_ms(mut self, deadline_ms: Option<u64>) -> Self {
        self.wall_deadline_ms = deadline_ms;
        self
    }

    /// Returns a copy without a wall deadline, as required by static checker passes.
    #[must_use]
    pub const fn without_deadline(self) -> Self {
        self.with_wall_deadline_ms(None)
    }

    /// Returns the fixed-width little-endian encoding of every deterministic field
    /// (`ast_depth ‖ max_bytes ‖ max_limbs ‖ const_steps ‖ work_steps`), excluding
    /// [`Self::wall_deadline_ms`].
    #[must_use]
    pub fn canonical_bytes(&self) -> [u8; 40] {
        let Self {
            ast_depth,
            max_bytes,
            max_limbs,
            const_steps,
            work_steps,
            wall_deadline_ms: _,
        } = *self;
        let widen = |v: usize| u64::try_from(v).unwrap_or(u64::MAX);
        let mut out = [0_u8; 40];
        let (chunks, _) = out.as_chunks_mut::<8>();
        for (slot, value) in chunks.iter_mut().zip([
            widen(ast_depth),
            widen(max_bytes),
            widen(max_limbs),
            const_steps,
            work_steps,
        ]) {
            *slot = value.to_le_bytes();
        }
        out
    }
}

impl Default for HostBudgetLimits {
    fn default() -> Self {
        Self::DEFAULT
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn normative_defaults_and_reasons() {
        let limits = NormativeLimits::default();
        assert_eq!(limits.machine_steps, 200_000);
        assert_eq!(limits.call_depth, 512);
        assert_eq!(limits.call_fuel, 100_000);
        assert_eq!(limits.fuel_exhausted_reason(), "fuel-exhausted:200000");
        assert_eq!(limits.call_depth_limit_reason(), "call-depth-limit:512");
        assert_eq!(limits.call_fuel_exhausted_reason(), "call-fuel-exhausted");
    }

    #[test]
    fn normative_reasons_roundtrip_and_reject_noncanonical() {
        for reason in [
            NormativeExhaustion::MachineSteps(8),
            NormativeExhaustion::CallDepth(16),
            NormativeExhaustion::CallFuel,
            NormativeExhaustion::MachineSteps(0),
        ] {
            assert_eq!(NormativeExhaustion::parse(&reason.to_string()), Some(reason));
        }
        for bad in [
            "fuel-exhausted:",
            "fuel-exhausted:08",
            "fuel-exhausted:+8",
            "fuel-exhausted:8 ",
            "call-depth-limit:-1",
            "call-fuel-exhausted:1",
            "machine-step-limit",
        ] {
            assert_eq!(NormativeExhaustion::parse(bad), None, "{bad}");
        }
    }

    #[test]
    fn canonical_bytes_are_field_sensitive() {
        let base = NormativeLimits::DEFAULT.canonical_bytes();
        let bumped = NormativeLimits {
            call_fuel: 1,
            ..NormativeLimits::DEFAULT
        };
        assert_ne!(base, bumped.canonical_bytes());
        assert_eq!(&base[..8], &200_000_u64.to_le_bytes());
    }

    #[test]
    fn host_canonical_bytes_ignore_wall_deadline() {
        let a = HostBudgetLimits::DEFAULT;
        let b = a.with_wall_deadline_ms(Some(5));
        assert_eq!(a.canonical_bytes(), b.canonical_bytes());
        let c = HostBudgetLimits {
            work_steps: 7,
            ..HostBudgetLimits::DEFAULT
        };
        assert_ne!(a.canonical_bytes(), c.canonical_bytes());
        assert_eq!(b.without_deadline(), a);
    }

    #[test]
    fn host_defaults_keep_work_separate_from_call_fuel() {
        let host = HostBudgetLimits::default();
        assert_eq!(host.ast_depth, 256);
        assert_eq!(host.max_bytes, 128 * 1024 * 1024);
        assert_eq!(host.const_steps, 100_000);
        assert_eq!(host.work_steps, 1_000_000);
        assert_eq!(host.wall_deadline_ms, None);
        assert_ne!(host.work_steps, NormativeLimits::DEFAULT.call_fuel);
    }
}
