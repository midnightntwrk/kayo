#![forbid(unsafe_code)]
//! Normative cross-leg limits and leg-local host resource budgets.
//!
//! Two classes of limit exist, and they must never be mixed:
//!
//! - [`NormativeLimits`] are part of the language semantics.
//!   Every leg (`CoreEval`, native, KORE, Lean, self-hosted, IR) enforces them identically,
//!   and exhaustion produces the canonical reason strings of [`NormativeExhaustion`].
//!   They are keyed in cache digests.
//! - [`HostBudgetLimits`] protect the host process.
//!   They are leg-local, their exhaustion ([`BudgetError`]) grades inconclusive and never as a
//!   cross-leg disagreement, and they are tracked at runtime by [`Budget`].
//!
//! The crate has no non-`std` dependency (the optional `serde` feature adds derives) and is
//! `wasm32`-safe: wall-clock deadlines are inert on `wasm32`.

mod budget;
mod limits;

pub use budget::{Budget, BudgetError, BudgetKind, BytesReservation, DepthGuard, cow_mut};
pub use limits::{
    CALL_DEPTH_LIMIT_REASON_PREFIX, CALL_FUEL_EXHAUSTED_REASON, FUEL_EXHAUSTED_REASON_PREFIX,
    HostBudgetLimits, NormativeExhaustion, NormativeLimits, ResourceLimits,
};
