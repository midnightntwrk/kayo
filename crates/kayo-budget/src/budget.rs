//! Runtime tracker for [`HostBudgetLimits`].

use std::fmt;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
#[cfg(not(target_arch = "wasm32"))]
use std::time::{Duration, Instant};

use crate::HostBudgetLimits;

/// Work units between two wall-deadline polls in [`Budget::charge_work`] and
/// [`Budget::charge_const_steps`].
const DEADLINE_POLL_INTERVAL: u64 = 4096;

/// The host budget dimension that was exhausted.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(
    feature = "serde",
    derive(serde::Serialize, serde::Deserialize),
    serde(rename_all = "kebab-case")
)]
pub enum BudgetKind {
    /// [`HostBudgetLimits::ast_depth`].
    AstDepth,
    /// [`HostBudgetLimits::max_bytes`].
    Bytes,
    /// [`HostBudgetLimits::max_limbs`].
    Limbs,
    /// [`HostBudgetLimits::const_steps`].
    ConstSteps,
    /// [`HostBudgetLimits::work_steps`].
    WorkSteps,
    /// [`HostBudgetLimits::wall_deadline_ms`].
    Deadline,
}

impl BudgetKind {
    /// Every kind in declaration order.
    pub const ALL: [Self; 6] = [
        Self::AstDepth,
        Self::Bytes,
        Self::Limbs,
        Self::ConstSteps,
        Self::WorkSteps,
        Self::Deadline,
    ];

    /// Returns the stable kebab-case code of this kind.
    #[must_use]
    pub const fn code(self) -> &'static str {
        match self {
            Self::AstDepth => "ast-depth",
            Self::Bytes => "bytes",
            Self::Limbs => "limbs",
            Self::ConstSteps => "const-steps",
            Self::WorkSteps => "work-steps",
            Self::Deadline => "deadline",
        }
    }

    /// Returns `false` only for [`Self::Deadline`], whose exhaustion depends on wall-clock time.
    #[must_use]
    pub const fn is_deterministic(self) -> bool {
        !matches!(self, Self::Deadline)
    }
}

impl fmt::Display for BudgetKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.code())
    }
}

/// A host budget was exhausted; graded `Incomplete(Budget(kind))`, never a disagreement.
///
/// `requested` is the total the failing charge would have reached and `limit` the configured
/// bound. For [`BudgetKind::Deadline`] both fields carry the configured deadline in milliseconds.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
pub struct BudgetError {
    /// Exhausted dimension.
    pub kind: BudgetKind,
    /// Total the failing charge would have reached.
    pub requested: u64,
    /// Configured bound.
    pub limit: u64,
}

impl BudgetError {
    /// Returns the canonical incomplete reason `budget:<kind>`.
    #[must_use]
    pub fn reason(&self) -> String {
        format!("budget:{}", self.kind.code())
    }
}

impl fmt::Display for BudgetError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "host budget `{}` exhausted: requested {}, limit {}",
            self.kind, self.requested, self.limit
        )
    }
}

impl std::error::Error for BudgetError {}

/// Thread-safe runtime tracker for one evaluation's [`HostBudgetLimits`].
///
/// Every charge is deterministic in its arguments; only [`BudgetKind::Deadline`] depends on the
/// wall clock, and a budget built with [`Budget::static_only`] never has a deadline.
#[derive(Debug)]
pub struct Budget {
    limits: HostBudgetLimits,
    bytes_used: AtomicUsize,
    work_used: AtomicU64,
    const_used: AtomicU64,
    depth: AtomicUsize,
    #[cfg(not(target_arch = "wasm32"))]
    deadline: Option<Instant>,
}

impl Budget {
    /// Creates a budget whose wall deadline (if any) starts now.
    ///
    /// On `wasm32` the wall deadline is inert.
    #[must_use]
    pub fn new(limits: HostBudgetLimits) -> Self {
        #[cfg(not(target_arch = "wasm32"))]
        let deadline = limits
            .wall_deadline_ms
            .and_then(|ms| Instant::now().checked_add(Duration::from_millis(ms)));
        Self {
            limits,
            bytes_used: AtomicUsize::new(0),
            work_used: AtomicU64::new(0),
            const_used: AtomicU64::new(0),
            depth: AtomicUsize::new(0),
            #[cfg(not(target_arch = "wasm32"))]
            deadline,
        }
    }

    /// Creates a budget without a wall deadline, so outcomes never depend on time.
    ///
    /// Static checker passes must use this constructor.
    #[must_use]
    pub fn static_only(limits: HostBudgetLimits) -> Self {
        Self::new(limits.without_deadline())
    }

    /// Returns the configured limits.
    #[must_use]
    pub const fn limits(&self) -> &HostBudgetLimits {
        &self.limits
    }

    /// Returns `true` when a wall deadline is armed.
    #[must_use]
    pub const fn has_deadline(&self) -> bool {
        #[cfg(not(target_arch = "wasm32"))]
        {
            self.deadline.is_some()
        }
        #[cfg(target_arch = "wasm32")]
        {
            false
        }
    }

    /// Returns the bytes currently charged.
    #[must_use]
    pub fn bytes_used(&self) -> usize {
        self.bytes_used.load(Ordering::Relaxed)
    }

    /// Returns the work units charged so far.
    #[must_use]
    pub fn work_used(&self) -> u64 {
        self.work_used.load(Ordering::Relaxed)
    }

    /// Returns the constant-evaluation steps charged so far.
    #[must_use]
    pub fn const_steps_used(&self) -> u64 {
        self.const_used.load(Ordering::Relaxed)
    }

    /// Returns the current nesting depth held by live [`DepthGuard`]s.
    #[must_use]
    pub fn depth(&self) -> usize {
        self.depth.load(Ordering::Relaxed)
    }

    /// Charges `n` bytes permanently, before the caller allocates them.
    ///
    /// # Errors
    /// Returns [`BudgetKind::Bytes`] when the total would exceed [`HostBudgetLimits::max_bytes`];
    /// nothing is charged in that case.
    pub fn charge_bytes(&self, n: usize) -> Result<(), BudgetError> {
        charge_usize(&self.bytes_used, n, self.limits.max_bytes, BudgetKind::Bytes).map(drop)
    }

    /// Charges `n` bytes for the lifetime of the returned reservation.
    ///
    /// Dropping the reservation releases the bytes; [`BytesReservation::commit`] keeps them.
    ///
    /// # Errors
    /// Returns [`BudgetKind::Bytes`] when the total would exceed [`HostBudgetLimits::max_bytes`].
    pub fn reserve_bytes(&self, n: usize) -> Result<BytesReservation<'_>, BudgetError> {
        self.charge_bytes(n)?;
        Ok(BytesReservation {
            budget: self,
            bytes: n,
        })
    }

    /// Releases up to `n` previously charged bytes (saturating at zero).
    pub fn release_bytes(&self, n: usize) {
        let mut used = self.bytes_used.load(Ordering::Relaxed);
        while let Err(next) = self.bytes_used.compare_exchange_weak(
            used,
            used.saturating_sub(n),
            Ordering::Relaxed,
            Ordering::Relaxed,
        ) {
            used = next;
        }
    }

    /// Charges `additional * size_of::<T>()` bytes, then reserves exactly `additional` more
    /// elements in `vec` without aborting on allocation failure.
    ///
    /// The charge depends only on the arguments, never on the vector's current capacity.
    ///
    /// # Errors
    /// Returns [`BudgetKind::Bytes`] when the byte count overflows, exceeds the budget, or the
    /// allocator refuses the reservation; nothing stays charged in that case.
    pub fn try_reserve_vec<T>(&self, vec: &mut Vec<T>, additional: usize) -> Result<(), BudgetError> {
        let limit = widen(self.limits.max_bytes);
        let bytes = additional
            .checked_mul(size_of::<T>())
            .ok_or(BudgetError {
                kind: BudgetKind::Bytes,
                requested: u64::MAX,
                limit,
            })?;
        let reservation = self.reserve_bytes(bytes)?;
        vec.try_reserve_exact(additional).map_err(|_| BudgetError {
            kind: BudgetKind::Bytes,
            requested: widen(bytes),
            limit,
        })?;
        reservation.commit();
        Ok(())
    }

    /// Charges `n` host work units (limb arithmetic, expansion, search).
    ///
    /// The wall deadline is polled whenever the counter crosses a multiple of 4096.
    ///
    /// # Errors
    /// Returns [`BudgetKind::WorkSteps`] when the total would exceed
    /// [`HostBudgetLimits::work_steps`], or [`BudgetKind::Deadline`] when the deadline passed.
    pub fn charge_work(&self, n: u64) -> Result<(), BudgetError> {
        let prev = charge_u64(
            &self.work_used,
            n,
            self.limits.work_steps,
            BudgetKind::WorkSteps,
        )?;
        self.poll_deadline(prev, n)
    }

    /// Charges `n` constant-evaluation steps.
    ///
    /// # Errors
    /// Returns [`BudgetKind::ConstSteps`] when the total would exceed
    /// [`HostBudgetLimits::const_steps`], or [`BudgetKind::Deadline`] when the deadline passed.
    pub fn charge_const_steps(&self, n: u64) -> Result<(), BudgetError> {
        let prev = charge_u64(
            &self.const_used,
            n,
            self.limits.const_steps,
            BudgetKind::ConstSteps,
        )?;
        self.poll_deadline(prev, n)
    }

    /// Checks a computed upper bound on the limbs of one integer result.
    ///
    /// This is a per-result bound, not a cumulative counter; callers charge the work of the
    /// operation separately through [`Self::charge_work`].
    ///
    /// # Errors
    /// Returns [`BudgetKind::Limbs`] when `result_limbs` exceeds [`HostBudgetLimits::max_limbs`].
    pub fn charge_limbs(&self, result_limbs: usize) -> Result<(), BudgetError> {
        if result_limbs > self.limits.max_limbs {
            return Err(BudgetError {
                kind: BudgetKind::Limbs,
                requested: widen(result_limbs),
                limit: widen(self.limits.max_limbs),
            });
        }
        Ok(())
    }

    /// Enters one nesting level; the returned guard leaves it on drop.
    ///
    /// # Errors
    /// Returns [`BudgetKind::AstDepth`] when the depth would exceed
    /// [`HostBudgetLimits::ast_depth`].
    pub fn enter_depth(&self) -> Result<DepthGuard<'_>, BudgetError> {
        charge_usize(&self.depth, 1, self.limits.ast_depth, BudgetKind::AstDepth)?;
        Ok(DepthGuard { budget: self })
    }

    /// Checks the wall deadline.
    ///
    /// # Errors
    /// Returns [`BudgetKind::Deadline`] once the deadline has passed.
    pub fn check_deadline(&self) -> Result<(), BudgetError> {
        #[cfg(not(target_arch = "wasm32"))]
        if let Some(deadline) = self.deadline
            && Instant::now() >= deadline
        {
            let ms = self.limits.wall_deadline_ms.unwrap_or(0);
            return Err(BudgetError {
                kind: BudgetKind::Deadline,
                requested: ms,
                limit: ms,
            });
        }
        Ok(())
    }

    fn poll_deadline(&self, prev: u64, n: u64) -> Result<(), BudgetError> {
        let next = prev.saturating_add(n);
        if prev / DEADLINE_POLL_INTERVAL != next / DEADLINE_POLL_INTERVAL {
            self.check_deadline()?;
        }
        Ok(())
    }
}

/// Bytes charged by [`Budget::reserve_bytes`], released on drop unless committed.
#[must_use = "dropping a BytesReservation immediately releases its bytes"]
#[derive(Debug)]
pub struct BytesReservation<'a> {
    budget: &'a Budget,
    bytes: usize,
}

impl BytesReservation<'_> {
    /// Returns the reserved byte count.
    #[must_use]
    pub const fn bytes(&self) -> usize {
        self.bytes
    }

    /// Keeps the bytes charged permanently.
    pub fn commit(mut self) {
        self.bytes = 0;
    }
}

impl Drop for BytesReservation<'_> {
    fn drop(&mut self) {
        if self.bytes > 0 {
            self.budget.release_bytes(self.bytes);
        }
    }
}

/// One nesting level held by [`Budget::enter_depth`], left on drop.
#[must_use = "dropping a DepthGuard immediately leaves the nesting level"]
#[derive(Debug)]
pub struct DepthGuard<'a> {
    budget: &'a Budget,
}

impl Drop for DepthGuard<'_> {
    fn drop(&mut self) {
        self.budget.depth.fetch_sub(1, Ordering::Relaxed);
    }
}

/// Copy-on-write access to a shared value that charges the clone to the byte budget.
///
/// When `value` is uniquely owned this is free; otherwise `clone_bytes(&*value)` bytes are
/// charged before [`Arc::make_mut`] clones it.
///
/// # Errors
/// Returns [`BudgetKind::Bytes`] when the clone would exceed the byte budget; `value` is left
/// unchanged in that case.
pub fn cow_mut<'a, T: Clone>(
    value: &'a mut Arc<T>,
    budget: &Budget,
    clone_bytes: impl FnOnce(&T) -> usize,
) -> Result<&'a mut T, BudgetError> {
    if Arc::get_mut(value).is_none() {
        budget.charge_bytes(clone_bytes(value.as_ref()))?;
    }
    Ok(Arc::make_mut(value))
}

fn widen(value: usize) -> u64 {
    u64::try_from(value).unwrap_or(u64::MAX)
}

fn charge_usize(
    counter: &AtomicUsize,
    n: usize,
    limit: usize,
    kind: BudgetKind,
) -> Result<usize, BudgetError> {
    let mut used = counter.load(Ordering::Relaxed);
    loop {
        let Some(total) = used.checked_add(n).filter(|&total| total <= limit) else {
            return Err(BudgetError {
                kind,
                requested: widen(used.saturating_add(n)),
                limit: widen(limit),
            });
        };
        match counter.compare_exchange_weak(used, total, Ordering::Relaxed, Ordering::Relaxed) {
            Ok(prev) => return Ok(prev),
            Err(next) => used = next,
        }
    }
}

fn charge_u64(counter: &AtomicU64, n: u64, limit: u64, kind: BudgetKind) -> Result<u64, BudgetError> {
    let mut used = counter.load(Ordering::Relaxed);
    loop {
        let Some(total) = used.checked_add(n).filter(|&total| total <= limit) else {
            return Err(BudgetError {
                kind,
                requested: used.saturating_add(n),
                limit,
            });
        };
        match counter.compare_exchange_weak(used, total, Ordering::Relaxed, Ordering::Relaxed) {
            Ok(prev) => return Ok(prev),
            Err(next) => used = next,
        }
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use super::*;

    fn small() -> HostBudgetLimits {
        HostBudgetLimits {
            ast_depth: 2,
            max_bytes: 100,
            max_limbs: 4,
            const_steps: 10,
            work_steps: 10,
            wall_deadline_ms: None,
        }
    }

    #[test]
    fn bytes_are_charged_released_and_committed() {
        let budget = Budget::new(small());
        budget.charge_bytes(40).expect("fits");
        {
            let r = budget.reserve_bytes(50).expect("fits");
            assert_eq!(r.bytes(), 50);
            assert_eq!(budget.bytes_used(), 90);
            let err = budget.charge_bytes(11).expect_err("over budget");
            assert_eq!(
                err,
                BudgetError {
                    kind: BudgetKind::Bytes,
                    requested: 101,
                    limit: 100
                }
            );
            assert_eq!(err.reason(), "budget:bytes");
        }
        assert_eq!(budget.bytes_used(), 40, "reservation released on drop");
        budget.reserve_bytes(10).expect("fits").commit();
        assert_eq!(budget.bytes_used(), 50, "committed reservation stays charged");
        budget.release_bytes(1_000);
        assert_eq!(budget.bytes_used(), 0);
        assert!(budget.charge_bytes(usize::MAX).is_err());
        assert_eq!(budget.bytes_used(), 0, "failed charge leaves no residue");
    }

    #[test]
    fn try_reserve_vec_charges_by_arguments_and_rolls_back() {
        let budget = Budget::new(small());
        let mut v: Vec<u64> = Vec::with_capacity(64);
        budget.try_reserve_vec(&mut v, 10).expect("80 bytes fit");
        assert_eq!(budget.bytes_used(), 80);
        assert!(v.capacity() >= 10);
        let err = budget
            .try_reserve_vec(&mut v, 3)
            .expect_err("24 more bytes exceed the budget");
        assert_eq!(err.kind, BudgetKind::Bytes);
        assert_eq!(budget.bytes_used(), 80);
        let err = budget
            .try_reserve_vec(&mut v, usize::MAX)
            .expect_err("byte count overflow");
        assert_eq!(err.requested, u64::MAX);
        assert_eq!(budget.bytes_used(), 80);
    }

    #[test]
    fn work_and_const_counters_are_independent() {
        let budget = Budget::static_only(small());
        budget.charge_work(10).expect("exactly at limit");
        let err = budget.charge_work(1).expect_err("work exhausted");
        assert_eq!((err.kind, err.requested, err.limit), (BudgetKind::WorkSteps, 11, 10));
        assert_eq!(budget.work_used(), 10);
        budget.charge_const_steps(10).expect("const counter is separate");
        let err = budget.charge_const_steps(1).expect_err("const exhausted");
        assert_eq!(err.kind, BudgetKind::ConstSteps);
        assert_eq!(budget.const_steps_used(), 10);
        assert!(budget.charge_work(u64::MAX).is_err());
    }

    #[test]
    fn limbs_are_a_per_result_bound() {
        let budget = Budget::new(small());
        budget.charge_limbs(4).expect("at limit");
        budget.charge_limbs(4).expect("not cumulative");
        let err = budget.charge_limbs(5).expect_err("over limit");
        assert_eq!((err.kind, err.requested, err.limit), (BudgetKind::Limbs, 5, 4));
    }

    #[test]
    fn depth_guards_nest_and_unwind() {
        let budget = Budget::new(small());
        let outer = budget.enter_depth().expect("depth 1");
        {
            let _inner = budget.enter_depth().expect("depth 2");
            assert_eq!(budget.depth(), 2);
            let err = budget.enter_depth().expect_err("depth 3 exceeds limit");
            assert_eq!((err.kind, err.requested), (BudgetKind::AstDepth, 3));
            assert_eq!(budget.depth(), 2);
        }
        assert_eq!(budget.depth(), 1);
        drop(outer);
        assert_eq!(budget.depth(), 0);
    }

    #[test]
    fn static_only_never_has_a_deadline() {
        let limits = small().with_wall_deadline_ms(Some(0));
        let budget = Budget::static_only(limits);
        assert!(!budget.has_deadline());
        assert_eq!(budget.limits().wall_deadline_ms, None);
        budget.check_deadline().expect("no deadline");
        budget.charge_work(10).expect("no deadline poll failure");
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn expired_deadline_is_reported_by_polls() {
        let mut limits = small().with_wall_deadline_ms(Some(0));
        limits.work_steps = 100_000;
        let budget = Budget::new(limits);
        assert!(budget.has_deadline());
        let err = budget.check_deadline().expect_err("zero deadline expired");
        assert_eq!(err.kind, BudgetKind::Deadline);
        assert!(!err.kind.is_deterministic());
        budget.charge_work(4095).expect("no poll before the interval boundary");
        let err = budget.charge_work(1).expect_err("crossing 4096 polls the deadline");
        assert_eq!(err.kind, BudgetKind::Deadline);
    }

    #[test]
    fn cow_mut_charges_only_shared_clones() {
        let budget = Budget::new(small());
        let mut unique = Arc::new(vec![1_u8; 8]);
        cow_mut(&mut unique, &budget, Vec::len).expect("unique").push(2);
        assert_eq!(budget.bytes_used(), 0);

        let mut shared = Arc::new(vec![1_u8; 30]);
        let other = Arc::clone(&shared);
        cow_mut(&mut shared, &budget, Vec::len).expect("clone fits").push(2);
        assert_eq!(budget.bytes_used(), 30);
        assert_eq!(other.len(), 30);
        assert_eq!(shared.len(), 31);

        let mut big = Arc::new(vec![0_u8; 80]);
        let keep = Arc::clone(&big);
        let err = cow_mut(&mut big, &budget, Vec::len).expect_err("clone exceeds budget");
        assert_eq!(err.kind, BudgetKind::Bytes);
        assert!(Arc::ptr_eq(&big, &keep), "value unchanged on failure");
    }

    #[test]
    fn kind_codes_are_unique() {
        let mut codes: Vec<_> = BudgetKind::ALL.iter().map(|k| k.code()).collect();
        codes.sort_unstable();
        codes.dedup();
        assert_eq!(codes.len(), BudgetKind::ALL.len());
        assert!(BudgetKind::ALL[..5].iter().all(|k| k.is_deterministic()));
    }
}
