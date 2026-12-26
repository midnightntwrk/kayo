use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::HookError;
use crate::guest::{
    DEFAULT_MAX_COMPONENT_INSTANCES, DEFAULT_MAX_MEMORIES, DEFAULT_MAX_MEMORY_BYTES,
    DEFAULT_MAX_TABLE_ELEMENTS, DEFAULT_MAX_TABLES,
};
use wasmtime::{ResourceLimiter, Trap};

/// An atomic byte budget.
#[derive(Debug)]
pub(crate) struct ByteBudget {
    cap: usize,
    used: AtomicUsize,
}

impl ByteBudget {
    pub(crate) const fn new(cap: usize) -> Self {
        Self {
            cap,
            used: AtomicUsize::new(0),
        }
    }

    pub(crate) fn used(&self) -> usize {
        self.used.load(Ordering::Acquire)
    }

    pub(crate) const fn cap(&self) -> usize {
        self.cap
    }

    fn try_reserve(&self, bytes: usize) -> bool {
        self.used
            .try_update(Ordering::AcqRel, Ordering::Acquire, |used| {
                used.checked_add(bytes).filter(|total| *total <= self.cap)
            })
            .is_ok()
    }

    fn release(&self, bytes: usize) {
        self.used.fetch_sub(bytes, Ordering::AcqRel);
    }
}

/// The linear-memory account of one guest call.
///
/// Every store that serves the call (the caller's and those of linked providers it calls) charges
/// its growth here. A charge must fit both the per-call cap and the dispatcher's pool budget, so
/// neither nested providers nor concurrent calls can exceed the pool ceiling.
#[derive(Debug)]
pub(crate) struct CallAccount {
    call: ByteBudget,
    pool: Arc<ByteBudget>,
}

impl CallAccount {
    pub(crate) fn new(call_cap: usize, pool: Arc<ByteBudget>) -> Arc<Self> {
        Arc::new(Self {
            call: ByteBudget::new(call_cap),
            pool,
        })
    }

    /// An account whose only bound is `cap`.
    pub(crate) fn standalone(cap: usize) -> Arc<Self> {
        Self::new(cap, Arc::new(ByteBudget::new(cap)))
    }

    fn charge(&self, bytes: usize) -> Result<(), HookError> {
        if !self.call.try_reserve(bytes) {
            return Err(HookError::GuestResourceExhausted(format!(
                "memory request of {bytes} bytes exceeds the per-call limit ({} of {} bytes in use)",
                self.call.used(),
                self.call.cap()
            )));
        }
        if !self.pool.try_reserve(bytes) {
            self.call.release(bytes);
            return Err(HookError::GuestResourceExhausted(format!(
                "memory request of {bytes} bytes exceeds the pool-wide limit ({} of {} bytes in use)",
                self.pool.used(),
                self.pool.cap()
            )));
        }
        Ok(())
    }

    fn refund(&self, bytes: usize) {
        self.call.release(bytes);
        self.pool.release(bytes);
    }
}

/// Per-store resource limiter.
///
/// Linear memory is accounted as the sum over every memory of the store: each growth charges
/// `desired - current` against the store's [`CallAccount`], and dropping the store refunds
/// everything it charged.
pub(crate) struct GuestLimits {
    /// Ceiling of one memory, independent of the account; `None` leaves only the account.
    pub memory_bytes: Option<usize>,
    pub instances: usize,
    pub memories: usize,
    pub tables: usize,
    account: Arc<CallAccount>,
    charged: usize,
    pending: usize,
}

impl Default for GuestLimits {
    fn default() -> Self {
        Self::new(CallAccount::standalone(DEFAULT_MAX_MEMORY_BYTES))
    }
}

impl Drop for GuestLimits {
    fn drop(&mut self) {
        self.account.refund(self.charged);
    }
}

impl GuestLimits {
    /// Default instance, memory, and table counts, with memory charged to `account`.
    pub fn new(account: Arc<CallAccount>) -> Self {
        Self {
            memory_bytes: None,
            instances: DEFAULT_MAX_COMPONENT_INSTANCES,
            memories: DEFAULT_MAX_MEMORIES,
            tables: DEFAULT_MAX_TABLES,
            account,
            charged: 0,
            pending: 0,
        }
    }

    /// One instance with one memory, charged to `account`.
    pub fn single(account: Arc<CallAccount>) -> Self {
        let mut limits = Self::new(account);
        limits.instances = 1;
        limits.memories = 1;
        limits
    }

    /// Limits of an oracle store that keeps every memory of a whole script: each of the
    /// [`DEFAULT_MAX_MEMORIES`] memories may hold [`DEFAULT_MAX_MEMORY_BYTES`], and all of them
    /// together at most `DEFAULT_MAX_MEMORIES * DEFAULT_MAX_MEMORY_BYTES`.
    #[cfg(feature = "wasm-components")]
    pub fn script(tables: usize) -> Self {
        let mut limits = Self::new(CallAccount::standalone(
            DEFAULT_MAX_MEMORIES * DEFAULT_MAX_MEMORY_BYTES,
        ));
        limits.memory_bytes = Some(DEFAULT_MAX_MEMORY_BYTES);
        limits.tables = tables;
        limits
    }

    /// The call account this store charges.
    #[cfg(feature = "wasm-components")]
    pub const fn account(&self) -> &Arc<CallAccount> {
        &self.account
    }

    /// Bytes of linear memory currently charged by this store.
    #[cfg(test)]
    pub const fn charged(&self) -> usize {
        self.charged
    }
}

impl ResourceLimiter for GuestLimits {
    fn memory_growing(
        &mut self,
        current: usize,
        desired: usize,
        maximum: Option<usize>,
    ) -> wasmtime::Result<bool> {
        self.pending = 0;
        if maximum.is_some_and(|max| desired > max) {
            return Ok(false);
        }
        if let Some(limit) = self.memory_bytes
            && desired > limit
        {
            return Err(wasmtime::Error::new(HookError::GuestResourceExhausted(
                format!("memory request {desired} exceeds host limit {limit}"),
            )));
        }
        let delta = desired.saturating_sub(current);
        self.account.charge(delta).map_err(wasmtime::Error::new)?;
        self.charged += delta;
        self.pending = delta;
        Ok(true)
    }

    fn table_growing(
        &mut self,
        _: usize,
        desired: usize,
        maximum: Option<usize>,
    ) -> wasmtime::Result<bool> {
        if maximum.is_some_and(|max| desired > max) {
            return Ok(false);
        }
        if desired > DEFAULT_MAX_TABLE_ELEMENTS {
            return Err(wasmtime::Error::new(HookError::GuestResourceExhausted(
                format!("table request {desired} exceeds host limit {DEFAULT_MAX_TABLE_ELEMENTS}"),
            )));
        }
        Ok(true)
    }

    fn memory_grow_failed(&mut self, err: wasmtime::Error) -> wasmtime::Result<()> {
        let pending = std::mem::take(&mut self.pending);
        self.charged = self.charged.saturating_sub(pending);
        self.account.refund(pending);
        Err(wasmtime::Error::new(HookError::GuestResourceExhausted(
            format!("{err:#}"),
        )))
    }

    fn table_grow_failed(&mut self, err: wasmtime::Error) -> wasmtime::Result<()> {
        Err(wasmtime::Error::new(HookError::GuestResourceExhausted(
            format!("{err:#}"),
        )))
    }

    fn instances(&self) -> usize {
        self.instances
    }
    fn tables(&self) -> usize {
        self.tables
    }
    fn memories(&self) -> usize {
        self.memories
    }
}

/// Canonical-ABI violations that Wasmtime 51 reports as untyped errors although the Component
/// Model specification defines them as traps of the guest that supplied the offending value.
///
/// Only messages listed here are guest traps; every other untyped error is a host error.
pub(crate) const CANONICAL_ABI_TRAPS: &[&str] = &[
    "realloc return: beyond end of memory",
    "realloc return: result not aligned",
    "string pointer/length out of bounds of memory",
    "list pointer/length out of bounds of memory",
    "string content out-of-bounds",
    "list content out-of-bounds",
    "pointer not aligned",
    "invalid variant discriminant",
    "invalid enum discriminant",
    "invalid option discriminant",
    "invalid result discriminant",
    "invalid utf8 encoding",
    "invalid utf16 encoding",
    "unknown handle index",
    "is not a resource",
    "used with the wrong type",
    "cannot lift own resource from a borrow",
    "cannot remove owned resource while borrowed",
    "cannot remove borrowed resource while it is lent out",
    "borrow handles still remain at the end of the call",
    "pointer out of bounds of memory",
    "list pointer is not aligned",
    "map pointer is not aligned",
    "map pointer/length out of bounds of memory",
    "string pointer not aligned",
    "invalid expected discriminant",
    "out of range [0..",
];

/// Lifting a malformed `char` or `string` surfaces the standard library's decoding error.
fn is_canonical_abi_trap(cause: &(dyn std::error::Error + 'static)) -> bool {
    let message = cause.to_string();
    cause.is::<std::char::CharTryFromError>()
        || cause.is::<std::char::DecodeUtf16Error>()
        || cause.is::<std::str::Utf8Error>()
        || CANONICAL_ABI_TRAPS.iter().any(|known| message.contains(known))
}

/// Classifies a Wasmtime error.
///
/// - A [`HookError`] anywhere in the chain is returned unchanged.
/// - Fuel, stack, interrupt, and allocation traps, and store limits, are
///   [`HookError::GuestResourceExhausted`].
/// - Every other [`Trap`], and every canonical-ABI violation, is [`HookError::GuestTrap`].
/// - Everything else (signature and type mismatches, linking, configuration) is
///   [`HookError::Host`].
pub(crate) fn classify_wasmtime_error(err: &wasmtime::Error) -> HookError {
    for cause in err.chain() {
        if let Some(hook) = cause.downcast_ref::<HookError>() {
            return hook.clone();
        }
        if let Some(trap) = cause.downcast_ref::<Trap>() {
            return match trap {
                Trap::OutOfFuel
                | Trap::StackOverflow
                | Trap::Interrupt
                | Trap::AllocationTooLarge => HookError::GuestResourceExhausted(trap.to_string()),
                _ => HookError::GuestTrap(format!("{err:#}")),
            };
        }
        // Wasmtime 51 reports store counts as untyped errors before invoking the limiter.
        if cause.is::<wasmtime::OutOfMemory>()
            || cause.to_string().starts_with("resource limit exceeded:")
            || cause
                .downcast_ref::<std::io::Error>()
                .is_some_and(|e| e.kind() == std::io::ErrorKind::OutOfMemory)
        {
            return HookError::GuestResourceExhausted(format!("{err:#}"));
        }
        #[cfg(all(feature = "pooling-allocator", not(target_family = "wasm")))]
        if cause.is::<wasmtime::PoolConcurrencyLimitError>() {
            return HookError::GuestResourceExhausted(format!("{err:#}"));
        }
        if is_canonical_abi_trap(cause) {
            return HookError::GuestTrap(format!("{err:#}"));
        }
    }
    HookError::Host(format!("{err:#}"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::guest::WASM_PAGE_BYTES;

    fn pool(cap: usize) -> Arc<ByteBudget> {
        Arc::new(ByteBudget::new(cap))
    }

    #[test]
    fn growth_is_summed_across_every_memory_of_a_store() {
        let mut limits = GuestLimits::new(CallAccount::new(4 * WASM_PAGE_BYTES, pool(usize::MAX)));
        for _ in 0..4 {
            assert!(limits.memory_growing(0, WASM_PAGE_BYTES, None).expect("fits"));
        }
        assert_eq!(limits.charged(), 4 * WASM_PAGE_BYTES);
        let err = limits
            .memory_growing(0, WASM_PAGE_BYTES, None)
            .expect_err("a fifth memory exceeds the per-store sum");
        assert!(matches!(
            classify_wasmtime_error(&err),
            HookError::GuestResourceExhausted(_)
        ));
    }

    #[test]
    fn growth_charges_only_the_delta() {
        let mut limits = GuestLimits::new(CallAccount::new(3 * WASM_PAGE_BYTES, pool(usize::MAX)));
        assert!(limits.memory_growing(0, WASM_PAGE_BYTES, None).expect("1 page"));
        assert!(
            limits
                .memory_growing(WASM_PAGE_BYTES, 3 * WASM_PAGE_BYTES, None)
                .expect("grow to 3 pages")
        );
        assert_eq!(limits.charged(), 3 * WASM_PAGE_BYTES);
        assert!(!limits.memory_growing(0, 2, Some(1)).expect("declared maximum"));
        assert_eq!(limits.charged(), 3 * WASM_PAGE_BYTES);
    }

    #[test]
    fn failed_growth_is_refunded() {
        let shared = pool(2 * WASM_PAGE_BYTES);
        let mut limits = GuestLimits::new(CallAccount::new(usize::MAX, Arc::clone(&shared)));
        assert!(limits.memory_growing(0, WASM_PAGE_BYTES, None).expect("fits"));
        assert_eq!(shared.used(), WASM_PAGE_BYTES);
        assert!(limits.memory_grow_failed(wasmtime::format_err!("mmap")).is_err());
        assert_eq!(shared.used(), 0);
        assert_eq!(limits.charged(), 0);
    }

    #[test]
    fn stores_share_the_pool_and_release_it_on_drop() {
        let shared = pool(2 * WASM_PAGE_BYTES);
        let account = || CallAccount::new(usize::MAX, Arc::clone(&shared));
        let mut first = GuestLimits::new(account());
        let mut nested = GuestLimits::new(account());
        assert!(first.memory_growing(0, WASM_PAGE_BYTES, None).expect("first"));
        assert!(nested.memory_growing(0, WASM_PAGE_BYTES, None).expect("nested"));
        let mut third = GuestLimits::new(account());
        assert!(third.memory_growing(0, 1, None).is_err(), "pool exhausted");
        drop(nested);
        assert_eq!(shared.used(), WASM_PAGE_BYTES);
        assert!(third.memory_growing(0, WASM_PAGE_BYTES, None).expect("released"));
        drop(first);
        drop(third);
        assert_eq!(shared.used(), 0);
    }

    #[test]
    fn nested_stores_of_one_call_share_the_call_cap() {
        let call = CallAccount::new(WASM_PAGE_BYTES, pool(usize::MAX));
        let mut caller = GuestLimits::new(Arc::clone(&call));
        let mut provider = GuestLimits::new(Arc::clone(&call));
        assert!(caller.memory_growing(0, WASM_PAGE_BYTES, None).expect("caller"));
        assert!(provider.memory_growing(0, 1, None).is_err());
        drop(caller);
        assert!(provider.memory_growing(0, WASM_PAGE_BYTES, None).expect("refunded"));
    }

    #[test]
    fn concurrent_reservations_never_exceed_the_pool() {
        let shared = pool(8 * WASM_PAGE_BYTES);
        let peak = Arc::new(AtomicUsize::new(0));
        std::thread::scope(|scope| {
            for _ in 0..32 {
                let shared = Arc::clone(&shared);
                let peak = Arc::clone(&peak);
                scope.spawn(move || {
                    for _ in 0..50 {
                        let mut limits =
                            GuestLimits::new(CallAccount::new(usize::MAX, Arc::clone(&shared)));
                        for _ in 0..4 {
                            let _ = limits.memory_growing(0, WASM_PAGE_BYTES, None);
                            peak.fetch_max(shared.used(), Ordering::AcqRel);
                        }
                    }
                });
            }
        });
        assert!(peak.load(Ordering::Acquire) <= 8 * WASM_PAGE_BYTES);
        assert_eq!(shared.used(), 0);
    }

    #[test]
    fn unrecognized_errors_are_host_errors_not_guest_traps() {
        assert!(matches!(
            classify_wasmtime_error(&wasmtime::format_err!("type mismatch with parameters")),
            HookError::Host(_)
        ));
        assert!(matches!(
            classify_wasmtime_error(&wasmtime::Error::new(Trap::UnreachableCodeReached)),
            HookError::GuestTrap(_)
        ));
        assert!(matches!(
            classify_wasmtime_error(&wasmtime::format_err!("realloc return: beyond end of memory")),
            HookError::GuestTrap(_)
        ));
        assert!(matches!(
            classify_wasmtime_error(&wasmtime::Error::new(Trap::OutOfFuel)),
            HookError::GuestResourceExhausted(_)
        ));
    }
}
