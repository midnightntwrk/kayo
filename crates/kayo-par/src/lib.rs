#![forbid(unsafe_code)]
//! One process-wide rayon pool whose workers have [`WORKER_STACK_BYTES`] of stack.
//!
//! Library, test, LSP and browser consumers never run a binary's `main`,
//! so the pool is created lazily on first use instead of through `build_global`.
//! On `wasm32` every entry point runs its work inline on the calling thread.
//!
//! Results are always returned in input order,
//! so callers that fold them keep first-error-in-item-order precedence.

/// Stack size of every worker thread in [`pool`].
pub const WORKER_STACK_BYTES: usize = 64 * 1024 * 1024;

#[cfg(not(target_arch = "wasm32"))]
const STACK_RED_ZONE_BYTES: usize = 512 * 1024;

#[cfg(not(target_arch = "wasm32"))]
const STACK_SEGMENT_BYTES: usize = 16 * 1024 * 1024;

/// Runs `f` with stack for one level of a recursion whose depth is dynamic.
#[inline]
pub fn with_stack<R>(f: impl FnOnce() -> R) -> R {
    #[cfg(not(target_arch = "wasm32"))]
    return stacker::maybe_grow(STACK_RED_ZONE_BYTES, STACK_SEGMENT_BYTES, f);
    #[cfg(target_arch = "wasm32")]
    f()
}

/// Runs `f` with stack for a recursion bounded by static input limits.
pub fn with_worker_stack<R>(f: impl FnOnce() -> R) -> R {
    #[cfg(not(target_arch = "wasm32"))]
    return stacker::maybe_grow(WORKER_STACK_BYTES / 2, WORKER_STACK_BYTES, f);
    #[cfg(target_arch = "wasm32")]
    f()
}

/// The shared pool, built on first call; `None` if the OS refused to spawn its threads.
///
/// The worker count follows rayon's defaults, including `RAYON_NUM_THREADS`.
#[cfg(not(target_arch = "wasm32"))]
#[must_use]
pub fn pool() -> Option<&'static rayon::ThreadPool> {
    static POOL: std::sync::OnceLock<Option<rayon::ThreadPool>> = std::sync::OnceLock::new();
    POOL.get_or_init(|| {
        rayon::ThreadPoolBuilder::new()
            .thread_name(|i| format!("kayo-{i}"))
            .stack_size(WORKER_STACK_BYTES)
            .build()
            .ok()
    })
    .as_ref()
}

/// Runs `f` on a [`pool`] worker, or inline when no pool is available.
pub fn install<R: Send>(f: impl FnOnce() -> R + Send) -> R {
    #[cfg(not(target_arch = "wasm32"))]
    if let Some(p) = pool() {
        return p.install(f);
    }
    f()
}

/// Splits `items` into at most `chunks` contiguous slices and maps them with `f` in parallel
/// when `items.len() >= min_parallel`; otherwise maps the whole slice once, inline.
///
/// The returned vector is in slice order.
pub fn map_chunks<'a, T: Sync, R: Send>(
    items: &'a [T],
    min_parallel: usize,
    chunks: usize,
    f: impl Fn(&'a [T]) -> R + Sync,
) -> Vec<R> {
    #[cfg(not(target_arch = "wasm32"))]
    if items.len() >= min_parallel.max(1)
        && let Some(p) = pool()
    {
        use rayon::prelude::*;
        let len = items.len().div_ceil(chunks.max(1)).max(1);
        return p.install(|| items.par_chunks(len).map(&f).collect());
    }
    #[cfg(target_arch = "wasm32")]
    let _ = (min_parallel, chunks);
    vec![f(items)]
}

/// Maps every item of `items` with `f` on [`pool`], with workers claiming one item at a time in
/// slice order, so a slice sorted by descending cost gets longest-processing-time-first scheduling.
///
/// Runs inline when `items` has fewer than two elements or no multi-threaded pool is available.
/// The returned vector is in slice order.
pub fn map_dynamic<T: Sync, R: Send>(items: &[T], f: impl Fn(&T) -> R + Sync) -> Vec<R> {
    #[cfg(not(target_arch = "wasm32"))]
    if items.len() > 1
        && let Some(p) = pool()
        && p.current_num_threads() > 1
    {
        use std::sync::atomic::{AtomicUsize, Ordering};
        use std::sync::{Mutex, PoisonError};

        let next = &AtomicUsize::new(0);
        let done = &Mutex::new(Vec::with_capacity(items.len()));
        let f = &f;
        p.scope(|s| {
            for _ in 0..p.current_num_threads().min(items.len()) {
                s.spawn(move |_| {
                    let mut local = Vec::new();
                    loop {
                        let idx = next.fetch_add(1, Ordering::Relaxed);
                        let Some(item) = items.get(idx) else { break };
                        local.push((idx, f(item)));
                    }
                    done.lock()
                        .unwrap_or_else(PoisonError::into_inner)
                        .append(&mut local);
                });
            }
        });
        let mut results =
            std::mem::take(&mut *done.lock().unwrap_or_else(PoisonError::into_inner));
        results.sort_unstable_by_key(|&(idx, _)| idx);
        return results.into_iter().map(|(_, r)| r).collect();
    }
    items.iter().map(f).collect()
}

/// Runs `a` and `b`, potentially in parallel on [`pool`], and returns both results.
pub fn join<RA: Send, RB: Send>(
    a: impl FnOnce() -> RA + Send,
    b: impl FnOnce() -> RB + Send,
) -> (RA, RB) {
    #[cfg(not(target_arch = "wasm32"))]
    if let Some(p) = pool() {
        return p.install(|| rayon::join(a, b));
    }
    (a(), b())
}

/// Configures rayon's global pool with [`WORKER_STACK_BYTES`] worker stacks,
/// for binaries whose dependencies use bare `rayon::spawn` or parallel iterators.
///
/// # Errors
///
/// Returns rayon's error if the global pool was already initialised or could not be built.
#[cfg(not(target_arch = "wasm32"))]
pub fn install_global() -> Result<(), rayon::ThreadPoolBuildError> {
    rayon::ThreadPoolBuilder::new()
        .stack_size(WORKER_STACK_BYTES)
        .build_global()
}

#[cfg(test)]
mod tests {
    #[test]
    fn map_chunks_preserves_order() {
        let items: Vec<u32> = (0..1000).collect();
        let sums = super::map_chunks(&items, 64, 4, <[u32]>::to_vec);
        assert!(sums.len() > 1 && sums.len() <= 4);
        assert_eq!(sums.concat(), items);
    }

    #[test]
    fn small_inputs_run_once() {
        let calls = super::map_chunks(&[1, 2, 3], 64, 4, <[i32]>::len);
        assert_eq!(calls, vec![3]);
    }

    #[test]
    fn empty_input_is_mapped_once() {
        let calls = super::map_chunks::<u8, usize>(&[], 0, 4, <[u8]>::len);
        assert_eq!(calls, vec![0]);
    }

    #[test]
    fn workers_have_deep_stacks() {
        fn depth(n: u32) -> u32 {
            let pad = std::hint::black_box([0u8; 1024]);
            if n == 0 { u32::from(pad[0]) } else { depth(n - 1) + 1 }
        }
        assert_eq!(super::install(|| depth(20_000)), 20_000);
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn with_stack_outgrows_the_calling_thread() {
        fn depth(n: u32) -> u32 {
            super::with_stack(|| {
                let pad = std::hint::black_box([0u8; 1024]);
                if n == 0 { u32::from(pad[0]) } else { depth(n - 1) + 1 }
            })
        }
        let deep = std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(|| depth(100_000))
            .expect("spawn")
            .join()
            .expect("depth");
        assert_eq!(deep, 100_000);
    }

    #[test]
    fn join_returns_both() {
        assert_eq!(super::join(|| 1, || "b"), (1, "b"));
    }

    #[test]
    fn map_dynamic_preserves_order_and_maps_each_item_once() {
        let items: Vec<u64> = (0..500).collect();
        let calls = std::sync::atomic::AtomicUsize::new(0);
        let doubled = super::map_dynamic(&items, |&x| {
            calls.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            x * 2
        });
        assert_eq!(doubled, items.iter().map(|x| x * 2).collect::<Vec<_>>());
        assert_eq!(calls.into_inner(), items.len());
        assert!(super::map_dynamic::<u8, u8>(&[], |&x| x).is_empty());
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn pool_is_a_process_singleton() {
        let first = super::pool().expect("pool initializes");
        let second = super::pool().expect("pool is reused");
        assert!(std::ptr::eq(first, second));
    }
}
