use crate::HookError;
use crate::guest::{
    DEFAULT_MAX_COMPONENT_INSTANCES, DEFAULT_MAX_MEMORIES, DEFAULT_MAX_MEMORY_BYTES,
    DEFAULT_MAX_TABLE_ELEMENTS, DEFAULT_MAX_TABLES,
};
use wasmtime::{ResourceLimiter, Trap};

pub(crate) struct GuestLimits {
    pub memory_bytes: usize,
    pub instances: usize,
    pub memories: usize,
    pub tables: usize,
}

impl Default for GuestLimits {
    fn default() -> Self {
        Self {
            memory_bytes: DEFAULT_MAX_MEMORY_BYTES,
            instances: DEFAULT_MAX_COMPONENT_INSTANCES,
            memories: DEFAULT_MAX_MEMORIES,
            tables: DEFAULT_MAX_TABLES,
        }
    }
}

impl GuestLimits {
    pub fn single(memory_bytes: usize) -> Self {
        Self {
            memory_bytes,
            instances: 1,
            memories: 1,
            tables: DEFAULT_MAX_TABLES,
        }
    }

    fn growth(
        resource: &str,
        desired: usize,
        maximum: Option<usize>,
        limit: usize,
    ) -> wasmtime::Result<bool> {
        if maximum.is_some_and(|max| desired > max) {
            return Ok(false);
        }
        if desired > limit {
            return Err(wasmtime::Error::new(HookError::GuestResourceExhausted(
                format!("{resource} request {desired} exceeds host limit {limit}"),
            )));
        }
        Ok(true)
    }
}

impl ResourceLimiter for GuestLimits {
    fn memory_growing(
        &mut self,
        _: usize,
        desired: usize,
        maximum: Option<usize>,
    ) -> wasmtime::Result<bool> {
        Self::growth("memory", desired, maximum, self.memory_bytes)
    }

    fn table_growing(
        &mut self,
        _: usize,
        desired: usize,
        maximum: Option<usize>,
    ) -> wasmtime::Result<bool> {
        Self::growth("table", desired, maximum, DEFAULT_MAX_TABLE_ELEMENTS)
    }

    fn memory_grow_failed(&mut self, err: wasmtime::Error) -> wasmtime::Result<()> {
        Err(wasmtime::Error::new(HookError::GuestResourceExhausted(
            format!("{err:#}"),
        )))
    }

    fn table_grow_failed(&mut self, err: wasmtime::Error) -> wasmtime::Result<()> {
        self.memory_grow_failed(err)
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
    }
    HookError::GuestTrap(format!("{err:#}"))
}
