//! Purely observational telemetry events, sinks, and RAII stage timers.

use std::fmt;
use std::io::Write;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;
#[cfg(not(target_arch = "wasm32"))]
use std::time::Instant;

use serde::{Deserialize, Serialize};

use crate::BundleError;

/// Monotonic clock snapshot that degrades to a zero-duration no-op on `wasm32` targets where
/// `std::time::Instant::now` panics at runtime.
#[derive(Clone, Copy, Debug)]
pub struct MonotonicClock {
    #[cfg(not(target_arch = "wasm32"))]
    started: Instant,
}

impl MonotonicClock {
    /// Captures the current monotonic timestamp (or a zero-overhead sentinel on `wasm32`).
    #[must_use]
    pub fn now() -> Self {
        Self {
            #[cfg(not(target_arch = "wasm32"))]
            started: Instant::now(),
        }
    }

    /// Returns elapsed wall-clock duration since [`Self::now`] (always [`Duration::ZERO`] on
    /// `wasm32`).
    #[must_use]
    pub fn elapsed(&self) -> Duration {
        #[cfg(not(target_arch = "wasm32"))]
        {
            self.started.elapsed()
        }
        #[cfg(target_arch = "wasm32")]
        {
            Duration::ZERO
        }
    }

    /// Returns elapsed microseconds since [`Self::now`], saturating at `u64::MAX`.
    #[must_use]
    pub fn elapsed_micros(&self) -> u64 {
        u64::try_from(self.elapsed().as_micros()).unwrap_or(u64::MAX)
    }
}

/// Observational timing or counter event emitted to a [`TelemetrySink`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TelemetryEvent {
    /// Hierarchical stage or metric name.
    pub stage: String,
    /// Elapsed wall duration in microseconds.
    pub duration_micros: u64,
    /// Optional work counter (for example rules lowered or polls executed).
    pub count: Option<u64>,
}

/// Purely observational telemetry sink that never influences semantic digests or cache keys.
pub trait TelemetrySink: Send + Sync {
    /// Records one observational event.
    fn record(&self, event: TelemetryEvent);
}

/// Zero-cost no-op telemetry sink.
#[derive(Clone, Copy, Debug, Default)]
pub struct NullTelemetrySink;

impl TelemetrySink for NullTelemetrySink {
    fn record(&self, _event: TelemetryEvent) {}
}

/// Thread-safe in-memory telemetry sink for testing, summaries, and trace export.
#[derive(Debug, Default)]
pub struct CollectingTelemetrySink {
    events: Mutex<Vec<TelemetryEvent>>,
}

impl CollectingTelemetrySink {
    /// Creates an empty collecting telemetry sink.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            events: Mutex::new(Vec::new()),
        }
    }

    /// Returns a cloned snapshot of all recorded events in emission order.
    #[must_use]
    pub fn snapshot(&self) -> Vec<TelemetryEvent> {
        self.events
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .clone()
    }

    /// Returns the number of recorded events.
    #[must_use]
    pub fn len(&self) -> usize {
        self.events
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .len()
    }

    /// Returns `true` when no events have been recorded.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Clears all collected events.
    pub fn clear(&self) {
        self.events
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .clear();
    }

    /// Returns the saturating sum of `duration_micros` across all recorded events.
    #[must_use]
    pub fn total_micros(&self) -> u64 {
        self.events
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .iter()
            .fold(0_u64, |acc, event| acc.saturating_add(event.duration_micros))
    }

    /// Serializes recorded events as newline-delimited JSON (`NDJSON`).
    ///
    /// # Errors
    /// Returns [`BundleError::Json`] if JSON serialization fails.
    pub fn to_json_lines(&self) -> Result<String, BundleError> {
        let events = self.snapshot();
        let mut out = String::new();
        for event in &events {
            let line = serde_json::to_string(event)?;
            out.push_str(&line);
            out.push('\n');
        }
        Ok(out)
    }

    /// Renders recorded events as a Chrome Trace Event JSON document (`{"traceEvents": [...]}`).
    ///
    /// # Errors
    /// Returns [`BundleError::Json`] if JSON serialization fails.
    pub fn to_chrome_trace_json(&self) -> Result<String, BundleError> {
        let events = self.snapshot();
        let mut trace_events = Vec::with_capacity(events.len());
        let mut cursor_micros = 0_u64;
        for event in events {
            let dur = event.duration_micros;
            trace_events.push(ChromeTraceEvent {
                name: event.stage,
                cat: "kayo",
                ph: "X",
                ts: cursor_micros,
                dur,
                pid: 1,
                tid: 1,
                args: ChromeTraceArgs { count: event.count },
            });
            cursor_micros = cursor_micros.saturating_add(dur);
        }
        let document = ChromeTraceDocument { trace_events };
        Ok(serde_json::to_string_pretty(&document)?)
    }
}

impl TelemetrySink for CollectingTelemetrySink {
    fn record(&self, event: TelemetryEvent) {
        self.events
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .push(event);
    }
}

/// Observational sink that streams newline-delimited JSON directly to a synchronized writer.
pub struct JsonLinesTelemetrySink {
    writer: Mutex<Box<dyn Write + Send>>,
    write_errors: AtomicU64,
}

impl JsonLinesTelemetrySink {
    /// Wraps `writer` in a thread-safe `NDJSON` telemetry sink.
    #[must_use]
    pub fn new<W: Write + Send + 'static>(writer: W) -> Self {
        Self {
            writer: Mutex::new(Box::new(writer)),
            write_errors: AtomicU64::new(0),
        }
    }

    /// Flushes the underlying writer.
    ///
    /// # Errors
    /// Returns [`BundleError::Io`] if flushing the writer fails.
    pub fn flush(&self) -> Result<(), BundleError> {
        self.writer
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .flush()?;
        Ok(())
    }

    /// Returns the number of observational write failures encountered during [`TelemetrySink::record`].
    #[must_use]
    pub fn write_error_count(&self) -> u64 {
        self.write_errors.load(Ordering::Relaxed)
    }
}

impl fmt::Debug for JsonLinesTelemetrySink {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("JsonLinesTelemetrySink")
            .field("write_errors", &self.write_error_count())
            .finish_non_exhaustive()
    }
}

impl TelemetrySink for JsonLinesTelemetrySink {
    fn record(&self, event: TelemetryEvent) {
        let Ok(line) = serde_json::to_string(&event) else {
            self.write_errors.fetch_add(1, Ordering::Relaxed);
            return;
        };
        let failed = {
            let mut writer = self
                .writer
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            writer.write_all(line.as_bytes()).is_err() || writer.write_all(b"\n").is_err()
        };
        if failed {
            self.write_errors.fetch_add(1, Ordering::Relaxed);
        }
    }
}

/// RAII drop guard that records elapsed microseconds for a named stage when dropped.
#[must_use = "StageTimer immediately drops and records zero duration if unused"]
pub struct StageTimer<'a> {
    sink: &'a dyn TelemetrySink,
    stage: String,
    started: MonotonicClock,
    count: Option<u64>,
    finished: bool,
}

impl<'a> StageTimer<'a> {
    /// Starts timing `stage` and records a [`TelemetryEvent`] to `sink` when dropped.
    pub fn start(sink: &'a dyn TelemetrySink, stage: impl Into<String>) -> Self {
        Self {
            sink,
            stage: stage.into(),
            started: MonotonicClock::now(),
            count: None,
            finished: false,
        }
    }

    /// Attaches an observational work counter to the emitted event.
    pub fn with_count(mut self, count: u64) -> Self {
        self.count = Some(count);
        self
    }

    /// Updates the observational work counter before the timer completes.
    pub fn set_count(&mut self, count: u64) {
        self.count = Some(count);
    }

    /// Returns elapsed microseconds since the timer started.
    #[must_use]
    pub fn elapsed_micros(&self) -> u64 {
        self.started.elapsed_micros()
    }

    /// Emits the event immediately and returns the recorded duration in microseconds.
    #[must_use]
    pub fn finish(mut self) -> u64 {
        let duration_micros = self.elapsed_micros();
        self.finished = true;
        self.sink.record(TelemetryEvent {
            stage: std::mem::take(&mut self.stage),
            duration_micros,
            count: self.count,
        });
        duration_micros
    }
}

impl Drop for StageTimer<'_> {
    fn drop(&mut self) {
        if !self.finished {
            self.sink.record(TelemetryEvent {
                stage: std::mem::take(&mut self.stage),
                duration_micros: self.elapsed_micros(),
                count: self.count,
            });
        }
    }
}

impl fmt::Debug for StageTimer<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StageTimer")
            .field("stage", &self.stage)
            .field("count", &self.count)
            .field("finished", &self.finished)
            .finish_non_exhaustive()
    }
}

#[derive(Serialize)]
struct ChromeTraceDocument {
    #[serde(rename = "traceEvents")]
    trace_events: Vec<ChromeTraceEvent>,
}

#[derive(Serialize)]
struct ChromeTraceEvent {
    name: String,
    cat: &'static str,
    ph: &'static str,
    ts: u64,
    dur: u64,
    pid: u32,
    tid: u32,
    args: ChromeTraceArgs,
}

#[derive(Serialize)]
struct ChromeTraceArgs {
    #[serde(skip_serializing_if = "Option::is_none")]
    count: Option<u64>,
}
