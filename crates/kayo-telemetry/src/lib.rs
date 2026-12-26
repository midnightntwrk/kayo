#![forbid(unsafe_code)]
//! Purely observational telemetry events, sinks, and RAII stage timers.

use std::fmt;
use std::io::Write;
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};
use std::sync::Mutex;
#[cfg(not(target_arch = "wasm32"))]
use std::sync::OnceLock;
use std::time::Duration;
#[cfg(not(target_arch = "wasm32"))]
use std::time::Instant;

use serde::{Deserialize, Serialize};

#[cfg(not(target_arch = "wasm32"))]
static PROCESS_EPOCH: OnceLock<Instant> = OnceLock::new();
static NEXT_WORKER_ID: AtomicU32 = AtomicU32::new(1);

thread_local! {
    static THREAD_WORKER_ID: u32 = NEXT_WORKER_ID.fetch_add(1, Ordering::Relaxed);
}

/// Returns monotonic microseconds elapsed since the first telemetry observation in this process.
#[must_use]
pub fn current_start_micros() -> u64 {
    #[cfg(not(target_arch = "wasm32"))]
    {
        let origin = PROCESS_EPOCH.get_or_init(Instant::now);
        u64::try_from(origin.elapsed().as_micros()).unwrap_or(u64::MAX)
    }
    #[cfg(target_arch = "wasm32")]
    {
        0
    }
}

/// Returns a stable positive worker/thread identifier for the calling thread.
#[must_use]
pub fn current_worker_id() -> u32 {
    THREAD_WORKER_ID.with(|id| *id)
}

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
    /// Monotonic start timestamp in microseconds since process telemetry epoch.
    #[serde(default)]
    pub start_micros: u64,
    /// Elapsed wall duration in microseconds.
    pub duration_micros: u64,
    /// Positive worker/thread identifier (`1` when unspecified).
    #[serde(default)]
    pub worker_id: u32,
    /// Optional work counter (for example rules lowered or polls executed).
    pub count: Option<u64>,
}

impl TelemetryEvent {
    /// Creates an event stamped with the current thread's worker ID and a start time derived from
    /// `current_start_micros().saturating_sub(duration_micros)`.
    #[must_use]
    pub fn new(stage: impl Into<String>, duration_micros: u64, count: Option<u64>) -> Self {
        let now = current_start_micros();
        Self {
            stage: stage.into(),
            start_micros: now.saturating_sub(duration_micros),
            duration_micros,
            worker_id: current_worker_id(),
            count,
        }
    }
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
    /// Returns a [`serde_json::Error`] if JSON serialization fails.
    pub fn to_json_lines(&self) -> Result<String, serde_json::Error> {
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
    /// Uses each event's recorded `start_micros` and `worker_id` so parallel worker spans render
    /// concurrently in Perfetto UI.
    ///
    /// # Errors
    /// Returns a [`serde_json::Error`] if JSON serialization fails.
    pub fn to_chrome_trace_json(&self) -> Result<String, serde_json::Error> {
        let events = self.snapshot();
        let mut trace_events = Vec::with_capacity(events.len());
        for event in events {
            let dur = event.duration_micros;
            let tid = if event.worker_id == 0 {
                1
            } else {
                event.worker_id
            };
            trace_events.push(ChromeTraceEvent {
                name: event.stage,
                cat: "kayo",
                ph: "X",
                ts: event.start_micros,
                dur,
                pid: 1,
                tid,
                args: ChromeTraceArgs { count: event.count },
            });
        }
        let document = ChromeTraceDocument { trace_events };
        serde_json::to_string_pretty(&document)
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
    /// Returns an [`std::io::Error`] if flushing the writer fails.
    pub fn flush(&self) -> Result<(), std::io::Error> {
        self.writer
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .flush()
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
    start_micros: u64,
    worker_id: u32,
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
            start_micros: current_start_micros(),
            worker_id: current_worker_id(),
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
            start_micros: self.start_micros,
            duration_micros,
            worker_id: self.worker_id,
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
                start_micros: self.start_micros,
                duration_micros: self.elapsed_micros(),
                worker_id: self.worker_id,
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

#[cfg(test)]
mod tests {
    use std::io::{self, Write};
    use std::sync::{Arc, Mutex};

    use super::{
        CollectingTelemetrySink, JsonLinesTelemetrySink, NullTelemetrySink, StageTimer,
        TelemetryEvent, TelemetrySink,
    };

    #[derive(Clone, Default)]
    struct SharedBuffer {
        bytes: Arc<Mutex<Vec<u8>>>,
    }

    impl SharedBuffer {
        fn contents(&self) -> String {
            let raw = self
                .bytes
                .lock()
                .expect("shared buffer mutex should not be poisoned")
                .clone();
            String::from_utf8(raw).expect("telemetry stream must be valid UTF-8")
        }
    }

    impl Write for SharedBuffer {
        fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
            self.bytes
                .lock()
                .expect("shared buffer mutex should not be poisoned")
                .extend_from_slice(buf);
            Ok(buf.len())
        }

        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    #[test]
    fn collecting_sink_and_stage_timer_record_events_in_order() {
        let collecting = CollectingTelemetrySink::new();
        {
            let _guard = StageTimer::start(&collecting, "frontend.parse").with_count(12);
        }
        let lowering = StageTimer::start(&collecting, "frontend.lower").with_count(6);
        let _elapsed = lowering.finish();

        let events = collecting.snapshot();
        assert_eq!(events.len(), 2);
        assert_eq!(events[0].stage, "frontend.parse");
        assert_eq!(events[0].count, Some(12));
        assert_eq!(events[1].stage, "frontend.lower");
        assert_eq!(events[1].count, Some(6));
        assert_eq!(
            collecting.total_micros(),
            events[0]
                .duration_micros
                .saturating_add(events[1].duration_micros)
        );

        let ndjson = collecting.to_json_lines().expect("serialize NDJSON");
        let lines: Vec<&str> = ndjson.lines().collect();
        assert_eq!(lines.len(), 2);
        let first: TelemetryEvent = serde_json::from_str(lines[0]).expect("parse NDJSON line");
        assert_eq!(first, events[0]);

        let chrome_json = collecting
            .to_chrome_trace_json()
            .expect("render Chrome Trace JSON");
        let parsed: serde_json::Value =
            serde_json::from_str(&chrome_json).expect("Chrome Trace JSON must parse");
        let trace_events = parsed
            .get("traceEvents")
            .and_then(serde_json::Value::as_array)
            .expect("traceEvents array present");
        assert_eq!(trace_events.len(), 2);
        assert_eq!(trace_events[0]["name"], "frontend.parse");
        assert_eq!(trace_events[0]["ph"], "X");
        assert_eq!(trace_events[0]["args"]["count"], 12);

        collecting.clear();
        assert!(collecting.is_empty());
    }

    #[test]
    fn json_lines_sink_streams_events_and_null_sink_is_inert() {
        let buffer = SharedBuffer::default();
        let streaming = JsonLinesTelemetrySink::new(buffer.clone());
        streaming.record(TelemetryEvent::new("bundle.save", 5, Some(6)));
        streaming.flush().expect("flush NDJSON sink");
        assert_eq!(streaming.write_error_count(), 0);
        let text = buffer.contents();
        let event: TelemetryEvent =
            serde_json::from_str(text.trim_end()).expect("parse streamed event");
        assert_eq!(event.stage, "bundle.save");
        assert_eq!(event.duration_micros, 5);
        assert_eq!(event.count, Some(6));
        assert!(event.worker_id >= 1);

        NullTelemetrySink.record(TelemetryEvent::new("compile", 42, Some(1)));
    }

    #[test]
    fn chrome_trace_preserves_parallel_worker_tids_and_real_overlapping_timestamps() {
        let sink = CollectingTelemetrySink::new();
        sink.record(TelemetryEvent {
            stage: "mutant.a".to_owned(),
            start_micros: 100,
            duration_micros: 500,
            worker_id: 2,
            count: None,
        });
        sink.record(TelemetryEvent {
            stage: "mutant.b".to_owned(),
            start_micros: 150,
            duration_micros: 400,
            worker_id: 3,
            count: None,
        });
        let parsed: serde_json::Value =
            serde_json::from_str(&sink.to_chrome_trace_json().expect("chrome trace"))
                .expect("valid json");
        let evs = parsed["traceEvents"].as_array().expect("traceEvents");
        assert_eq!(evs.len(), 2);
        assert_eq!(evs[0]["ts"], 100);
        assert_eq!(evs[0]["dur"], 500);
        assert_eq!(evs[0]["tid"], 2);
        assert_eq!(evs[1]["ts"], 150);
        assert_eq!(evs[1]["tid"], 3);
        assert!(
            evs[1]["ts"].as_u64() < Some(100 + 500),
            "parallel worker events must overlap rather than serialize cumulatively"
        );
    }
}
