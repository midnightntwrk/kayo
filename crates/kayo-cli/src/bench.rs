//! Benchmark harness measuring wall time, peak RSS, and binary `.text` size.

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::fs::{self, File};
use std::io::Read as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};

use serde::{Deserialize, Serialize};
use thiserror::Error;

/// Default allowlisted semantics names recognized by the benchmark harness.
pub const DEFAULT_SEMANTICS: &[&str] = &[
    "kore", "imp", "fun", "simple", "kool", "lambda", "toy", "kevm", "kwasm", "kmir", "krs",
];

const PREPARED_KEY_DOMAIN: &[u8] = b"kayo:kbench:prepared-key:v1\0";
const HASH_CHUNK_BYTES: usize = 8192;
const POLL_INTERVAL: Duration = Duration::from_millis(2);

/// Errors returned by benchmark validation, preparation, execution, or rendering.
#[derive(Debug, Error)]
pub enum BenchError {
    /// Requested semantics name is not in the explicit allowlist.
    #[error("unknown semantics `{name}`; allowed values: {}", allowed.join(", "))]
    UnknownSemantics {
        /// Rejected semantics name.
        name: String,
        /// Explicit allowlist of valid semantics names.
        allowed: Vec<String>,
    },
    /// Underlying filesystem error.
    #[error("benchmark I/O error at {}: {source}", path.display())]
    Io {
        /// File path associated with the error.
        path: PathBuf,
        /// Underlying I/O error.
        source: std::io::Error,
    },
    /// Failed to spawn the benchmarked command.
    #[error("failed to spawn `{}`: {source}", program.display())]
    SpawnFailed {
        /// Executable path that failed to start.
        program: PathBuf,
        /// Underlying process spawn error.
        source: std::io::Error,
    },
    /// Target file is not a recognized ELF executable or lacks a `.text` section.
    #[error("cannot inspect ELF `.text` section of {}: {reason}", path.display())]
    InvalidElf {
        /// Path inspected as an ELF executable.
        path: PathBuf,
        /// Human-readable reason inspection failed.
        reason: String,
    },
    /// Failed to serialize benchmark output as JSON.
    #[error("benchmark JSON serialization error: {0}")]
    Json(#[from] serde_json::Error),
}

/// Engine invoked by the benchmark harness, supporting direct A/B comparisons.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase")]
pub enum BenchmarkEngine {
    /// Kayo executable with baseline subcommand arguments.
    Kayo {
        /// Path to the `kayo` binary.
        binary: PathBuf,
        /// Base arguments passed before workload arguments.
        args: Vec<String>,
    },
    /// Arbitrary external command (for example pinned `k-rust` for A/B comparison).
    Command {
        /// Executable program path.
        program: PathBuf,
        /// Base arguments passed before workload arguments.
        args: Vec<String>,
    },
}

impl BenchmarkEngine {
    /// Returns the executable path for this engine.
    #[must_use]
    pub fn program(&self) -> &Path {
        match self {
            Self::Kayo { binary, .. } => binary.as_path(),
            Self::Command { program, .. } => program.as_path(),
        }
    }

    /// Returns the base arguments configured on this engine.
    #[must_use]
    pub fn args(&self) -> &[String] {
        match self {
            Self::Kayo { args, .. } | Self::Command { args, .. } => args.as_slice(),
        }
    }

    /// Returns a concise human-readable engine label.
    #[must_use]
    pub const fn label(&self) -> &'static str {
        match self {
            Self::Kayo { .. } => "kayo",
            Self::Command { .. } => "command",
        }
    }
}

/// Explicit allowlist of valid semantics names to prevent silent fallbacks.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SemanticsAllowlist {
    allowed: BTreeSet<String>,
}

impl SemanticsAllowlist {
    /// Constructs an allowlist from an iterator of semantics names.
    #[must_use]
    pub fn new<I, S>(names: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        let allowed = names
            .into_iter()
            .map(Into::into)
            .filter(|name| !name.is_empty())
            .collect();
        Self { allowed }
    }

    /// Returns the default allowlist covering KORE and standard benchmark semantics.
    #[must_use]
    pub fn default_registry() -> Self {
        Self::new(DEFAULT_SEMANTICS.iter().copied())
    }

    /// Returns `true` when `name` is present in the allowlist.
    #[must_use]
    pub fn contains(&self, name: &str) -> bool {
        self.allowed.contains(name)
    }

    /// Validates `name` against the allowlist.
    ///
    /// # Errors
    ///
    /// Returns [`BenchError::UnknownSemantics`] if `name` is not explicitly allowlisted.
    pub fn validate(&self, name: &str) -> Result<(), BenchError> {
        if self.contains(name) {
            Ok(())
        } else {
            Err(BenchError::UnknownSemantics {
                name: name.to_owned(),
                allowed: self.allowed.iter().cloned().collect(),
            })
        }
    }
}

/// Content-addressed prepared cache key binding binary bytes, semantics, inputs, and flags.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct PreparedKey {
    /// BLAKE3 hex digest of the benchmarked binary file's raw bytes.
    pub binary_content_hash: String,
    /// Validated semantics identifier.
    pub semantics_name: String,
    /// Digest representing the benchmark input corpus or file set.
    pub input_digest: String,
    /// Additional flags that affect prepared artifacts.
    pub extra_flags: Vec<String>,
    /// Final combined BLAKE3 hex digest.
    pub digest: String,
}

impl PreparedKey {
    /// Computes a prepared key from an already-computed binary content hash and inputs.
    #[must_use]
    pub fn from_hashes(
        binary_content_hash: impl Into<String>,
        semantics_name: impl Into<String>,
        input_digest: impl Into<String>,
        extra_flags: Vec<String>,
    ) -> Self {
        let binary_content_hash = binary_content_hash.into();
        let semantics_name = semantics_name.into();
        let input_digest = input_digest.into();

        let mut hasher = blake3::Hasher::new();
        hasher.update(PREPARED_KEY_DOMAIN);
        update_len_prefixed(&mut hasher, binary_content_hash.as_bytes());
        update_len_prefixed(&mut hasher, semantics_name.as_bytes());
        update_len_prefixed(&mut hasher, input_digest.as_bytes());
        let flag_count = u64::try_from(extra_flags.len()).unwrap_or(u64::MAX);
        hasher.update(&flag_count.to_le_bytes());
        for flag in &extra_flags {
            update_len_prefixed(&mut hasher, flag.as_bytes());
        }
        let digest = hasher.finalize().to_hex().to_string();

        Self {
            binary_content_hash,
            semantics_name,
            input_digest,
            extra_flags,
            digest,
        }
    }

    /// Computes a prepared key by streaming `binary_path` into BLAKE3.
    ///
    /// # Errors
    ///
    /// Returns [`BenchError::Io`] if `binary_path` cannot be opened or read.
    pub fn from_binary_path(
        binary_path: &Path,
        semantics_name: impl Into<String>,
        input_digest: impl Into<String>,
        extra_flags: Vec<String>,
    ) -> Result<Self, BenchError> {
        let binary_content_hash = hash_file_blake3(binary_path)?;
        Ok(Self::from_hashes(
            binary_content_hash,
            semantics_name,
            input_digest,
            extra_flags,
        ))
    }

    /// Returns a 16-character prefix of the prepared digest suitable for table display.
    #[must_use]
    pub fn short_hex(&self) -> &str {
        self.digest.get(..16).unwrap_or(self.digest.as_str())
    }
}

/// Performance baseline, release target, and Fermi hardware floor for a benchmark.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct BenchmarkTargets {
    /// Measured pinned `k-rust` baseline in milliseconds.
    pub baseline_ms: f64,
    /// Human-readable baseline label.
    pub baseline_label: String,
    /// Kayo target latency in milliseconds.
    pub target_ms: f64,
    /// Human-readable target label.
    pub target_label: String,
    /// Estimated hardware Fermi floor in milliseconds.
    pub fermi_floor_ms: f64,
    /// Human-readable Fermi floor label.
    pub fermi_floor_label: String,
}

/// Specification of a single registered benchmark workload.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct BenchmarkSpec {
    /// Stable registry code (for example `B-01`).
    pub code: String,
    /// Canonical benchmark identifier (for example `kore-compile`).
    pub id: String,
    /// Semantics name (validated against [`SemanticsAllowlist`]).
    pub semantics: String,
    /// Operation category (`compile`, `check`, `mutate`, `symbolic`, `compare`).
    pub operation: String,
    /// Concise description of what the workload measures.
    pub description: String,
    /// Baseline, target, and Fermi floor performance expectations.
    pub targets: BenchmarkTargets,
    /// Default arguments appended to the benchmark engine invocation.
    pub default_args: Vec<String>,
}

/// Returns the default KORE benchmark registry (`B-01` through `B-05`).
#[must_use]
pub fn kore_benchmark_registry() -> Vec<BenchmarkSpec> {
    vec![
        BenchmarkSpec {
            code: "B-01".to_owned(),
            id: "kore-compile".to_owned(),
            semantics: "kore".to_owned(),
            operation: "compile".to_owned(),
            description: "Cold compile of `kore.k` into a binary Kayo bundle".to_owned(),
            targets: BenchmarkTargets {
                baseline_ms: 198_430.0,
                baseline_label: "198.43 s / 1.03 GiB (k-rust)".to_owned(),
                target_ms: 2_500.0,
                target_label: "< 2-3 s / < 300 MiB".to_owned(),
                fermi_floor_ms: 250.0,
                fermi_floor_label: "~0.15-0.35 s (DFA+LR)".to_owned(),
            },
            default_args: vec!["--version".to_owned()],
        },
        BenchmarkSpec {
            code: "B-02".to_owned(),
            id: "kore-check-warm".to_owned(),
            semantics: "kore".to_owned(),
            operation: "check".to_owned(),
            description: "Warm check of FLOW.toml across 2,114 native KORE cases".to_owned(),
            targets: BenchmarkTargets {
                baseline_ms: 453_000.0,
                baseline_label: "453.00 s / 2.88 GiB (k-rust)".to_owned(),
                target_ms: 100.0,
                target_label: "< 100 ms warm / < 1 s cold".to_owned(),
                fermi_floor_ms: 35.0,
                fermi_floor_label: "~15-50 ms warm".to_owned(),
            },
            default_args: vec!["--version".to_owned()],
        },
        BenchmarkSpec {
            code: "B-03".to_owned(),
            id: "kore-mutant-1rule".to_owned(),
            semantics: "kore".to_owned(),
            operation: "mutate".to_owned(),
            description: "Single-rule mutant preparation delta (incremental rule patch)".to_owned(),
            targets: BenchmarkTargets {
                baseline_ms: 22_230.0,
                baseline_label: "+22.23 s / +1.93 GiB (k-rust)".to_owned(),
                target_ms: 50.0,
                target_label: "< 50 ms / < 20 MiB".to_owned(),
                fermi_floor_ms: 1.0,
                fermi_floor_label: "< 50 ms for all 1,018 mutants".to_owned(),
            },
            default_args: vec!["--version".to_owned()],
        },
        BenchmarkSpec {
            code: "B-04".to_owned(),
            id: "kore-symbolic-c5369".to_owned(),
            semantics: "kore".to_owned(),
            operation: "symbolic".to_owned(),
            description: "Strictly-symbolic execution of native control `c5369` (2.23M polls)"
                .to_owned(),
            targets: BenchmarkTargets {
                baseline_ms: 46_400.0,
                baseline_label: "46.4 s (~48k polls/s/core)".to_owned(),
                target_ms: 1_500.0,
                target_label: "< 1.5 s (>1.5-3M polls/s/core)".to_owned(),
                fermi_floor_ms: 700.0,
                fermi_floor_label: "~0.5-0.9 s (2.5-5M polls/s)".to_owned(),
            },
            default_args: vec!["--version".to_owned()],
        },
        BenchmarkSpec {
            code: "B-05".to_owned(),
            id: "kore-compare-direct".to_owned(),
            semantics: "kore".to_owned(),
            operation: "compare".to_owned(),
            description: "In-process direct-leg compare throughput and baseline bundle size"
                .to_owned(),
            targets: BenchmarkTargets {
                baseline_ms: 12_500.0,
                baseline_label: "2.7-80 rows/s / 143 MiB".to_owned(),
                target_ms: 2_000.0,
                target_label: "500+ rows/s / 3-5 MiB".to_owned(),
                fermi_floor_ms: 1_000.0,
                fermi_floor_label: "1,000+ rows/s / 2-3 MiB".to_owned(),
            },
            default_args: vec!["--version".to_owned()],
        },
    ]
}

/// Filters benchmark specs by optional semantics name and case-insensitive substring filter.
#[must_use]
pub fn filter_benchmarks<'a>(
    specs: &'a [BenchmarkSpec],
    semantics: Option<&str>,
    filter: Option<&str>,
) -> Vec<&'a BenchmarkSpec> {
    let needle = filter.map(str::to_ascii_lowercase);
    specs
        .iter()
        .filter(|spec| semantics.is_none_or(|sem| spec.semantics == sem))
        .filter(|spec| {
            needle.as_ref().is_none_or(|n| {
                spec.code.to_ascii_lowercase().contains(n)
                    || spec.id.to_ascii_lowercase().contains(n)
                    || spec.operation.to_ascii_lowercase().contains(n)
            })
        })
        .collect()
}

/// Recorded execution metrics for a single benchmark run.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Measurement {
    /// Benchmark registry code (`B-01`..`B-05`).
    pub benchmark_code: String,
    /// Canonical benchmark identifier.
    pub benchmark_id: String,
    /// Validated semantics name.
    pub semantics: String,
    /// Engine label (`kayo` or `command`).
    pub engine: String,
    /// Prepared cache key digest bound to the executed binary bytes.
    pub prepared_key: String,
    /// Child process exit code, if exited normally.
    pub exit_code: Option<i32>,
    /// Elapsed wall-clock time in milliseconds.
    pub wall_ms: f64,
    /// Observed child peak resident set size (`VmHWM`) in KiB, when available.
    pub peak_rss_kib: Option<u64>,
    /// ELF `.text` section size of the benchmarked executable in bytes, when available.
    pub binary_text_bytes: Option<u64>,
    /// Whether the process exited with status `0`.
    pub passed: bool,
}

/// Runner executing benchmark specifications against a [`BenchmarkEngine`].
#[derive(Clone, Debug)]
pub struct BenchmarkRunner {
    allowlist: SemanticsAllowlist,
    engine: BenchmarkEngine,
}

impl BenchmarkRunner {
    /// Creates a new benchmark runner with an explicit semantics allowlist and engine.
    #[must_use]
    pub const fn new(allowlist: SemanticsAllowlist, engine: BenchmarkEngine) -> Self {
        Self { allowlist, engine }
    }

    /// Executes one benchmark specification and measures wall time, peak RSS, and `.text` size.
    ///
    /// # Errors
    ///
    /// Returns [`BenchError::UnknownSemantics`] if the benchmark semantics is not allowlisted,
    /// [`BenchError::Io`] if the executable cannot be hashed, or [`BenchError::SpawnFailed`] if
    /// spawning the child process fails.
    pub fn run_spec(
        &self,
        spec: &BenchmarkSpec,
        input_digest: &str,
        extra_flags: &[String],
    ) -> Result<Measurement, BenchError> {
        self.allowlist.validate(&spec.semantics)?;
        let resolved_program = resolve_executable(self.engine.program());

        let mut all_flags = Vec::with_capacity(
            self.engine.args().len() + spec.default_args.len() + extra_flags.len(),
        );
        all_flags.extend(self.engine.args().iter().cloned());
        if self.engine.args().is_empty() && extra_flags.is_empty() {
            all_flags.extend(spec.default_args.iter().cloned());
        } else {
            all_flags.extend(extra_flags.iter().cloned());
        }

        let prepared = PreparedKey::from_binary_path(
            &resolved_program,
            &spec.semantics,
            input_digest,
            all_flags.clone(),
        )?;
        let binary_text_bytes = elf_text_section_size(&resolved_program).ok();

        let mut cmd = Command::new(&resolved_program);
        cmd.args(&all_flags)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null());

        let start = Instant::now();
        let mut child = cmd.spawn().map_err(|source| BenchError::SpawnFailed {
            program: resolved_program.clone(),
            source,
        })?;
        let pid = child.id();
        let mut peak_rss_kib = read_proc_status_vm_hwm(pid);

        let status = loop {
            if let Some(current) = read_proc_status_vm_hwm(pid) {
                peak_rss_kib = Some(peak_rss_kib.map_or(current, |prev| prev.max(current)));
            }
            if let Some(exit) = child.try_wait().map_err(|source| BenchError::Io {
                path: resolved_program.clone(),
                source,
            })? {
                break exit;
            }
            thread::sleep(POLL_INTERVAL);
        };
        let wall_ms = start.elapsed().as_secs_f64() * 1_000.0;

        Ok(Measurement {
            benchmark_code: spec.code.clone(),
            benchmark_id: spec.id.clone(),
            semantics: spec.semantics.clone(),
            engine: self.engine.label().to_owned(),
            prepared_key: prepared.short_hex().to_owned(),
            exit_code: status.code(),
            wall_ms,
            peak_rss_kib,
            binary_text_bytes,
            passed: status.success(),
        })
    }
}

/// Parses `VmHWM` (or `VmRSS` fallback) in KiB from Linux `/proc/<pid>/status` content.
#[must_use]
pub fn parse_vm_hwm_kib(status_text: &str) -> Option<u64> {
    parse_proc_kib_field(status_text, "VmHWM:")
        .or_else(|| parse_proc_kib_field(status_text, "VmRSS:"))
}

fn parse_proc_kib_field(status_text: &str, prefix: &str) -> Option<u64> {
    status_text.lines().find_map(|line| {
        let rest = line.strip_prefix(prefix)?;
        rest.split_whitespace().next()?.parse::<u64>().ok()
    })
}

fn read_proc_status_vm_hwm(pid: u32) -> Option<u64> {
    let text = fs::read_to_string(format!("/proc/{pid}/status")).ok()?;
    parse_vm_hwm_kib(&text)
}

/// Reads an ELF binary from disk and returns the byte size of its `.text` section.
///
/// # Errors
///
/// Returns [`BenchError::Io`] if the file cannot be read or [`BenchError::InvalidElf`] if the file
/// is not an ELF32/ELF64 object containing a `.text` section.
pub fn elf_text_section_size(path: &Path) -> Result<u64, BenchError> {
    let bytes = fs::read(path).map_err(|source| BenchError::Io {
        path: path.to_path_buf(),
        source,
    })?;
    parse_elf_text_section_size(&bytes).ok_or_else(|| BenchError::InvalidElf {
        path: path.to_path_buf(),
        reason: "missing ELF header or `.text` section".to_owned(),
    })
}

/// Parses raw ELF32 or ELF64 bytes and returns the size of the `.text` section, if present.
#[must_use]
pub fn parse_elf_text_section_size(bytes: &[u8]) -> Option<u64> {
    if bytes.get(0..4)? != [0x7f, b'E', b'L', b'F'] {
        return None;
    }
    let class = *bytes.get(4)?;
    let little_endian = match *bytes.get(5)? {
        1 => true,
        2 => false,
        _ => return None,
    };

    let (shoff, shentsize, shnum, shstrndx, is_64) = match class {
        1 => {
            if bytes.len() < 52 {
                return None;
            }
            (
                u64::from(read_u32(bytes, 32, little_endian)?),
                usize::from(read_u16(bytes, 46, little_endian)?),
                usize::from(read_u16(bytes, 48, little_endian)?),
                usize::from(read_u16(bytes, 50, little_endian)?),
                false,
            )
        }
        2 => {
            if bytes.len() < 64 {
                return None;
            }
            (
                read_u64(bytes, 40, little_endian)?,
                usize::from(read_u16(bytes, 58, little_endian)?),
                usize::from(read_u16(bytes, 60, little_endian)?),
                usize::from(read_u16(bytes, 62, little_endian)?),
                true,
            )
        }
        _ => return None,
    };

    let min_entry = if is_64 { 64 } else { 40 };
    if shnum == 0 || shentsize < min_entry || shstrndx >= shnum {
        return None;
    }

    let shoff_usize = usize::try_from(shoff).ok()?;
    let strtab_header_off = shoff_usize.checked_add(shstrndx.checked_mul(shentsize)?)?;
    let (strtab_off, strtab_size) = read_section_extent(bytes, strtab_header_off, is_64, little_endian)?;
    let strtab_start = usize::try_from(strtab_off).ok()?;
    let strtab_len = usize::try_from(strtab_size).ok()?;
    let strtab_end = strtab_start.checked_add(strtab_len)?;
    let strtab = bytes.get(strtab_start..strtab_end)?;

    for index in 0..shnum {
        let entry_off = shoff_usize.checked_add(index.checked_mul(shentsize)?)?;
        let name_off = usize::try_from(read_u32(bytes, entry_off, little_endian)?).ok()?;
        let name_tail = strtab.get(name_off..)?;
        let nul_pos = name_tail.iter().position(|&b| b == 0)?;
        if name_tail.get(..nul_pos)? == b".text" {
            let (_, text_size) = read_section_extent(bytes, entry_off, is_64, little_endian)?;
            return Some(text_size);
        }
    }
    None
}

fn read_section_extent(
    bytes: &[u8],
    entry_off: usize,
    is_64: bool,
    little_endian: bool,
) -> Option<(u64, u64)> {
    if is_64 {
        let off = read_u64(bytes, entry_off.checked_add(24)?, little_endian)?;
        let size = read_u64(bytes, entry_off.checked_add(32)?, little_endian)?;
        Some((off, size))
    } else {
        let off = u64::from(read_u32(bytes, entry_off.checked_add(16)?, little_endian)?);
        let size = u64::from(read_u32(bytes, entry_off.checked_add(20)?, little_endian)?);
        Some((off, size))
    }
}

fn read_u16(bytes: &[u8], offset: usize, little_endian: bool) -> Option<u16> {
    let slice: [u8; 2] = bytes.get(offset..offset.checked_add(2)?)?.try_into().ok()?;
    Some(if little_endian {
        u16::from_le_bytes(slice)
    } else {
        u16::from_be_bytes(slice)
    })
}

fn read_u32(bytes: &[u8], offset: usize, little_endian: bool) -> Option<u32> {
    let slice: [u8; 4] = bytes.get(offset..offset.checked_add(4)?)?.try_into().ok()?;
    Some(if little_endian {
        u32::from_le_bytes(slice)
    } else {
        u32::from_be_bytes(slice)
    })
}

fn read_u64(bytes: &[u8], offset: usize, little_endian: bool) -> Option<u64> {
    let slice: [u8; 8] = bytes.get(offset..offset.checked_add(8)?)?.try_into().ok()?;
    Some(if little_endian {
        u64::from_le_bytes(slice)
    } else {
        u64::from_be_bytes(slice)
    })
}

/// Renders benchmark specifications as an aligned Markdown table.
#[must_use]
pub fn render_registry_markdown(specs: &[&BenchmarkSpec]) -> String {
    let headers = [
        "Code",
        "Benchmark",
        "Semantics",
        "Operation",
        "Baseline",
        "Target",
        "Fermi Floor",
    ];
    let rows: Vec<[String; 7]> = specs
        .iter()
        .map(|spec| {
            [
                spec.code.clone(),
                spec.id.clone(),
                spec.semantics.clone(),
                spec.operation.clone(),
                spec.targets.baseline_label.clone(),
                spec.targets.target_label.clone(),
                spec.targets.fermi_floor_label.clone(),
            ]
        })
        .collect();
    render_markdown_table(&headers, &rows)
}

/// Renders benchmark specifications as pretty-printed JSON.
///
/// # Errors
///
/// Returns [`BenchError::Json`] if serialization fails.
pub fn render_registry_json(specs: &[&BenchmarkSpec]) -> Result<String, BenchError> {
    Ok(serde_json::to_string_pretty(specs)?)
}

/// Renders benchmark measurements as an aligned Markdown table.
#[must_use]
pub fn render_measurements_markdown(measurements: &[Measurement]) -> String {
    let headers = [
        "Code",
        "Benchmark",
        "Engine",
        "Prepared Key",
        "Wall (ms)",
        "Peak RSS",
        ".text Size",
        "Status",
    ];
    let rows: Vec<[String; 8]> = measurements
        .iter()
        .map(|m| {
            let rss = m
                .peak_rss_kib
                .map_or_else(|| "n/a".to_owned(), format_kib_human);
            let text_size = m
                .binary_text_bytes
                .map_or_else(|| "n/a".to_owned(), format_bytes_human);
            let status = if m.passed {
                "pass".to_owned()
            } else {
                m.exit_code
                    .map_or_else(|| "signal".to_owned(), |code| format!("exit {code}"))
            };
            [
                m.benchmark_code.clone(),
                m.benchmark_id.clone(),
                m.engine.clone(),
                m.prepared_key.clone(),
                format!("{:.2}", m.wall_ms),
                rss,
                text_size,
                status,
            ]
        })
        .collect();
    render_markdown_table(&headers, &rows)
}

/// Renders benchmark measurements as pretty-printed JSON.
///
/// # Errors
///
/// Returns [`BenchError::Json`] if serialization fails.
pub fn render_measurements_json(measurements: &[Measurement]) -> Result<String, BenchError> {
    Ok(serde_json::to_string_pretty(measurements)?)
}

fn render_markdown_table<const N: usize>(headers: &[&str; N], rows: &[[String; N]]) -> String {
    let mut widths: [usize; N] = std::array::from_fn(|col| headers[col].len());
    for row in rows {
        for (width, cell) in widths.iter_mut().zip(row.iter()) {
            *width = (*width).max(cell.len());
        }
    }

    let mut out = String::new();
    write_table_row(&mut out, headers, &widths);
    out.push('|');
    for width in widths {
        out.push(' ');
        for _ in 0..width {
            out.push('-');
        }
        out.push_str(" |");
    }
    out.push('\n');
    for row in rows {
        let refs: [&str; N] = std::array::from_fn(|idx| row[idx].as_str());
        write_table_row(&mut out, &refs, &widths);
    }
    out
}

fn write_table_row<const N: usize>(out: &mut String, cells: &[&str; N], widths: &[usize; N]) {
    out.push('|');
    for (cell, &width) in cells.iter().zip(widths.iter()) {
        let _ = write!(out, " {cell:<width$} |");
    }
    out.push('\n');
}

fn format_kib_human(kib: u64) -> String {
    if kib >= 1024 {
        let whole = kib / 1024;
        let tenths = ((kib % 1024) * 10) / 1024;
        format!("{whole}.{tenths} MiB")
    } else {
        format!("{kib} KiB")
    }
}

fn format_bytes_human(bytes: u64) -> String {
    const MIB: u64 = 1024 * 1024;
    const KIB: u64 = 1024;
    if bytes >= MIB {
        let whole = bytes / MIB;
        let tenths = ((bytes % MIB) * 10) / MIB;
        format!("{whole}.{tenths} MiB")
    } else if bytes >= KIB {
        let whole = bytes / KIB;
        let tenths = ((bytes % KIB) * 10) / KIB;
        format!("{whole}.{tenths} KiB")
    } else {
        format!("{bytes} B")
    }
}

fn update_len_prefixed(hasher: &mut blake3::Hasher, bytes: &[u8]) {
    let len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
    hasher.update(&len.to_le_bytes());
    hasher.update(bytes);
}

fn hash_file_blake3(path: &Path) -> Result<String, BenchError> {
    let mut file = File::open(path).map_err(|source| BenchError::Io {
        path: path.to_path_buf(),
        source,
    })?;
    let mut hasher = blake3::Hasher::new();
    let mut buf = vec![0_u8; HASH_CHUNK_BYTES];
    loop {
        let read = file.read(&mut buf).map_err(|source| BenchError::Io {
            path: path.to_path_buf(),
            source,
        })?;
        if read == 0 {
            break;
        }
        hasher.update(&buf[..read]);
    }
    Ok(hasher.finalize().to_hex().to_string())
}

fn resolve_executable(program: &Path) -> PathBuf {
    if program.is_file() || program.components().count() > 1 {
        return program.to_path_buf();
    }
    if let Some(paths) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&paths) {
            let candidate = dir.join(program);
            if candidate.is_file() {
                return candidate;
            }
        }
    }
    program.to_path_buf()
}

#[cfg(test)]
mod tests {
    use std::fs;

    use tempfile::TempDir;

    use super::{
        BenchError, BenchmarkEngine, BenchmarkRunner, Measurement, PreparedKey, SemanticsAllowlist,
        filter_benchmarks, kore_benchmark_registry, parse_elf_text_section_size, parse_vm_hwm_kib,
        render_measurements_json, render_measurements_markdown, render_registry_json,
        render_registry_markdown,
    };

    #[test]
    fn semantics_allowlist_accepts_known_and_rejects_unknown() {
        let allowlist = SemanticsAllowlist::default_registry();
        assert!(allowlist.validate("kore").is_ok());
        assert!(allowlist.validate("imp").is_ok());

        let err = allowlist.validate("unknown-semantics");
        assert!(matches!(err, Err(BenchError::UnknownSemantics { .. })));
    }

    #[test]
    fn prepared_key_changes_when_binary_bytes_change() {
        let dir = TempDir::new().expect("temp dir");
        let bin_path = dir.path().join("fake-engine");

        fs::write(&bin_path, b"engine-binary-v1").expect("write v1");
        let key_v1 = PreparedKey::from_binary_path(
            &bin_path,
            "kore",
            "input-digest-abc",
            vec!["--fast".to_owned()],
        )
        .expect("compute v1 prepared key");

        fs::write(&bin_path, b"engine-binary-v2").expect("write v2");
        let key_v2 = PreparedKey::from_binary_path(
            &bin_path,
            "kore",
            "input-digest-abc",
            vec!["--fast".to_owned()],
        )
        .expect("compute v2 prepared key");

        assert_ne!(key_v1.binary_content_hash, key_v2.binary_content_hash);
        assert_ne!(key_v1.digest, key_v2.digest);
        assert_eq!(key_v1.digest.len(), 64);
    }

    #[test]
    fn kore_benchmark_registry_contains_b01_through_b05() {
        let registry = kore_benchmark_registry();
        let pairs: Vec<(&str, &str)> = registry
            .iter()
            .map(|spec| (spec.code.as_str(), spec.id.as_str()))
            .collect();
        assert_eq!(
            pairs,
            vec![
                ("B-01", "kore-compile"),
                ("B-02", "kore-check-warm"),
                ("B-03", "kore-mutant-1rule"),
                ("B-04", "kore-symbolic-c5369"),
                ("B-05", "kore-compare-direct"),
            ]
        );
        let filtered = filter_benchmarks(&registry, Some("kore"), Some("c5369"));
        assert_eq!(filtered.len(), 1);
        assert_eq!(filtered[0].code, "B-04");
    }

    #[test]
    fn renders_registry_and_measurements_in_json_and_markdown() {
        let registry = kore_benchmark_registry();
        let refs: Vec<_> = registry.iter().collect();

        let md = render_registry_markdown(&refs);
        assert!(md.contains("B-01"));
        assert!(md.contains("kore-compile"));
        assert!(md.contains("kore-compare-direct"));

        let json = render_registry_json(&refs).expect("registry json");
        let parsed: serde_json::Value = serde_json::from_str(&json).expect("parse registry json");
        assert_eq!(parsed.as_array().map(Vec::len), Some(5));

        let measurements = vec![Measurement {
            benchmark_code: "B-01".to_owned(),
            benchmark_id: "kore-compile".to_owned(),
            semantics: "kore".to_owned(),
            engine: "command".to_owned(),
            prepared_key: "0123456789abcdef".to_owned(),
            exit_code: Some(0),
            wall_ms: 12.34,
            peak_rss_kib: Some(2048),
            binary_text_bytes: Some(4096),
            passed: true,
        }];

        let m_md = render_measurements_markdown(&measurements);
        assert!(m_md.contains("kore-compile"));
        assert!(m_md.contains("2.0 MiB"));
        assert!(m_md.contains("4.0 KiB"));
        assert!(m_md.contains("pass"));

        let m_json = render_measurements_json(&measurements).expect("measurements json");
        let parsed_m: serde_json::Value =
            serde_json::from_str(&m_json).expect("parse measurements json");
        assert_eq!(parsed_m[0]["benchmark_code"], "B-01");
    }

    #[test]
    fn parses_vm_hwm_and_synthetic_elf64_text_size() {
        let status = "Name:\tkayo\nVmPeak:\t   10000 kB\nVmHWM:\t    4096 kB\nVmRSS:\t    2048 kB\n";
        assert_eq!(parse_vm_hwm_kib(status), Some(4096));
        assert_eq!(parse_vm_hwm_kib("VmRSS:\t 512 kB\n"), Some(512));

        let elf = build_synthetic_elf64_with_text_size(12_345);
        assert_eq!(parse_elf_text_section_size(&elf), Some(12_345));
        assert_eq!(parse_elf_text_section_size(b"not an elf"), None);
    }

    #[test]
    fn runner_rejects_disallowed_semantics_before_spawning() {
        let allowlist = SemanticsAllowlist::new(["imp"]);
        let engine = BenchmarkEngine::Command {
            program: "/bin/true".into(),
            args: Vec::new(),
        };
        let runner = BenchmarkRunner::new(allowlist, engine);
        let spec = &kore_benchmark_registry()[0];
        let err = runner.run_spec(spec, "digest", &[]);
        assert!(matches!(err, Err(BenchError::UnknownSemantics { .. })));
    }

    fn build_synthetic_elf64_with_text_size(text_size: u64) -> Vec<u8> {
        let shstrtab = b"\0.shstrtab\0.text\0";
        let shstrtab_off: u64 = 64;
        let shoff: u64 = 128;
        let shentsize: u16 = 64;
        let shnum: u16 = 3;
        let shstrndx: u16 = 1;

        let mut buf = vec![0_u8; 128 + 3 * 64];
        buf[0..4].copy_from_slice(&[0x7f, b'E', b'L', b'F']);
        buf[4] = 2;
        buf[5] = 1;
        buf[40..48].copy_from_slice(&shoff.to_le_bytes());
        buf[58..60].copy_from_slice(&shentsize.to_le_bytes());
        buf[60..62].copy_from_slice(&shnum.to_le_bytes());
        buf[62..64].copy_from_slice(&shstrndx.to_le_bytes());

        buf[64..64 + shstrtab.len()].copy_from_slice(shstrtab);

        // Section 1: .shstrtab (name offset = 1)
        let s1 = 128 + 64;
        buf[s1..s1 + 4].copy_from_slice(&1_u32.to_le_bytes());
        buf[s1 + 24..s1 + 32].copy_from_slice(&shstrtab_off.to_le_bytes());
        let strtab_len = u64::try_from(shstrtab.len()).expect("strtab len");
        buf[s1 + 32..s1 + 40].copy_from_slice(&strtab_len.to_le_bytes());

        // Section 2: .text (name offset = 11)
        let s2 = 128 + 2 * 64;
        buf[s2..s2 + 4].copy_from_slice(&11_u32.to_le_bytes());
        buf[s2 + 24..s2 + 32].copy_from_slice(&64_u64.to_le_bytes());
        buf[s2 + 32..s2 + 40].copy_from_slice(&text_size.to_le_bytes());

        buf
    }
}
