#![forbid(unsafe_code)]
//! Editor-agnostic spec hot-reload watcher for `kayo lsp --watch-spec`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::{Duration, Instant};

use kayo_dsl::lang::ide::GenericDslEngine;
use kayo_dsl::lang::manifest::KayoManifest;
use kayo_dsl::lang::module_sources::ModuleSources;
use kayo_lang_verify::lang::ide_verify::CachedVerifyOverlayProvider;
use kayo_lang_verify::lang::tool_registry::DiscoveredToolHandler;

use crate::CliError;
use crate::inspect_cmd::{
    LoadedSpecEngine, collect_tool_sources_confined, load_spec_engine_with_options_confined,
};
use crate::lsp_cmd::IdeSandbox;

/// Default polling interval for `--watch-spec` content-hash scans.
pub const DEFAULT_WATCH_POLL_INTERVAL: Duration = Duration::from_millis(250);

/// Result of polling [`SpecWatcher`] for specification changes.
#[derive(Debug)]
pub enum SpecReloadEvent {
    /// No watched `kayo.toml` or `.kayo` files changed since the previous poll.
    Unchanged,
    /// Watched spec files changed and reloaded cleanly into a fresh [`GenericDslEngine`].
    Reloaded {
        /// Fresh engine built under the watcher's configured sandbox policy.
        engine: Box<GenericDslEngine>,
        /// Shared verification-overlay provider bound to the reloaded engine.
        verify: Arc<CachedVerifyOverlayProvider>,
        /// Optional `[tools]` `IdeFormatProvider::fmt` synthesized function name.
        ide_format_fn: Option<String>,
        /// Optional standalone `[tools]` formatter handler loaded alongside a World-1 spec engine.
        ide_format_tool: Option<Box<DiscoveredToolHandler>>,
        /// Human-readable summary of changed spec files.
        summary: String,
    },
    /// Watched spec files changed, but reloading failed (e.g. broken in-progress edit).
    ///
    /// Callers must retain their last-known-good [`GenericDslEngine`] and emit a
    /// `window/logMessage` warning.
    Failed {
        /// Human-readable error message from manifest loading, parsing, or static checking.
        error: String,
    },
}

/// Content-hash watcher over `kayo.toml`, `.kayo`, and `[dependencies]` path files under a
/// specification directory.
#[derive(Debug, Clone)]
pub struct SpecWatcher {
    spec_path: PathBuf,
    watch_root: PathBuf,
    extra_watch_roots: Vec<PathBuf>,
    extra_watch_files: Vec<PathBuf>,
    grammar: Option<String>,
    handler: Option<String>,
    sandbox: IdeSandbox,
    wasm_fuel: Option<u64>,
    wasm_max_memory_bytes: Option<usize>,
    poll_interval: Duration,
    last_poll: Instant,
    hashes: BTreeMap<PathBuf, [u8; 32]>,
}

impl SpecWatcher {
    /// Creates a new [`SpecWatcher`] rooted at `spec_path`, recording initial BLAKE3 content
    /// hashes for all `kayo.toml`, `.kayo`, and resolved `[dependencies]` files.
    #[must_use]
    pub fn new(spec_path: PathBuf, grammar: Option<String>) -> Self {
        let watch_root = watch_root_for_spec(&spec_path);
        let (extra_watch_roots, extra_watch_files) = discover_extra_watch_targets(&spec_path);
        let hashes = scan_spec_hashes(
            &watch_root,
            &extra_watch_roots,
            &spec_path,
            &extra_watch_files,
        );
        Self {
            spec_path,
            watch_root,
            extra_watch_roots,
            extra_watch_files,
            grammar,
            handler: None,
            sandbox: IdeSandbox::default(),
            wasm_fuel: None,
            wasm_max_memory_bytes: None,
            poll_interval: DEFAULT_WATCH_POLL_INTERVAL,
            last_poll: Instant::now(),
            hashes,
        }
    }

    /// Configures the optional explicit `[tools]` `IdeCore` handler name preserved across hot-reloads.
    #[must_use]
    pub fn with_handler(mut self, handler: Option<String>) -> Self {
        self.handler = handler;
        self
    }

    /// Configures the sandbox backend and optional Wasm limits preserved across hot-reloads.
    ///
    /// When `sandbox == IdeSandbox::Wasm`, reloads exclusively use `IdeSandbox::Wasm` with the
    /// configured limits and never downgrade to host `CoreEval`.
    #[must_use]
    pub const fn with_sandbox(
        mut self,
        sandbox: IdeSandbox,
        wasm_fuel: Option<u64>,
        wasm_max_memory_bytes: Option<usize>,
    ) -> Self {
        self.sandbox = sandbox;
        self.wasm_fuel = wasm_fuel;
        self.wasm_max_memory_bytes = wasm_max_memory_bytes;
        self
    }

    /// Overrides the polling interval used by [`Self::poll_reload`] and the idle LSP loop.
    #[must_use]
    pub const fn with_poll_interval(mut self, interval: Duration) -> Self {
        self.poll_interval = interval;
        self
    }

    /// Returns the configured polling interval.
    #[must_use]
    pub const fn poll_interval(&self) -> Duration {
        self.poll_interval
    }

    /// Returns the configured sandbox backend.
    #[must_use]
    pub const fn sandbox(&self) -> IdeSandbox {
        self.sandbox
    }

    /// Returns the last-observed BLAKE3 content hashes keyed by file path.
    #[must_use]
    pub const fn tracked_files(&self) -> &BTreeMap<PathBuf, [u8; 32]> {
        &self.hashes
    }

    /// Throttled poll: skips filesystem scans when called within [`Self::poll_interval`] of the
    /// previous scan so rapid LSP messages never stall on synchronous hashing.
    pub fn poll_reload(&mut self) -> SpecReloadEvent {
        if self.last_poll.elapsed() < self.poll_interval {
            return SpecReloadEvent::Unchanged;
        }
        self.poll_reload_now()
    }

    /// Immediately scans watched spec files and dependency paths for content-hash changes and,
    /// when changed, reloads into a fresh [`GenericDslEngine`].
    pub fn poll_reload_now(&mut self) -> SpecReloadEvent {
        let handler = self.handler.clone();
        self.poll_reload_with_loader(move |spec, grammar, sandbox, fuel, mem| {
            load_spec_engine_with_options_confined(
                spec,
                grammar,
                handler.as_deref(),
                sandbox,
                fuel,
                mem,
                None,
            )
        })
    }

    fn poll_reload_with_loader<F>(&mut self, load_fn: F) -> SpecReloadEvent
    where
        F: FnOnce(
            &Path,
            Option<&str>,
            IdeSandbox,
            Option<u64>,
            Option<usize>,
        ) -> Result<LoadedSpecEngine, CliError>,
    {
        self.last_poll = Instant::now();
        let next_hashes = scan_spec_hashes(
            &self.watch_root,
            &self.extra_watch_roots,
            &self.spec_path,
            &self.extra_watch_files,
        );
        if next_hashes == self.hashes {
            return SpecReloadEvent::Unchanged;
        }
        let changed = diff_hash_maps(&self.hashes, &next_hashes);
        let pre_load_hashes = next_hashes.clone();
        self.hashes = next_hashes;

        let reload_sandbox = self.sandbox;

        match load_fn(
            &self.spec_path,
            self.grammar.as_deref(),
            reload_sandbox,
            self.wasm_fuel,
            self.wasm_max_memory_bytes,
        ) {
            Ok(loaded) => {
                let (mut extra_roots, mut extra_files) =
                    discover_extra_watch_targets(&self.spec_path);
                for path in loaded.fingerprint.module_files.keys() {
                    if !extra_files.contains(path) {
                        extra_files.push(path.clone());
                    }
                }
                extra_roots.sort();
                extra_roots.dedup();
                extra_files.sort();
                extra_files.dedup();
                self.extra_watch_roots = extra_roots;
                self.extra_watch_files = extra_files;
                let mut hashes = scan_spec_hashes(
                    &self.watch_root,
                    &self.extra_watch_roots,
                    &self.spec_path,
                    &self.extra_watch_files,
                );
                hashes.extend(pre_load_hashes);
                self.hashes = hashes;

                let names: Vec<String> = changed
                    .iter()
                    .map(|p| {
                        p.strip_prefix(&self.watch_root)
                            .unwrap_or(p)
                            .display()
                            .to_string()
                    })
                    .collect();
                let summary = format!("reloaded spec ({})", names.join(", "));
                SpecReloadEvent::Reloaded {
                    engine: Box::new(loaded.engine),
                    verify: loaded.verify,
                    ide_format_fn: loaded.ide_format_fn,
                    ide_format_tool: loaded.ide_format_tool.map(Box::new),
                    summary,
                }
            }
            Err(err) => {
                let (new_roots, new_files) = discover_extra_watch_targets(&self.spec_path);
                self.extra_watch_roots.extend(new_roots);
                self.extra_watch_roots.sort();
                self.extra_watch_roots.dedup();
                self.extra_watch_files.extend(new_files);
                self.extra_watch_files.sort();
                self.extra_watch_files.dedup();
                let mut hashes = scan_spec_hashes(
                    &self.watch_root,
                    &self.extra_watch_roots,
                    &self.spec_path,
                    &self.extra_watch_files,
                );
                hashes.extend(pre_load_hashes);
                self.hashes = hashes;
                SpecReloadEvent::Failed {
                    error: err.to_string(),
                }
            }
        }
    }
}

fn watch_root_for_spec(spec_path: &Path) -> PathBuf {
    if spec_path.is_dir() {
        spec_path.to_path_buf()
    } else {
        spec_path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .map_or_else(|| PathBuf::from("."), Path::to_path_buf)
    }
}

fn discover_extra_watch_targets(spec_path: &Path) -> (Vec<PathBuf>, Vec<PathBuf>) {
    let mut roots = Vec::new();
    let mut files = Vec::new();
    let is_manifest = spec_path.is_dir()
        || spec_path
            .file_name()
            .and_then(|n| n.to_str())
            .is_some_and(|n| n.eq_ignore_ascii_case("kayo.toml"));

    let entry_path = if is_manifest {
        let manifest_path = if spec_path.is_dir() {
            spec_path.join("kayo.toml")
        } else {
            spec_path.to_path_buf()
        };
        if let Ok(root_manifest) = KayoManifest::load(&manifest_path) {
            let entry = root_manifest.ide_entry_path();
            collect_dep_dirs(&root_manifest, &mut roots);
            for (_, tool_path) in root_manifest.tool_entries() {
                if let Some(parent) = tool_path.parent()
                    && parent.is_dir()
                {
                    roots.push(parent.to_path_buf());
                }
                if let Ok(sources) = collect_tool_sources_confined(&tool_path, None) {
                    files.extend(sources.module_files.into_keys());
                    for dep_manifest in sources.dep_manifests.into_keys() {
                        if let Some(dep_dir) = dep_manifest.parent()
                            && dep_dir.is_dir()
                        {
                            roots.push(dep_dir.to_path_buf());
                        }
                        files.push(dep_manifest);
                    }
                }
                files.push(tool_path);
            }
            Some(entry)
        } else {
            None
        }
    } else {
        Some(spec_path.to_path_buf())
    };

    if let Some(entry) = entry_path
        && let Ok((_, sources)) = ModuleSources::load(&entry)
    {
        files.extend(sources.pinned(&BTreeMap::new()).into_keys());
    }

    roots.sort();
    roots.dedup();
    files.sort();
    files.dedup();
    (roots, files)
}

fn collect_dep_dirs(root: &KayoManifest, out: &mut Vec<PathBuf>) {
    let mut visited = BTreeSet::new();
    let mut stack = vec![(root.clone(), true)];
    while let Some((manifest, include_dev_deps)) = stack.pop() {
        let mut dep_dirs: Vec<PathBuf> = manifest
            .dependencies
            .keys()
            .filter_map(|dep_name| manifest.dependency_dir(dep_name))
            .collect();
        if include_dev_deps {
            dep_dirs.extend(
                manifest
                    .dev_dependencies
                    .keys()
                    .filter_map(|dep_name| manifest.dev_dependency_dir(dep_name)),
            );
        }
        for dep_dir in dep_dirs {
            let canon = fs::canonicalize(&dep_dir).unwrap_or_else(|_| dep_dir.clone());
            if !visited.insert(canon) {
                continue;
            }
            if dep_dir.is_dir() {
                out.push(dep_dir.clone());
                let dep_manifest = dep_dir.join("kayo.toml");
                if let Ok(child) = KayoManifest::load(&dep_manifest) {
                    stack.push((child, false));
                }
            }
        }
    }
}

fn diff_hash_maps(
    prev: &BTreeMap<PathBuf, [u8; 32]>,
    next: &BTreeMap<PathBuf, [u8; 32]>,
) -> Vec<PathBuf> {
    let mut changed = Vec::new();
    for (path, hash) in next {
        if prev.get(path) != Some(hash) {
            changed.push(path.clone());
        }
    }
    for path in prev.keys() {
        if !next.contains_key(path) {
            changed.push(path.clone());
        }
    }
    changed
}

fn scan_spec_hashes(
    watch_root: &Path,
    extra_roots: &[PathBuf],
    spec_path: &Path,
    extra_files: &[PathBuf],
) -> BTreeMap<PathBuf, [u8; 32]> {
    let mut out = BTreeMap::new();
    collect_dir_hashes(watch_root, watch_root, &mut out);
    for dir in extra_roots {
        collect_dir_hashes(dir, dir, &mut out);
    }
    if spec_path.is_file()
        && !out.contains_key(spec_path)
        && let Ok(bytes) = fs::read(spec_path)
    {
        out.insert(spec_path.to_path_buf(), *blake3::hash(&bytes).as_bytes());
    }
    for file in extra_files {
        if file.is_file()
            && !out.contains_key(file)
            && let Ok(bytes) = fs::read(file)
        {
            out.insert(file.clone(), *blake3::hash(&bytes).as_bytes());
        }
    }
    out
}

fn collect_dir_hashes(root: &Path, dir: &Path, out: &mut BTreeMap<PathBuf, [u8; 32]>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        let Ok(file_type) = entry.file_type() else {
            continue;
        };
        if file_type.is_symlink() {
            continue;
        }
        if file_type.is_dir() {
            if should_skip_dir(root, &path) {
                continue;
            }
            collect_dir_hashes(root, &path, out);
        } else if file_type.is_file()
            && is_watched_spec_file(&path)
            && let Ok(bytes) = fs::read(&path)
        {
            out.insert(path, *blake3::hash(&bytes).as_bytes());
        }
    }
}

fn should_skip_dir(root: &Path, dir: &Path) -> bool {
    if dir == root {
        return false;
    }
    let Some(name) = dir.file_name().and_then(|n| n.to_str()) else {
        return true;
    };
    name.starts_with('.') || matches!(name, "target" | "node_modules")
}

fn is_watched_spec_file(path: &Path) -> bool {
    if path
        .file_name()
        .and_then(|n| n.to_str())
        .is_some_and(|n| n.eq_ignore_ascii_case("kayo.toml"))
    {
        return true;
    }
    path.extension()
        .and_then(|e| e.to_str())
        .is_some_and(|e| e.eq_ignore_ascii_case("kayo"))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn write_toy_isa_spec(dir: &Path, prefix: &str) {
        fs::write(
            dir.join("kayo.toml"),
            "[package]\nname = \"watch-isa\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n\n\
             [ide]\nextensions = [\"isa\"]\ndiag = \"isa_diag\"\nsymbols = \"isa_symbols\"\n",
        )
        .expect("write kayo.toml");
        fs::write(
            dir.join("main.kayo"),
            format!(
                "pub struct IsaDiag {{ span: Span, message: Str, severity: Str, uri: Option<Str> }}\n\
                 pub struct IsaSymbol {{ name: Str, kind: Str, span: Span, uri: Option<Str> }}\n\
                 pub query isa_diag(docs: List<(Str, Str)>) -> List<IsaDiag> {{\n\
                     List::fold(docs, [], |acc, entry| {{\n\
                         let (uri, content) = entry;\n\
                         if !Str::starts_with(content, \"{prefix}\") {{\n\
                             List::push(acc, new IsaDiag {{\n\
                                 span: span_of(content),\n\
                                 message: \"missing prefix {prefix}\",\n\
                                 severity: \"error\",\n\
                                 uri: Option::Some(uri),\n\
                             }})\n\
                         }} else {{ acc }}\n\
                     }})\n\
                 }}\n\
                 pub query isa_symbols(docs: List<(Str, Str)>) -> List<IsaSymbol> {{\n\
                     List::fold(docs, [], |acc, entry| {{\n\
                         let (uri, _) = entry;\n\
                         List::push(acc, new IsaSymbol {{ name: uri, kind: \"image\", span: span_of(uri), uri: Option::Some(uri) }})\n\
                     }})\n\
                 }}\n"
            ),
        )
        .expect("write main.kayo");
    }

    #[test]
    fn spec_watcher_retains_stability_on_broken_edit_and_reloads_on_fix() {
        let dir = tempfile::tempdir().expect("tempdir");
        write_toy_isa_spec(dir.path(), "ISA:");

        let mut watcher = SpecWatcher::new(dir.path().join("kayo.toml"), None);
        assert_eq!(watcher.tracked_files().len(), 2);
        assert!(matches!(
            watcher.poll_reload_now(),
            SpecReloadEvent::Unchanged
        ));

        // Broken in-progress edit must produce Failed without panicking.
        fs::write(dir.path().join("main.kayo"), "pub query broken( -> {\n").expect("broken write");
        let failed = watcher.poll_reload_now();
        assert!(
            matches!(failed, SpecReloadEvent::Failed { .. }),
            "expected Failed on broken spec, got {failed:?}"
        );
        // Subsequent poll with unchanged broken content stays quiet (Unchanged).
        assert!(matches!(
            watcher.poll_reload_now(),
            SpecReloadEvent::Unchanged
        ));

        // Fix spec with new required prefix `ROM:` -> clean hot-reload!
        write_toy_isa_spec(dir.path(), "ROM:");
        let reloaded = watcher.poll_reload_now();
        let SpecReloadEvent::Reloaded { mut engine, .. } = reloaded else {
            panic!("expected Reloaded after fixing spec, got {reloaded:?}");
        };
        let diags = engine.update_document("file:///a.isa", "ISA:0102".to_owned());
        assert_eq!(diags.len(), 1);
        assert!(diags[0].message.contains("missing prefix ROM:"));
        let clean = engine.update_document("file:///a.isa", "ROM:0102".to_owned());
        assert!(clean.is_empty());
    }

    #[test]
    fn watch_root_for_bare_relative_kayo_toml_resolves_to_dot() {
        assert_eq!(watch_root_for_spec(Path::new("kayo.toml")), Path::new("."));
        assert_eq!(
            watch_root_for_spec(Path::new("sub/kayo.toml")),
            Path::new("sub")
        );
    }

    #[test]
    fn poll_reload_throttles_within_interval_while_poll_reload_now_is_immediate() {
        let dir = tempfile::tempdir().expect("tempdir");
        write_toy_isa_spec(dir.path(), "ISA:");

        let mut watcher = SpecWatcher::new(dir.path().join("kayo.toml"), None)
            .with_poll_interval(Duration::from_secs(60));
        write_toy_isa_spec(dir.path(), "ROM:");

        // Throttled poll skips synchronous hash scan within poll_interval.
        assert!(matches!(watcher.poll_reload(), SpecReloadEvent::Unchanged));
        // Immediate deterministic poll detects the change right away.
        assert!(matches!(
            watcher.poll_reload_now(),
            SpecReloadEvent::Reloaded { .. }
        ));
    }

    #[test]
    fn spec_watcher_watches_local_path_dependencies() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let dep_dir = tmp.path().join("dep_pkg");
        let app_dir = tmp.path().join("app_pkg");
        fs::create_dir_all(&dep_dir).expect("mkdir dep");
        fs::create_dir_all(&app_dir).expect("mkdir app");

        fs::write(
            dep_dir.join("kayo.toml"),
            "[package]\nname = \"dep_pkg\"\nversion = \"0.1.0\"\nentry = \"lib.kayo\"\n",
        )
        .expect("write dep kayo.toml");
        fs::write(
            dep_dir.join("lib.kayo"),
            "pub fn required_prefix() -> Str { \"ISA:\" }\n",
        )
        .expect("write dep lib.kayo");

        fs::write(
            app_dir.join("kayo.toml"),
            "[package]\nname = \"app_pkg\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n\n\
             [dependencies]\ndep_pkg = { path = \"../dep_pkg\" }\n\n\
             [ide]\nextensions = [\"isa\"]\ndiag = \"isa_diag\"\n",
        )
        .expect("write app kayo.toml");
        fs::write(
            app_dir.join("main.kayo"),
            "import dep_pkg::lib::{required_prefix};\n\
             pub struct IsaDiag { span: Span, message: Str, severity: Str, uri: Option<Str> }\n\
             pub query isa_diag(docs: List<(Str, Str)>) -> List<IsaDiag> {\n\
                 let p = required_prefix();\n\
                 List::fold(docs, [], |acc, entry| {\n\
                     let (uri, content) = entry;\n\
                     if !Str::starts_with(content, p) {\n\
                         List::push(acc, new IsaDiag {\n\
                             span: span_of(content),\n\
                             message: \"missing \" ++ p,\n\
                             severity: \"error\",\n\
                             uri: Option::Some(uri),\n\
                         })\n\
                     } else { acc }\n\
                 })\n\
             }\n",
        )
        .expect("write app main.kayo");

        let mut watcher = SpecWatcher::new(app_dir.join("kayo.toml"), None);
        assert!(
            watcher
                .tracked_files()
                .keys()
                .any(|p| p.ends_with("lib.kayo")),
            "expected dependency lib.kayo to be watched: {:?}",
            watcher.tracked_files().keys().collect::<Vec<_>>()
        );

        // Edit the dependency's lib.kayo to require `ROM:` instead of `ISA:`.
        fs::write(
            dep_dir.join("lib.kayo"),
            "pub fn required_prefix() -> Str { \"ROM:\" }\n",
        )
        .expect("update dep lib.kayo");

        let reloaded = watcher.poll_reload_now();
        let SpecReloadEvent::Reloaded { mut engine, .. } = reloaded else {
            panic!("expected Reloaded on dependency edit, got {reloaded:?}");
        };
        let diags = engine.update_document("file:///a.isa", "ISA:01".to_owned());
        assert_eq!(diags.len(), 1);
        assert!(diags[0].message.contains("missing ROM:"));
    }

    #[test]
    fn spec_watcher_preserves_wasm_sandbox_never_downgrading_to_core() {
        let dir = tempfile::tempdir().expect("tempdir");
        write_toy_isa_spec(dir.path(), "ISA:");

        let mut watcher = SpecWatcher::new(dir.path().join("kayo.toml"), None)
            .with_sandbox(IdeSandbox::Wasm, Some(1), None);
        assert_eq!(watcher.sandbox(), IdeSandbox::Wasm);

        write_toy_isa_spec(dir.path(), "ROM:");
        let ev = watcher.poll_reload_now();
        #[cfg(not(feature = "wasm-hooks"))]
        {
            assert!(
                matches!(ev, SpecReloadEvent::Failed { ref error } if error.contains("wasm-hooks")),
                "without wasm-hooks feature, Wasm watcher must fail instead of downgrading to CoreEval: {ev:?}"
            );
        }
        #[cfg(feature = "wasm-hooks")]
        {
            let SpecReloadEvent::Reloaded { mut engine, .. } = ev else {
                panic!("expected Wasm reload to succeed with wasm-hooks enabled, got {ev:?}");
            };
            // With fuel=1 preserved, the reloaded Wasm engine must report budget exhaustion.
            let diags = engine.update_document("file:///a.isa", "ROM:01".to_owned());
            assert!(
                diags
                    .iter()
                    .any(|d| d.code.as_deref() == Some("ide-budget-exceeded")),
                "reloaded engine must preserve wasm_fuel=1 rather than downgrading to host CoreEval: {diags:?}"
            );
        }
    }

    #[test]
    fn spec_watcher_does_not_lose_edit_written_during_reload() {
        let dir = tempfile::tempdir().expect("tempdir");
        write_toy_isa_spec(dir.path(), "ISA:");
        let mut watcher = SpecWatcher::new(dir.path().join("kayo.toml"), None);

        // Save A triggers reload; while reload runs, format-on-save writes B.
        write_toy_isa_spec(dir.path(), "MID:");
        let first = watcher.poll_reload_with_loader(|spec, grammar, sandbox, fuel, mem| {
            let loaded = load_spec_engine_with_options_confined(
                spec, grammar, None, sandbox, fuel, mem, None,
            )?;
            write_toy_isa_spec(dir.path(), "FINAL:");
            Ok(loaded)
        });
        let SpecReloadEvent::Reloaded {
            engine: mut mid_engine,
            ..
        } = first
        else {
            panic!("expected first Reloaded for MID:, got {first:?}");
        };
        assert!(
            mid_engine
                .update_document("file:///a.isa", "MID:01".to_owned())
                .is_empty()
        );

        // Next poll MUST detect FINAL: (not masked by post-load scan).
        let second = watcher.poll_reload_now();
        let SpecReloadEvent::Reloaded {
            engine: mut final_engine,
            ..
        } = second
        else {
            panic!("expected second Reloaded for edit landing during reload, got {second:?}");
        };
        let diags = final_engine.update_document("file:///a.isa", "MID:01".to_owned());
        assert_eq!(diags.len(), 1);
        assert!(diags[0].message.contains("missing prefix FINAL:"));
        assert!(
            final_engine
                .update_document("file:///a.isa", "FINAL:01".to_owned())
                .is_empty()
        );
    }

    #[test]
    fn spec_watcher_refreshes_watch_targets_on_failed_reload_for_new_broken_dep() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let dep_dir = tmp.path().join("ext_dep");
        let app_dir = tmp.path().join("app");
        fs::create_dir_all(&dep_dir).expect("mkdir ext_dep");
        fs::create_dir_all(&app_dir).expect("mkdir app");

        write_toy_isa_spec(&app_dir, "ISA:");
        let mut watcher = SpecWatcher::new(app_dir.join("kayo.toml"), None);

        // Create a broken external dependency and wire it into app/kayo.toml.
        fs::write(
            dep_dir.join("kayo.toml"),
            "[package]\nname = \"ext_dep\"\nversion = \"0.1.0\"\nentry = \"lib.kayo\"\n",
        )
        .expect("write dep kayo.toml");
        fs::write(dep_dir.join("lib.kayo"), "pub fn broken( -> {\n").expect("write broken dep");
        fs::write(
            app_dir.join("kayo.toml"),
            "[package]\nname = \"watch-isa\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n\n\
             [dependencies]\next_dep = { path = \"../ext_dep\" }\n\n\
             [ide]\nextensions = [\"isa\"]\ndiag = \"isa_diag\"\n",
        )
        .expect("update app kayo.toml");
        fs::write(
            app_dir.join("main.kayo"),
            "import ext_dep::lib::{prefix};\n\
             pub struct IsaDiag { span: Span, message: Str, severity: Str, uri: Option<Str> }\n\
             pub query isa_diag(docs: List<(Str, Str)>) -> List<IsaDiag> {\n\
                 let p = prefix();\n\
                 List::fold(docs, [], |acc, entry| {\n\
                     let (uri, content) = entry;\n\
                     if !Str::starts_with(content, p) {\n\
                         List::push(acc, new IsaDiag {\n\
                             span: span_of(content),\n\
                             message: \"missing \" ++ p,\n\
                             severity: \"error\",\n\
                             uri: Option::Some(uri),\n\
                         })\n\
                     } else { acc }\n\
                 })\n\
             }\n",
        )
        .expect("update app main.kayo");

        assert!(matches!(
            watcher.poll_reload_now(),
            SpecReloadEvent::Failed { .. }
        ));

        // Fixing ONLY the external dependency must trigger Reloaded!
        fs::write(
            dep_dir.join("lib.kayo"),
            "pub fn prefix() -> Str { \"EXT:\" }\n",
        )
        .expect("fix dep lib.kayo");
        let reloaded = watcher.poll_reload_now();
        let SpecReloadEvent::Reloaded { mut engine, .. } = reloaded else {
            panic!("expected Reloaded after fixing external dep, got {reloaded:?}");
        };
        let diags = engine.update_document("file:///a.isa", "ISA:01".to_owned());
        assert_eq!(diags.len(), 1);
        assert!(diags[0].message.contains("missing EXT:"));
    }

    fn assert_reload_resolves_cross_document_line_col_refs(sandbox: IdeSandbox) {
        let dir = tempfile::tempdir().expect("tempdir");
        fs::write(
            dir.path().join("kayo.toml"),
            "[package]\nname = \"watch-refs\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n\n\
             [ide]\nextensions = [\"x\"]\nrefs = \"x_refs\"\n",
        )
        .expect("write kayo.toml");
        let write_spec = |def_line: u32| {
            fs::write(
                dir.path().join("main.kayo"),
                format!(
                    "pub struct R {{ start_line: U64, start_col: U64, end_line: U64, end_col: U64 }}\n\
                     pub struct E {{ use_uri: Option<Str>, use_span: R, def_uri: Option<Str>, def_span: R, name: Str }}\n\
                     pub query x_refs(uri: Str, text: Str) -> List<E> {{\n\
                         if text == \"use\" {{\n\
                             [new E {{\n\
                                 use_uri: Option::Some(uri),\n\
                                 use_span: new R {{ start_line: 1, start_col: 1, end_line: 1, end_col: 4 }},\n\
                                 def_uri: Option::Some(\"file:///b.x\"),\n\
                                 def_span: new R {{ start_line: {def_line}, start_col: 2, end_line: {def_line}, end_col: 5 }},\n\
                                 name: \"sym\",\n\
                             }}]\n\
                         }} else {{ [] }}\n\
                     }}\n"
                ),
            )
            .expect("write main.kayo");
        };
        write_spec(1);
        let mut watcher = SpecWatcher::new(dir.path().join("kayo.toml"), None)
            .with_sandbox(sandbox, None, None);
        write_spec(3);
        let reloaded = watcher.poll_reload_now();
        let SpecReloadEvent::Reloaded { mut engine, .. } = reloaded else {
            panic!("expected Reloaded, got {reloaded:?}");
        };
        engine.update_document("file:///a.x", "use".to_owned());
        engine.update_document("file:///b.x", "first\nsecond\n λdef\n".to_owned());
        let def = engine
            .goto_definition("file:///a.x", 1, 2)
            .expect("cross-document definition");
        assert_eq!(def.uri, "file:///b.x");
        assert_eq!((def.range.start_line, def.range.start_col), (3, 2));
        assert_eq!((def.range.end_line, def.range.end_col), (3, 5));
    }

    #[test]
    fn reloaded_engine_resolves_cross_document_line_col_refs_after_replay() {
        assert_reload_resolves_cross_document_line_col_refs(IdeSandbox::Core);
    }

    #[cfg(feature = "wasm-hooks")]
    #[test]
    fn reloaded_wasm_lsp_engine_resolves_cross_document_line_col_refs_after_replay() {
        assert_reload_resolves_cross_document_line_col_refs(IdeSandbox::Wasm);
    }

    #[test]
    fn spec_watcher_reloads_on_tools_file_and_dev_dependency_edit() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let dev_dir = tmp.path().join("dev_rules");
        let app_dir = tmp.path().join("app");
        fs::create_dir_all(dev_dir.join("src")).expect("mkdir dev_rules/src");
        fs::create_dir_all(app_dir.join("src")).expect("mkdir app/src");
        fs::create_dir_all(app_dir.join("tools")).expect("mkdir app/tools");

        fs::write(
            dev_dir.join("kayo.toml"),
            "[package]\nname = \"dev-rules\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n",
        )
        .expect("write dev_rules kayo.toml");
        fs::write(
            dev_dir.join("src/main.kayo"),
            "pub fn required_tag() -> Str { \"V1:\" }\n",
        )
        .expect("write dev_rules main.kayo");

        fs::write(
            app_dir.join("kayo.toml"),
            "[package]\nname = \"watch-tools\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [dev-dependencies]\ndev-rules = { path = \"../dev_rules\" }\n\n\
             [tools]\nide = \"tools/ide.kayo\"\n",
        )
        .expect("write app kayo.toml");
        fs::write(app_dir.join("src/main.kayo"), "pub fn ok() -> U8 { 1 }\n")
            .expect("write app main.kayo");
        let write_ide_tool = |msg_prefix: &str| {
            fs::write(
                app_dir.join("tools/ide.kayo"),
                format!(
                    "import dev_rules::main::{{required_tag}};\n\
                     import kayo_ide::ide::{{IdeCore, IdeDiag, IdeRef, IdeSymbol}};\n\
                     fn do_diag(files: List<(Str, Str)>) -> List<IdeDiag> {{\n\
                         let tag = required_tag();\n\
                         List::fold(files, [], |acc, entry| {{\n\
                             let (uri, src) = entry;\n\
                             if !Str::starts_with(src, tag) {{\n\
                                 List::push(acc, new IdeDiag {{\n\
                                     span: span_of(src),\n\
                                     message: \"{msg_prefix}\" ++ tag,\n\
                                     severity: \"error\",\n\
                                     code: Option::None,\n\
                                     hint: Option::None,\n\
                                     uri: Option::Some(uri),\n\
                                     related: [],\n\
                                 }})\n\
                             }} else {{ acc }}\n\
                         }})\n\
                     }}\n\
                     fn do_syms(files: List<(Str, Str)>) -> List<IdeSymbol> {{ [] }}\n\
                     fn do_refs(files: List<(Str, Str)>) -> List<IdeRef> {{ [] }}\n\
                     pub machine WatchToolsIde : IdeCore {{\n\
                         rule diag = do_diag;\n\
                         rule symbols = do_syms;\n\
                         rule refs = do_refs;\n\
                     }}\n"
                ),
            )
            .expect("write tools/ide.kayo");
        };
        write_ide_tool("need ");

        let mut watcher = SpecWatcher::new(app_dir.join("kayo.toml"), None);
        assert!(
            watcher
                .tracked_files()
                .keys()
                .any(|p| p.ends_with("tools/ide.kayo")),
            "watcher must track tools/ide.kayo"
        );
        assert!(
            watcher
                .tracked_files()
                .keys()
                .any(|p| p.ends_with("dev_rules/src/main.kayo")),
            "watcher must track [dev-dependencies] files"
        );

        // 1. Edit tools/ide.kayo -> hot-reload!
        write_ide_tool("missing ");
        let ev1 = watcher.poll_reload_now();
        let SpecReloadEvent::Reloaded { mut engine, .. } = ev1 else {
            panic!("expected Reloaded after editing tools/ide.kayo, got {ev1:?}");
        };
        let d1 = engine.update_document("file:///x.dat", "BAD".to_owned());
        assert_eq!(d1.len(), 1);
        assert_eq!(d1[0].message, "missing V1:");

        // 2. Edit [dev-dependencies] file -> hot-reload!
        fs::write(
            dev_dir.join("src/main.kayo"),
            "pub fn required_tag() -> Str { \"V2:\" }\n",
        )
        .expect("update dev_rules main.kayo");
        let ev2 = watcher.poll_reload_now();
        let SpecReloadEvent::Reloaded { mut engine, .. } = ev2 else {
            panic!("expected Reloaded after editing [dev-dependencies], got {ev2:?}");
        };
        let d2 = engine.update_document("file:///x.dat", "V1:ok".to_owned());
        assert_eq!(d2.len(), 1);
        assert_eq!(d2[0].message, "missing V2:");
    }

    #[test]
    fn spec_watcher_preserves_native_sandbox_never_downgrading_to_core() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let app_dir = tmp.path().join("stateful_watch");
        fs::create_dir_all(app_dir.join("src")).expect("mkdir src");
        fs::create_dir_all(app_dir.join("tools")).expect("mkdir tools");
        fs::write(
            app_dir.join("kayo.toml"),
            "[package]\nname = \"stateful-watch\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\nide = \"tools/ide.kayo\"\n",
        )
        .expect("write kayo.toml");
        fs::write(app_dir.join("src/main.kayo"), "pub fn ok() -> U8 { 1 }\n")
            .expect("write main.kayo");
        let write_stateful = |label: &str| {
            fs::write(
                app_dir.join("tools/ide.kayo"),
                format!(
                    "import kayo_ide::ide::{{IdeCore, IdeDiag, IdeRef, IdeSymbol}};\n\
                     pub machine StatefulIde : IdeCore {{\n\
                         tapes {{ count: U64 }}\n\
                         rule diag(files: List<(Str, Str)>) -> List<IdeDiag> {{ count: c => c + 1 }} where {{\n\
                             [new IdeDiag {{\n\
                                 span: span_of(files),\n\
                                 message: \"{label}\",\n\
                                 severity: \"warning\",\n\
                                 code: Option::Some(\"ST\"),\n\
                                 hint: Option::None,\n\
                                 uri: Option::None,\n\
                                 related: [],\n\
                             }}]\n\
                         }}\n\
                         rule symbols(files: List<(Str, Str)>) -> List<IdeSymbol> {{ count: c => c + 1 }} where {{ [] }}\n\
                         rule refs(files: List<(Str, Str)>) -> List<IdeRef> {{ count: c => c + 1 }} where {{ [] }}\n\
                     }}\n"
                ),
            )
            .expect("write stateful tools/ide.kayo");
        };
        write_stateful("v1");

        let mut watcher = SpecWatcher::new(app_dir.join("kayo.toml"), None)
            .with_sandbox(IdeSandbox::Native, None, None);
        assert_eq!(watcher.sandbox(), IdeSandbox::Native);

        write_stateful("v2");
        let ev = watcher.poll_reload_now();
        let SpecReloadEvent::Reloaded { mut engine, .. } = ev else {
            panic!("expected Reloaded on edit, got {ev:?}");
        };
        let diags = engine.update_document("file:///doc.x", "hi".to_owned());
        assert!(
            diags
                .iter()
                .any(|d| d.message.contains("stateful") && d.message.contains("--sandbox native")),
            "reloaded engine must preserve IdeSandbox::Native and refuse stateful handler (not downgrade to Core): {diags:?}"
        );
    }

    #[test]
    fn r2b_m6_spec_watcher_tracks_nested_tools_manifest_deps_from_startup_and_across_failures() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let shared_dir = tmp.path().join("shared");
        let app_dir = tmp.path().join("app");
        fs::create_dir_all(&shared_dir).expect("mkdir shared");
        fs::create_dir_all(app_dir.join("src")).expect("mkdir src");
        fs::create_dir_all(app_dir.join("tools")).expect("mkdir tools");

        fs::write(
            shared_dir.join("kayo.toml"),
            "[package]\nname = \"shared\"\nversion = \"0.1.0\"\nentry = \"lib.kayo\"\n",
        )
        .expect("write shared/kayo.toml");
        fs::write(
            shared_dir.join("lib.kayo"),
            "pub fn tag() -> Str { \"V1\" }\n",
        )
        .expect("write shared/lib.kayo");

        fs::write(
            app_dir.join("kayo.toml"),
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [tools]\nide = \"tools/ide.kayo\"\n",
        )
        .expect("write app/kayo.toml");
        fs::write(app_dir.join("src/main.kayo"), "pub fn noop() -> U64 { 0 }\n")
            .expect("write app/src/main.kayo");
        fs::write(
            app_dir.join("tools/kayo.toml"),
            "[package]\nname = \"app-tools\"\nversion = \"0.1.0\"\nentry = \"ide.kayo\"\n\n\
             [dependencies]\nshared = { path = \"../../shared\" }\n",
        )
        .expect("write app/tools/kayo.toml");
        fs::write(
            app_dir.join("tools/ide.kayo"),
            "import kayo_ide::ide::{IdeCore, IdeDiag, IdeRef, IdeSymbol};\n\
             import shared::lib::{tag};\n\
             fn d(files: List<(Str, Str)>) -> List<IdeDiag> {\n\
                 [new IdeDiag {\n\
                     span: span_of(files),\n\
                     message: tag(),\n\
                     severity: \"warning\",\n\
                     code: Option::Some(\"TAG\"),\n\
                     hint: Option::None,\n\
                     uri: Option::None,\n\
                     related: [],\n\
                 }]\n\
             }\n\
             fn s(files: List<(Str, Str)>) -> List<IdeSymbol> { [] }\n\
             fn r(files: List<(Str, Str)>) -> List<IdeRef> { [] }\n\
             pub machine NestedIde : IdeCore { rule diag = d; rule symbols = s; rule refs = r; }\n",
        )
        .expect("write app/tools/ide.kayo");

        let mut watcher = SpecWatcher::new(app_dir.join("kayo.toml"), None)
            .with_sandbox(IdeSandbox::Core, None, None);

        // Editing sibling `shared/lib.kayo` immediately triggers a reload from startup.
        fs::write(
            shared_dir.join("lib.kayo"),
            "pub fn tag() -> Str { \"V2\" }\n",
        )
        .expect("edit shared/lib.kayo to V2");
        let ev1 = watcher.poll_reload_now();
        let SpecReloadEvent::Reloaded { mut engine, .. } = ev1 else {
            panic!("expected Reloaded after editing nested tools/kayo.toml dependency: {ev1:?}");
        };
        let d1 = engine.update_document("file:///x.dat", "hello".to_owned());
        assert_eq!(d1[0].message, "V2");

        // Break shared/lib.kayo -> reload fails, then fix it -> watcher must still track shared/lib.kayo!
        fs::write(shared_dir.join("lib.kayo"), "pub fn tag( -> broken\n")
            .expect("break shared/lib.kayo");
        let ev_fail = watcher.poll_reload_now();
        assert!(
            matches!(ev_fail, SpecReloadEvent::Failed { .. }),
            "expected Failed reload on broken shared/lib.kayo: {ev_fail:?}"
        );

        fs::write(
            shared_dir.join("lib.kayo"),
            "pub fn tag() -> Str { \"V3\" }\n",
        )
        .expect("fix shared/lib.kayo to V3");
        let ev2 = watcher.poll_reload_now();
        let SpecReloadEvent::Reloaded { mut engine, .. } = ev2 else {
            panic!("expected Reloaded after fixing shared/lib.kayo following failed reload: {ev2:?}");
        };
        let d2 = engine.update_document("file:///x.dat", "hello".to_owned());
        assert_eq!(d2[0].message, "V3");
    }
}
