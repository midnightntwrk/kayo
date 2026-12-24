#![forbid(unsafe_code)]
//! Editor-agnostic spec hot-reload watcher for `kayo lsp --watch-spec`.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Duration;

use kayo_dsl::lang::ide::GenericDslEngine;

use crate::lsp_cmd::{IdeProviderBackend, load_generic_engine_with_backend};

/// Default polling interval for `--watch-spec` content-hash scans.
pub const DEFAULT_WATCH_POLL_INTERVAL: Duration = Duration::from_millis(150);

/// Result of polling [`SpecWatcher`] for specification changes.
#[derive(Debug)]
pub enum SpecReloadEvent {
    /// No watched `kayo.toml` or `.kayo` files changed since the previous poll.
    Unchanged,
    /// Watched spec files changed and reloaded cleanly into a fresh [`GenericDslEngine`].
    Reloaded {
        /// Fresh engine built on the fast `CoreEval` path for sub-second hot-reload.
        engine: Box<GenericDslEngine>,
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

/// Content-hash watcher over `kayo.toml` and `.kayo` files under a specification directory.
#[derive(Debug, Clone)]
pub struct SpecWatcher {
    spec_path: PathBuf,
    watch_root: PathBuf,
    grammar: Option<String>,
    poll_interval: Duration,
    hashes: BTreeMap<PathBuf, [u8; 32]>,
}

impl SpecWatcher {
    /// Creates a new [`SpecWatcher`] rooted at `spec_path`, recording initial BLAKE3 content
    /// hashes for all `kayo.toml` and `.kayo` files under the spec directory.
    #[must_use]
    pub fn new(spec_path: PathBuf, grammar: Option<String>) -> Self {
        let watch_root = if spec_path.is_dir() {
            spec_path.clone()
        } else {
            spec_path
                .parent()
                .map_or_else(|| PathBuf::from("."), Path::to_path_buf)
        };
        let hashes = scan_spec_hashes(&watch_root, &spec_path);
        Self {
            spec_path,
            watch_root,
            grammar,
            poll_interval: DEFAULT_WATCH_POLL_INTERVAL,
            hashes,
        }
    }

    /// Overrides the polling interval used by the LSP loop while idle.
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

    /// Returns the last-observed BLAKE3 content hashes keyed by file path.
    #[must_use]
    pub const fn tracked_files(&self) -> &BTreeMap<PathBuf, [u8; 32]> {
        &self.hashes
    }

    /// Scans the spec directory for content-hash changes and, when changed, attempts a fast
    /// `CoreEval` reload into a fresh [`GenericDslEngine`].
    pub fn poll_reload(&mut self) -> SpecReloadEvent {
        let next_hashes = scan_spec_hashes(&self.watch_root, &self.spec_path);
        if next_hashes == self.hashes {
            return SpecReloadEvent::Unchanged;
        }
        let changed = diff_hash_maps(&self.hashes, &next_hashes);
        self.hashes = next_hashes;

        match load_generic_engine_with_backend(
            Some(&self.spec_path),
            self.grammar.as_deref(),
            IdeProviderBackend::CoreEval,
        ) {
            Ok(Some(engine)) => {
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
                    engine: Box::new(engine),
                    summary,
                }
            }
            Ok(None) => SpecReloadEvent::Failed {
                error: format!(
                    "spec `{}` produced no generic DSL engine",
                    self.spec_path.display()
                ),
            },
            Err(err) => SpecReloadEvent::Failed {
                error: err.to_string(),
            },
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

fn scan_spec_hashes(watch_root: &Path, spec_path: &Path) -> BTreeMap<PathBuf, [u8; 32]> {
    let mut out = BTreeMap::new();
    collect_dir_hashes(watch_root, watch_root, &mut out);
    if spec_path.is_file()
        && !out.contains_key(spec_path)
        && let Ok(bytes) = fs::read(spec_path)
    {
        out.insert(spec_path.to_path_buf(), *blake3::hash(&bytes).as_bytes());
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
        assert!(matches!(watcher.poll_reload(), SpecReloadEvent::Unchanged));

        // Broken in-progress edit must produce Failed without panicking.
        fs::write(dir.path().join("main.kayo"), "pub query broken( -> {\n").expect("broken write");
        let failed = watcher.poll_reload();
        assert!(
            matches!(failed, SpecReloadEvent::Failed { .. }),
            "expected Failed on broken spec, got {failed:?}"
        );
        // Subsequent poll with unchanged broken content stays quiet (Unchanged).
        assert!(matches!(watcher.poll_reload(), SpecReloadEvent::Unchanged));

        // Fix spec with new required prefix `ROM:` -> clean hot-reload!
        write_toy_isa_spec(dir.path(), "ROM:");
        let reloaded = watcher.poll_reload();
        let SpecReloadEvent::Reloaded { mut engine, .. } = reloaded else {
            panic!("expected Reloaded after fixing spec, got {reloaded:?}");
        };
        let diags = engine.update_document("file:///a.isa", "ISA:0102".to_owned());
        assert_eq!(diags.len(), 1);
        assert!(diags[0].message.contains("missing prefix ROM:"));
        let clean = engine.update_document("file:///a.isa", "ROM:0102".to_owned());
        assert!(clean.is_empty());
    }
}
