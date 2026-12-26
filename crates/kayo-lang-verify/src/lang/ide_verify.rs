#![forbid(unsafe_code)]
//! Cached Z3 CAS and hillclimb verification overlays (`codeLens`/`inlayHint`) and transient
//! `try_law` probing for IDE and `kayo inspect` surfaces.

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::sync::{Arc, RwLock};

use super::ast::TopItem;
use super::cache::{ArtifactCache, ToolchainId};
use super::core_ir::{CoreProgram, DeclNamespace};
use super::ide::{IdeRange, LawProofEntry, LawProofStatus, LineIndex, LineText};
use super::ide_contract::{
    CancelToken, IdeCodeLens, IdeInlayHint, IdeProviderError, IdeVerifyOverlayProvider,
    TryLawRequest, TryLawVerdict,
};
use super::parser::parse_program;
use super::prove;
use super::span::LangError;

/// Verification-overlay provider serving cached Z3 proof verdicts and hillclimb surviving-mutant
/// counts for `codeLens`/`inlayHint` without ever invoking Z3 or live mutation testing during
/// interactive editor queries.
///
/// Interactive `code_lenses` and `inlay_hints` requests are strictly read-only over the in-memory
/// cache and optional [`ArtifactCache`] CAS. Asynchronous background callers (`kayo lsp`,
/// `kayo inspect --prove`) populate the cache via [`Self::warm_prove_laws`] and then refresh
/// editor lenses (`workspace/codeLens/refresh`).
pub struct CachedVerifyOverlayProvider {
    core: Arc<CoreProgram>,
    spec_source: Option<String>,
    entry_path: Option<PathBuf>,
    confined_root: Option<PathBuf>,
    cache: Option<Arc<dyn ArtifactCache>>,
    toolchain: ToolchainId,
    cached_laws: RwLock<BTreeMap<String, LawProofEntry>>,
    surviving_mutants: RwLock<BTreeMap<String, usize>>,
}

impl std::fmt::Debug for CachedVerifyOverlayProvider {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let cached_count = self.cached_laws.read().map_or(0, |m| m.len());
        let mutant_count = self.surviving_mutants.read().map_or(0, |m| m.len());
        f.debug_struct("CachedVerifyOverlayProvider")
            .field("world1_digest", &self.core.semantic_digest)
            .field("has_spec_source", &self.spec_source.is_some())
            .field("entry_path", &self.entry_path)
            .field("confined_root", &self.confined_root)
            .field("has_artifact_cache", &self.cache.is_some())
            .field("cached_law_entries", &cached_count)
            .field("surviving_mutant_decls", &mutant_count)
            .finish_non_exhaustive()
    }
}

impl CachedVerifyOverlayProvider {
    /// Creates a new cached verification-overlay provider for `core` with an empty in-memory
    /// cache and no backing [`ArtifactCache`].
    #[must_use]
    pub fn new(core: Arc<CoreProgram>) -> Self {
        Self {
            core,
            spec_source: None,
            entry_path: None,
            confined_root: None,
            cache: None,
            toolchain: ToolchainId::current(),
            cached_laws: RwLock::new(BTreeMap::new()),
            surviving_mutants: RwLock::new(BTreeMap::new()),
        }
    }

    /// Attaches the raw `.kayo` specification source used by [`IdeVerifyOverlayProvider::try_law`]
    /// when elaborating transient law declarations.
    #[must_use]
    pub fn with_spec_source(mut self, spec_source: impl Into<String>) -> Self {
        self.spec_source = Some(spec_source.into());
        self
    }

    /// Attaches the entry `.kayo` module path so multi-file [`IdeVerifyOverlayProvider::try_law`]
    /// elaborates against the full module graph via
    /// [`crate::lang::load_and_elaborate_with_overrides_confined`].
    #[must_use]
    pub fn with_entry_path(mut self, path: PathBuf) -> Self {
        self.entry_path = Some(path);
        self
    }

    /// Constrains multi-file [`IdeVerifyOverlayProvider::try_law`] elaboration and ancestor
    /// manifest discovery to `root` when `Some`.
    #[must_use]
    pub fn with_confined_root(mut self, root: Option<PathBuf>) -> Self {
        self.confined_root = root;
        self
    }

    /// Attaches a content-addressed [`ArtifactCache`] for read-only CAS hits in
    /// `code_lenses`/`inlay_hints` and persistence in [`Self::warm_prove_laws`].
    #[must_use]
    pub fn with_cache(mut self, cache: Arc<dyn ArtifactCache>) -> Self {
        self.cache = Some(cache);
        self
    }

    /// Overrides the [`ToolchainId`] folded into [`ArtifactCache`] lookups and writes.
    #[must_use]
    pub fn with_toolchain(mut self, toolchain: ToolchainId) -> Self {
        self.toolchain = toolchain;
        self
    }

    /// Pre-populates the in-memory law proof cache from existing [`LawProofEntry`] verdicts.
    #[must_use]
    pub fn with_cached_laws(self, laws: Vec<LawProofEntry>) -> Self {
        self.set_cached_laws(laws);
        self
    }

    /// Pre-populates per-declaration surviving hillclimb mutant counts.
    #[must_use]
    pub fn with_surviving_mutants(self, counts: BTreeMap<String, usize>) -> Self {
        self.set_surviving_mutants(counts);
        self
    }

    /// Returns the sealed [`CoreProgram`] backing this provider.
    #[must_use]
    pub const fn core(&self) -> &Arc<CoreProgram> {
        &self.core
    }

    /// Replaces or merges cached [`LawProofEntry`] verdicts in memory without invoking Z3.
    pub fn set_cached_laws(&self, laws: Vec<LawProofEntry>) {
        if let Ok(mut guard) = self.cached_laws.write() {
            for entry in laws {
                guard.insert(entry.name.clone(), entry);
            }
        }
    }

    /// Replaces the cached per-declaration surviving hillclimb mutant counts without running
    /// live mutations.
    pub fn set_surviving_mutants(&self, counts: BTreeMap<String, usize>) {
        if let Ok(mut guard) = self.surviving_mutants.write() {
            *guard = counts;
        }
    }

    /// Looks up a cached [`LawProofEntry`] for `law_name` in the root module from the in-memory
    /// map or the optional [`ArtifactCache`] (strictly read-only; never spawns Z3).
    #[must_use]
    pub fn cached_law_verdict(&self, law_name: &str) -> Option<LawProofEntry> {
        self.cached_law_verdict_for_uri(law_name, None)
    }

    /// Looks up a cached [`LawProofEntry`] for `law_name` scoped to the module owning `uri`
    /// (defaulting to the root module when `uri` is `None` or does not match an imported module)
    /// from the in-memory map or optional [`ArtifactCache`] (strictly read-only; never spawns Z3).
    #[must_use]
    pub fn cached_law_verdict_for_uri(
        &self,
        law_name: &str,
        uri: Option<&str>,
    ) -> Option<LawProofEntry> {
        if let Ok(guard) = self.cached_laws.read()
            && let Some(entry) = self.lookup_decl_in_map(&guard, DeclNamespace::Law, law_name, uri)
        {
            return Some(entry.clone());
        }
        let cache = self.cache.as_deref()?;
        let from_cas = prove::lookup_cached_law_verdicts(&self.core, cache, &self.toolchain);
        self.lookup_decl_in_map(&from_cas, DeclNamespace::Law, law_name, uri)
            .cloned()
    }

    /// Runs live Z3 law verification for `self.core` (reusing and persisting to `self.cache`
    /// when configured), populates the in-memory cache, and returns the resulting verdicts.
    ///
    /// Propagates prover or sealing errors as [`LangError`].
    ///
    /// # Errors
    ///
    /// Returns [`LangError`] if `self.core` is unsealed or Z3 fails to spawn/execute.
    pub fn try_warm_prove_laws(&self, rlimit: Option<u32>) -> Result<Vec<LawProofEntry>, LangError> {
        let report = prove::prove_core_laws_with_z3_rlimit(
            &self.core,
            self.cache.as_deref(),
            Some(&self.toolchain),
            rlimit,
        )?;
        self.set_cached_laws(report.laws.clone());
        Ok(report.laws)
    }

    /// Compatibility wrapper around [`Self::try_warm_prove_laws`] that returns an empty vector on
    /// prover failure. New callers should prefer [`Self::try_warm_prove_laws`].
    #[must_use]
    pub fn warm_prove_laws(&self, rlimit: Option<u32>) -> Vec<LawProofEntry> {
        self.try_warm_prove_laws(rlimit).unwrap_or_default()
    }

    fn resolve_owner_for_uri(&self, uri: Option<&str>) -> Option<&str> {
        let root = self.core.modules.last().map(|m| m.id.as_str());
        let Some(u) = uri.filter(|u| !u.is_empty()) else {
            return root;
        };
        if let Some(entry) = &self.entry_path {
            let uri_path = uri_to_path_buf(u);
            let canon_uri = std::fs::canonicalize(&uri_path).unwrap_or(uri_path);
            let canon_entry = std::fs::canonicalize(entry).unwrap_or_else(|_| entry.clone());
            if canon_uri == canon_entry {
                return root;
            }
            if let Some(base_dir) = entry.parent() {
                for m in &self.core.modules {
                    let mod_path = base_dir.join(&m.rel_path);
                    let canon_mod = std::fs::canonicalize(&mod_path).unwrap_or(mod_path);
                    if canon_mod == canon_uri {
                        return Some(m.id.as_str());
                    }
                }
            }
        }
        let norm_uri = normalize_slash_path(u);
        let mut best: Option<(usize, &str)> = None;
        for m in &self.core.modules {
            let rel = m.rel_path.replace('\\', "/");
            let matches_rel = norm_uri == rel || norm_uri.ends_with(&format!("/{rel}"));
            if matches_rel && best.is_none_or(|(best_len, _)| rel.len() > best_len) {
                best = Some((rel.len(), m.id.as_str()));
            }
        }
        best.map(|(_, id)| id).or(root)
    }

    fn owner_of_decl(&self, ns: DeclNamespace, canonical: &str) -> Option<&str> {
        if let Some(owner) = self.core.decl_modules.get(ns, canonical) {
            return Some(owner.as_str());
        }
        if ns == DeclNamespace::Law
            && let Some((prefix, _)) = canonical.split_once("::")
            && let Some(owner) = self
                .core
                .decl_modules
                .get(DeclNamespace::LawGroup, prefix)
                .or_else(|| self.core.decl_modules.get(DeclNamespace::Effect, prefix))
        {
            return Some(owner.as_str());
        }
        if self.core.modules.len() == 1 {
            return self.core.modules.first().map(|m| m.id.as_str());
        }
        None
    }

    fn lookup_decl_in_map<'a, T>(
        &self,
        map: &'a BTreeMap<String, T>,
        ns: DeclNamespace,
        name: &str,
        uri: Option<&str>,
    ) -> Option<&'a T> {
        let target_owner = self.resolve_owner_for_uri(uri)?;
        map.iter().find_map(|(k, v)| {
            let owner_matches = self.owner_of_decl(ns, k) == Some(target_owner);
            let name_matches = k == name || self.core.decl_modules.source_name(k) == name;
            (owner_matches && name_matches).then_some(v)
        })
    }

    fn resolve_cached_map(
        &self,
        needed_laws: &[LawAnchor],
        uri: Option<&str>,
    ) -> BTreeMap<String, LawProofEntry> {
        let mut resolved = self
            .cached_laws
            .read()
            .map_or_else(|_| BTreeMap::new(), |guard| guard.clone());
        let any_missing = needed_laws.iter().any(|anchor| {
            self.lookup_decl_in_map(&resolved, DeclNamespace::Law, &anchor.name, uri)
                .is_none()
        });
        if any_missing && let Some(cache) = self.cache.as_deref() {
            let from_cas = prove::lookup_cached_law_verdicts(&self.core, cache, &self.toolchain);
            for (name, entry) in from_cas {
                resolved.entry(name).or_insert(entry);
            }
        }
        resolved
    }

    fn surviving_mutants_snapshot(&self) -> BTreeMap<String, usize> {
        self.surviving_mutants
            .read()
            .map_or_else(|_| BTreeMap::new(), |guard| guard.clone())
    }
}

impl IdeVerifyOverlayProvider for CachedVerifyOverlayProvider {
    fn code_lenses(
        &self,
        uri: &str,
        text: &str,
        cancel: &CancelToken,
    ) -> Result<Vec<IdeCodeLens>, IdeProviderError> {
        if cancel.is_cancelled() {
            return Err(IdeProviderError::Cancelled);
        }
        let anchors = extract_decl_anchors(text);
        let cached = self.resolve_cached_map(&anchors.laws, Some(uri));
        let mutants = self.surviving_mutants_snapshot();
        let mut lenses = Vec::with_capacity(anchors.laws.len());

        for law in &anchors.laws {
            if cancel.is_cancelled() {
                return Err(IdeProviderError::Cancelled);
            }
            let entry = self.lookup_decl_in_map(&cached, DeclNamespace::Law, &law.name, Some(uri));
            let surviving = self
                .lookup_decl_in_map(&mutants, DeclNamespace::Law, &law.name, Some(uri))
                .copied()
                .filter(|&n| n > 0);
            let title = format_law_overlay_title(entry, surviving);
            let command = if entry.is_some() {
                "kayo.showProof"
            } else {
                "kayo.proveLaw"
            };
            lenses.push(IdeCodeLens {
                range: law.range,
                title,
                command: Some(command.to_owned()),
                arguments: vec![uri.to_owned(), law.name.clone()],
            });
        }

        for decl in &anchors.other_decls {
            if cancel.is_cancelled() {
                return Err(IdeProviderError::Cancelled);
            }
            if let Some(&n) =
                self.lookup_decl_in_map(&mutants, decl.ns, &decl.name, Some(uri))
                && n > 0
            {
                lenses.push(IdeCodeLens {
                    range: decl.range,
                    title: format!("{n} surviving mutants"),
                    command: Some("kayo.showMutants".to_owned()),
                    arguments: vec![uri.to_owned(), decl.name.clone()],
                });
            }
        }

        Ok(lenses)
    }

    fn inlay_hints(
        &self,
        uri: &str,
        text: &str,
        cancel: &CancelToken,
    ) -> Result<Vec<IdeInlayHint>, IdeProviderError> {
        if cancel.is_cancelled() {
            return Err(IdeProviderError::Cancelled);
        }
        let anchors = extract_decl_anchors(text);
        let cached = self.resolve_cached_map(&anchors.laws, Some(uri));
        let mutants = self.surviving_mutants_snapshot();
        let mut hints = Vec::with_capacity(anchors.laws.len());

        for law in &anchors.laws {
            if cancel.is_cancelled() {
                return Err(IdeProviderError::Cancelled);
            }
            let entry = self.lookup_decl_in_map(&cached, DeclNamespace::Law, &law.name, Some(uri));
            let surviving = self
                .lookup_decl_in_map(&mutants, DeclNamespace::Law, &law.name, Some(uri))
                .copied()
                .filter(|&n| n > 0);
            let label = format_law_overlay_title(entry, surviving);
            hints.push(IdeInlayHint {
                line: law.hint_line,
                col: law.hint_col,
                label,
                kind: "proof".to_owned(),
            });
        }

        Ok(hints)
    }

    fn try_law(
        &self,
        request: &TryLawRequest,
        cancel: &CancelToken,
    ) -> Result<TryLawVerdict, IdeProviderError> {
        prove::try_law_on_core_with_context(
            &self.core,
            self.spec_source.as_deref(),
            self.entry_path.as_deref(),
            self.confined_root.as_deref(),
            request,
            cancel,
        )
    }
}

fn format_law_overlay_title(entry: Option<&LawProofEntry>, surviving_mutants: Option<usize>) -> String {
    let base = match entry {
        Some(e) => match e.status {
            LawProofStatus::Proved => "✓ Z3 Proved",
            LawProofStatus::Refuted => "✗ Z3 Refuted",
            LawProofStatus::Unknown => "⏱ Z3 Unknown",
            LawProofStatus::ToolError => "✗ Z3 Error",
            LawProofStatus::SoundnessFault => "✗ Soundness fault",
        },
        None => "◦ Law (run prove)",
    };
    match surviving_mutants {
        Some(n) if n > 0 => format!("{base} | {n} surviving mutants"),
        _ => base.to_owned(),
    }
}

fn uri_to_path_buf(uri: &str) -> PathBuf {
    PathBuf::from(uri.strip_prefix("file://").unwrap_or(uri))
}

fn normalize_slash_path(raw: &str) -> String {
    raw.strip_prefix("file://")
        .unwrap_or(raw)
        .replace('\\', "/")
}

struct LawAnchor {
    name: String,
    range: IdeRange,
    hint_line: u32,
    hint_col: u32,
}

struct DeclAnchor {
    ns: DeclNamespace,
    name: String,
    range: IdeRange,
}

struct ExtractedAnchors {
    laws: Vec<LawAnchor>,
    other_decls: Vec<DeclAnchor>,
}

fn extract_decl_anchors(text: &str) -> ExtractedAnchors {
    if text.trim().is_empty() {
        return ExtractedAnchors {
            laws: Vec::new(),
            other_decls: Vec::new(),
        };
    }
    let line_index = LineIndex::new(text);
    let src = LineText::indexed(text, &line_index);
    if let Ok(program) = parse_program(text) {
        let mut laws = Vec::new();
        let mut other_decls = Vec::new();
        for item in &program.items {
            match item {
                TopItem::Law(l) if !l.is_premise => {
                    laws.push(law_anchor(text, &line_index, src, l.name.clone(), l.span));
                }
                TopItem::LawGroup(g) => {
                    for l in g.laws.iter().filter(|l| !l.is_premise) {
                        let name = prove::law_group_member_name(&g.name, &l.name);
                        laws.push(law_anchor(text, &line_index, src, name, l.span));
                    }
                }
                TopItem::Effect(e) => {
                    for l in e.laws.iter().filter(|l| !l.is_premise) {
                        let name = format!("{}::{}", e.name, l.name);
                        laws.push(law_anchor(text, &line_index, src, name, l.span));
                    }
                }
                TopItem::Fn(f) => other_decls.push(DeclAnchor {
                    ns: DeclNamespace::Value,
                    name: f.name.clone(),
                    range: IdeRange::from_span(src, f.span),
                }),
                TopItem::Machine(m) => other_decls.push(DeclAnchor {
                    ns: DeclNamespace::Machine,
                    name: m.name.clone(),
                    range: IdeRange::from_span(src, m.span),
                }),
                _ => {}
            }
        }
        return ExtractedAnchors { laws, other_decls };
    }

    // Resilient fallback for half-typed `.kayo` buffers: scan line-anchored `law <name>` headers
    // so lenses and hints remain stable while editing.
    let mut laws = Vec::new();
    let mut off = 0_usize;
    for line in text.split_inclusive('\n') {
        let trimmed = line.trim_start();
        let lead = line.len() - trimmed.len();
        let after_pub = trimmed.strip_prefix("pub ").map_or(trimmed, str::trim_start);
        if let Some(rest) = after_pub.strip_prefix("law")
            && rest.starts_with(char::is_whitespace)
        {
            let rest_trim = rest.trim_start();
            let name_len = rest_trim
                .bytes()
                .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
                .count();
            if name_len > 0 && !rest_trim.as_bytes()[0].is_ascii_digit() {
                let name = rest_trim[..name_len].to_owned();
                let start = off + lead;
                let end = off + line.trim_end_matches(['\r', '\n']).len();
                let range = IdeRange::from_bytes(src, start, end);
                let name_end = off + (line.len() - rest_trim.len()) + name_len;
                let (hint_line, hint_col) = line_index.line_col(text, name_end);
                laws.push(LawAnchor {
                    name,
                    range,
                    hint_line,
                    hint_col,
                });
            }
        }
        off += line.len();
    }
    ExtractedAnchors {
        laws,
        other_decls: Vec::new(),
    }
}

fn law_anchor(
    text: &str,
    line_index: &LineIndex,
    src: LineText<'_>,
    name: String,
    span: super::span::Span,
) -> LawAnchor {
    let range = IdeRange::from_span(src, span);
    let simple_name = name.rsplit("::").next().unwrap_or(name.as_str());
    let (hint_line, hint_col) = find_ident_end(text, span.start, span.end, simple_name)
        .map_or((range.start_line, range.end_col), |end_off| {
            line_index.line_col(text, end_off)
        });
    LawAnchor {
        name,
        range,
        hint_line,
        hint_col,
    }
}

fn find_ident_end(text: &str, start: usize, end: usize, name: &str) -> Option<usize> {
    let slice = text.get(start..end.min(text.len()))?;
    let bytes = slice.as_bytes();
    let mut i = 0_usize;
    while i < bytes.len() {
        if bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' {
            let tok_start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            if slice.get(tok_start..i) == Some(name) {
                return Some(start + i);
            }
        } else {
            i += 1;
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;
    use std::sync::Arc;

    use super::*;
    use crate::lang::cache::{MemoryCache, ToolchainId};
    use crate::lang::elaborate_spec;
    use crate::lang::prove::{z3_available, z3_spawns_on_this_thread};

    const VERIFY_SPEC: &str = r"fn double(x: Int) -> Int {
    x + x
}

law double_eq: forall x: Int . double(x) == x * 2;
law bad_gt: forall x: Int . x > 10;
";

    #[test]
    fn ide_verify_cache_miss_never_spawns_z3_and_warm_prove_populates_overlays() {
        let core = Arc::new(elaborate_spec(VERIFY_SPEC).expect("elaborate fixture"));
        let cache = Arc::new(MemoryCache::new());
        let tc = ToolchainId::ephemeral();
        let provider = CachedVerifyOverlayProvider::new(Arc::clone(&core))
            .with_spec_source(VERIFY_SPEC)
            .with_cache(Arc::clone(&cache) as Arc<dyn ArtifactCache>)
            .with_toolchain(tc.clone());
        let uri = "file:///verify_demo.kayo";
        let cancel = CancelToken::new();

        // 1. Cache miss: instant read-only lenses & hints, ZERO Z3 spawns!
        let spawns_before = z3_spawns_on_this_thread();
        let miss_lenses = provider
            .code_lenses(uri, VERIFY_SPEC, &cancel)
            .expect("code_lenses on cache miss");
        let miss_hints = provider
            .inlay_hints(uri, VERIFY_SPEC, &cancel)
            .expect("inlay_hints on cache miss");
        assert_eq!(
            z3_spawns_on_this_thread(),
            spawns_before,
            "code_lenses/inlay_hints MUST NEVER spawn Z3 on cache miss"
        );
        assert_eq!(miss_lenses.len(), 2);
        assert_eq!(miss_hints.len(), 2);
        assert_eq!(miss_lenses[0].title, "◦ Law (run prove)");
        assert_eq!(miss_lenses[1].title, "◦ Law (run prove)");
        assert_eq!(miss_lenses[0].range.start_line, 5);
        assert_eq!(miss_lenses[1].range.start_line, 6);
        assert_eq!(miss_hints[0].label, "◦ Law (run prove)");
        assert_eq!(miss_hints[0].kind, "proof");
        assert_eq!(miss_hints[0].line, 5);

        // Cancelled token returns Cancelled immediately.
        let cancelled = CancelToken::new();
        cancelled.cancel();
        assert_eq!(
            provider.code_lenses(uri, VERIFY_SPEC, &cancelled),
            Err(IdeProviderError::Cancelled)
        );
        assert_eq!(
            provider.inlay_hints(uri, VERIFY_SPEC, &cancelled),
            Err(IdeProviderError::Cancelled)
        );

        if !z3_available() {
            return;
        }

        // 2. Warm the cache explicitly via `warm_prove_laws`.
        let warmed = provider.warm_prove_laws(None);
        assert_eq!(warmed.len(), 2);

        // Attach cached hillclimb surviving-mutant counts for both a law and a function.
        provider.set_surviving_mutants(BTreeMap::from([
            ("double_eq".to_owned(), 2),
            ("double".to_owned(), 3),
        ]));

        // 3. Cache hit: instant read-only lenses & hints, ZERO additional Z3 spawns!
        let spawns_after_warm = z3_spawns_on_this_thread();
        let hit_lenses = provider
            .code_lenses(uri, VERIFY_SPEC, &cancel)
            .expect("code_lenses on cache hit");
        let hit_hints = provider
            .inlay_hints(uri, VERIFY_SPEC, &cancel)
            .expect("inlay_hints on cache hit");
        assert_eq!(
            z3_spawns_on_this_thread(),
            spawns_after_warm,
            "code_lenses/inlay_hints MUST NEVER spawn Z3 on cache hit"
        );
        assert_eq!(hit_lenses[0].title, "✓ Z3 Proved | 2 surviving mutants");
        assert_eq!(hit_lenses[1].title, "✗ Z3 Refuted");
        assert_eq!(hit_lenses[2].title, "3 surviving mutants");
        assert_eq!(hit_lenses[2].range.start_line, 1);
        assert_eq!(hit_hints[0].label, "✓ Z3 Proved | 2 surviving mutants");
        assert_eq!(hit_hints[1].label, "✗ Z3 Refuted");

        // 4. Fresh provider sharing ONLY the ArtifactCache (empty in-memory map) still hits CAS
        //    with ZERO Z3 spawns!
        let fresh_provider = CachedVerifyOverlayProvider::new(Arc::clone(&core))
            .with_cache(cache as Arc<dyn ArtifactCache>)
            .with_toolchain(tc);
        let spawns_before_cas = z3_spawns_on_this_thread();
        let cas_lenses = fresh_provider
            .code_lenses(uri, VERIFY_SPEC, &cancel)
            .expect("CAS-only code_lenses");
        let cas_hints = fresh_provider
            .inlay_hints(uri, VERIFY_SPEC, &cancel)
            .expect("CAS-only inlay_hints");
        assert_eq!(
            z3_spawns_on_this_thread(),
            spawns_before_cas,
            "CAS-read-only lookup MUST NEVER spawn Z3"
        );
        assert_eq!(cas_lenses[0].title, "✓ Z3 Proved");
        assert_eq!(cas_lenses[1].title, "✗ Z3 Refuted");
        assert_eq!(cas_hints[0].label, "✓ Z3 Proved");
        assert_eq!(cas_hints[1].label, "✗ Z3 Refuted");
    }

    #[test]
    fn ide_verify_try_law_proved_refuted_and_malformed() {
        let core = Arc::new(elaborate_spec(VERIFY_SPEC).expect("elaborate fixture"));
        let provider = CachedVerifyOverlayProvider::new(core).with_spec_source(VERIFY_SPEC);
        let cancel = CancelToken::new();

        // Malformed syntax -> SpecError.
        let malformed = provider.try_law(
            &TryLawRequest {
                law_expr: "forall x: Int . (x +".to_owned(),
                rlimit: Some(100_000),
            },
            &cancel,
        );
        assert!(
            matches!(malformed, Err(IdeProviderError::SpecError(_))),
            "expected SpecError on malformed law, got {malformed:?}"
        );

        // Cancelled token -> Cancelled.
        let cancelled = CancelToken::new();
        cancelled.cancel();
        assert_eq!(
            provider.try_law(
                &TryLawRequest {
                    law_expr: "forall x: Int . x == x".to_owned(),
                    rlimit: Some(100_000),
                },
                &cancelled,
            ),
            Err(IdeProviderError::Cancelled)
        );

        if !z3_available() {
            return;
        }

        // Valid tautology law -> proved.
        let proved = provider
            .try_law(
                &TryLawRequest {
                    law_expr: "forall x: Int . double(x) == x + x".to_owned(),
                    rlimit: Some(250_000),
                },
                &cancel,
            )
            .expect("try_law proved");
        assert_eq!(proved.status, "proved", "{proved:?}");
        assert!(proved.counterexample.is_none(), "{proved:?}");

        // False law -> refuted with non-empty concrete counterexample.
        let refuted = provider
            .try_law(
                &TryLawRequest {
                    law_expr: "forall x: Int . x > 100".to_owned(),
                    rlimit: Some(250_000),
                },
                &cancel,
            )
            .expect("try_law refuted");
        assert_eq!(refuted.status, "refuted", "{refuted:?}");
        assert!(
            refuted
                .counterexample
                .as_deref()
                .is_some_and(|cex| !cex.trim().is_empty()),
            "expected non-empty counterexample, got {refuted:?}"
        );
    }

    #[test]
    fn ide_verify_unknown_law_overlay_title() {
        let src = "law opaque: true;\n";
        let core = Arc::new(elaborate_spec(src).expect("elaborate"));
        let provider = CachedVerifyOverlayProvider::new(core).with_cached_laws(vec![
            LawProofEntry {
                name: "opaque".to_owned(),
                status: LawProofStatus::Unknown,
                detail: Some("outside typed SMT fragment".to_owned()),
            },
        ]);
        let cancel = CancelToken::new();
        let lenses = provider
            .code_lenses("file:///opaque.kayo", src, &cancel)
            .expect("code_lenses");
        let hints = provider
            .inlay_hints("file:///opaque.kayo", src, &cancel)
            .expect("inlay_hints");
        assert_eq!(lenses.len(), 1);
        assert_eq!(lenses[0].title, "⏱ Z3 Unknown");
        assert_eq!(hints.len(), 1);
        assert_eq!(hints[0].label, "⏱ Z3 Unknown");
    }

    #[test]
    fn ide_verify_try_warm_prove_laws_propagates_errors_and_matches_canonical_names() {
        let dir = tempfile::tempdir().expect("tempdir");
        let helper_path = dir.path().join("helper.kayo");
        let entry_path = dir.path().join("main.kayo");
        let helper_src = "\
pub fn triple(x: Int) -> Int {
    x + x + x
}

pub law triple_eq: forall x: Int . triple(x) == x * 3;
";
        let entry_src = "\
import helper::{triple};

law entry_check: forall x: Int . triple(x) == x + x + x;
";
        std::fs::write(&helper_path, helper_src).expect("write helper.kayo");
        std::fs::write(&entry_path, entry_src).expect("write main.kayo");

        let (_, core) = crate::lang::load_and_elaborate_with_overrides(
            &entry_path,
            &BTreeMap::new(),
        )
        .expect("elaborate multi-file project");
        let core = Arc::new(core);
        let cache = Arc::new(MemoryCache::new());
        let tc = ToolchainId::ephemeral();
        let provider = CachedVerifyOverlayProvider::new(Arc::clone(&core))
            .with_entry_path(entry_path)
            .with_cache(Arc::clone(&cache) as Arc<dyn ArtifactCache>)
            .with_toolchain(tc);
        let cancel = CancelToken::new();

        provider.set_cached_laws(vec![
            LawProofEntry {
                name: "triple_eq".to_owned(),
                status: LawProofStatus::Proved,
                detail: None,
            },
            LawProofEntry {
                name: "entry_check".to_owned(),
                status: LawProofStatus::Proved,
                detail: None,
            },
        ]);
        let helper_lenses = provider
            .code_lenses("file:///helper.kayo", helper_src, &cancel)
            .expect("helper code_lenses");
        assert_eq!(helper_lenses.len(), 1);
        assert_eq!(helper_lenses[0].title, "✓ Z3 Proved");
        let helper_hints = provider
            .inlay_hints("file:///helper.kayo", helper_src, &cancel)
            .expect("helper inlay_hints");
        assert_eq!(helper_hints.len(), 1);
        assert_eq!(helper_hints[0].label, "✓ Z3 Proved");
        assert_eq!(
            provider
                .cached_law_verdict_for_uri("triple_eq", Some("file:///helper.kayo"))
                .map(|e| e.status),
            Some(LawProofStatus::Proved)
        );
        assert_eq!(
            provider
                .cached_law_verdict("entry_check")
                .map(|e| e.status),
            Some(LawProofStatus::Proved)
        );
        assert_eq!(
            provider.cached_law_verdict("triple_eq"),
            None,
            "root lookup must not return helper module's law"
        );

        // Prover / Z3-lowering error MUST propagate from `try_warm_prove_laws` instead of
        // being silently swallowed as an empty Vec.
        let uninstantiated_generic = elaborate_spec(
            "machine Box<T> {\n    tapes { x: T }\n}\n",
        )
        .expect("elaborate generic machine");
        let bad_provider = CachedVerifyOverlayProvider::new(Arc::new(uninstantiated_generic));
        assert!(
            bad_provider.try_warm_prove_laws(None).is_err(),
            "try_warm_prove_laws must propagate prover/lowering errors"
        );

        if !z3_available() {
            return;
        }

        // Multi-file `try_law` via `with_entry_path` preserves imports (`triple`).
        let warmed = provider
            .try_warm_prove_laws(Some(250_000))
            .expect("try_warm_prove_laws");
        assert!(!warmed.is_empty());

        let verdict = provider
            .try_law(
                &TryLawRequest {
                    law_expr: "forall x: Int . triple(x) == 3 * x".to_owned(),
                    rlimit: Some(250_000),
                },
                &cancel,
            )
            .expect("multi-file try_law");
        assert_eq!(verdict.status, "proved", "{verdict:?}");
    }

    #[test]
    fn ide_verify_same_law_name_across_modules_never_cross_contaminates() {
        let dir = tempfile::tempdir().expect("tempdir");
        let helper_path = dir.path().join("helper.kayo");
        let entry_path = dir.path().join("main.kayo");
        let helper_src =
            "pub fn triple(x: Int) -> Int { x + x + x }\npub law foo: forall x: Int . triple(x) == x * 3;\n";
        let entry_src =
            "import helper::{triple};\nlaw foo: forall x: Int . triple(x) == x + x + x;\n";
        std::fs::write(&helper_path, helper_src).expect("write helper.kayo");
        std::fs::write(&entry_path, entry_src).expect("write main.kayo");

        let (_, core) =
            crate::lang::load_and_elaborate_with_overrides(&entry_path, &BTreeMap::new())
                .expect("elaborate colliding-law project");
        let core = Arc::new(core);
        let (smt_plan, _) = crate::lang::smt_ir::Plan::lower(&core);
        assert!(smt_plan.laws.iter().any(|l| l.name == "foo_m6helper"));
        assert!(smt_plan.laws.iter().any(|l| l.name == "foo"));
        assert_eq!(
            core.decl_modules.get(DeclNamespace::Law, "foo_m6helper").map(String::as_str),
            Some("helper")
        );
        assert_eq!(
            core.decl_modules.get(DeclNamespace::Law, "foo").map(String::as_str),
            Some("main")
        );

        let helper_uri = format!("file://{}", helper_path.display());
        let main_uri = format!("file://{}", entry_path.display());
        let cancel = CancelToken::new();

        let helper_only = CachedVerifyOverlayProvider::new(Arc::clone(&core))
            .with_entry_path(entry_path.clone())
            .with_cached_laws(vec![LawProofEntry {
                name: "foo_m6helper".to_owned(),
                status: LawProofStatus::Proved,
                detail: None,
            }]);
        assert_eq!(
            helper_only.code_lenses(&helper_uri, helper_src, &cancel).expect("helper lenses")[0].title,
            "✓ Z3 Proved"
        );
        assert_eq!(
            helper_only.inlay_hints(&helper_uri, helper_src, &cancel).expect("helper hints")[0].label,
            "✓ Z3 Proved"
        );
        assert_eq!(
            helper_only.cached_law_verdict_for_uri("foo", Some(&helper_uri)).map(|e| e.status),
            Some(LawProofStatus::Proved)
        );
        assert_eq!(
            helper_only.code_lenses(&main_uri, entry_src, &cancel).expect("main lenses")[0].title,
            "◦ Law (run prove)"
        );
        assert_eq!(
            helper_only.inlay_hints(&main_uri, entry_src, &cancel).expect("main hints")[0].label,
            "◦ Law (run prove)"
        );
        assert_eq!(helper_only.cached_law_verdict("foo"), None);
        assert_eq!(helper_only.cached_law_verdict_for_uri("foo", Some(&main_uri)), None);

        let main_only = CachedVerifyOverlayProvider::new(Arc::clone(&core))
            .with_entry_path(entry_path)
            .with_cached_laws(vec![LawProofEntry {
                name: "foo".to_owned(),
                status: LawProofStatus::Proved,
                detail: None,
            }]);
        assert_eq!(
            main_only.code_lenses(&helper_uri, helper_src, &cancel).expect("helper rev")[0].title,
            "◦ Law (run prove)"
        );
        assert_eq!(main_only.cached_law_verdict_for_uri("foo", Some(&helper_uri)), None);
        assert_eq!(
            main_only.code_lenses(&main_uri, entry_src, &cancel).expect("main rev")[0].title,
            "✓ Z3 Proved"
        );
        assert_eq!(
            main_only.cached_law_verdict("foo").map(|e| e.status),
            Some(LawProofStatus::Proved)
        );
    }
}
