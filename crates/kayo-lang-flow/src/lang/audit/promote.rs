#![forbid(unsafe_code)]
//! Persisted fuzz findings: loud replay, and promotion into a `hillclimb.toml`.
//!
//! A promoted finding is corpus text, a `[[case]]` and a justified `[[obligation]]`, so it runs on
//! every `[[subject]]` of the manifest.
//! A Rust `#[test]` is never a promotion; [`export_debug_rust_repro`] only prints a debugging aid.

pub use kayo_lang_eval::lang::reduce::{reduce_trace, reduce_val};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs::File;
use std::path::{Path, PathBuf};

#[cfg(not(target_arch = "wasm32"))]
use kayo_cas_core::fs::{ReplaceSpec, atomic_replace};
use kayo_lang_verify::lang::adapter_proto::{Blame, Finding};
use serde::{Deserialize, Serialize};

use super::buckets::BucketKey;
use super::{ObligationSpec, load_flow_audit_metadata};
use crate::lang::LangError;
use crate::lang::ast::TopItem;
use crate::lang::compare::CompareLeg;
use crate::lang::flow::{KayoFlowManifest, run_kayo_flow};
use crate::lang::parser::parse_program;

/// Schema tag of a persisted [`FuzzFinding`].
pub const FINDING_SCHEMA: &str = "kayo-fuzz-finding/1";

/// Category of every promoted `[[obligation]]`.
pub const PROMOTED_CATEGORY: &str = "Fuzz Regression";

/// What [`FuzzFinding::source`] is.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum FindingKind {
    /// One Kayo `test` block that runs a machine trace, after the [`observer_name`] machine when
    /// the test shows returned values.
    KayoTest,
    /// One corpus file of a `driver = "source"` specification.
    CorpusFile,
}

/// Reduced failure of one fuzz campaign.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FuzzFinding {
    /// Always [`FINDING_SCHEMA`].
    pub schema: String,
    /// Identifier, also used as case, obligation, test and file name.
    pub id: String,
    /// Kind of [`Self::source`].
    pub kind: FindingKind,
    /// Machine or evaluation function under test.
    pub subject: String,
    /// `--adapter` value that produced the failure.
    pub adapter: String,
    /// Campaign seed.
    pub seed: u64,
    /// Failures of the campaign that share [`Self::bucket`].
    pub count: usize,
    /// Identity of the failure; replay must observe the same one.
    pub bucket: BucketKey,
    /// Reduced input.
    pub source: String,
    /// Classified difference of the reduced input.
    pub finding: Finding,
}

impl FuzzFinding {
    /// Identifier derived from the bucket and the reduced input.
    #[must_use]
    pub fn derive_id(bucket: &BucketKey, source: &str) -> String {
        let head: String = bucket
            .ast_head
            .chars()
            .map(|c| {
                if c.is_ascii_alphanumeric() {
                    c.to_ascii_lowercase()
                } else {
                    '_'
                }
            })
            .collect();
        let mut hasher = blake3::Hasher::new();
        for part in [
            &bucket.phase,
            &bucket.leg_pair,
            &bucket.error_code,
            &bucket.ast_head,
            source,
        ] {
            hasher.update(&(part.len() as u64).to_le_bytes());
            hasher.update(part.as_bytes());
        }
        format!("fuzz_{head}_{}", &hasher.finalize().to_hex()[..12])
    }

    fn found_by(&self) -> String {
        format!(
            "kayo fuzz --adapter '{}' --seed {}",
            self.adapter, self.seed
        )
    }

    fn rationale(&self) -> String {
        let cause = match &self.finding {
            Finding::Blamed {
                blame, rationale, ..
            } => format!("{blame:?} blamed: {rationale}"),
            Finding::Undetermined {
                candidates,
                rationale,
                ..
            } => {
                format!("one of {candidates:?} is wrong: {rationale}")
            }
            Finding::Agree { .. } | Finding::Inconclusive { .. } => String::new(),
        };
        format!(
            "Minimal input on which {} differed ({}); {cause}. The expected outcome is the core-eval reference.",
            self.bucket.leg_pair, self.bucket.error_code
        )
    }
}

/// A persisted finding that no longer shows its failure.
#[derive(Debug, thiserror::Error)]
pub enum StaleFinding {
    /// The file is not a finding of the current schema.
    #[error("StaleFinding: {path}: not a `{FINDING_SCHEMA}` finding: {detail}")]
    Unreadable {
        /// Finding file.
        path: String,
        /// Reason.
        detail: String,
    },
    /// The input is not accepted by the parser.
    #[error("StaleFinding: `{id}` no longer parses: {detail}")]
    NoLongerParses {
        /// Finding identifier.
        id: String,
        /// Parser diagnostic.
        detail: String,
    },
    /// The input is not accepted by the current specification.
    #[error("StaleFinding: `{id}` no longer typechecks: {detail}")]
    NoLongerTypechecks {
        /// Finding identifier.
        id: String,
        /// Checker diagnostic.
        detail: String,
    },
    /// The input runs without the recorded failure.
    #[error(
        "StaleFinding: `{id}` no longer reproduces: recorded {recorded:?}, observed {observed}"
    )]
    NoLongerReproduces {
        /// Finding identifier.
        id: String,
        /// Recorded failure.
        recorded: Box<BucketKey>,
        /// Observed failure or agreement.
        observed: String,
    },
}

fn io_error(context: &Path, detail: &dyn ToString) -> LangError {
    LangError::Io {
        context: context.display().to_string(),
        detail: detail.to_string(),
    }
}

/// Replaces `path` with `text` through a uniquely named temporary file in the same directory.
#[cfg(not(target_arch = "wasm32"))]
fn write_atomic(path: &Path, text: &str) -> Result<(), LangError> {
    atomic_replace(ReplaceSpec::new(path), text.as_bytes())
        .map(|_| ())
        .map_err(|e| io_error(path, &e))
}

#[cfg(target_arch = "wasm32")]
fn write_atomic(path: &Path, _text: &str) -> Result<(), LangError> {
    Err(io_error(
        path,
        &"atomic writes are unsupported on wasm32",
    ))
}

/// Canonical directories of the files that a promotion into `manifest_path` rewrites.
/// The ascending order is the lock order, so concurrent promotions cannot deadlock.
fn promotion_directories(manifest_path: &Path) -> Result<BTreeSet<PathBuf>, LangError> {
    let manifest = KayoFlowManifest::load(manifest_path)?;
    let mut files = vec![manifest_path.to_path_buf()];
    if manifest.spec.driver == "kayo-tests" {
        files.push(entry_module(manifest_path, &manifest)?);
    }
    files
        .iter()
        .map(|path| {
            let dir = path
                .parent()
                .filter(|dir| !dir.as_os_str().is_empty())
                .unwrap_or(Path::new("."));
            dir.canonicalize().map_err(|e| io_error(dir, &e))
        })
        .collect()
}

/// Holds exclusive locks on [`promotion_directories`] until the result is dropped.
///
/// The manifest names the entry module, so it is read again under the locks, and they are taken
/// again when the directories changed.
fn lock_promotion(manifest_path: &Path) -> Result<Vec<File>, LangError> {
    let mut dirs = promotion_directories(manifest_path)?;
    loop {
        let locks = dirs
            .iter()
            .map(|dir| {
                File::open(dir)
                    .and_then(|file| file.lock().map(|()| file))
                    .map_err(|e| io_error(dir, &e))
            })
            .collect::<Result<_, _>>()?;
        let current = promotion_directories(manifest_path)?;
        if current == dirs {
            return Ok(locks);
        }
        dirs = current;
    }
}

/// Writes `finding` to `<dir>/<id>.json` and returns the path.
///
/// # Errors
/// Returns [`LangError`] when the directory or file cannot be written.
pub fn persist_finding(dir: &Path, finding: &FuzzFinding) -> Result<PathBuf, LangError> {
    check_id(&finding.id)?;
    std::fs::create_dir_all(dir).map_err(|e| io_error(dir, &e))?;
    let path = dir.join(format!("{}.json", finding.id));
    let mut text = serde_json::to_string_pretty(finding).map_err(|e| io_error(&path, &e))?;
    text.push('\n');
    write_atomic(&path, &text)?;
    Ok(path)
}

/// Reads the finding at `path`.
///
/// # Errors
/// Returns [`StaleFinding::Unreadable`] for a missing or malformed file, another schema, or an
/// identifier that [`export_debug_rust_repro`] and [`promote_finding`] cannot use as a name.
pub fn load_finding(path: &Path) -> Result<FuzzFinding, StaleFinding> {
    let unreadable = |detail: String| StaleFinding::Unreadable {
        path: path.display().to_string(),
        detail,
    };
    let text = std::fs::read_to_string(path).map_err(|e| unreadable(e.to_string()))?;
    let finding: FuzzFinding =
        serde_json::from_str(&text).map_err(|e| unreadable(e.to_string()))?;
    if finding.schema != FINDING_SCHEMA {
        return Err(unreadable(format!("schema is `{}`", finding.schema)));
    }
    check_id(&finding.id).map_err(|e| unreadable(e.to_string()))?;
    Ok(finding)
}

/// Replays `finding`: `compile` checks its input against the current specification, and `observe`
/// runs it against the current adapter and returns the observed failure.
///
/// # Errors
/// Returns [`StaleFinding`] unless `observe` returns exactly the recorded [`FuzzFinding::bucket`].
/// An `observe` error is also one, because the failure was not seen.
pub fn replay_persisted_finding<T>(
    finding: &FuzzFinding,
    compile: impl FnOnce(&FuzzFinding) -> Result<T, LangError>,
    observe: impl FnOnce(T) -> Result<Option<BucketKey>, String>,
) -> Result<(), StaleFinding> {
    let id = finding.id.clone();
    if finding.kind == FindingKind::KayoTest
        && let Err(e) = parse_test(finding)
    {
        return Err(StaleFinding::NoLongerParses {
            id,
            detail: e.to_string(),
        });
    }
    let compiled = compile(finding).map_err(|e| {
        let (id, detail) = (id.clone(), e.to_string());
        if matches!(e, LangError::Parse { .. }) {
            StaleFinding::NoLongerParses { id, detail }
        } else {
            StaleFinding::NoLongerTypechecks { id, detail }
        }
    })?;
    let observed = match observe(compiled) {
        Ok(Some(key)) if key == finding.bucket => return Ok(()),
        Ok(Some(key)) => format!("{key:?}"),
        Ok(None) => "agreement".to_owned(),
        Err(reason) => format!("no comparison: {reason}"),
    };
    Err(StaleFinding::NoLongerReproduces {
        id,
        recorded: Box::new(finding.bucket.clone()),
        observed,
    })
}

/// Entry written by [`promote_finding`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Promotion {
    /// Manifest that received the entries.
    pub manifest: PathBuf,
    /// File that received the input: a new corpus file, or the entry module of a
    /// `driver = "kayo-tests"` manifest.
    pub corpus_file: PathBuf,
    /// Pinned outcome of the `[[case]]`.
    pub expect: String,
    /// Added `[[obligation]]`.
    pub obligation: ObligationSpec,
}

fn refuse(finding: &FuzzFinding, detail: impl std::fmt::Display) -> LangError {
    LangError::Backend {
        backend: "promote",
        detail: format!("`{}`: {detail}", finding.id),
    }
}

fn check_id(id: &str) -> Result<(), LangError> {
    let valid = id.starts_with(|c: char| c.is_ascii_lowercase())
        && id
            .chars()
            .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_');
    if valid {
        Ok(())
    } else {
        Err(LangError::Backend {
            backend: "promote",
            detail: format!("finding id `{id}` is not a lowercase identifier"),
        })
    }
}

/// Name of the machine that may stand before the `test` block of the finding `id`, to call the
/// rules of the subject and keep the values they return.
#[must_use]
pub fn observer_name(id: &str) -> String {
    format!("Observer_{id}")
}

fn parse_test(finding: &FuzzFinding) -> Result<(), LangError> {
    let program = parse_program(&finding.source)?;
    let observer_only = match &program.items[..] {
        [] => true,
        [TopItem::Machine(m)] => m.name == observer_name(&finding.id),
        _ => false,
    };
    if observer_only && matches!(&program.tests[..], [t] if t.name == finding.id) {
        Ok(())
    } else {
        Err(refuse(
            finding,
            "the source is not one `test` block with the name of the finding, \
             with at most its observer machine",
        ))
    }
}

fn check_promotable(finding: &FuzzFinding) -> Result<(), LangError> {
    check_id(&finding.id)?;
    match &finding.finding {
        Finding::Blamed {
            blame: Blame::Adapter,
            ..
        } => {
            return Err(refuse(
                finding,
                "the adapter is at fault, not a specification or implementation",
            ));
        }
        Finding::Agree { .. } | Finding::Inconclusive { .. } => {
            return Err(refuse(finding, "the finding records no difference"));
        }
        Finding::Blamed { .. } | Finding::Undetermined { .. } => {}
    }
    if finding.source.contains("#[test]") {
        return Err(refuse(
            finding,
            "a Rust `#[test]` is not a durable regression",
        ));
    }
    match finding.kind {
        FindingKind::KayoTest => parse_test(finding),
        FindingKind::CorpusFile => Ok(()),
    }
}

fn quoted(text: &str) -> String {
    toml::Value::from(text).to_string()
}

fn manifest_with(
    base: &str,
    case: (&str, &str, Option<&str>),
    obligation: &ObligationSpec,
) -> String {
    let (id, file, expect) = case;
    let mut out = base.trim_end().to_owned();
    let _ = write!(
        out,
        "\n\n[[case]]\nid = {}\nfile = {}\n",
        quoted(id),
        quoted(file)
    );
    if let Some(expect) = expect {
        let _ = writeln!(out, "expect = {}", quoted(expect));
    }
    let _ = write!(
        out,
        "\n[[obligation]]\nid = {}\ncategory = {}\ndescription = {}\ncases = [{}]\n",
        quoted(&obligation.id),
        quoted(&obligation.category),
        quoted(&obligation.description),
        quoted(id),
    );
    for (key, value) in [
        ("found_by", &obligation.found_by),
        ("rationale", &obligation.rationale),
    ] {
        if let Some(value) = value {
            let _ = writeln!(out, "{key} = {}", quoted(value));
        }
    }
    out
}

/// Path of the new corpus file relative to the manifest, beside the existing single-file cases.
fn corpus_path(manifest: &KayoFlowManifest, id: &str) -> PathBuf {
    let sibling = manifest
        .cases
        .iter()
        .map(|c| &c.file)
        .find(|f| !f.as_os_str().is_empty());
    let dir = sibling
        .and_then(|f| f.parent())
        .unwrap_or(Path::new("corpus"));
    let extension = sibling
        .and_then(|f| f.extension())
        .unwrap_or("kayo".as_ref());
    dir.join(id).with_extension(extension)
}

fn entry_module(manifest_path: &Path, manifest: &KayoFlowManifest) -> Result<PathBuf, LangError> {
    let base = manifest_path.parent().unwrap_or(Path::new("."));
    let entry = base.join(&manifest.spec.entry);
    if entry.is_dir() || entry.ends_with("kayo.toml") {
        Ok(crate::lang::project::KayoManifest::load(&entry)?.entry_path())
    } else {
        Ok(entry)
    }
}

/// Files changed by a promotion, restored on drop unless committed.
struct Edit {
    originals: BTreeMap<PathBuf, Option<String>>,
    committed: bool,
}

impl Edit {
    fn write(&mut self, path: &Path, text: &str) -> Result<(), LangError> {
        if !self.originals.contains_key(path) {
            let original = if path.exists() {
                Some(std::fs::read_to_string(path).map_err(|e| io_error(path, &e))?)
            } else {
                None
            };
            self.originals.insert(path.to_path_buf(), original);
        }
        write_atomic(path, text)
    }
}

impl Drop for Edit {
    fn drop(&mut self) {
        if self.committed {
            return;
        }
        for (path, original) in &self.originals {
            let restored = match original {
                Some(text) => write_atomic(path, text),
                None => std::fs::remove_file(path).map_err(|e| io_error(path, &e)),
            };
            if let Err(e) = restored {
                eprintln!("promotion rollback failed: {e}");
            }
        }
    }
}

/// Reference outcome of case `id`, evaluated by `core-eval` through the manifest.
fn reference_outcome(manifest: &Path, finding: &FuzzFinding) -> Result<(String, bool), LangError> {
    let (_, _, report) = run_kayo_flow(manifest, Some(&[CompareLeg::CoreEval]), None)?;
    let case = report
        .cases
        .iter()
        .find(|c| c.id == finding.id)
        .ok_or_else(|| refuse(finding, "the manifest does not run the promoted case"))?;
    let outcome = case
        .legs
        .get(CompareLeg::CoreEval.as_str())
        .cloned()
        .ok_or_else(|| refuse(finding, "core-eval produced no outcome"))?;
    Ok((outcome, case.holds))
}

/// Adds `finding` to the `hillclimb.toml` at `manifest_path` as corpus text, a `[[case]]` pinned to
/// the `core-eval` outcome, and an `[[obligation]]` with `found_by` and `rationale`.
///
/// Existing bytes of the manifest stay unchanged. The entries are evaluated before they are kept,
/// and every changed file is restored when a step fails.
/// Concurrent promotions that share the directory of a manifest or of an entry module run one after
/// another.
///
/// # Errors
/// Returns [`LangError`] for a finding without a specification or implementation difference, a
/// Rust test, an input of another driver, an existing case or obligation of the same name, or an
/// outcome that cannot be pinned.
pub fn promote_finding(
    manifest_path: &Path,
    finding: &FuzzFinding,
) -> Result<Promotion, LangError> {
    check_promotable(finding)?;
    let _locks = lock_promotion(manifest_path)?;
    let manifest = KayoFlowManifest::load(manifest_path)?;
    let original =
        std::fs::read_to_string(manifest_path).map_err(|e| io_error(manifest_path, &e))?;
    if manifest.cases.iter().any(|c| c.id == finding.id)
        || manifest.meta.obligation.iter().any(|o| o.id == finding.id)
    {
        return Err(refuse(finding, "already promoted"));
    }
    let base = manifest_path.parent().unwrap_or(Path::new("."));
    let (corpus_file, file, text) = match (manifest.spec.driver.as_str(), finding.kind) {
        ("source", FindingKind::CorpusFile) => {
            let file = corpus_path(&manifest, &finding.id);
            let path = base.join(&file);
            if path.exists() {
                return Err(refuse(finding, format!("{} exists", path.display())));
            }
            let file = file.to_string_lossy().replace('\\', "/");
            (path, file, format!("{}\n", finding.source.trim_end()))
        }
        ("kayo-tests", FindingKind::KayoTest) => {
            let path = entry_module(manifest_path, &manifest)?;
            let module = std::fs::read_to_string(&path).map_err(|e| io_error(&path, &e))?;
            let text = format!("{}\n\n{}\n", module.trim_end(), finding.source.trim_end());
            (path, finding.id.clone(), text)
        }
        (driver, kind) => {
            return Err(refuse(
                finding,
                format!("driver `{driver}` cannot run a {kind:?} finding"),
            ));
        }
    };
    let obligation = ObligationSpec {
        id: finding.id.clone(),
        category: PROMOTED_CATEGORY.to_owned(),
        description: format!(
            "`{}` in `{}` keeps its outcome on every leg",
            finding.bucket.ast_head, finding.subject
        ),
        cases: vec![finding.id.clone()],
        refusals: Vec::new(),
        rules: Vec::new(),
        query: None,
        projection: None,
        min_hits: None,
        fmt_pattern: None,
        found_by: Some(finding.found_by()),
        rationale: Some(finding.rationale()),
    };
    let mut edit = Edit {
        originals: BTreeMap::new(),
        committed: false,
    };
    if let Some(dir) = corpus_file.parent() {
        std::fs::create_dir_all(dir).map_err(|e| io_error(dir, &e))?;
    }
    edit.write(&corpus_file, &text)?;
    let entry = |expect| manifest_with(&original, (&finding.id, &file, expect), &obligation);
    edit.write(manifest_path, &entry(None))?;
    let (expect, _) = reference_outcome(manifest_path, finding)?;
    if ["error:", "incomplete:", "not-run:", "not-applicable"]
        .iter()
        .any(|prefix| expect.starts_with(prefix))
    {
        return Err(refuse(
            finding,
            format!("core-eval has no outcome to pin: {expect}"),
        ));
    }
    edit.write(manifest_path, &entry(Some(&expect)))?;
    let (_, holds) = reference_outcome(manifest_path, finding)?;
    if !holds
        || !load_flow_audit_metadata(manifest_path)?
            .obligation
            .contains(&obligation)
    {
        return Err(refuse(
            finding,
            format!("the pinned case does not hold: {expect}"),
        ));
    }
    edit.committed = true;
    Ok(Promotion {
        manifest: manifest_path.to_path_buf(),
        corpus_file,
        expect,
        obligation,
    })
}

/// Rust snippet that holds the input of `finding` for a debugger session.
///
/// It has no `#[test]` and no assertion, so it cannot stand in for [`promote_finding`].
#[must_use]
pub fn export_debug_rust_repro(finding: &FuzzFinding) -> String {
    format!(
        "// DEBUG ONLY: not a regression test. Use `kayo fuzz --promote <hillclimb.toml>` to keep this finding.\n\
         // {}\n\
         pub const SUBJECT: &str = {:?};\n\
         pub const INPUT: &str = {:?};\n\n\
         pub fn debug_{}() {{\n    println!(\"{{SUBJECT}}: {{INPUT}}\");\n}}\n",
        finding.found_by().replace(['\n', '\r'], " "),
        finding.subject,
        finding.source,
        finding.id,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use kayo_lang_verify::lang::adapter_proto::StepEvidence;
    use std::fs;

    const SPEC: &str = "// store
machine Store {
    tapes { value: U64 }
    rule put(v: U64) { value: _ => v }
}
test empty { Store::init({ value: 0 }) }
";
    const MANIFEST: &str = "# keep this comment
[spec]
entry = \"main.kayo\"

[[subject]]
kind = \"core-eval\"

[[subject]]
kind = \"native\"

[[subject]]
kind = \"expected\"
role = \"oracle\"

[[case]]
id = \"empty\" # and this one
file = \"empty\"
";

    fn key() -> BucketKey {
        BucketKey::new("step", ("core-eval", "native"), "state:value", "put")
    }

    fn difference(blame: Blame) -> Finding {
        Finding::Blamed {
            blame,
            step: Some(0),
            rationale: "state `/value` is 1 (sent \"2\")".to_owned(),
            evidence: Box::new(StepEvidence::default()),
        }
    }

    fn finding() -> FuzzFinding {
        FuzzFinding {
            schema: FINDING_SCHEMA.to_owned(),
            id: "fuzz_put_1".to_owned(),
            kind: FindingKind::KayoTest,
            subject: "Store".to_owned(),
            adapter: "native".to_owned(),
            seed: 7,
            count: 3,
            bucket: key(),
            source: "test fuzz_put_1 { Store::init({ value: 0 }).put(2) }".to_owned(),
            finding: difference(Blame::Kayo),
        }
    }

    fn flow() -> (tempfile::TempDir, PathBuf) {
        let dir = tempfile::tempdir().expect("tempdir");
        fs::write(dir.path().join("main.kayo"), SPEC).expect("spec");
        let manifest = dir.path().join("hillclimb.toml");
        fs::write(&manifest, MANIFEST).expect("manifest");
        (dir, manifest)
    }

    #[test]
    fn promote_adds_a_pinned_case_and_a_justified_obligation() {
        let (dir, manifest) = flow();
        let promotion = promote_finding(&manifest, &finding()).expect("promote");
        let text = fs::read_to_string(&manifest).expect("manifest");
        assert!(text.starts_with(MANIFEST), "{text}");
        assert!(!text.contains("#[test]"), "{text}");
        let spec = fs::read_to_string(dir.path().join("main.kayo")).expect("spec");
        assert!(
            spec.starts_with(SPEC) && spec.contains("test fuzz_put_1"),
            "{spec}"
        );

        let meta = load_flow_audit_metadata(&manifest).expect("metadata");
        let [obligation] = &meta.obligation[..] else {
            panic!("{:?}", meta.obligation);
        };
        assert_eq!(*obligation, promotion.obligation);
        assert_eq!(obligation.cases, ["fuzz_put_1"]);
        assert!(
            obligation
                .found_by
                .as_deref()
                .is_some_and(|f| f.contains("--seed 7"))
        );
        assert!(
            obligation
                .rationale
                .as_deref()
                .is_some_and(|r| r.contains("/value"))
        );

        let (parsed, _, report) =
            run_kayo_flow(&manifest, Some(&[CompareLeg::CoreEval]), None).expect("flow");
        assert_eq!(
            parsed.spec_legs(),
            [CompareLeg::CoreEval, CompareLeg::Native]
        );
        assert!(report.is_clean(), "{}", report.render_text());
        assert_eq!(
            parsed.cases[1].expect.as_deref(),
            Some(promotion.expect.as_str())
        );
        assert!(
            promotion.expect.starts_with("finished:"),
            "{}",
            promotion.expect
        );

        let again = promote_finding(&manifest, &finding()).expect_err("duplicate");
        assert!(again.to_string().contains("already promoted"), "{again}");
    }

    #[test]
    fn promote_writes_a_corpus_file_for_a_source_driver() {
        let dir = tempfile::tempdir().expect("tempdir");
        fs::create_dir(dir.path().join("corpus")).expect("corpus");
        fs::write(dir.path().join("corpus/a.txt"), "x\n").expect("case");
        fs::write(
            dir.path().join("main.kayo"),
            "fn eval_source(s: Str) -> Result<Str, Str> { Result::Ok(s) }",
        )
        .expect("spec");
        let manifest = dir.path().join("hillclimb.toml");
        let base = "[spec]\nentry = \"main.kayo\"\ndriver = \"source\"\n[[case]]\nid = \"a\"\nfile = \"corpus/a.txt\"\nexpect = \"ok:x\\n\"\n";
        fs::write(&manifest, base).expect("manifest");
        let mut machine = finding();
        assert!(promote_finding(&manifest, &machine).is_err());
        machine.kind = FindingKind::CorpusFile;
        machine.source = "say \"hi\"\n\\".to_owned();
        let promotion = promote_finding(&manifest, &machine).expect("promote");
        assert_eq!(
            promotion.corpus_file,
            dir.path().join("corpus/fuzz_put_1.txt")
        );
        assert_eq!(promotion.expect, "ok:say \"hi\"\n\\\n");
    }

    #[test]
    fn promote_refuses_rust_tests_and_adapter_faults_without_changing_a_file() {
        let (dir, manifest) = flow();
        let rust = "#[test]\nfn fuzz_put_1() { assert_eq!(1, 1); }".to_owned();
        let with = |edit: &dyn Fn(&mut FuzzFinding)| {
            let mut f = finding();
            edit(&mut f);
            f
        };
        for (bad, reason) in [
            (with(&|f| f.source.clone_from(&rust)), "#[test]"),
            (
                with(&|f| {
                    f.source.clone_from(&rust);
                    f.kind = FindingKind::CorpusFile;
                }),
                "#[test]",
            ),
            (with(&|f| f.finding = difference(Blame::Adapter)), "adapter"),
            (
                with(&|f| f.finding = Finding::Agree { steps: 1 }),
                "no difference",
            ),
            (with(&|f| f.id = "../escape".to_owned()), "identifier"),
            (
                with(&|f| {
                    f.source = "test fuzz_put_1 { Store::init({ value: 0 }).gone(2) }".to_owned();
                }),
                "gone",
            ),
        ] {
            let err = promote_finding(&manifest, &bad)
                .expect_err(reason)
                .to_string();
            assert!(err.contains(reason), "{reason}: {err}");
            assert_eq!(fs::read_to_string(&manifest).expect("manifest"), MANIFEST);
            assert_eq!(
                fs::read_to_string(dir.path().join("main.kayo")).expect("spec"),
                SPEC
            );
        }
    }

    #[test]
    fn promote_concurrent_writes_use_distinct_temporary_files() {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("hillclimb.toml");
        let texts: Vec<String> = (0..8).map(|i| format!("{i}").repeat(100_000)).collect();
        std::thread::scope(|scope| {
            for text in &texts {
                let (path, texts) = (&path, &texts);
                scope.spawn(move || {
                    for _ in 0..20 {
                        write_atomic(path, text).expect("write");
                        let read = fs::read_to_string(path).expect("read");
                        assert!(texts.contains(&read), "partial or mixed file");
                    }
                });
            }
        });
        let files = fs::read_dir(dir.path()).expect("dir").count();
        assert_eq!(files, 1, "no temporary file is left");
    }

    #[test]
    fn promote_keeps_every_concurrent_promotion() {
        let (dir, manifest) = flow();
        let ids: Vec<String> = (1..=4).map(|i| format!("fuzz_put_{i}")).collect();
        std::thread::scope(|scope| {
            for id in &ids {
                let manifest = &manifest;
                scope.spawn(move || {
                    let mut f = finding();
                    f.source = f.source.replace(&f.id, id);
                    f.id.clone_from(id);
                    promote_finding(manifest, &f).expect("promote");
                });
            }
        });
        let spec = fs::read_to_string(dir.path().join("main.kayo")).expect("spec");
        let (parsed, _, report) =
            run_kayo_flow(&manifest, Some(&[CompareLeg::CoreEval]), None).expect("flow");
        assert!(report.is_clean(), "{}", report.render_text());
        for id in &ids {
            assert!(
                parsed.cases.iter().any(|c| c.id == *id),
                "{id} lost its case"
            );
            assert!(spec.contains(&format!("test {id} ")), "{id} lost its test");
        }
    }

    /// Directories `a` and `b` whose manifests share the entry module `spec/main.kayo`.
    fn shared_entry() -> (tempfile::TempDir, [PathBuf; 2]) {
        let dir = tempfile::tempdir().expect("tempdir");
        fs::create_dir(dir.path().join("spec")).expect("spec");
        fs::write(dir.path().join("spec/main.kayo"), SPEC).expect("spec");
        let manifests = ["a", "b"].map(|name| {
            fs::create_dir(dir.path().join(name)).expect("directory");
            let path = dir.path().join(name).join("hillclimb.toml");
            fs::write(&path, MANIFEST.replace("main.kayo", "../spec/main.kayo")).expect("manifest");
            path
        });
        (dir, manifests)
    }

    fn named(id: &str) -> FuzzFinding {
        let mut f = finding();
        f.source = f.source.replace(&f.id, id);
        id.clone_into(&mut f.id);
        f
    }

    #[test]
    fn promote_waits_for_the_manifest_and_entry_directories() {
        for held in ["a", "spec"] {
            let (dir, [manifest, _]) = shared_entry();
            let lock = File::open(dir.path().join(held)).expect("directory");
            lock.lock().expect("lock");
            std::thread::scope(|scope| {
                let promotion = scope.spawn(|| promote_finding(&manifest, &finding()));
                std::thread::sleep(std::time::Duration::from_millis(500));
                let early = promotion.is_finished();
                let spec = fs::read_to_string(dir.path().join("spec/main.kayo")).expect("spec");
                lock.unlock().expect("unlock");
                assert!(!early && spec == SPEC, "`{held}` is not locked");
                promotion.join().expect("thread").expect("promote");
            });
        }
    }

    #[test]
    fn promote_keeps_concurrent_promotions_into_a_shared_entry_module() {
        let (dir, manifests) = shared_entry();
        std::thread::scope(|scope| {
            for i in 0..6 {
                let manifest = &manifests[i % 2];
                scope.spawn(move || {
                    promote_finding(manifest, &named(&format!("fuzz_put_{i}"))).expect("promote");
                });
            }
        });
        let spec = fs::read_to_string(dir.path().join("spec/main.kayo")).expect("spec");
        for i in 0..6 {
            assert!(spec.contains(&format!("test fuzz_put_{i} ")), "{spec}");
        }
        for manifest in &manifests {
            let (parsed, _, report) =
                run_kayo_flow(manifest, Some(&[CompareLeg::CoreEval]), None).expect("flow");
            assert_eq!(parsed.cases.len(), 4);
            assert!(report.is_clean(), "{}", report.render_text());
        }
    }

    #[test]
    fn promote_does_not_load_a_finding_whose_id_is_not_an_identifier() {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = dir.path().join("finding.json");
        for id in [
            "x() {} pub fn owned() { std::process::exit(1) } fn y",
            "../escape",
            "Upper",
            "",
        ] {
            let mut f = finding();
            id.clone_into(&mut f.id);
            fs::write(&path, serde_json::to_string(&f).expect("json")).expect("write");
            let err = load_finding(&path).expect_err(id);
            assert!(matches!(err, StaleFinding::Unreadable { .. }), "{err}");
            assert!(err.to_string().contains("identifier"), "{err}");
        }
    }

    #[test]
    fn promote_accepts_only_the_observer_of_the_finding_beside_its_test() {
        let (dir, manifest) = flow();
        let with = |machine: &str| {
            let mut f = finding();
            f.source = format!("machine {machine} {{ tapes {{ n: U64 }} }}\n{}", f.source);
            f
        };
        for name in ["Other", "Observer_fuzz_put_2"] {
            let err = promote_finding(&manifest, &with(name)).expect_err(name);
            assert!(err.to_string().contains("one `test` block"), "{err}");
        }
        promote_finding(&manifest, &with("Observer_fuzz_put_1")).expect("promote");
        let spec = fs::read_to_string(dir.path().join("main.kayo")).expect("spec");
        assert!(spec.contains("machine Observer_fuzz_put_1 "), "{spec}");
    }

    #[test]
    fn promote_stale_findings_never_replay_as_a_pass() {
        let replay = |f: &FuzzFinding, observed: Result<Option<BucketKey>, String>| {
            replay_persisted_finding(
                f,
                |f| crate::lang::elaborate_spec(&format!("{SPEC}{}", f.source)),
                |_| observed,
            )
        };
        replay(&finding(), Ok(Some(key()))).expect("reproduces");

        let other = BucketKey::new("step", ("core-eval", "native"), "events", "put");
        for observed in [Ok(None), Ok(Some(other)), Err("no toolchain".to_owned())] {
            let err = replay(&finding(), observed).expect_err("stale");
            assert!(
                matches!(err, StaleFinding::NoLongerReproduces { .. }),
                "{err}"
            );
            assert!(err.to_string().starts_with("StaleFinding: "), "{err}");
        }
        let mut f = finding();
        f.source = "test fuzz_put_1 { Store::init({ value: 0 }).gone(2) }".to_owned();
        assert!(matches!(
            replay(&f, Ok(Some(key()))),
            Err(StaleFinding::NoLongerTypechecks { .. })
        ));
        f.source = "test fuzz_put_1 {".to_owned();
        assert!(matches!(
            replay(&f, Ok(Some(key()))),
            Err(StaleFinding::NoLongerParses { .. })
        ));
    }

    #[test]
    fn promote_reads_only_current_finding_files() {
        let dir = tempfile::tempdir().expect("tempdir");
        let path = persist_finding(dir.path(), &finding()).expect("persist");
        assert_eq!(load_finding(&path).expect("load"), finding());
        let text = fs::read_to_string(&path).expect("json");
        for bad in [
            String::new(),
            text.replace(FINDING_SCHEMA, "kayo-fuzz-finding/0"),
            text.replacen("\"seed\"", "\"sead\"", 1),
        ] {
            fs::write(&path, bad).expect("write");
            assert!(matches!(
                load_finding(&path),
                Err(StaleFinding::Unreadable { .. })
            ));
        }
        assert!(load_finding(&dir.path().join("missing.json")).is_err());
    }

    #[test]
    fn promote_debug_export_is_not_a_test() {
        let text = export_debug_rust_repro(&finding());
        assert!(text.starts_with("// DEBUG ONLY"), "{text}");
        assert!(
            !text.contains("#[test]") && !text.contains("assert"),
            "{text}"
        );
    }
}
