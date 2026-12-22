//! Fail-closed multi-file source loading from the working tree, a git revision, or the git
//! index.
//!
//! Git-backed providers keep one `git cat-file --batch` session per provider (run with
//! `GIT_OPTIONAL_LOCKS=0`, so reads never take the index lock), instead of one `git show`
//! process per file. A revision is resolved to its tree once, so every read of one provider
//! observes the same snapshot even if the ref moves.

use std::ffi::OsStr;
use std::io::{BufRead as _, BufReader, Read as _, Write as _};
use std::path::{Component, Path, PathBuf};
use std::process::{ChildStdin, ChildStdout};
use std::time::Duration;

use thiserror::Error;

use crate::{DEFAULT_MAX_CAPTURE_BYTES, ProcessError, ProcessSpec, StderrMode, StreamingChild};

/// Default wall-clock deadline of one `git cat-file --batch` session.
pub const DEFAULT_GIT_SESSION_TIMEOUT: Duration = Duration::from_secs(600);

/// Default upper bound on the size of a single blob read from git.
pub const DEFAULT_MAX_SOURCE_BYTES: usize = DEFAULT_MAX_CAPTURE_BYTES;

/// Failure of a [`SourceProvider`].
#[derive(Debug, Error)]
pub enum SourceError {
    /// The path cannot name a source in this provider.
    #[error("invalid source path `{}`: {reason}", path.display())]
    InvalidPath {
        /// Offending path.
        path: PathBuf,
        /// Why the path was refused.
        reason: &'static str,
    },
    /// A required source does not exist in this provider.
    #[error("`{}` does not exist in {provider}", path.display())]
    Missing {
        /// Missing path.
        path: PathBuf,
        /// Provider description (for example `git revision HEAD`).
        provider: String,
    },
    /// Reading a working-tree file failed.
    #[error("cannot read `{}`: {detail}", path.display())]
    Io {
        /// Path being read.
        path: PathBuf,
        /// Underlying error.
        detail: String,
    },
    /// The source exceeds the provider's size limit.
    #[error("`{}` is {size} bytes, above the {limit}-byte limit", path.display())]
    TooLarge {
        /// Path being read.
        path: PathBuf,
        /// Reported size.
        size: u64,
        /// Configured limit.
        limit: usize,
    },
    /// A git process could not be run.
    #[error(transparent)]
    Process(#[from] ProcessError),
    /// Git rejected a request or violated the batch protocol.
    #[error("git: {detail}")]
    Git {
        /// Description of the failure.
        detail: String,
    },
}

/// A source of file contents keyed by repository-relative paths.
///
/// A missing file is `Ok(None)` from [`SourceProvider::read`]; every other failure is an error,
/// never an empty or substituted result.
pub trait SourceProvider {
    /// Human-readable description of the snapshot (for example `working tree`).
    fn describe(&self) -> String;

    /// Reads `path`, returning `Ok(None)` when it does not exist in this snapshot.
    ///
    /// # Errors
    /// Returns [`SourceError`] for invalid paths, I/O or git failures, and oversized sources.
    fn read(&mut self, path: &Path) -> Result<Option<Vec<u8>>, SourceError>;

    /// Reads `path`, treating absence as [`SourceError::Missing`].
    ///
    /// # Errors
    /// Returns [`SourceError::Missing`] when `path` is absent, or any error of
    /// [`SourceProvider::read`].
    fn read_required(&mut self, path: &Path) -> Result<Vec<u8>, SourceError> {
        self.read(path)?.ok_or_else(|| SourceError::Missing {
            path: path.to_path_buf(),
            provider: self.describe(),
        })
    }

    /// Reads every path in order; the first error aborts the whole load.
    ///
    /// # Errors
    /// Returns the first error of [`SourceProvider::read`].
    fn read_many(&mut self, paths: &[&Path]) -> Result<Vec<Option<Vec<u8>>>, SourceError> {
        paths.iter().map(|path| self.read(path)).collect()
    }
}

/// Reads sources from the working tree under `root`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FsSourceProvider {
    root: PathBuf,
}

impl FsSourceProvider {
    /// Reads paths relative to `root` (absolute paths are read as given).
    #[must_use]
    pub fn new(root: impl Into<PathBuf>) -> Self {
        Self { root: root.into() }
    }

    /// Returns the working-tree root.
    #[must_use]
    pub fn root(&self) -> &Path {
        &self.root
    }
}

impl SourceProvider for FsSourceProvider {
    fn describe(&self) -> String {
        format!("working tree `{}`", self.root.display())
    }

    fn read(&mut self, path: &Path) -> Result<Option<Vec<u8>>, SourceError> {
        let full = self.root.join(path);
        match std::fs::read(&full) {
            Ok(bytes) => Ok(Some(bytes)),
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(err) => Err(SourceError::Io {
                path: full,
                detail: err.to_string(),
            }),
        }
    }
}

/// Reads sources from one git revision, resolved to its tree when the provider is created.
#[derive(Debug)]
pub struct GitRevSourceProvider {
    rev: String,
    session: CatFileSession,
}

impl GitRevSourceProvider {
    /// Resolves `rev` to a tree in the repository containing `repo` and prepares a batch session.
    ///
    /// # Errors
    /// Returns [`SourceError::Git`] when `rev` is malformed or does not name a commit or tree,
    /// or [`SourceError::Process`] when git cannot be run.
    pub fn new(repo: impl Into<PathBuf>, rev: &str) -> Result<Self, SourceError> {
        if rev.is_empty()
            || rev.starts_with('-')
            || rev.bytes().any(|b| b == b'\n' || b == b'\0' || b == b':')
        {
            return Err(SourceError::Git {
                detail: format!("refusing malformed revision {rev:?}"),
            });
        }
        let repo = repo.into();
        let out = git_command(&repo)
            .args(["rev-parse", "--verify", "--quiet"])
            .arg(format!("{rev}^{{tree}}"))
            .timeout(Duration::from_secs(60))
            .run()?;
        let tree = String::from_utf8(out.stdout)
            .ok()
            .map(|text| text.trim().to_owned())
            .filter(|tree| out.status.success() && is_object_id(tree))
            .ok_or_else(|| SourceError::Git {
                detail: format!(
                    "revision {rev:?} does not name a commit or tree: {}",
                    String::from_utf8_lossy(&out.stderr).trim()
                ),
            })?;
        Ok(Self {
            rev: rev.to_owned(),
            session: CatFileSession::new(repo, format!("{tree}:").into_bytes()),
        })
    }

    /// Overrides the per-blob size limit (default [`DEFAULT_MAX_SOURCE_BYTES`]).
    #[must_use]
    pub fn with_max_bytes(mut self, max_bytes: usize) -> Self {
        self.session.max_bytes = max_bytes;
        self
    }

    /// Returns the object-name prefix (`<tree-id>:`) this provider reads from.
    #[must_use]
    pub fn tree_prefix(&self) -> &[u8] {
        &self.session.prefix
    }
}

impl SourceProvider for GitRevSourceProvider {
    fn describe(&self) -> String {
        format!("git revision {}", self.rev)
    }

    fn read(&mut self, path: &Path) -> Result<Option<Vec<u8>>, SourceError> {
        self.session.read(path)
    }
}

/// Reads the stage-0 entries of the git index (what `git commit` would record).
#[derive(Debug)]
pub struct GitIndexSourceProvider {
    session: CatFileSession,
}

impl GitIndexSourceProvider {
    /// Prepares a batch session over the index of the repository containing `repo`.
    #[must_use]
    pub fn new(repo: impl Into<PathBuf>) -> Self {
        Self {
            session: CatFileSession::new(repo.into(), b":0:".to_vec()),
        }
    }

    /// Overrides the per-blob size limit (default [`DEFAULT_MAX_SOURCE_BYTES`]).
    #[must_use]
    pub fn with_max_bytes(mut self, max_bytes: usize) -> Self {
        self.session.max_bytes = max_bytes;
        self
    }
}

impl SourceProvider for GitIndexSourceProvider {
    fn describe(&self) -> String {
        "git index".to_owned()
    }

    fn read(&mut self, path: &Path) -> Result<Option<Vec<u8>>, SourceError> {
        self.session.read(path)
    }
}

fn git_command(repo: &Path) -> ProcessSpec {
    ProcessSpec::new("git")
        .arg("-C")
        .arg(repo)
        .env("GIT_OPTIONAL_LOCKS", "0")
        .env("GIT_TERMINAL_PROMPT", "0")
        .env("LC_ALL", "C")
}

fn is_object_id(text: &str) -> bool {
    matches!(text.len(), 40 | 64) && text.bytes().all(|b| b.is_ascii_hexdigit())
}

/// Encodes `path` as a repository-relative, `/`-separated git path.
fn git_path_bytes(path: &Path) -> Result<Vec<u8>, SourceError> {
    let invalid = |reason| SourceError::InvalidPath {
        path: path.to_path_buf(),
        reason,
    };
    let mut out = Vec::new();
    for component in path.components() {
        match component {
            Component::Normal(part) => {
                if !out.is_empty() {
                    out.push(b'/');
                }
                out.extend_from_slice(os_str_bytes(part).ok_or_else(|| invalid("not UTF-8"))?);
            }
            Component::CurDir => {}
            Component::ParentDir => return Err(invalid("`..` components are not allowed")),
            Component::RootDir | Component::Prefix(_) => {
                return Err(invalid("path must be repository-relative"));
            }
        }
    }
    if out.is_empty() {
        return Err(invalid("path is empty"));
    }
    if out.iter().any(|&b| b == b'\n' || b == b'\0') {
        return Err(invalid("path contains a newline or NUL byte"));
    }
    Ok(out)
}

#[cfg(unix)]
#[expect(
    clippy::unnecessary_wraps,
    reason = "matches the non-unix signature, which returns None on non-UTF-8 OsStr"
)]
fn os_str_bytes(part: &OsStr) -> Option<&[u8]> {
    use std::os::unix::ffi::OsStrExt as _;
    Some(part.as_bytes())
}

#[cfg(not(unix))]
fn os_str_bytes(part: &OsStr) -> Option<&[u8]> {
    part.to_str().map(str::as_bytes)
}

/// One lazily started `git cat-file --batch` process; any protocol failure discards it so the
/// next read starts a fresh, synchronized session.
#[derive(Debug)]
struct CatFileSession {
    repo: PathBuf,
    prefix: Vec<u8>,
    max_bytes: usize,
    live: Option<LiveSession>,
}

#[derive(Debug)]
struct LiveSession {
    child: StreamingChild,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
}

impl CatFileSession {
    fn new(repo: PathBuf, prefix: Vec<u8>) -> Self {
        Self {
            repo,
            prefix,
            max_bytes: DEFAULT_MAX_SOURCE_BYTES,
            live: None,
        }
    }

    fn read(&mut self, path: &Path) -> Result<Option<Vec<u8>>, SourceError> {
        let mut request = self.prefix.clone();
        request.extend_from_slice(&git_path_bytes(path)?);
        request.push(b'\n');
        let mut live = match self.live.take() {
            Some(live) => live,
            None => self.spawn()?,
        };
        let result = Self::exchange(&mut live, &request, path, self.max_bytes);
        if result.is_ok() {
            self.live = Some(live);
        }
        result
    }

    fn spawn(&self) -> Result<LiveSession, SourceError> {
        let spec = git_command(&self.repo)
            .args(["cat-file", "--batch"])
            .stderr_mode(StderrMode::DrainTail { max_bytes: 8 * 1024 })
            .timeout(DEFAULT_GIT_SESSION_TIMEOUT)
            .without_concurrency_limit();
        let mut child = StreamingChild::spawn(&spec)?;
        let stdin = child.take_stdin();
        let stdout = child.take_stdout();
        match (stdin, stdout) {
            (Some(stdin), Some(stdout)) => Ok(LiveSession {
                child,
                stdin,
                stdout: BufReader::new(stdout),
            }),
            _ => Err(SourceError::Git {
                detail: "cat-file session has no stdin/stdout pipe".to_owned(),
            }),
        }
    }

    fn exchange(
        live: &mut LiveSession,
        request: &[u8],
        path: &Path,
        max_bytes: usize,
    ) -> Result<Option<Vec<u8>>, SourceError> {
        let protocol = |detail: String| SourceError::Git { detail };
        let broken = |err: std::io::Error, live: &LiveSession| SourceError::Git {
            detail: format!("cat-file session failed: {err}; {}", live.child.stderr_tail()),
        };
        if let Err(err) = live.stdin.write_all(request).and_then(|()| live.stdin.flush()) {
            return Err(broken(err, &*live));
        }
        let mut header = Vec::new();
        match live.stdout.read_until(b'\n', &mut header) {
            Ok(0) => {
                return Err(protocol(format!(
                    "cat-file exited early; {}",
                    live.child.stderr_tail()
                )));
            }
            Ok(_) => {}
            Err(err) => return Err(broken(err, &*live)),
        }
        let header = header
            .strip_suffix(b"\n")
            .ok_or_else(|| protocol("truncated cat-file header".to_owned()))?;
        let header = std::str::from_utf8(header)
            .map_err(|_| protocol("non-UTF-8 cat-file header".to_owned()))?;
        let size = match parse_header(header) {
            Header::Object { kind: "blob", size } => size,
            Header::Object { kind, .. } => {
                return Err(protocol(format!(
                    "`{}` is a {kind}, not a file",
                    path.display()
                )));
            }
            Header::Missing => return Ok(None),
            Header::Other => {
                return Err(protocol(format!(
                    "unexpected cat-file response {header:?} for `{}`",
                    path.display()
                )));
            }
        };
        let len = usize::try_from(size)
            .ok()
            .filter(|&len| len <= max_bytes)
            .ok_or_else(|| SourceError::TooLarge {
                path: path.to_path_buf(),
                size,
                limit: max_bytes,
            })?;
        let mut body = vec![0_u8; len + 1];
        if let Err(err) = live.stdout.read_exact(&mut body) {
            return Err(broken(err, &*live));
        }
        if body.pop() != Some(b'\n') {
            return Err(protocol("cat-file object is not newline-terminated".to_owned()));
        }
        Ok(Some(body))
    }
}

enum Header<'a> {
    Object { kind: &'a str, size: u64 },
    Missing,
    Other,
}

/// Parses `<oid> <type> <size>`, or `<name> missing`.
fn parse_header(header: &str) -> Header<'_> {
    let mut fields = header.split(' ');
    if let (Some(oid), Some(kind), Some(size), None) =
        (fields.next(), fields.next(), fields.next(), fields.next())
        && is_object_id(oid)
        && let Ok(size) = size.parse::<u64>()
    {
        return Header::Object { kind, size };
    }
    if header.ends_with(" missing") {
        Header::Missing
    } else {
        Header::Other
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Runs git in `repo`; `None` only when git is not installed.
    fn git(repo: &Path, args: &[&str]) -> Option<String> {
        let result = git_command(repo)
            .args(["-c", "user.name=kayo", "-c", "user.email=kayo@example.invalid"])
            .args(["-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null"])
            .args(args)
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .timeout(Duration::from_secs(60))
            .run();
        match result {
            Err(err) if err.is_not_found() => None,
            Err(err) => panic!("git {args:?}: {err}"),
            Ok(out) => {
                assert!(out.success(), "git {args:?}: {}", out.stderr_lossy());
                Some(out.stdout_lossy())
            }
        }
    }

    /// Builds a repository with commit 1 (`a.kayo = v1`, `dir/b.kayo`) and a staged, uncommitted
    /// `a.kayo = v2`; the working tree holds `a.kayo = v3`. Returns `None` without git.
    fn fixture() -> Option<tempfile::TempDir> {
        let dir = tempfile::tempdir().expect("tempdir");
        let repo = dir.path();
        git(repo, &["init", "-q"])?;
        std::fs::create_dir(repo.join("dir")).expect("mkdir");
        std::fs::write(repo.join("a.kayo"), b"v1\n").expect("write");
        std::fs::write(repo.join("dir").join("b.kayo"), b"b with spaces\0and nul").expect("write");
        git(repo, &["add", "-A"])?;
        git(repo, &["commit", "-q", "-m", "one"])?;
        std::fs::write(repo.join("a.kayo"), b"v2\n").expect("write");
        git(repo, &["add", "a.kayo"])?;
        std::fs::write(repo.join("a.kayo"), b"v3\n").expect("write");
        Some(dir)
    }

    #[test]
    fn git_paths_are_relative_slash_separated_and_clean() {
        assert_eq!(git_path_bytes(Path::new("a/./b.kayo")).expect("ok"), b"a/b.kayo");
        for bad in ["", ".", "../x", "a/../b", "/abs", "a\nb"] {
            assert!(
                matches!(
                    git_path_bytes(Path::new(bad)),
                    Err(SourceError::InvalidPath { .. })
                ),
                "{bad:?}"
            );
        }
    }

    #[test]
    fn header_parsing_distinguishes_objects_missing_and_garbage() {
        let oid = "a".repeat(40);
        assert!(matches!(
            parse_header(&format!("{oid} blob 12")),
            Header::Object { kind: "blob", size: 12 }
        ));
        assert!(matches!(
            parse_header("HEAD:dir/with space missing"),
            Header::Missing
        ));
        assert!(matches!(
            parse_header(&format!("{oid} blob twelve")),
            Header::Other
        ));
        assert!(matches!(parse_header("HEAD:x ambiguous"), Header::Other));
    }

    #[test]
    fn rev_index_and_fs_providers_read_their_own_snapshot() {
        let Some(dir) = fixture() else {
            return;
        };
        let repo = dir.path();
        let a = Path::new("a.kayo");
        let b = Path::new("dir/b.kayo");
        let missing = Path::new("nope.kayo");

        let mut rev = GitRevSourceProvider::new(repo, "HEAD").expect("rev provider");
        assert_eq!(rev.read(a).expect("read a"), Some(b"v1\n".to_vec()));
        assert_eq!(
            rev.read(b).expect("read b"),
            Some(b"b with spaces\0and nul".to_vec())
        );
        assert_eq!(rev.read(missing).expect("missing is None"), None);
        assert!(matches!(
            rev.read_required(missing),
            Err(SourceError::Missing { .. })
        ));
        assert!(matches!(
            rev.read(Path::new("dir")),
            Err(SourceError::Git { .. })
        ));
        assert_eq!(
            rev.read_many(&[a, missing, b]).expect("read many"),
            vec![
                Some(b"v1\n".to_vec()),
                None,
                Some(b"b with spaces\0and nul".to_vec())
            ],
            "a failed read discards its session and the next read starts a synchronized one"
        );

        let mut index = GitIndexSourceProvider::new(repo);
        assert_eq!(index.read(a).expect("index a"), Some(b"v2\n".to_vec()));
        assert_eq!(index.read(missing).expect("index missing"), None);

        let mut fs = FsSourceProvider::new(repo);
        assert_eq!(fs.read(a).expect("fs a"), Some(b"v3\n".to_vec()));
        assert_eq!(fs.read(missing).expect("fs missing"), None);
    }

    #[test]
    fn rev_provider_fails_closed_on_bad_revisions_and_limits() {
        let Some(dir) = fixture() else {
            return;
        };
        let repo = dir.path();
        for bad in ["", "-x", "HEAD:a", "a\nb"] {
            assert!(
                matches!(
                    GitRevSourceProvider::new(repo, bad),
                    Err(SourceError::Git { .. })
                ),
                "{bad:?}"
            );
        }
        assert!(GitRevSourceProvider::new(repo, "no-such-branch").is_err());
        let mut tiny = GitRevSourceProvider::new(repo, "HEAD")
            .expect("rev provider")
            .with_max_bytes(2);
        assert!(matches!(
            tiny.read(Path::new("a.kayo")),
            Err(SourceError::TooLarge { size: 3, limit: 2, .. })
        ));
        assert!(
            tiny.read(Path::new("nope.kayo")).expect("fresh session").is_none(),
            "a failed read respawns a synchronized session"
        );
    }
}
