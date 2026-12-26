//! The single atomic file writer and private scratch directories.

use std::fmt;
use std::io;
use std::path::{Path, PathBuf};

use crate::FileStat;

/// Permissions of a file written by [`atomic_replace`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum Perms {
    /// `0o666 & !umask`, the permissions an ordinary `open(O_CREAT)` would produce.
    #[default]
    Default,
    /// Owner read/write only (`0o600`).
    Private0600,
    /// An explicit mode (masked to `0o7777`), applied with `fchmod` on the owned descriptor.
    Mode(u32),
}

impl Perms {
    /// Returns the mode passed to `open(2)` when creating the temporary file.
    ///
    /// Explicit modes start from `0o600` and are widened by `fchmod` only after creation.
    #[must_use]
    pub const fn create_mode(self) -> u32 {
        match self {
            Self::Default => 0o666,
            Self::Private0600 | Self::Mode(_) => 0o600,
        }
    }

    /// Returns the mode applied with `fchmod` after creation, or `None` for [`Self::Default`],
    /// whose umask-filtered creation mode is final.
    #[must_use]
    pub const fn explicit_mode(self) -> Option<u32> {
        match self {
            Self::Default => None,
            Self::Private0600 => Some(0o600),
            Self::Mode(mode) => Some(mode & 0o7777),
        }
    }
}

/// Durability of a write performed by [`atomic_replace`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum Durability {
    /// Atomic rename without `fsync`; readers never observe a torn file, but a crash may lose
    /// the write. Suitable for self-verifying, re-derivable cache entries.
    Cached,
    /// `fsync` of the temporary file before the rename and of the target's parent directory
    /// after it.
    #[default]
    Durable,
}

/// Directory that holds the temporary file before it is renamed over the target.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum TempPlacement<'a> {
    /// The target's own parent directory.
    #[default]
    Sibling,
    /// A dedicated directory on the same filesystem (for example `<cas>/tmp`), so orphaned
    /// temporaries can be swept in one place.
    Dir(&'a Path),
}

/// Full specification of one [`atomic_replace`] call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReplaceSpec<'a> {
    /// File to create or replace. A symlink or non-regular file at this path is refused.
    pub target: &'a Path,
    /// Compare-and-swap precondition.
    ///
    /// `Some(stat)` requires the target to exist and still match `stat` at commit time;
    /// `None` imposes no precondition (the target is created or replaced).
    pub expect: Option<FileStat>,
    /// Permissions of the written file.
    pub perms: Perms,
    /// Durability of the write.
    pub durability: Durability,
    /// Placement of the temporary file.
    pub temp: TempPlacement<'a>,
}

impl<'a> ReplaceSpec<'a> {
    /// Creates a spec for `target` with no precondition, [`Perms::Default`],
    /// [`Durability::Durable`], and [`TempPlacement::Sibling`].
    #[must_use]
    pub const fn new(target: &'a Path) -> Self {
        Self {
            target,
            expect: None,
            perms: Perms::Default,
            durability: Durability::Durable,
            temp: TempPlacement::Sibling,
        }
    }

    /// Sets the compare-and-swap precondition.
    #[must_use]
    pub const fn expecting(mut self, expect: Option<FileStat>) -> Self {
        self.expect = expect;
        self
    }

    /// Sets the permissions of the written file.
    #[must_use]
    pub const fn with_perms(mut self, perms: Perms) -> Self {
        self.perms = perms;
        self
    }

    /// Sets the durability of the write.
    #[must_use]
    pub const fn with_durability(mut self, durability: Durability) -> Self {
        self.durability = durability;
        self
    }

    /// Sets the placement of the temporary file.
    #[must_use]
    pub const fn with_temp(mut self, temp: TempPlacement<'a>) -> Self {
        self.temp = temp;
        self
    }
}

/// A refusal raised by [`atomic_replace`], carried inside the returned [`io::Error`] and
/// recovered with [`replace_refusal`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReplaceRefusal {
    /// The target is a symbolic link; writers never follow or replace links.
    SymlinkTarget {
        /// Refused target path.
        target: PathBuf,
    },
    /// The target exists but is not a regular file.
    NotARegularFile {
        /// Refused target path.
        target: PathBuf,
    },
    /// The target no longer matches the expected [`FileStat`] (or no longer exists); the
    /// target is left untouched.
    TargetChanged {
        /// Target path.
        target: PathBuf,
        /// Expected identity.
        expected: FileStat,
        /// Identity found at commit time, if any.
        found: Option<FileStat>,
    },
    /// A compare-and-swap detected a concurrent change after exchanging the files but could not
    /// exchange them back. The target holds the new bytes and the displaced previous file is
    /// kept at `displaced`.
    SwapBackFailed {
        /// Target path.
        target: PathBuf,
        /// Location of the displaced previous file.
        displaced: PathBuf,
        /// Error of the failed swap-back.
        detail: String,
    },
}

impl fmt::Display for ReplaceRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::SymlinkTarget { target } => {
                write!(f, "refusing to replace symlink `{}`", target.display())
            }
            Self::NotARegularFile { target } => {
                write!(f, "refusing to replace non-regular file `{}`", target.display())
            }
            Self::TargetChanged { target, found, .. } => match found {
                Some(_) => write!(f, "`{}` changed since it was read", target.display()),
                None => write!(f, "`{}` disappeared since it was read", target.display()),
            },
            Self::SwapBackFailed {
                target,
                displaced,
                detail,
            } => write!(
                f,
                "`{}` changed concurrently and could not be restored ({detail}); the previous \
                 file is kept at `{}`",
                target.display(),
                displaced.display()
            ),
        }
    }
}

impl std::error::Error for ReplaceRefusal {}

#[cfg(not(target_arch = "wasm32"))]
impl ReplaceRefusal {
    fn into_io(self) -> io::Error {
        let kind = match self {
            Self::SymlinkTarget { .. } | Self::NotARegularFile { .. } => io::ErrorKind::InvalidInput,
            Self::TargetChanged { .. } | Self::SwapBackFailed { .. } => io::ErrorKind::Other,
        };
        io::Error::new(kind, self)
    }
}

/// Returns the [`ReplaceRefusal`] carried by an error of [`atomic_replace`], if any.
#[must_use]
pub fn replace_refusal(err: &io::Error) -> Option<&ReplaceRefusal> {
    err.get_ref()?.downcast_ref::<ReplaceRefusal>()
}

#[cfg(not(target_arch = "wasm32"))]
pub use native::{atomic_replace, private_build_dir};

#[cfg(not(target_arch = "wasm32"))]
mod native {
    use std::fs::{self, File, OpenOptions};
    use std::io::{self, Write as _};
    use std::path::{Path, PathBuf};

    use super::{Durability, Perms, ReplaceRefusal, ReplaceSpec, TempPlacement};
    use crate::FileStat;

    const TEMP_ATTEMPTS: u32 = 16;
    const TEMP_STEM_MAX_CHARS: usize = 32;

    /// Atomically writes `bytes` to `spec.target` and returns the [`FileStat`] of the new file.
    ///
    /// 1. A symlink or non-regular file at the target is refused ([`ReplaceRefusal`]).
    /// 2. With `spec.expect = Some(stat)`, the target must exist and match `stat` exactly.
    /// 3. A temporary file with an unpredictable name is created exclusively (`O_EXCL`) in the
    ///    [`TempPlacement`] directory with the [`Perms`] creation mode, then `fchmod`-ed to an
    ///    explicit mode, written, and (for [`Durability::Durable`]) `fsync`-ed.
    /// 4. Without a precondition it is renamed over the target. With a precondition on Linux,
    ///    it is exchanged with the target (`renameat2(RENAME_EXCHANGE)`); the displaced file
    ///    must still have the expected device, inode, length and modification time, otherwise
    ///    the exchange is undone and [`ReplaceRefusal::TargetChanged`] is returned. Elsewhere,
    ///    or on filesystems without exchange support, the precondition is re-checked
    ///    immediately before a plain rename.
    /// 5. For [`Durability::Durable`] the target's parent directory is `fsync`-ed, as is the
    ///    parent of every ancestor directory this call created.
    ///
    /// The temporary file is removed on every failure path.
    ///
    /// # Errors
    /// Returns an [`io::Error`] on any filesystem failure, or one carrying a
    /// [`ReplaceRefusal`] (see [`super::replace_refusal`]) when the target is refused or changed.
    pub fn atomic_replace(spec: ReplaceSpec<'_>, bytes: &[u8]) -> io::Result<FileStat> {
        let target = spec.target;
        let parent = parent_dir(target);
        if spec.durability == Durability::Durable {
            create_dir_all_synced(parent)?;
        } else {
            fs::create_dir_all(parent)?;
        }
        let current = existing_target(target)?;
        if let Some(expected) = spec.expect {
            check_expected(target, expected, current.as_ref())?;
        }
        let temp_dir = match spec.temp {
            TempPlacement::Sibling => parent,
            TempPlacement::Dir(dir) => {
                fs::create_dir_all(dir)?;
                dir
            }
        };
        let (mut file, mut temp) = create_temp(temp_dir, target, spec.perms)?;
        apply_explicit_mode(&file, spec.perms)?;
        file.write_all(bytes)?;
        if spec.durability == Durability::Durable {
            file.sync_all()?;
        }
        match spec.expect {
            None => {
                fs::rename(&temp.path, target)?;
                temp.armed = false;
            }
            Some(expected) => commit_expected(&mut temp, target, expected)?,
        }
        if spec.durability == Durability::Durable {
            sync_dir(parent)?;
        }
        FileStat::from_metadata(&file.metadata()?)
            .ok_or_else(|| io::Error::other("written file has no usable modification time"))
    }

    /// Creates an exclusive private scratch directory `<base>/<prefix>-<random>` with mode
    /// `0700` (on Unix), creating `base` with mode `0700` when missing.
    ///
    /// The directory and its contents are removed when the returned handle drops; no other
    /// code path may remove it.
    ///
    /// # Errors
    /// Returns [`io::ErrorKind::InvalidInput`] when `prefix` is empty, longer than 64 bytes, or
    /// contains a byte outside `[A-Za-z0-9._-]`, or any error creating the directories.
    pub fn private_build_dir(base: &Path, prefix: &str) -> io::Result<tempfile::TempDir> {
        let valid = !prefix.is_empty()
            && prefix.len() <= 64
            && prefix
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'));
        if !valid {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("invalid private build directory prefix {prefix:?}"),
            ));
        }
        create_private_dir_all(base)?;
        let prefix = format!("{prefix}-");
        let mut builder = tempfile::Builder::new();
        builder.prefix(&prefix);
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt as _;
            builder.permissions(fs::Permissions::from_mode(0o700));
        }
        let dir = builder.tempdir_in(base)?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt as _;
            let meta = fs::symlink_metadata(dir.path())?;
            if !meta.is_dir() {
                return Err(io::Error::other("private build directory is not a directory"));
            }
            if meta.permissions().mode() & 0o7777 != 0o700 {
                fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o700))?;
            }
        }
        Ok(dir)
    }

    /// Temporary file removed on drop while `armed`.
    struct TempGuard {
        path: PathBuf,
        armed: bool,
    }

    impl Drop for TempGuard {
        fn drop(&mut self) {
            if self.armed {
                let _ = fs::remove_file(&self.path);
            }
        }
    }

    fn parent_dir(target: &Path) -> &Path {
        target
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."))
    }

    fn existing_target(target: &Path) -> io::Result<Option<fs::Metadata>> {
        match fs::symlink_metadata(target) {
            Ok(meta) if meta.file_type().is_symlink() => Err(ReplaceRefusal::SymlinkTarget {
                target: target.to_path_buf(),
            }
            .into_io()),
            Ok(meta) if !meta.file_type().is_file() => Err(ReplaceRefusal::NotARegularFile {
                target: target.to_path_buf(),
            }
            .into_io()),
            Ok(meta) => Ok(Some(meta)),
            Err(err) if err.kind() == io::ErrorKind::NotFound => Ok(None),
            Err(err) => Err(err),
        }
    }

    /// Full equality, including the status-change time, before any file is touched.
    fn check_expected(
        target: &Path,
        expected: FileStat,
        current: Option<&fs::Metadata>,
    ) -> io::Result<()> {
        let found = current.and_then(FileStat::from_metadata);
        if found == Some(expected) {
            Ok(())
        } else {
            Err(changed(target, expected, found))
        }
    }

    fn changed(target: &Path, expected: FileStat, found: Option<FileStat>) -> io::Error {
        ReplaceRefusal::TargetChanged {
            target: target.to_path_buf(),
            expected,
            found,
        }
        .into_io()
    }

    /// Identity check after a rename, which updates the status-change time of the moved inode.
    #[cfg(target_os = "linux")]
    fn same_identity(found: &FileStat, expected: &FileStat) -> bool {
        found.dev == expected.dev
            && found.ino == expected.ino
            && found.len == expected.len
            && found.mtime_secs == expected.mtime_secs
            && found.mtime_nanos == expected.mtime_nanos
    }

    #[cfg(target_os = "linux")]
    fn commit_expected(temp: &mut TempGuard, target: &Path, expected: FileStat) -> io::Result<()> {
        use rustix::fs::{CWD, RenameFlags, renameat_with};
        use rustix::io::Errno;

        let exchange = |from: &Path, to: &Path| {
            renameat_with(CWD, from, CWD, to, RenameFlags::EXCHANGE)
        };
        if let Err(errno) = exchange(temp.path.as_path(), target) {
            if errno == Errno::NOENT {
                return Err(changed(target, expected, None));
            }
            if errno == Errno::INVAL || errno == Errno::NOSYS || errno == Errno::OPNOTSUPP {
                return commit_expected_fallback(temp, target, expected);
            }
            return Err(io::Error::from_raw_os_error(errno.raw_os_error()));
        }
        let found = fs::symlink_metadata(&temp.path)
            .ok()
            .filter(|meta| meta.file_type().is_file())
            .and_then(|meta| FileStat::from_metadata(&meta));
        if found.is_some_and(|stat| same_identity(&stat, &expected)) {
            return Ok(());
        }
        match exchange(temp.path.as_path(), target) {
            Ok(()) => Err(changed(target, expected, found)),
            Err(errno) => {
                temp.armed = false;
                Err(ReplaceRefusal::SwapBackFailed {
                    target: target.to_path_buf(),
                    displaced: temp.path.clone(),
                    detail: io::Error::from_raw_os_error(errno.raw_os_error()).to_string(),
                }
                .into_io())
            }
        }
    }

    #[cfg(not(target_os = "linux"))]
    fn commit_expected(temp: &mut TempGuard, target: &Path, expected: FileStat) -> io::Result<()> {
        commit_expected_fallback(temp, target, expected)
    }

    /// Best-effort compare-and-swap: re-check, then rename (a narrow check-to-rename window).
    fn commit_expected_fallback(
        temp: &mut TempGuard,
        target: &Path,
        expected: FileStat,
    ) -> io::Result<()> {
        let current = existing_target(target)?;
        check_expected(target, expected, current.as_ref())?;
        fs::rename(&temp.path, target)?;
        temp.armed = false;
        Ok(())
    }

    fn create_temp(dir: &Path, target: &Path, perms: Perms) -> io::Result<(File, TempGuard)> {
        let stem = temp_stem(target);
        for _ in 0..TEMP_ATTEMPTS {
            let path = dir.join(format!(".{stem}.kayo-tmp.{:016x}", random_u64()));
            let mut options = OpenOptions::new();
            options.write(true).create_new(true);
            #[cfg(unix)]
            {
                use std::os::unix::fs::OpenOptionsExt as _;
                options.mode(perms.create_mode());
            }
            match options.open(&path) {
                Ok(file) => return Ok((file, TempGuard { path, armed: true })),
                Err(err) if err.kind() == io::ErrorKind::AlreadyExists => {}
                Err(err) => return Err(err),
            }
        }
        #[cfg(not(unix))]
        let _ = perms;
        Err(io::Error::new(
            io::ErrorKind::AlreadyExists,
            format!(
                "could not create a unique temporary file in `{}`",
                dir.display()
            ),
        ))
    }

    fn apply_explicit_mode(file: &File, perms: Perms) -> io::Result<()> {
        #[cfg(unix)]
        if let Some(mode) = perms.explicit_mode() {
            use std::os::unix::fs::PermissionsExt as _;
            file.set_permissions(fs::Permissions::from_mode(mode))?;
        }
        #[cfg(not(unix))]
        let _ = (file, perms);
        Ok(())
    }

    fn temp_stem(target: &Path) -> String {
        let stem: String = target
            .file_name()
            .map(|name| name.to_string_lossy())
            .unwrap_or_default()
            .chars()
            .take(TEMP_STEM_MAX_CHARS)
            .map(|c| {
                if c.is_ascii_alphanumeric() || matches!(c, '.' | '_' | '-') {
                    c
                } else {
                    '_'
                }
            })
            .collect();
        if stem.is_empty() { "file".to_owned() } else { stem }
    }

    /// Unpredictable per-call value from the process-randomized `RandomState` keys.
    fn random_u64() -> u64 {
        use std::collections::hash_map::RandomState;
        use std::hash::BuildHasher as _;
        use std::sync::atomic::{AtomicU64, Ordering};

        static SEQ: AtomicU64 = AtomicU64::new(0);
        RandomState::new().hash_one((SEQ.fetch_add(1, Ordering::Relaxed), std::process::id()))
    }

    fn sync_dir(dir: &Path) -> io::Result<()> {
        #[cfg(unix)]
        {
            File::open(dir)?.sync_all()
        }
        #[cfg(not(unix))]
        {
            let _ = dir;
            Ok(())
        }
    }

    fn create_dir_all_synced(dir: &Path) -> io::Result<()> {
        let missing: Vec<&Path> = dir
            .ancestors()
            .take_while(|ancestor| !ancestor.as_os_str().is_empty() && !ancestor.exists())
            .collect();
        fs::create_dir_all(dir)?;
        for created in missing {
            sync_dir(parent_dir(created))?;
        }
        Ok(())
    }

    fn create_private_dir_all(dir: &Path) -> io::Result<()> {
        let mut builder = fs::DirBuilder::new();
        builder.recursive(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt as _;
            builder.mode(0o700);
        }
        builder.create(dir)
    }
}

#[cfg(all(test, unix))]
mod tests {
    use std::fs;
    use std::os::unix::fs::PermissionsExt as _;
    use std::path::Path;

    use super::*;
    use crate::FileStat;

    fn mode(path: &Path) -> u32 {
        fs::metadata(path).expect("stat").permissions().mode() & 0o7777
    }

    fn entries(dir: &Path) -> Vec<String> {
        let mut names: Vec<String> = fs::read_dir(dir)
            .expect("read dir")
            .map(|e| e.expect("entry").file_name().to_string_lossy().into_owned())
            .collect();
        names.sort();
        names
    }

    #[test]
    fn creates_and_replaces_returning_the_new_stat() {
        let dir = tempfile::tempdir().expect("tempdir");
        let target = dir.path().join("sub").join("out.txt");
        let first = atomic_replace(ReplaceSpec::new(&target), b"v1").expect("create");
        assert_eq!(fs::read(&target).expect("read"), b"v1");
        assert_eq!(FileStat::from_path(&target), Some(first));
        let second = atomic_replace(
            ReplaceSpec::new(&target).with_durability(Durability::Cached),
            b"v2!",
        )
        .expect("replace");
        assert_eq!(fs::read(&target).expect("read"), b"v2!");
        assert_eq!(second.len, 3);
        assert_eq!(entries(&dir.path().join("sub")), vec!["out.txt".to_owned()]);
    }

    #[test]
    fn default_perms_follow_umask_not_0600() {
        let dir = tempfile::tempdir().expect("tempdir");
        let target = dir.path().join("plain");
        atomic_replace(ReplaceSpec::new(&target), b"x").expect("write");
        let probe = dir.path().join("probe");
        fs::write(&probe, b"x").expect("plain create");
        assert_eq!(mode(&target), mode(&probe), "Perms::Default must match open(O_CREAT)");

        let private = dir.path().join("private");
        atomic_replace(ReplaceSpec::new(&private).with_perms(Perms::Private0600), b"x")
            .expect("write private");
        assert_eq!(mode(&private), 0o600);

        let explicit = dir.path().join("explicit");
        atomic_replace(ReplaceSpec::new(&explicit).with_perms(Perms::Mode(0o640)), b"x")
            .expect("write explicit");
        assert_eq!(mode(&explicit), 0o640);
        assert_eq!(Perms::Mode(0o10_644).explicit_mode(), Some(0o644));
    }

    #[test]
    fn refuses_symlink_and_directory_targets() {
        let dir = tempfile::tempdir().expect("tempdir");
        let real = dir.path().join("real");
        fs::write(&real, b"keep").expect("write real");
        let link = dir.path().join("link");
        std::os::unix::fs::symlink(&real, &link).expect("symlink");
        let err = atomic_replace(ReplaceSpec::new(&link), b"evil").expect_err("symlink refused");
        assert!(matches!(
            replace_refusal(&err),
            Some(ReplaceRefusal::SymlinkTarget { .. })
        ));
        assert_eq!(fs::read(&real).expect("read"), b"keep");

        let sub = dir.path().join("subdir");
        fs::create_dir(&sub).expect("mkdir");
        let err = atomic_replace(ReplaceSpec::new(&sub), b"x").expect_err("directory refused");
        assert!(matches!(
            replace_refusal(&err),
            Some(ReplaceRefusal::NotARegularFile { .. })
        ));
        assert_eq!(
            entries(dir.path()),
            vec!["link".to_owned(), "real".to_owned(), "subdir".to_owned()],
            "no temporary file survives a refusal"
        );
    }

    #[test]
    fn compare_and_swap_accepts_matching_and_refuses_stale_stats() {
        let dir = tempfile::tempdir().expect("tempdir");
        let target = dir.path().join("doc.kayo");
        let original = atomic_replace(ReplaceSpec::new(&target), b"one").expect("create");

        let updated = atomic_replace(ReplaceSpec::new(&target).expecting(Some(original)), b"two")
            .expect("matching stat swaps");
        assert_eq!(fs::read(&target).expect("read"), b"two");

        let err = atomic_replace(ReplaceSpec::new(&target).expecting(Some(original)), b"three")
            .expect_err("stale stat is refused");
        match replace_refusal(&err) {
            Some(ReplaceRefusal::TargetChanged { found, .. }) => assert_eq!(*found, Some(updated)),
            other => panic!("expected TargetChanged, got {other:?}"),
        }
        assert_eq!(fs::read(&target).expect("read"), b"two", "target untouched");

        fs::remove_file(&target).expect("remove");
        let err = atomic_replace(ReplaceSpec::new(&target).expecting(Some(updated)), b"four")
            .expect_err("vanished target is refused");
        assert!(matches!(
            replace_refusal(&err),
            Some(ReplaceRefusal::TargetChanged { found: None, .. })
        ));
        assert!(!target.exists());
        assert!(entries(dir.path()).is_empty(), "no temporary file survives");
    }

    #[test]
    fn dir_placement_writes_temps_in_the_given_directory() {
        let dir = tempfile::tempdir().expect("tempdir");
        let tmp = dir.path().join("tmp");
        let target = dir.path().join("blobs").join("ab").join("x.zst");
        atomic_replace(
            ReplaceSpec::new(&target)
                .with_durability(Durability::Cached)
                .with_temp(TempPlacement::Dir(&tmp)),
            b"blob",
        )
        .expect("write via tmp dir");
        assert_eq!(fs::read(&target).expect("read"), b"blob");
        assert!(tmp.is_dir());
        assert!(entries(&tmp).is_empty());
    }

    #[test]
    fn private_build_dir_is_exclusive_0700_and_cleaned_up() {
        let base = tempfile::tempdir().expect("tempdir");
        let root = base.path().join("cache").join("build");
        let a = private_build_dir(&root, "comp-build").expect("first");
        let b = private_build_dir(&root, "comp-build").expect("second");
        assert_ne!(a.path(), b.path());
        assert_eq!(mode(a.path()), 0o700);
        assert_eq!(mode(&root), 0o700);
        assert!(
            a.path()
                .file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n.starts_with("comp-build-"))
        );
        let kept = a.path().to_path_buf();
        fs::write(kept.join("Cargo.toml"), b"[package]").expect("write inside");
        drop(a);
        assert!(!kept.exists());
        let long = "x".repeat(65);
        for bad in ["", "../escape", "a/b", "nul\0", long.as_str()] {
            let err = private_build_dir(&root, bad).expect_err("invalid prefix");
            assert_eq!(err.kind(), io::ErrorKind::InvalidInput, "{bad:?}");
        }
        drop(b);
    }
}
