#![forbid(unsafe_code)]
//! Multi-file `kayo.toml` project loader & Wasm guest hook runtime attachment.

pub use crate::lang::manifest::{HookLinkSpec, KayoManifest};

use crate::lang::ast::Program;
use crate::lang::core_eval::{
    EvalOutcome, eval_program_all_tests_with_grammar_coverage, eval_program_with_wasm_hooks,
};
use crate::lang::core_ir::CoreProgram;
use crate::lang::{LoadMode, load_and_elaborate_with_mode};
use crate::lang::span::LangError;
use kayo_hooks::tape::{HookCallRepro, HookCassette, TapeMismatch};
use kayo_hooks::{GuestPoolConfig, SharedHookTape, TapeDecodeError, TapeMode, WasmHookRuntime};
use std::collections::BTreeMap;
use std::fmt;
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// Loaded multi-file `kayo-lang` project (manifest + merged surface program + sealed Core-IR).
#[derive(Debug, Clone)]
pub struct LoadedProject {
    /// Parsed `kayo.toml` manifest.
    pub manifest: KayoManifest,
    /// Merged surface AST across the entry module and all transitive `import`s.
    pub program: Program,
    /// Sealed canonical Core-IR program.
    pub core: CoreProgram,
}

/// Load a `kayo.toml` project directory (or path to `kayo.toml`), recursively merge all
/// `import`ed `.kayo` files, and elaborate into a sealed [`CoreProgram`].
///
/// # Errors
///
/// Returns [`LangError`] on manifest, I/O, parse, or static validation failure.
pub fn load_project(path: &Path) -> Result<LoadedProject, LangError> {
    load_project_with_overrides(path, &BTreeMap::new())
}

/// Same as [`load_project`], applying in-memory source overrides (e.g. from `MUTATIONS.toml`).
///
/// # Errors
///
/// Returns [`LangError`] on manifest, I/O, parse, or static validation failure.
pub fn load_project_with_overrides(
    path: &Path,
    overrides: &BTreeMap<PathBuf, String>,
) -> Result<LoadedProject, LangError> {
    let manifest = KayoManifest::load(path)?;
    let entry_path = manifest.entry_path();
    load_entry(manifest, &entry_path, overrides)
}

/// Same as [`load_project`], elaborating the module that has the `[ide]` hooks
/// ([`KayoManifest::ide_entry_path`]).
///
/// # Errors
///
/// Returns [`LangError`] on manifest, I/O, parse, or static validation failure.
pub fn load_ide_project(path: &Path) -> Result<LoadedProject, LangError> {
    let manifest = KayoManifest::load(path)?;
    let entry_path = manifest.ide_entry_path();
    load_entry(manifest, &entry_path, &BTreeMap::new())
}

/// Load a named tool entry declared under `[tools]` in `kayo.toml` using [`LoadMode::Tool`],
/// granting access to `[dependencies]`, `[dev-dependencies]`, and `import crate::...`.
///
/// # Errors
///
/// Returns [`LangError`] on manifest failure, an undeclared tool name, or load/elaboration
/// failure.
pub fn load_tool_project(path: &Path, tool_name: &str) -> Result<LoadedProject, LangError> {
    let manifest = KayoManifest::load(path)?;
    let entry_path = manifest.tool_entry_path(tool_name).ok_or_else(|| LangError::Io {
        context: manifest.root_dir.join("kayo.toml").display().to_string(),
        detail: format!("tool `{tool_name}` is not declared in [tools]"),
    })?;
    load_entry_with_mode(manifest, &entry_path, &BTreeMap::new(), LoadMode::Tool)
}

/// Load every tool entry declared under `[tools]` in `kayo.toml` using [`LoadMode::Tool`].
///
/// # Errors
///
/// Returns [`LangError`] on manifest failure or if any declared tool fails to load or elaborate.
pub fn load_all_tool_projects(path: &Path) -> Result<BTreeMap<String, LoadedProject>, LangError> {
    let manifest = KayoManifest::load(path)?;
    let mut out = BTreeMap::new();
    for (name, entry_path) in manifest.tool_entries() {
        let loaded = load_entry_with_mode(
            manifest.clone(),
            &entry_path,
            &BTreeMap::new(),
            LoadMode::Tool,
        )?;
        out.insert(name, loaded);
    }
    Ok(out)
}

fn load_entry(
    manifest: KayoManifest,
    entry_path: &Path,
    overrides: &BTreeMap<PathBuf, String>,
) -> Result<LoadedProject, LangError> {
    load_entry_with_mode(manifest, entry_path, overrides, LoadMode::World1)
}

fn load_entry_with_mode(
    manifest: KayoManifest,
    entry_path: &Path,
    overrides: &BTreeMap<PathBuf, String>,
    mode: LoadMode,
) -> Result<LoadedProject, LangError> {
    let (program, core) = load_and_elaborate_with_mode(entry_path, overrides, mode)?;
    Ok(LoadedProject {
        manifest,
        program,
        core,
    })
}

impl LoadedProject {
    /// Load any existing compiled `.wasm` guest hook binaries declared in `[hooks.<Name>]` of
    /// `kayo.toml`.
    ///
    /// # Errors
    ///
    /// Returns [`LangError`] if a declared `.wasm` file exists on disk but fails validation.
    pub fn load_wasm_hooks(&self) -> Result<WasmHooks, LangError> {
        self.load_wasm_hooks_with_tape_mode(TapeMode::Untaped)
    }

    /// Same as [`Self::load_wasm_hooks`], recording every hook call under `mode`.
    ///
    /// # Errors
    ///
    /// Returns [`LangError`] if a declared `.wasm` file exists on disk but fails validation.
    pub fn load_wasm_hooks_with_tape_mode(&self, mode: TapeMode) -> Result<WasmHooks, LangError> {
        self.load_wasm_hooks_with(|_| Ok(SharedHookTape::new(mode)))
    }

    /// Same as [`Self::load_wasm_hooks`], answering every hook call from the tape that
    /// [`save_hook_tapes`] wrote to `dir`. Call [`check_hook_replay`] after the run.
    ///
    /// # Errors
    ///
    /// Returns [`HookReplayError`] if a hook fails to load or its tape is missing or invalid.
    pub fn load_wasm_hooks_for_replay(&self, dir: &Path) -> Result<WasmHooks, HookReplayError> {
        self.load_wasm_hooks_with(|hook| {
            let path = tape_path(dir, hook)?;
            let bytes = std::fs::read(&path).map_err(|e| io_error(&path, &e))?;
            HookCassette::decode(&bytes)
                .map(SharedHookTape::replaying)
                .map_err(|source| HookReplayError::Decode {
                    path,
                    source: Box::new(source),
                })
        })
    }

    fn load_wasm_hooks_with<E: From<LangError>>(
        &self,
        tape_of: impl Fn(&str) -> Result<SharedHookTape, E>,
    ) -> Result<WasmHooks, E> {
        let mut out = BTreeMap::new();
        for (hook_name, link) in &self.manifest.hooks {
            if let Some(wasm_path) = &link.wasm
                && wasm_path.is_file()
            {
                let mut runtime =
                    WasmHookRuntime::from_wasm_file(wasm_path, GuestPoolConfig::default())
                        .map_err(|e| io_error(wasm_path, &e))?;
                runtime.set_hook_tape(tape_of(hook_name)?);
                out.insert(hook_name.clone(), Arc::new(runtime));
            }
        }
        Ok(out)
    }

    /// Evaluates every test and writes the tape and failure repros of each hook to `dir`
    /// (see [`save_hook_tapes`]).
    ///
    /// # Errors
    ///
    /// Returns [`LangError`] if a hook fails to load or a file cannot be written.
    pub fn record_hook_tapes(&self, dir: &Path) -> Result<Vec<(String, EvalOutcome)>, LangError> {
        let hooks = self.load_wasm_hooks_with_tape_mode(TapeMode::FullCassette)?;
        let outcomes = eval_program_all_tests_with_grammar_coverage(&self.core, &hooks).0;
        save_hook_tapes(&hooks, dir)?;
        Ok(outcomes)
    }

    /// Evaluates every test, answering hook calls from the tapes in `dir`.
    ///
    /// # Errors
    ///
    /// Returns [`HookReplayError`] if a tape is missing or invalid, or if the run makes different
    /// hook calls from the recorded ones.
    pub fn replay_hook_tapes(
        &self,
        dir: &Path,
    ) -> Result<Vec<(String, EvalOutcome)>, HookReplayError> {
        let hooks = self.load_wasm_hooks_for_replay(dir)?;
        let outcomes = eval_program_all_tests_with_grammar_coverage(&self.core, &hooks).0;
        check_hook_replay(&hooks)?;
        Ok(outcomes)
    }

    /// Runs the single hook call of the repro file `path` on the current module of `hook` and
    /// compares its outcome with the recorded one.
    ///
    /// # Errors
    ///
    /// Returns [`HookReplayError`] if the hook or repro cannot be loaded, the module changed, or
    /// the outcome differs.
    pub fn rerun_hook_call(&self, hook: &str, path: &Path) -> Result<(), HookReplayError> {
        let hooks = self.load_wasm_hooks()?;
        let runtime = hooks.get(hook).ok_or_else(|| LangError::Io {
            context: format!("hook `{hook}`"),
            detail: "no compiled `.wasm` module".to_owned(),
        })?;
        let bytes = std::fs::read(path).map_err(|e| io_error(path, &e))?;
        let repro = HookCallRepro::decode(&bytes).map_err(|source| HookReplayError::Decode {
            path: path.to_owned(),
            source: Box::new(source),
        })?;
        runtime
            .rerun_call(&repro)
            .map_err(|mismatch| HookReplayError::Mismatch {
                hook: hook.to_owned(),
                mismatch,
            })
    }

    /// Evaluate the project's test(s) with any compiled `.wasm` guest hooks attached.
    ///
    /// # Errors
    ///
    /// Returns [`LangError`] if loading a declared `.wasm` guest hook fails.
    pub fn eval_with_wasm_hooks(&self) -> Result<EvalOutcome, LangError> {
        let hooks = self.load_wasm_hooks()?;
        Ok(eval_program_with_wasm_hooks(&self.core, &hooks))
    }
}

/// Loaded hook runtimes keyed by hook name.
pub type WasmHooks = BTreeMap<String, Arc<WasmHookRuntime>>;

/// Failure to replay recorded hook calls.
#[derive(Debug)]
pub enum HookReplayError {
    /// The project, a hook, or a file could not be loaded.
    Lang(LangError),
    /// A tape or repro file is invalid.
    Decode {
        /// File path.
        path: PathBuf,
        /// Decoding error.
        source: Box<TapeDecodeError>,
    },
    /// A hook call differs from the recording.
    Mismatch {
        /// Hook name.
        hook: String,
        /// First difference.
        mismatch: Box<TapeMismatch>,
    },
}

impl fmt::Display for HookReplayError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Lang(error) => error.fmt(f),
            Self::Decode { path, source } => write!(f, "{}: {source}", path.display()),
            Self::Mismatch { hook, mismatch } => write!(f, "hook `{hook}`: {mismatch}"),
        }
    }
}

impl std::error::Error for HookReplayError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Lang(error) => Some(error),
            Self::Decode { source, .. } => Some(source.as_ref()),
            Self::Mismatch { mismatch, .. } => Some(mismatch.as_ref()),
        }
    }
}

impl From<LangError> for HookReplayError {
    fn from(error: LangError) -> Self {
        Self::Lang(error)
    }
}

/// Writes the cassette of each hook to `<dir>/<hook>.kayotape` and each of its failed calls to
/// `<dir>/<hook>.<index>.kayocall`, replacing the files of an earlier recording of that hook.
/// Returns the repro paths.
///
/// # Errors
///
/// Returns [`LangError`] if a hook was not recorded under [`TapeMode::FullCassette`] or a file
/// cannot be written.
pub fn save_hook_tapes(hooks: &WasmHooks, dir: &Path) -> Result<Vec<PathBuf>, LangError> {
    std::fs::create_dir_all(dir).map_err(|e| io_error(dir, &e))?;
    let mut repros = Vec::new();
    for (hook, runtime) in hooks {
        let path = tape_path(dir, hook)?;
        let cassette = runtime
            .hook_tape()
            .and_then(SharedHookTape::cassette)
            .ok_or_else(|| LangError::Io {
                context: format!("hook `{hook}`"),
                detail: "calls were not recorded as a full cassette".to_owned(),
            })?;
        remove_old_repros(dir, hook)?;
        std::fs::write(&path, cassette.encode()).map_err(|e| io_error(&path, &e))?;
        for repro in cassette.failures() {
            let path = dir.join(format!("{hook}.{}.{REPRO_EXTENSION}", repro.index));
            std::fs::write(&path, repro.encode()).map_err(|e| io_error(&path, &e))?;
            repros.push(path);
        }
    }
    Ok(repros)
}

/// Checks that the replay of every hook matched its whole tape.
///
/// # Errors
///
/// Returns [`HookReplayError::Mismatch`] for the first hook whose calls differ from its tape.
pub fn check_hook_replay(hooks: &WasmHooks) -> Result<(), HookReplayError> {
    for (hook, runtime) in hooks {
        runtime
            .finish_replay()
            .map_err(|mismatch| HookReplayError::Mismatch {
                hook: hook.clone(),
                mismatch,
            })?;
    }
    Ok(())
}

const REPRO_EXTENSION: &str = "kayocall";

fn io_error(path: &Path, error: &dyn fmt::Display) -> LangError {
    LangError::Io {
        context: path.display().to_string(),
        detail: error.to_string(),
    }
}

fn tape_path(dir: &Path, hook: &str) -> Result<PathBuf, LangError> {
    let is_file_stem = |c: char| c.is_ascii_alphanumeric() || c == '_' || c == '-';
    if hook.is_empty() || !hook.chars().all(is_file_stem) {
        return Err(LangError::Io {
            context: format!("hook `{hook}`"),
            detail: "name cannot be used as a tape file name".to_owned(),
        });
    }
    Ok(dir.join(format!("{hook}.kayotape")))
}

fn remove_old_repros(dir: &Path, hook: &str) -> Result<(), LangError> {
    for entry in std::fs::read_dir(dir).map_err(|e| io_error(dir, &e))? {
        let path = entry.map_err(|e| io_error(dir, &e))?.path();
        let is_repro = path
            .file_name()
            .and_then(|name| name.to_str())
            .and_then(|name| name.strip_prefix(hook)?.strip_prefix('.'))
            .and_then(|rest| rest.strip_suffix(REPRO_EXTENSION)?.strip_suffix('.'))
            .is_some_and(|index| index.parse::<usize>().is_ok());
        if is_repro {
            std::fs::remove_file(&path).map_err(|e| io_error(&path, &e))?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hook_names_that_leave_the_tape_directory_are_refused() {
        let dir = Path::new("tapes");
        assert_eq!(
            tape_path(dir, "Sensor").expect("identifier"),
            dir.join("Sensor.kayotape")
        );
        for name in ["", "../Sensor", "a/b", "a.b"] {
            assert!(tape_path(dir, name).is_err(), "{name:?}");
        }
    }

    #[test]
    fn load_tool_project_and_load_all_tool_projects_isolate_world1() {
        let tmp = std::env::temp_dir().join(format!("kayo-tool-proj-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(tmp.join("dev-kit/src")).expect("mkdir dev-kit");
        std::fs::write(
            tmp.join("dev-kit/kayo.toml"),
            "[package]\nname = \"dev-kit\"\nversion = \"1.0.0\"\nentry = \"src/main.kayo\"\n",
        )
        .expect("write dev-kit manifest");
        std::fs::write(
            tmp.join("dev-kit/src/main.kayo"),
            "pub fn dev_bonus() -> U8 { 3 }\n",
        )
        .expect("write dev-kit src");

        std::fs::create_dir_all(tmp.join("app/src")).expect("mkdir app/src");
        std::fs::create_dir_all(tmp.join("app/tools")).expect("mkdir app/tools");
        std::fs::write(
            tmp.join("app/kayo.toml"),
            "[package]\nname = \"demo\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [dev-dependencies]\ndev-kit = { path = \"../dev-kit\" }\n\n\
             [tools]\nide = \"tools/ide.kayo\"\naudit = \"tools/audit.kayo\"\n",
        )
        .expect("write app manifest");
        std::fs::write(
            tmp.join("app/src/main.kayo"),
            "pub fn base_val() -> U8 { 7 }\n",
        )
        .expect("write app main");
        std::fs::write(
            tmp.join("app/tools/ide.kayo"),
            "import crate::main::{base_val};\n\
             import dev_kit::main::{dev_bonus};\n\
             pub fn ide_val() -> U8 { base_val() + dev_bonus() }\n",
        )
        .expect("write ide tool");
        std::fs::write(
            tmp.join("app/tools/audit.kayo"),
            "import crate::{base_val};\n\
             pub fn audit_val() -> U8 { base_val() + 1 }\n",
        )
        .expect("write audit tool");

        let ide = load_tool_project(&tmp.join("app"), "ide").expect("load ide tool");
        assert!(ide.program.modules.iter().any(|m| m.id == "main"));
        assert!(ide.program.modules.iter().any(|m| m.id == "dev_kit::main"));
        assert!(load_tool_project(&tmp.join("app"), "nonexistent").is_err());

        let all = load_all_tool_projects(&tmp.join("app")).expect("load all tools");
        assert_eq!(all.keys().cloned().collect::<Vec<_>>(), vec!["audit", "ide"]);

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn i1_physical_deletion_and_same_name_collision_preserves_world1_digest() {
        let tmp = std::env::temp_dir().join(format!("kayo-i1-deletion-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(tmp.join("dev-kit/src")).expect("mkdir dev-kit");
        std::fs::write(
            tmp.join("dev-kit/kayo.toml"),
            "[package]\nname = \"dev-kit\"\nversion = \"1.0.0\"\nentry = \"src/main.kayo\"\n",
        )
        .expect("write dev-kit manifest");
        std::fs::write(
            tmp.join("dev-kit/src/main.kayo"),
            "pub fn dev_tag() -> Str { \"dev\" }\n",
        )
        .expect("write dev-kit main");

        let app_dir = tmp.join("app");
        std::fs::create_dir_all(app_dir.join("src")).expect("mkdir src");
        std::fs::create_dir_all(app_dir.join("tools")).expect("mkdir tools");
        std::fs::write(
            app_dir.join("kayo.toml"),
            "[package]\nname = \"i1-demo\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n\n\
             [dev-dependencies]\ndev-kit = { path = \"../dev-kit\" }\n\n\
             [tools]\nide = \"tools/ide.kayo\"\n",
        )
        .expect("write kayo.toml");
        std::fs::write(
            app_dir.join("src/main.kayo"),
            "pub fn join_strs(a: Str, b: Str) -> Str { a }\n\
             pub fn world1_entry() -> Str { join_strs(\"w1\", \"ok\") }\n",
        )
        .expect("write src/main.kayo");
        std::fs::write(
            app_dir.join("tools/ide.kayo"),
            "import crate::main::{world1_entry};\n\
             import dev_kit::main::{dev_tag};\n\
             fn join_strs(a: Str, b: Str) -> Str { b }\n\
             pub fn ide_check() -> Str { join_strs(world1_entry(), dev_tag()) }\n",
        )
        .expect("write tools/ide.kayo");

        let tool_loaded = load_tool_project(&app_dir, "ide")
            .expect("tool with same-named fn join_strs and dev-dep must elaborate");
        assert!(tool_loaded.program.modules.iter().any(|m| m.id == "main"));

        let before = load_project(&app_dir).expect("world1 loads with [tools] present");
        let digest_before = before.core.digest_table().world1_digest;
        let str_digest_before = before.core.compute_world1_digest();

        std::fs::remove_dir_all(app_dir.join("tools")).expect("delete tools/");
        std::fs::remove_dir_all(tmp.join("dev-kit")).expect("delete dev-kit/");
        std::fs::write(
            app_dir.join("kayo.toml"),
            "[package]\nname = \"i1-demo\"\nversion = \"0.1.0\"\nentry = \"src/main.kayo\"\n",
        )
        .expect("strip [tools] and [dev-dependencies]");

        let after = load_project(&app_dir).expect("world1 loads after physical deletion");
        let digest_after = after.core.digest_table().world1_digest;
        let str_digest_after = after.core.compute_world1_digest();

        assert_eq!(
            digest_before, digest_after,
            "I1 violated: world1_digest bytes changed after deleting tools/ and [tools]/[dev-dependencies]"
        );
        assert_eq!(str_digest_before, str_digest_after);

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[cfg(feature = "wasm-hooks")]
    mod wasm {
        use super::*;
        use crate::lang::core_eval::Val;
        use kayo_hooks::tape::{CallOutcome, TapeValue};

        const SPEC: &str = "effect Sensor {
            fn read(n: Int) -> Int; fn crash(n: Int) -> Int; fn spin(n: Int) -> Int;
        }
        test good { Sensor::read(1) + Sensor::read(2) }
        test bad { Sensor::crash(3) }
        test stuck { Sensor::spin(4) }";

        /// Core-module guest: `read` answers `Int(42)`, `crash` traps, and `spin` never returns.
        /// `tail` is appended as a custom section, which changes only the module digest.
        fn sensor_guest(tail: &[u8]) -> Vec<u8> {
            let custom = [&[1, b'v'], tail].concat();
            let sections: [(u8, &[u8]); 8] = [
                (1, &[2, 0x60, 1, 0x7f, 1, 0x7f, 0x60, 3, 0x7f, 0x7f, 0x7f, 1, 0x7e]),
                (3, &[2, 0, 1]),
                (5, &[1, 0, 1]),
                (6, &[1, 0x7f, 1, 0x41, 0x80, 0x08, 0x0b]),
                (
                    7,
                    b"\x03\x06memory\x02\x00\x0akayo_alloc\x00\x00\x0ekayo_hook_call\x00\x01",
                ),
                (
                    10,
                    &[
                        2, 15, 1, 1, 0x7f, 0x23, 0, 0x22, 1, 0x20, 0, 0x6a, 0x24, 0, 0x20, 1, 0x0b,
                        31, 0, 0x20, 0, 0x41, 1, 0x46, 0x04, 0x40, 0x00, 0x0b, 0x20, 0, 0x41, 2,
                        0x46, 0x04, 0x40, 0x03, 0x40, 0x0c, 0, 0x0b, 0x0b, 0x42, 0x89, 0x80, 0x80,
                        0x80, 0x80, 0x08, 0x0b,
                    ],
                ),
                (11, &[1, 0, 0x41, 0xc0, 0, 0x0b, 9, 1, 1, 1, 2, 0, 0, 0, b'4', b'2']),
                (0, &custom),
            ];
            let mut wasm = b"\0asm\x01\0\0\0".to_vec();
            for (id, body) in sections {
                wasm.push(id);
                wasm.push(u8::try_from(body.len()).expect("short section"));
                wasm.extend(body);
            }
            wasm
        }

        struct TempProject(PathBuf);

        impl TempProject {
            fn new(name: &str) -> Self {
                let dir = std::env::temp_dir()
                    .join(format!("kayo-hook-tape-{name}-{}", std::process::id()));
                std::fs::create_dir_all(&dir).expect("create project");
                let project = Self(dir);
                project.write(
                    "kayo.toml",
                    "[package]\nname = \"sensor\"\nentry = \"main.kayo\"\n\n[hooks.Sensor]\nwasm = \"sensor.wasm\"\n",
                );
                project.write("main.kayo", SPEC);
                project.write("sensor.wasm", sensor_guest(b"1"));
                project
            }

            fn write(&self, name: &str, bytes: impl AsRef<[u8]>) {
                std::fs::write(self.0.join(name), bytes).expect("write project file");
            }

            fn load(&self) -> LoadedProject {
                load_project(&self.0).expect("project loads")
            }

            fn tapes(&self) -> PathBuf {
                self.0.join("tapes")
            }
        }

        impl Drop for TempProject {
            fn drop(&mut self) {
                let _ = std::fs::remove_dir_all(&self.0);
            }
        }

        fn mismatch(result: Result<impl fmt::Debug, HookReplayError>) -> TapeMismatch {
            match result {
                Err(HookReplayError::Mismatch { hook, mismatch }) => {
                    assert_eq!(hook, "Sensor");
                    *mismatch
                }
                other => panic!("expected a mismatch, got {other:?}"),
            }
        }

        #[test]
        fn recorded_project_replays_every_outcome() {
            let temp = TempProject::new("replay");
            let project = temp.load();
            let recorded = project.record_hook_tapes(&temp.tapes()).expect("record");
            assert!(matches!(&recorded[0].1, EvalOutcome::Finished(Val::Z(n)) if n.to_string() == "84"));
            assert!(matches!(recorded[1].1, EvalOutcome::Refused(_)));
            assert!(matches!(recorded[2].1, EvalOutcome::Incomplete { .. }));

            let bytes = std::fs::read(temp.tapes().join("Sensor.kayotape")).expect("tape");
            let cassette = HookCassette::decode(&bytes).expect("valid tape");
            assert_eq!(cassette.calls.len(), 4);
            assert!(matches!(cassette.calls[2].outcome, CallOutcome::Trap(_)));
            assert!(matches!(cassette.calls[3].outcome, CallOutcome::Exhausted(_)));

            let replayed = project.replay_hook_tapes(&temp.tapes()).expect("replay");
            assert_eq!(format!("{replayed:?}"), format!("{recorded:?}"));
        }

        #[test]
        fn replay_names_the_call_that_differs() {
            let temp = TempProject::new("mismatch");
            temp.load().record_hook_tapes(&temp.tapes()).expect("record");

            temp.write("main.kayo", SPEC.replace("read(2)", "read(9)"));
            let changed_args = mismatch(temp.load().replay_hook_tapes(&temp.tapes()));
            assert_eq!(changed_args.index, 1);
            assert!(matches!(changed_args.expected, TapeValue::Args(_)));
            let hooks = temp
                .load()
                .load_wasm_hooks_for_replay(&temp.tapes())
                .expect("tapes load");
            let outcome = eval_program_with_wasm_hooks(&temp.load().core, &hooks);
            assert!(
                matches!(&outcome, EvalOutcome::Incomplete { reason } if reason.contains("mismatch at call 1")),
                "a replay mismatch is not a refusal of the program: {outcome:?}"
            );

            temp.write("main.kayo", SPEC.replace("test stuck { Sensor::spin(4) }", ""));
            let missing = mismatch(temp.load().replay_hook_tapes(&temp.tapes()));
            assert_eq!((missing.index, missing.actual), (3, TapeValue::EndOfTape));

            temp.write("main.kayo", SPEC);
            temp.write("sensor.wasm", sensor_guest(b"2"));
            let module = mismatch(temp.load().replay_hook_tapes(&temp.tapes()));
            assert_eq!(module.index, 0);
            assert!(matches!(module.expected, TapeValue::ModuleDigest(_)));
        }

        #[test]
        fn failed_calls_are_dumped_and_rerun_alone() {
            let temp = TempProject::new("repro");
            let project = temp.load();
            project.record_hook_tapes(&temp.tapes()).expect("record");
            let repro = |index: usize| temp.tapes().join(format!("Sensor.{index}.kayocall"));
            for index in 0..4 {
                assert_eq!(repro(index).is_file(), index >= 2, "call {index}");
            }
            project.rerun_hook_call("Sensor", &repro(2)).expect("trap reproduces");
            project.rerun_hook_call("Sensor", &repro(3)).expect("fuel limit reproduces");
            assert!(matches!(
                project.rerun_hook_call("Missing", &repro(2)),
                Err(HookReplayError::Lang(_))
            ));

            temp.write("main.kayo", "effect Sensor { fn read(n: Int) -> Int; } test t { Sensor::read(1) }");
            temp.load().record_hook_tapes(&temp.tapes()).expect("record again");
            assert!(!repro(2).exists() && !repro(3).exists(), "old repros are replaced");
        }

        #[test]
        fn missing_tapes_and_untaped_runs_are_errors() {
            let temp = TempProject::new("missing");
            let project = temp.load();
            assert!(matches!(
                project.replay_hook_tapes(&temp.tapes()),
                Err(HookReplayError::Lang(LangError::Io { .. }))
            ));
            let hooks = project.load_wasm_hooks().expect("hooks");
            assert!(save_hook_tapes(&hooks, &temp.tapes()).is_err());
            temp.write("tapes/Sensor.kayotape", b"KAYOTAPE\x01\x00");
            assert!(matches!(
                project.replay_hook_tapes(&temp.tapes()),
                Err(HookReplayError::Decode { .. })
            ));
        }
    }
}
