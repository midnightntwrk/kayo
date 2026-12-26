#![forbid(unsafe_code)]
//! `SymbolicLayer` (`A2`): compiles a sealed [`CoreProgram`] into a self-validated `definition.kore`
//! whose `KAYO-SPEC` module evaluates every test by equational simplification alone, plus a
//! `KAYO-MACHINE` module with one ordered `\rewrites` per machine, and content-addressed
//! `hooks.json` / `manifest.json`.
//!
//! Modules are emitted in import order.
//! Every profile except [`KoreProfile::StrictExpression`] emits
//! `[KAYO-PRELUDE, KAYO-SPEC, KAYO-MACHINE]`, where `KAYO-PRELUDE` is the frozen,
//! program-independent prelude (built, digested, and cached once per process)
//! and `KAYO-SPEC` imports it.
//! [`KoreProfile::StrictExpression`] emits `[KAYO-SPEC, KAYO-MACHINE]`
//! with the prelude tree-shaken into `KAYO-SPEC`.
//! `KAYO-SPEC` carries the `main` attribute in both layouts.
//!
//! Values mirror `core_eval::Val` one-to-one (integer width tags included), abrupt control flow is
//! the explicit `Abr(..)` constructor, and every stdlib, coercion, ordering and equality operation
//! is a total equational definition over hooked `INT`/`BOOL`/`STRING` builtins.

pub mod decode;
mod float_prelude;
pub mod grammar;
pub mod kdsl;
pub mod lower;
pub mod machine;
#[cfg(test)]
mod parity_tests;
pub mod prelude;

pub use lower::KoreProfile;

use kayo_lang_core::lang::backend_api::{Backend, BackendOutput, EmittedFile};
use kayo_lang_core::lang::core_ir::CoreProgram;
use kayo_lang_core::lang::span::LangError;
use kayo_kore::{
    Attributes, ContentDigest, Definition, Identifier, Module, Sentence, validate_definition,
};
use lower::Lowerer;
use serde_json::json;
use std::sync::OnceLock;

/// Name of the frozen prelude module imported by `KAYO-SPEC` outside
/// [`KoreProfile::StrictExpression`].
pub const PRELUDE_MODULE: &str = "KAYO-PRELUDE";
/// Name of the main module holding the program's declarations and equations.
pub const SPEC_MODULE: &str = "KAYO-SPEC";
/// Name of the module holding machine configurations and `\rewrites`.
pub const MACHINE_MODULE: &str = "KAYO-MACHINE";

/// Whether `profile` emits the frozen `KAYO-PRELUDE` module instead of a tree-shaken prelude.
#[must_use]
pub fn freezes_prelude(profile: KoreProfile) -> bool {
    profile != KoreProfile::StrictExpression
}

/// `SymbolicLayer` KORE backend (default profile).
pub struct SymbolicBackend;

impl Backend for SymbolicBackend {
    fn emit(&self, core: &CoreProgram) -> Result<BackendOutput, LangError> {
        let source = core;
        let core = source.executable()?;
        let kore = emit_validated_kore(core, KoreProfile::Default)?;
        let hooks_json = emit_hooks_json(source)?;
        let manifest_json = emit_manifest_json(source)?;
        Ok(BackendOutput {
            files: vec![
                EmittedFile {
                    path: "definition.kore".to_owned(),
                    contents: kore,
                },
                EmittedFile {
                    path: "hooks.json".to_owned(),
                    contents: hooks_json,
                },
                EmittedFile {
                    path: "manifest.json".to_owned(),
                    contents: manifest_json,
                },
            ],
        })
    }
}

/// Build, validate, and digest the typed KORE [`Definition`] in-process, running validation and
/// BLAKE3 digesting concurrently on native targets.
///
/// # Errors
///
/// Returns [`LangError::Backend`] when lowering or KORE structural validation fails.
pub fn emit_validated_kore_definition_with_digest(
    core: &CoreProgram,
    profile: KoreProfile,
) -> Result<(Definition, ContentDigest), LangError> {
    let core = core.executable()?;
    let def = emit_kore_definition(core, profile).map_err(|detail| LangError::Backend {
        backend: "symbolic",
        detail,
    })?;
    let (val_res, digest) =
        kayo_par::join(|| validate_definition(&def), || definition_digest(&def));
    val_res.map_err(|err| LangError::Backend {
        backend: "symbolic",
        detail: format!("emitted KORE failed validation: {err}"),
    })?;
    let digest = digest.map_err(|detail| LangError::Backend {
        backend: "symbolic",
        detail,
    })?;
    Ok((def, digest))
}

/// Digest of a definition produced by [`emit_kore_definition`], reusing the cached digest of the
/// frozen prelude module in the three-module layout (whose first module is always a clone of the
/// cached prelude module).
///
/// Equal to [`kayo_kore::digest_definition`] on every such input.
fn definition_digest(def: &Definition) -> Result<ContentDigest, String> {
    match def.modules.as_slice() {
        [first, spec, machine] if first.name.as_str() == PRELUDE_MODULE => {
            let pre = prelude()?;
            debug_assert!(pre.module().is_ok_and(|cached| cached == first));
            let prelude_digest = pre.module_digest()?;
            Ok(kayo_kore::digest_definition_from_modules(
                &def.attributes,
                [
                    prelude_digest,
                    kayo_kore::digest_module(spec),
                    kayo_kore::digest_module(machine),
                ],
            ))
        }
        _ => Ok(kayo_kore::digest_definition(def)),
    }
}

/// Build and validate the typed KORE [`Definition`] in-process without printing or re-parsing
/// KORE text.
///
/// # Errors
///
/// Returns [`LangError::Backend`] when lowering or KORE structural validation fails.
pub fn emit_validated_kore_definition(
    core: &CoreProgram,
    profile: KoreProfile,
) -> Result<Definition, LangError> {
    let core = core.executable()?;
    let def = emit_kore_definition(core, profile).map_err(|detail| LangError::Backend {
        backend: "symbolic",
        detail,
    })?;
    validate_definition(&def).map_err(|err| LangError::Backend {
        backend: "symbolic",
        detail: format!("emitted KORE failed validation: {err}"),
    })?;
    Ok(def)
}

/// Emit and validate the KORE definition text for `profile` (validating the in-process AST
/// without re-parsing text).
///
/// # Errors
///
/// Returns [`LangError::Backend`] when lowering fails or the emitted definition is not valid KORE.
pub fn emit_validated_kore(core: &CoreProgram, profile: KoreProfile) -> Result<String, LangError> {
    validated_text(core, profile, false)
}

/// Emit and validate the KORE definition text for `profile`; `batch` lowers every test into a
/// `Test<i>()` entry instead of only the first one under [`KoreProfile::Default`].
///
/// # Errors
///
/// Returns [`LangError::Backend`] when lowering fails or the emitted definition is not valid KORE.
#[doc(hidden)]
pub fn validated_text(
    core: &CoreProgram,
    profile: KoreProfile,
    batch: bool,
) -> Result<String, LangError> {
    let core = core.executable()?;
    let (def, kore) =
        emit_kore_both(core, profile, true, batch).map_err(|detail| LangError::Backend {
            backend: "symbolic",
            detail,
        })?;
    validate_definition(&def).map_err(|err| LangError::Backend {
        backend: "symbolic",
        detail: format!("emitted KORE failed validation: {err}"),
    })?;
    Ok(kore)
}

struct CachedPrelude {
    unit: kdsl::Unit,
    body_text: OnceLock<String>,
    body_sentences: OnceLock<Result<Vec<Sentence>, String>>,
    module: OnceLock<Result<Module, String>>,
    module_digest: OnceLock<ContentDigest>,
}

impl CachedPrelude {
    fn text(&self) -> &str {
        self.body_text
            .get_or_init(|| self.unit.render_module_body())
    }

    fn sentences(&self) -> Result<&[Sentence], String> {
        self.body_sentences
            .get_or_init(|| self.unit.to_kore_sentences(None))
            .as_deref()
            .map_err(Clone::clone)
    }

    /// The frozen `KAYO-PRELUDE` module: sort declarations followed by every prelude sentence.
    fn module(&self) -> Result<&Module, String> {
        self.module
            .get_or_init(|| {
                let body = self.sentences()?;
                let mut sentences = prelude_sort_sentences();
                sentences.reserve(body.len());
                sentences.extend(body.iter().cloned());
                Ok(Module {
                    name: Identifier::new(PRELUDE_MODULE),
                    sentences,
                    attributes: Attributes::new(),
                })
            })
            .as_ref()
            .map_err(Clone::clone)
    }

    fn module_digest(&self) -> Result<ContentDigest, String> {
        let module = self.module()?;
        Ok(*self
            .module_digest
            .get_or_init(|| kayo_kore::digest_module(module)))
    }
}

fn prelude() -> Result<&'static CachedPrelude, String> {
    static PRELUDE: OnceLock<Result<CachedPrelude, String>> = OnceLock::new();
    PRELUDE
        .get_or_init(|| {
            let unit = prelude::prelude_unit()?;
            Ok(CachedPrelude {
                unit,
                body_text: OnceLock::new(),
                body_sentences: OnceLock::new(),
                module: OnceLock::new(),
                module_digest: OnceLock::new(),
            })
        })
        .as_ref()
        .map_err(Clone::clone)
}

/// Render the definition text in the same module layout as the typed [`Definition`].
fn render_definition_text(
    frozen_prelude: bool,
    prelude_text: &str,
    program_body: &str,
    mu: &kdsl::Unit,
) -> String {
    let machine_body = mu.render_module_body();
    let rewrites = mu.render_rewrites();
    let mut out = String::with_capacity(
        prelude_text.len() + program_body.len() + machine_body.len() + rewrites.len() + 512,
    );
    out.push_str("[]\n\n");
    if frozen_prelude {
        out.push_str("module KAYO-PRELUDE\n");
        out.push_str(prelude::SORTS);
        out.push_str(prelude_text);
        out.push_str("endmodule []\n\nmodule KAYO-SPEC\n  import KAYO-PRELUDE []\n");
    } else {
        out.push_str("module KAYO-SPEC\n");
        out.push_str(prelude::SORTS);
        out.push_str(prelude_text);
    }
    out.push_str(program_body);
    out.push_str(
        "endmodule [main{}()]\n\nmodule KAYO-MACHINE\n  import KAYO-SPEC []\n  sort SortMCfg{} []\n",
    );
    out.push_str(&machine_body);
    out.push_str(&rewrites);
    out.push_str("endmodule []\n");
    out
}

fn prelude_sort_sentences() -> Vec<Sentence> {
    vec![
        Sentence::SortDecl {
            name: Identifier::new("SortVal"),
            sort_vars: Box::new([]),
            attributes: Attributes::new(),
        },
        Sentence::HookedSortDecl {
            name: Identifier::new("SortInt"),
            sort_vars: Box::new([]),
            attributes: Attributes(vec![
                kdsl::attr_string("hook", "INT.Int"),
                kdsl::attr_flag("hasDomainValues"),
            ]),
        },
        Sentence::HookedSortDecl {
            name: Identifier::new("SortBool"),
            sort_vars: Box::new([]),
            attributes: Attributes(vec![
                kdsl::attr_string("hook", "BOOL.Bool"),
                kdsl::attr_flag("hasDomainValues"),
            ]),
        },
        Sentence::HookedSortDecl {
            name: Identifier::new("SortString"),
            sort_vars: Box::new([]),
            attributes: Attributes(vec![
                kdsl::attr_string("hook", "STRING.String"),
                kdsl::attr_flag("hasDomainValues"),
            ]),
        },
    ]
}

/// Build the typed KORE [`Definition`] in-process for `profile` (unvalidated).
///
/// # Errors
///
/// Returns a description of the first internal lowering error.
pub fn emit_kore_definition(core: &CoreProgram, profile: KoreProfile) -> Result<Definition, String> {
    let (def, _) = emit_kore_both(core, profile, false, false)?;
    Ok(def)
}

fn check_symbolic_grammars(core: &CoreProgram) -> Result<(), String> {
    for g in &core.grammars {
        if g.scanner_machine().is_some() || g.is_data_dependent() {
            return Err(format!(
                "grammar `{}` requires Tier B/C runtime support unsupported by SymbolicBackend",
                g.name
            ));
        }
        for tok in &g.tokens {
            if !g.token_dfas.contains_key(&tok.name) {
                return Err(format!(
                    "grammar `{}` token `{}` exceeds explicit DFA state limit ({}) unsupported by SymbolicBackend",
                    g.name,
                    tok.name,
                    kayo_lang_core::lang::grammar_lr::MAX_TOKEN_DFA_STATES
                ));
            }
        }
    }
    Ok(())
}

/// Emit the KORE definition text for `profile` (unvalidated).
///
/// # Errors
///
/// Returns a description of the first internal lowering error.
pub fn emit_kore(core: &CoreProgram, profile: KoreProfile) -> Result<String, String> {
    let core = core.executable().map_err(|e| e.to_string())?;
    check_symbolic_grammars(core)?;
    let pre = prelude()?;
    let mut lw = Lowerer::new(core, &pre.unit, profile);
    lw.declare_decls();
    lw.lower_machines();
    lw.lower_consts();
    for f in core.world1_fns() {
        lw.lower_fn(f);
    }
    for q in &core.queries {
        lw.lower_query(q);
    }
    for l in &core.laws {
        lw.lower_law(l);
    }
    lw.lower_tests(false);
    lw.lower_qmiss();
    let mu = lw.machine_unit();
    if let Some(e) = lw.error() {
        return Err(format!("symbolic lowering failed: {e}"));
    }
    let frozen = freezes_prelude(profile);
    let shaken;
    let prelude_text = if frozen {
        pre.text()
    } else {
        let mut roots = lw.u.mentioned();
        roots.extend(mu.mentioned());
        shaken = pre.unit.render_reachable(&pre.unit.reach(roots));
        &shaken
    };
    Ok(render_definition_text(
        frozen,
        prelude_text,
        &lw.u.render_module_body(),
        &mu,
    ))
}

fn lower_core_program<'a>(
    core: &'a CoreProgram,
    pre_unit: &kdsl::Unit,
    profile: KoreProfile,
    batch: bool,
) -> Result<(Lowerer<'a>, kdsl::Unit), String> {
    let mut lw = Lowerer::new(core, pre_unit, profile);
    lw.declare_decls();
    lw.lower_machines();
    lw.lower_consts();
    for f in &core.fns {
        lw.lower_fn(f);
    }
    for q in &core.queries {
        lw.lower_query(q);
    }
    for l in &core.laws {
        lw.lower_law(l);
    }
    lw.lower_tests(batch);
    lw.lower_qmiss();
    let mu = lw.machine_unit();
    if let Some(e) = lw.error() {
        return Err(format!("symbolic lowering failed: {e}"));
    }
    Ok((lw, mu))
}

fn emit_kore_both(
    core: &CoreProgram,
    profile: KoreProfile,
    render_text: bool,
    batch: bool,
) -> Result<(Definition, String), String> {
    let core = core.executable().map_err(|e| e.to_string())?;
    check_symbolic_grammars(core)?;
    let pre = prelude()?;
    let lower_program = || lower_core_program(core, &pre.unit, profile, batch);

    let frozen = freezes_prelude(profile);
    let (lw, mu, frozen_module) = if frozen {
        match kayo_par::join(lower_program, || pre.module()) {
            (Ok((lw, mu)), Ok(module)) => (lw, mu, Some(module)),
            (Err(e), _) | (_, Err(e)) => return Err(e),
        }
    } else {
        let (lw, mu) = lower_program()?;
        (lw, mu, None)
    };

    let keep = if frozen {
        None
    } else {
        let mut roots = lw.u.mentioned();
        roots.extend(mu.mentioned());
        Some(pre.unit.reach(roots))
    };

    let program_sentences = lw.u.to_kore_sentences(None)?;
    let mut modules = Vec::with_capacity(3);
    let spec_sentences = if let Some(module) = frozen_module {
        modules.push(module.clone());
        let mut s = Vec::with_capacity(program_sentences.len() + 1);
        s.push(Sentence::Import {
            module: Identifier::new(PRELUDE_MODULE),
            attributes: Attributes::new(),
        });
        s.extend(program_sentences);
        s
    } else {
        let mut s = prelude_sort_sentences();
        if let Some(ref k) = keep {
            s.extend(pre.unit.to_kore_sentences(Some(k))?);
        }
        s.extend(program_sentences);
        s
    };
    modules.push(Module {
        name: Identifier::new(SPEC_MODULE),
        sentences: spec_sentences,
        attributes: Attributes(vec![kdsl::attr_flag("main")]),
    });

    let mut machine_sentences = vec![
        Sentence::Import {
            module: Identifier::new(SPEC_MODULE),
            attributes: Attributes::new(),
        },
        Sentence::SortDecl {
            name: Identifier::new("SortMCfg"),
            sort_vars: Box::new([]),
            attributes: Attributes::new(),
        },
    ];
    machine_sentences.extend(mu.to_kore_sentences(None)?);
    machine_sentences.extend(mu.to_kore_rewrites()?);
    modules.push(Module {
        name: Identifier::new(MACHINE_MODULE),
        sentences: machine_sentences,
        attributes: Attributes::new(),
    });

    let def = Definition {
        attributes: Attributes::new(),
        modules,
    };

    let text = if render_text {
        let shaken;
        let prelude_text: &str = if let Some(ref k) = keep {
            shaken = pre.unit.render_reachable(k);
            shaken.as_str()
        } else {
            pre.text()
        };
        render_definition_text(frozen, prelude_text, &lw.u.render_module_body(), &mu)
    } else {
        String::new()
    };

    Ok((def, text))
}

fn format_type_expr(ty: &kayo_lang_core::lang::core_ir::TypeExpr) -> String {
    use kayo_lang_core::lang::core_ir::TypeExpr;
    match ty {
        TypeExpr::Unit => "Unit".to_owned(),
        TypeExpr::Bool => "Bool".to_owned(),
        TypeExpr::U8 => "U8".to_owned(),
        TypeExpr::U16 => "U16".to_owned(),
        TypeExpr::U32 => "U32".to_owned(),
        TypeExpr::U64 => "U64".to_owned(),
        TypeExpr::I64 => "I64".to_owned(),
        TypeExpr::U256 => "U256".to_owned(),
        TypeExpr::F32 => "F32".to_owned(),
        TypeExpr::F64 => "F64".to_owned(),
        TypeExpr::Int => "Int".to_owned(),
        TypeExpr::Bytes => "Bytes".to_owned(),
        TypeExpr::Str => "Str".to_owned(),
        TypeExpr::Option(t) => format!("Option<{}>", format_type_expr(t)),
        TypeExpr::Result(a, b) => format!("Result<{}, {}>", format_type_expr(a), format_type_expr(b)),
        TypeExpr::Tuple(a, b, _) => format!("({}, {})", format_type_expr(a), format_type_expr(b)),
        TypeExpr::List(t) => format!("List<{}>", format_type_expr(t)),
        TypeExpr::Map(k, v) => format!("Map<{}, {}>", format_type_expr(k), format_type_expr(v)),
        TypeExpr::Set(t) => format!("Set<{}>", format_type_expr(t)),
        TypeExpr::Trace(m) => format!("Trace<{}>", format_type_expr(m)),
        TypeExpr::Pool(m) => format!("Pool<{}>", format_type_expr(m)),
        TypeExpr::Named(n, args) => {
            if args.is_empty() {
                n.clone()
            } else {
                let ps: Vec<String> = args.iter().map(format_type_expr).collect();
                format!("{n}<{}>", ps.join(", "))
            }
        }
        TypeExpr::ConstNat(expr) => expr.to_string(),
        TypeExpr::MachineStates(m, _) => format_type_expr(m),
    }
}

fn emit_hooks_json(core: &CoreProgram) -> Result<String, LangError> {
    let table = core.digest_table();
    let hooks_entries: Vec<serde_json::Value> = core
        .hooks
        .iter()
        .map(|h| {
            let digest = table
                .defs
                .get(&(kayo_lang_core::lang::core_ir::DeclNamespace::Effect, h.name.clone()))
                .map_or_else(
                    || core.semantic_digest.clone(),
                    |d| d.semantic.to_string(),
                );
            let fns: Vec<serde_json::Value> = h
                .fns
                .iter()
                .map(|f| {
                    json!({
                        "name": f.name,
                        "params": f.params.iter().map(|p| format!("{}: {}", p.name, format_type_expr(&p.ty))).collect::<Vec<_>>(),
                        "ret": format_type_expr(&f.ret_ty),
                    })
                })
                .collect();
            json!({
                "name": h.name,
                "digest": digest,
                "functions": fns,
                "laws": h.laws.iter().map(|l| &l.name).collect::<Vec<_>>(),
            })
        })
        .collect();
    serde_json::to_string_pretty(&json!({
        "semantic_digest": core.semantic_digest,
        "hooks": hooks_entries,
    }))
    .map_err(|e| LangError::Backend {
        backend: "symbolic",
        detail: e.to_string(),
    })
}

fn emit_manifest_json(core: &CoreProgram) -> Result<String, LangError> {
    let table = core.digest_table();
    let def_digests: serde_json::Map<String, serde_json::Value> = table
        .defs
        .iter()
        .map(|((ns, name), d)| {
            (
                format!("{ns:?}::{name}"),
                json!({
                    "interface": d.interface.to_string(),
                    "semantic": d.semantic.to_string(),
                    "transitive": d.transitive.to_string(),
                }),
            )
        })
        .collect();
    serde_json::to_string_pretty(&json!({
        "format": "kayo-symbolic-manifest/2",
        "semantic_digest": core.semantic_digest,
        "main_module": "KAYO-SPEC",
        "machines": core.machines.iter().map(|m| &m.name).collect::<Vec<_>>(),
        "fns": core.world1_fns().map(|f| &f.name).collect::<Vec<_>>(),
        "laws": core.laws.iter().map(|l| &l.name).collect::<Vec<_>>(),
        "def_digests": def_digests,
    }))
    .map_err(|e| LangError::Backend {
        backend: "symbolic",
        detail: e.to_string(),
    })
}

/// Escape a string for a KORE `\dv{SortString{}}("...")` literal.
#[must_use]
pub fn escape_kore_str(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for ch in raw.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}

#[cfg(test)]
mod module_layout_tests {
    use super::{
        KoreProfile, MACHINE_MODULE, PRELUDE_MODULE, SPEC_MODULE, definition_digest, emit_kore,
        emit_kore_both, emit_validated_kore_definition_with_digest, freezes_prelude, prelude,
    };
    use kayo_lang_core::lang::core_ir::CoreProgram;
    use kayo_kore::{Definition, Sentence, validate_definition};

    const WITH_MACHINE: &str = r"
        enum Bit { Zero, One }

        fn flip(b: Bit) -> Bit {
            match b {
                Bit::Zero => Bit::One,
                Bit::One => Bit::Zero,
            }
        }

        machine Counter {
            tapes { n: Int }
            rule step { n: x => x + 1 } where { requires x < 5; }
        }

        test t { flip(Bit::Zero) }
    ";

    const PLAIN: &str = "fn one() -> Int { 1 }\ntest t { one() }";

    fn core(src: &str) -> CoreProgram {
        kayo_lang_core::lang::elaborate_spec(src).expect("spec elaborates")
    }

    fn module_names(def: &Definition) -> Vec<&str> {
        def.modules.iter().map(|m| m.name.as_str()).collect()
    }

    fn imports(sentences: &[Sentence]) -> Vec<&str> {
        sentences
            .iter()
            .filter_map(|s| match s {
                Sentence::Import { module, .. } => Some(module.as_str()),
                _ => None,
            })
            .collect()
    }

    fn header_positions(text: &str) -> Vec<(usize, &str)> {
        let mut out: Vec<(usize, &str)> = [PRELUDE_MODULE, SPEC_MODULE, MACHINE_MODULE]
            .into_iter()
            .filter_map(|name| {
                text.find(&format!("\nmodule {name}\n"))
                    .map(|pos| (pos, name))
            })
            .collect();
        out.sort_unstable();
        out
    }

    #[test]
    fn non_strict_profiles_freeze_the_prelude() {
        assert!(freezes_prelude(KoreProfile::Default));
        assert!(!freezes_prelude(KoreProfile::StrictExpression));
    }

    #[test]
    fn default_profile_emits_prelude_spec_machine_in_import_order() {
        let program = core(WITH_MACHINE);
        let (def, text) =
            emit_kore_both(&program, KoreProfile::Default, true, false).expect("emits");
        assert_eq!(
            module_names(&def),
            [PRELUDE_MODULE, SPEC_MODULE, MACHINE_MODULE]
        );
        assert!(imports(&def.modules[0].sentences).is_empty());
        assert_eq!(imports(&def.modules[1].sentences), [PRELUDE_MODULE]);
        assert!(matches!(
            &def.modules[1].sentences[0],
            Sentence::Import { module, .. } if module.as_str() == PRELUDE_MODULE
        ));
        assert_eq!(imports(&def.modules[2].sentences), [SPEC_MODULE]);
        assert!(def.modules[0].attributes.0.is_empty());
        assert_eq!(def.modules[1].attributes.0.len(), 1);
        assert!(def.modules[2].attributes.0.is_empty());
        validate_definition(&def).expect("three-module definition validates");

        let headers: Vec<&str> = header_positions(&text).into_iter().map(|(_, n)| n).collect();
        assert_eq!(headers, [PRELUDE_MODULE, SPEC_MODULE, MACHINE_MODULE]);
        assert!(text.contains("module KAYO-SPEC\n  import KAYO-PRELUDE []\n"));
        assert!(text.contains("endmodule [main{}()]\n\nmodule KAYO-MACHINE\n"));
        assert_eq!(text.matches("[main{}()]").count(), 1);
        let machine_at = text.find("\nmodule KAYO-MACHINE\n").expect("machine module");
        let first_rewrite = text.find("\\rewrites").expect("machine rewrite");
        assert!(first_rewrite > machine_at);
        let spec_at = text.find("\nmodule KAYO-SPEC\n").expect("spec module");
        assert!(text.find("hooked-sort SortInt").expect("sorts") < spec_at);
    }

    #[test]
    fn default_profile_text_parses_to_the_typed_definition() {
        for src in [WITH_MACHINE, PLAIN] {
            let program = core(src);
            let (def, text) =
                emit_kore_both(&program, KoreProfile::Default, true, false).expect("emits");
            let parsed = kayo_kore::parse_definition(&text).expect("text parses");
            assert_eq!(module_names(&parsed), module_names(&def));
            for (p, d) in parsed.modules.iter().zip(&def.modules) {
                assert_eq!(p, d, "module {} differs", d.name.as_str());
            }
            assert_eq!(parsed, def);
            assert_eq!(
                emit_kore(&program, KoreProfile::Default).expect("text-only path"),
                text
            );
        }
    }

    #[test]
    fn strict_profile_keeps_two_modules_with_a_shaken_prelude() {
        let program = core(WITH_MACHINE);
        let (strict, text) =
            emit_kore_both(&program, KoreProfile::StrictExpression, true, false).expect("emits");
        assert_eq!(module_names(&strict), [SPEC_MODULE, MACHINE_MODULE]);
        assert!(imports(&strict.modules[0].sentences).is_empty());
        assert_eq!(imports(&strict.modules[1].sentences), [SPEC_MODULE]);
        validate_definition(&strict).expect("strict definition validates");
        assert!(!text.contains(PRELUDE_MODULE));
        let headers: Vec<&str> = header_positions(&text).into_iter().map(|(_, n)| n).collect();
        assert_eq!(headers, [SPEC_MODULE, MACHINE_MODULE]);
        assert!(text.starts_with("[]\n\nmodule KAYO-SPEC\n  sort SortVal{} []\n"));
        assert_eq!(
            emit_kore(&program, KoreProfile::StrictExpression).expect("text-only path"),
            text
        );
    }

    #[test]
    fn frozen_prelude_is_identical_across_programs() {
        let cached = prelude().expect("prelude").module().expect("prelude module");
        let mut first_modules = Vec::new();
        for src in [WITH_MACHINE, PLAIN] {
            let (def, _) =
                emit_kore_both(&core(src), KoreProfile::Default, false, false).expect("emits");
            assert_eq!(&def.modules[0], cached);
            first_modules.push(def.modules[0].clone());
        }
        assert_eq!(first_modules[0], first_modules[1]);
        let standalone = Definition {
            attributes: kayo_kore::Attributes::new(),
            modules: vec![cached.clone()],
        };
        validate_definition(&standalone).expect("prelude module is closed");
        assert_eq!(
            kayo_kore::digest_module(cached),
            prelude().expect("prelude").module_digest().expect("digest")
        );
    }

    #[test]
    fn cached_prelude_digest_matches_full_redigest() {
        for src in [WITH_MACHINE, PLAIN] {
            let program = core(src);
            for profile in [KoreProfile::Default, KoreProfile::StrictExpression] {
                let (def, _) = emit_kore_both(&program, profile, false, false).expect("emits");
                assert_eq!(
                    definition_digest(&def).expect("digest"),
                    kayo_kore::digest_definition(&def)
                );
                let (validated, digest) =
                    emit_validated_kore_definition_with_digest(&program, profile)
                        .expect("validated with digest");
                assert_eq!(validated, def);
                assert_eq!(digest, kayo_kore::digest_definition(&def));
            }
        }
    }

    #[test]
    fn spec_and_machine_digests_track_the_program_only() {
        let (a, _) =
            emit_kore_both(&core(WITH_MACHINE), KoreProfile::Default, false, false).expect("a");
        let (b, _) = emit_kore_both(&core(PLAIN), KoreProfile::Default, false, false).expect("b");
        assert_eq!(
            kayo_kore::digest_module(&a.modules[0]),
            kayo_kore::digest_module(&b.modules[0])
        );
        assert_ne!(
            kayo_kore::digest_module(&a.modules[1]),
            kayo_kore::digest_module(&b.modules[1])
        );
        assert_ne!(
            definition_digest(&a).expect("a digest"),
            definition_digest(&b).expect("b digest")
        );
    }

    #[test]
    fn kore_manifest_and_emission_exclude_synthesized_tool_fns() {
        let program = core(
            r"
            pub effect Echo {
                fn ping(x: U64) -> U64;
            }
            fn do_ping(x: U64) -> U64 { x + 1 }
            pub machine EchoTool : Echo {
                rule ping = do_ping;
            }
            ",
        );
        assert!(
            program.synthesized_tool_fn("EchoTool", "ping").is_some(),
            "CoreProgram preserves synthetic tool fn for evaluators"
        );
        let manifest_text = super::emit_manifest_json(&program).expect("manifest json");
        let manifest: serde_json::Value =
            serde_json::from_str(&manifest_text).expect("parse manifest");
        let fns = manifest["fns"].as_array().expect("fns array");
        assert_eq!(fns, &vec![serde_json::json!("do_ping")]);
        assert!(
            !manifest_text.contains("__tool__"),
            "manifest.json must not include synthesized tool fns:\n{manifest_text}"
        );
    }

    #[test]
    fn symbolic_backend_closes_const_generic_params() {
        use super::SymbolicBackend;
        use kayo_lang_core::lang::backend_api::Backend as _;
        let program = core(
            r"
            fn add_n<const N: Nat>(x: Int) -> Int { x + N }
            test t { add_n::<7>(3) == 10 }
            ",
        );
        let output = SymbolicBackend.emit(&program).expect("closes and emits KORE");
        let kore = output
            .files
            .iter()
            .find(|f| f.path == "definition.kore")
            .expect("definition.kore");
        assert!(
            !kore.contents.contains("unbound-const-param"),
            "emitted KORE must close ConstParam via core.executable()"
        );
    }
}
