#![forbid(unsafe_code)]
//! `SymbolicLayer` (`A2`): compiles a sealed [`CoreProgram`] into a self-validated `definition.kore`
//! whose `KAYO-SPEC` module evaluates every test by equational simplification alone, plus a
//! `KAYO-MACHINE` module with one ordered `\rewrites` per machine, and content-addressed
//! `hooks.json` / `manifest.json`.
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
pub mod prelude;

pub use lower::KoreProfile;

use crate::lang::backend::{Backend, BackendOutput, EmittedFile};
use crate::lang::core_ir::CoreProgram;
use crate::lang::span::LangError;
use kayo_kore::{Attributes, Definition, Identifier, Module, Sentence, validate_definition};
use lower::Lowerer;
use serde_json::json;
use std::sync::OnceLock;

/// `SymbolicLayer` KORE backend (default profile).
pub struct SymbolicBackend;

impl Backend for SymbolicBackend {
    fn emit(&self, core: &CoreProgram) -> Result<BackendOutput, LangError> {
        let kore = emit_validated_kore(core, KoreProfile::Default)?;
        let hooks_json = emit_hooks_json(core)?;
        let manifest_json = emit_manifest_json(core)?;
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
///
/// # Panics
///
/// Panics if the scoped digest worker thread panics.
pub fn emit_validated_kore_definition_with_digest(
    core: &CoreProgram,
    profile: KoreProfile,
) -> Result<(Definition, kayo_kore::ContentDigest), LangError> {
    let def = emit_kore_definition(core, profile).map_err(|detail| LangError::Backend {
        backend: "symbolic",
        detail,
    })?;
    #[cfg(not(target_arch = "wasm32"))]
    let (val_res, digest) = std::thread::scope(|s| {
        let dig_handle = s.spawn(|| kayo_kore::digest_definition(&def));
        let val_res = validate_definition(&def);
        let digest = dig_handle.join().expect("kore digest worker panicked");
        (val_res, digest)
    });
    #[cfg(target_arch = "wasm32")]
    let (val_res, digest) = (validate_definition(&def), kayo_kore::digest_definition(&def));
    val_res.map_err(|err| LangError::Backend {
        backend: "symbolic",
        detail: format!("emitted KORE failed validation: {err}"),
    })?;
    Ok((def, digest))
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

pub(crate) fn validated_text(
    core: &CoreProgram,
    profile: KoreProfile,
    batch: bool,
) -> Result<String, LangError> {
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
            })
        })
        .as_ref()
        .map_err(Clone::clone)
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

/// Emit the KORE definition text for `profile` (unvalidated).
///
/// # Errors
///
/// Returns a description of the first internal lowering error.
pub fn emit_kore(core: &CoreProgram, profile: KoreProfile) -> Result<String, String> {
    for g in &core.grammars {
        if g.scanner_machine().is_some() || g.is_data_dependent() {
            return Err(format!(
                "grammar `{}` requires Tier B/C runtime support unsupported by SymbolicBackend",
                g.name
            ));
        }
    }
    let pre = prelude()?;
    let mut lw = Lowerer::new(core, &pre.unit, profile);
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
    lw.lower_tests(false);
    lw.lower_qmiss();
    let mu = lw.machine_unit();
    let shaken;
    let prelude_text = if profile == KoreProfile::StrictExpression {
        let mut roots = lw.u.mentioned();
        roots.extend(mu.mentioned());
        shaken = pre.unit.render_reachable(&pre.unit.reach(roots));
        &shaken
    } else {
        pre.text()
    };
    if let Some(e) = lw.error() {
        return Err(format!("symbolic lowering failed: {e}"));
    }
    let program_body = lw.u.render_module_body();
    let mut out = String::with_capacity(prelude_text.len() + program_body.len() + 4096);
    out.push_str("[]\n\nmodule KAYO-SPEC\n");
    out.push_str(prelude::SORTS);
    out.push_str(prelude_text);
    out.push_str(&program_body);
    out.push_str(
        "endmodule [main{}()]\n\nmodule KAYO-MACHINE\n  import KAYO-SPEC []\n  sort SortMCfg{} []\n",
    );
    out.push_str(&mu.render_module_body());
    out.push_str(&mu.render_rewrites());
    out.push_str("endmodule []\n");
    Ok(out)
}

#[expect(
    clippy::too_many_lines,
    reason = "single lowering pass building both typed KORE Definition and optional text"
)]
fn emit_kore_both(
    core: &CoreProgram,
    profile: KoreProfile,
    render_text: bool,
    batch: bool,
) -> Result<(Definition, String), String> {
    for g in &core.grammars {
        if g.scanner_machine().is_some() || g.is_data_dependent() {
            return Err(format!(
                "grammar `{}` requires Tier B/C runtime support unsupported by SymbolicBackend",
                g.name
            ));
        }
    }
    let pre = prelude()?;
    let lower_program = || -> Result<(Lowerer<'_>, kdsl::Unit), String> {
        let mut lw = Lowerer::new(core, &pre.unit, profile);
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
    };

    #[cfg(not(target_arch = "wasm32"))]
    let (lw, mu, pre_sentences_opt) = if profile == KoreProfile::StrictExpression {
        let (lw, mu) = lower_program()?;
        (lw, mu, None)
    } else {
        std::thread::scope(|s| {
            let pre_handle = s.spawn(|| pre.sentences());
            let lower_res = lower_program();
            let pre_res = pre_handle.join().expect("prelude sentences worker panicked");
            match (lower_res, pre_res) {
                (Ok((lw, mu)), Ok(ps)) => Ok((lw, mu, Some(ps))),
                (Err(e), _) | (_, Err(e)) => Err(e),
            }
        })?
    };
    #[cfg(target_arch = "wasm32")]
    let (lw, mu, pre_sentences_opt) = {
        let (lw, mu) = lower_program()?;
        let ps = if profile != KoreProfile::StrictExpression {
            Some(pre.sentences()?)
        } else {
            None
        };
        (lw, mu, ps)
    };

    let keep = if profile == KoreProfile::StrictExpression {
        let mut roots = lw.u.mentioned();
        roots.extend(mu.mentioned());
        Some(pre.unit.reach(roots))
    } else {
        None
    };

    let mut spec_sentences = prelude_sort_sentences();
    if let Some(ref k) = keep {
        spec_sentences.extend(pre.unit.to_kore_sentences(Some(k))?);
    } else if let Some(ps) = pre_sentences_opt {
        spec_sentences.extend(ps.iter().cloned());
    } else {
        spec_sentences.extend(pre.sentences()?.iter().cloned());
    }
    spec_sentences.extend(lw.u.to_kore_sentences(None)?);

    let mut machine_sentences = vec![
        Sentence::Import {
            module: Identifier::new("KAYO-SPEC"),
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

    let def = Definition {
        attributes: Attributes::new(),
        modules: vec![
            Module {
                name: Identifier::new("KAYO-SPEC"),
                sentences: spec_sentences,
                attributes: Attributes(vec![kdsl::attr_flag("main")]),
            },
            Module {
                name: Identifier::new("KAYO-MACHINE"),
                sentences: machine_sentences,
                attributes: Attributes::new(),
            },
        ],
    };

    let text = if render_text {
        let shaken;
        let prelude_text: &str = if let Some(ref k) = keep {
            shaken = pre.unit.render_reachable(k);
            shaken.as_str()
        } else {
            pre.text()
        };
        let program_body = lw.u.render_module_body();
        let mut out = String::with_capacity(prelude_text.len() + program_body.len() + 4096);
        out.push_str("[]\n\nmodule KAYO-SPEC\n");
        out.push_str(prelude::SORTS);
        out.push_str(prelude_text);
        out.push_str(&program_body);
        out.push_str(
            "endmodule [main{}()]\n\nmodule KAYO-MACHINE\n  import KAYO-SPEC []\n  sort SortMCfg{} []\n",
        );
        out.push_str(&mu.render_module_body());
        out.push_str(&mu.render_rewrites());
        out.push_str("endmodule []\n");
        out
    } else {
        String::new()
    };

    Ok((def, text))
}

fn format_type_expr(ty: &crate::lang::core_ir::TypeExpr) -> String {
    use crate::lang::core_ir::TypeExpr;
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
                .get(&(crate::lang::core_ir::DeclNamespace::Effect, h.name.clone()))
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
        "fns": core.fns.iter().map(|f| &f.name).collect::<Vec<_>>(),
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
