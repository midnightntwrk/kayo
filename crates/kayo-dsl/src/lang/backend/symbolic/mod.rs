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
pub mod grammar;
pub mod kdsl;
pub mod lower;
pub mod machine;
pub mod prelude;

pub use lower::KoreProfile;

use crate::lang::backend::{Backend, BackendOutput, EmittedFile};
use crate::lang::core_ir::CoreProgram;
use crate::lang::span::LangError;
use kayo_kore::{parse_definition, validate_definition};
use lower::Lowerer;
use serde_json::json;
use std::fmt::Write as _;
use std::sync::OnceLock;

/// kore-lean evaluates closed terms call-by-value (deep recursion, indexed equations) only in
/// definitions with more than 256 equation heads; smaller ones get a 32-pass rewriter. The strict
/// profile prunes unreachable prelude equations and then pads to this many heads (with margin).
const GROUND_EVALUATOR_HEADS: usize = 288;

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

/// Emit, parse and validate the KORE definition for `profile`.
///
/// # Errors
///
/// Returns [`LangError::Backend`] when lowering fails or the emitted text is not valid KORE.
pub fn emit_validated_kore(core: &CoreProgram, profile: KoreProfile) -> Result<String, LangError> {
    let kore = emit_kore(core, profile).map_err(|detail| LangError::Backend {
        backend: "symbolic",
        detail,
    })?;
    let parsed = parse_definition(&kore).map_err(|err| LangError::Backend {
        backend: "symbolic",
        detail: format!("emitted KORE failed to parse: {err}"),
    })?;
    validate_definition(&parsed).map_err(|err| LangError::Backend {
        backend: "symbolic",
        detail: format!("emitted KORE failed validation: {err}"),
    })?;
    Ok(kore)
}

fn prelude() -> Result<&'static (kdsl::Unit, String), String> {
    static PRELUDE: OnceLock<Result<(kdsl::Unit, String), String>> = OnceLock::new();
    PRELUDE
        .get_or_init(|| {
            let u = prelude::prelude_unit()?;
            let body = u.render_module_body();
            Ok((u, body))
        })
        .as_ref()
        .map_err(Clone::clone)
}

/// Emit the KORE definition text for `profile` (unvalidated).
///
/// # Errors
///
/// Returns a description of the first internal lowering error.
pub fn emit_kore(core: &CoreProgram, profile: KoreProfile) -> Result<String, String> {
    let (pu, prelude_body) = prelude()?;
    let mut lw = Lowerer::new(core, pu, profile);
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
    lw.lower_tests();
    lw.lower_qmiss();
    let mu = lw.machine_unit();
    let shaken;
    let prelude_text = if profile == KoreProfile::StrictExpression {
        let mut roots = lw.u.mentioned();
        roots.extend(mu.mentioned());
        roots.insert("VUnit".to_owned());
        let keep = pu.reach(roots);
        let mut heads = pu.equation_heads(Some(&keep));
        heads.extend(lw.u.equation_heads(None));
        for i in 0..GROUND_EVALUATOR_HEADS.saturating_sub(heads.len()) {
            let name = format!("GroundPad'{i}");
            lw.sym(&name, &[]);
            lw.eq(&format!("{name}() => VUnit() @20"));
        }
        shaken = pu.render_reachable(&keep);
        &shaken
    } else {
        prelude_body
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
    let _ = write!(
        out,
        "endmodule [main{{}}(), kayoDigest{{}}(\"{}\")]\n\nmodule KAYO-MACHINE\n  import KAYO-SPEC []\n  sort SortMCfg{{}} []\n",
        escape_kore_str(&core.semantic_digest)
    );
    out.push_str(&mu.render_module_body());
    out.push_str(&mu.render_rewrites());
    out.push_str("endmodule []\n");
    Ok(out)
}

fn emit_hooks_json(core: &CoreProgram) -> Result<String, LangError> {
    let hooks_entries: Vec<serde_json::Value> = core
        .hooks
        .iter()
        .map(|h| {
            let sig_str = format!("{h:?}");
            let digest = blake3::hash(sig_str.as_bytes()).to_hex().to_string();
            let fns: Vec<serde_json::Value> = h
                .fns
                .iter()
                .map(|f| {
                    json!({
                        "name": f.name,
                        "params": f.params.iter().map(|p| format!("{}: {:?}", p.name, p.ty)).collect::<Vec<_>>(),
                        "ret": format!("{:?}", f.ret_ty),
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
    serde_json::to_string_pretty(&json!({
        "format": "kayo-symbolic-manifest/1",
        "semantic_digest": core.semantic_digest,
        "main_module": "KAYO-SPEC",
        "machines": core.machines.iter().map(|m| &m.name).collect::<Vec<_>>(),
        "fns": core.fns.iter().map(|f| &f.name).collect::<Vec<_>>(),
        "laws": core.laws.iter().map(|l| &l.name).collect::<Vec<_>>(),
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
