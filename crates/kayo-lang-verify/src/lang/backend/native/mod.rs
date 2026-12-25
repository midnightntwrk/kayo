#![forbid(unsafe_code)]
//! `NativeLayer` (`A3`): compiles a sealed [`CoreProgram`] into a zero-interpreter,
//! `#![no_std]` (`extern crate alloc`), WASM-ready Rust crate with real checked arithmetic,
//! compiled pattern matching, Pratt grammars, atomic machines, session-typed coroutine handles,
//! and a canonical `__kayo_test_main()` entrypoint.

pub(crate) mod coverage;
pub mod expr;
pub mod grammar;
pub mod machine;
mod places;
pub(crate) mod schemata;
pub mod types;

use crate::lang::backend::native::expr::{EmitCtx, TAIL_LABEL, TailSelf, TryMode};
use crate::lang::backend::native::grammar::emit_grammar_native;
use crate::lang::backend::native::machine::emit_machine_native;
use crate::lang::backend::native::types::{
    TypeCtx, bare_ident, bare_ident_collisions, format_type_params, format_type_params_bounded,
    local_ident, mangle_user_type, prefixed_ident, rust_type,
};
use crate::lang::backend::{Backend, BackendOutput, EmittedFile};
use crate::lang::core_eval::NormativeLimits;
use crate::lang::core_ir::CoreProgram;
use crate::lang::core_ir::{
    EnumDecl, FnDecl, HookDecl, LawBody, LawDecl, QueryDecl, StructDecl, TypeExpr, VariantDecl,
    VariantKind,
};
use crate::lang::span::LangError;
use std::fmt::Write as _;

/// `NativeLayer` zero-interpreter Rust/WASM backend.
pub struct NativeBackend;

/// Path of the `kayo-native-rt` crate that emitted crates compile against.
///
/// The crate has a `build.rs`, so it is resolved with [`kayo_process::ResourceUse::ExecuteOrCompile`]:
/// ancestors of the working directory are never searched.
fn resolve_native_rt_path() -> String {
    kayo_process::find_repo_resource_for(
        Some("KAYO_NATIVE_RT_DIR"),
        "crates/kayo-native-rt",
        kayo_process::ResourceUse::ExecuteOrCompile,
    )
    .map_or_else(
        || "kayo-native-rt".to_owned(),
        |p| p.to_string_lossy().into_owned(),
    )
}

/// The [`CoreProgram::executable`] of `core` whose tests are exactly `tests`, in order, or `None`
/// when `core` is closed and runs as it is.
///
/// `tests` need not be tests of `core`, and may reach instances that `core` does not reach.
///
/// # Errors
/// Returns the errors of [`CoreProgram::executable`] and of resealing `tests` into `core`.
pub fn native_batch(
    core: &CoreProgram,
    tests: &[&crate::lang::core_ir::TestDecl],
) -> Result<Option<CoreProgram>, LangError> {
    if std::ptr::eq(core.executable()?, core) {
        return Ok(None);
    }
    let batch = core.with_tests(tests.iter().copied().cloned().collect())?;
    batch.executable().map(|closed| Some(closed.clone()))
}

impl Backend for NativeBackend {
    fn emit(&self, core: &CoreProgram) -> Result<BackendOutput, LangError> {
        let source = core;
        let core = source.executable()?;
        crate::lang::backend::check_tier_a_explicit_grammars(core, "native", "NativeBackend")?;
        check_native_idents(core).map_err(|detail| LangError::Backend {
            backend: "native",
            detail,
        })?;
        crate::lang::backend::check_backend_call_targets(core, "native", true)?;
        // The no_std library relies on its final host for allocation and
        // panic handling. Only the standalone component wrapper is a cdylib.
        let rt_path = resolve_native_rt_path();
        let cargo_toml = format!(
            "[package]\nname = \"kayo-spec-native\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[lib]\ncrate-type = [\"rlib\"]\n\n[workspace]\n\n[dependencies]\nkayo-native-rt = {{ path = {rt_path:?} }}\n",
        );
        let lib_rs = emit_lib_rs(core, &source.semantic_digest);
        let manifest = emit_native_manifest_json(source)?;
        Ok(BackendOutput {
            files: vec![
                EmittedFile {
                    path: "Cargo.toml".to_owned(),
                    contents: cargo_toml,
                },
                EmittedFile {
                    path: "src/lib.rs".to_owned(),
                    contents: lib_rs,
                },
                EmittedFile {
                    path: "manifest.json".to_owned(),
                    contents: manifest,
                },
            ],
        })
    }
}

fn emit_native_manifest_json(core: &CoreProgram) -> Result<String, LangError> {
    let table = core.digest_table();
    let def_digests: serde_json::Map<String, serde_json::Value> = table
        .defs
        .iter()
        .map(|((ns, name), d)| {
            (
                format!("{ns:?}::{name}"),
                serde_json::json!({
                    "interface": d.interface.to_string(),
                    "semantic": d.semantic.to_string(),
                    "transitive": d.transitive.to_string(),
                }),
            )
        })
        .collect();
    serde_json::to_string_pretty(&serde_json::json!({
        "format": "kayo-native-manifest/1",
        "semantic_digest": core.semantic_digest,
        "def_digests": def_digests,
    }))
    .map_err(|e| LangError::Backend {
        backend: "native",
        detail: e.to_string(),
    })
}

/// Emits a complete, zero-`unsafe` WebAssembly Component Rust crate (`Cargo.toml`, `wit/spec.wit`,
/// `src/spec.rs`, `src/lib.rs`) exporting `kayo:<pkg>/runner@0.1.0` (`semantic-digest`, `run-test`)
/// and importing every `extern hook` WIT interface declared by `core`.
///
/// Build for `wasm32-unknown-unknown --release` and wrap with `kayo_hooks::componentize_core_module`.
///
/// # Errors
/// Returns the errors of [`CoreProgram::executable`].
pub fn emit_component_crate(
    core: &CoreProgram,
    package_name: Option<&str>,
) -> Result<BackendOutput, LangError> {
    let digest = &core.semantic_digest;
    let core = core.executable()?;
    let pkg_slug = package_name
        .map(kayo_hooks::to_wit_kebab)
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "spec".to_owned());
    let pkg_snake = pkg_slug.replace('-', "_");

    let wit = crate::lang::backend::tooling::emit_spec_component_wit(core, Some(&pkg_slug));
    let raw_spec = emit_lib_rs(core, digest);
    let spec_rs = raw_spec
        .strip_prefix("#![no_std]\n")
        .unwrap_or(&raw_spec)
        .to_owned();

    let rt_path = resolve_native_rt_path();
    let cargo_toml = format!(
        "[package]\nname = \"kayo-component-{pkg_slug}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[lib]\ncrate-type = [\"cdylib\"]\n\n[dependencies]\nkayo-native-rt = {{ path = {rt_path:?} }}\nwit-bindgen = \"0.57.1\"\n\n[profile.release]\nopt-level = \"z\"\nlto = true\npanic = \"abort\"\n",
    );

    let mut lib_rs = String::new();
    lib_rs
        .push_str("// Generated by `kayo-lang` NativeLayer (composable WebAssembly Component).\n");
    lib_rs.push_str("#![allow(dead_code, unused_imports, unused_variables, clippy::all)]\n\n");
    lib_rs.push_str("mod spec;\n\n");
    lib_rs.push_str(
        "wit_bindgen::generate!({\n    path: \"wit\",\n    world: \"kayo-spec-component\",\n});\n\n",
    );

    let has_test = !core.tests.is_empty();
    let has_plain_hooks = core.hooks.iter().any(|h| h.generic_params.is_empty());
    let run_body = if has_test {
        if !has_plain_hooks {
            "spec::__kayo_test_main()".to_owned()
        } else {
            "spec::__kayo_test_main_with_ext(Some(dispatch_wit_hook))".to_owned()
        }
    } else {
        "String::from(\"finished:unit\")".to_owned()
    };

    lib_rs.push_str("struct KayoSpecComponent;\n\n");
    let _ = writeln!(
        lib_rs,
        "impl exports::kayo::{pkg_snake}::runner::Guest for KayoSpecComponent {{"
    );
    lib_rs.push_str(
        "    fn semantic_digest() -> String {\n        String::from(spec::SEMANTIC_DIGEST)\n    }\n",
    );
    let _ = writeln!(
        lib_rs,
        "    fn run_test() -> String {{\n        {run_body}\n    }}"
    );
    lib_rs.push_str("}\n\nexport!(KayoSpecComponent);\n");

    if has_plain_hooks {
        emit_wit_hook_bridge(&mut lib_rs, core, &pkg_snake);
    }

    Ok(BackendOutput {
        files: vec![
            EmittedFile {
                path: "Cargo.toml".to_owned(),
                contents: cargo_toml,
            },
            EmittedFile {
                path: "wit/spec.wit".to_owned(),
                contents: wit,
            },
            EmittedFile {
                path: "src/spec.rs".to_owned(),
                contents: spec_rs,
            },
            EmittedFile {
                path: "src/lib.rs".to_owned(),
                contents: lib_rs,
            },
        ],
    })
}

fn emit_wit_hook_bridge(out: &mut String, core: &CoreProgram, pkg_snake: &str) {
    out.push_str(
        "\nfn dispatch_wit_hook(hook: &str, op: &str, args: &[String]) -> Option<String> {\n",
    );
    out.push_str("    use spec::KayoHookWire;\n");
    out.push_str("    match (hook, op) {\n");
    for h in core.hooks.iter().filter(|h| h.generic_params.is_empty()) {
        let iface_snake = kayo_hooks::to_wit_kebab(&h.name).replace('-', "_");
        for f in &h.fns {
            if !is_wire_supported(&f.ret_ty, core)
                || !f.params.iter().all(|p| is_wire_supported(&p.ty, core))
            {
                continue;
            }
            emit_wit_hook_bridge_arm(out, core, pkg_snake, &iface_snake, &h.name, f);
        }
    }
    out.push_str("        _ => None,\n    }\n}\n");
}

fn emit_wit_hook_bridge_arm(
    out: &mut String,
    core: &CoreProgram,
    pkg_snake: &str,
    iface_snake: &str,
    hook_name: &str,
    f: &crate::lang::core_ir::HookFnSig,
) {
    let fn_snake = kayo_hooks::to_wit_kebab(&f.name).replace('-', "_");
    let _ = writeln!(out, "        (\"{hook_name}\", \"{}\") => {{", f.name);
    let mut call_args = Vec::with_capacity(f.params.len());
    for (i, p) in f.params.iter().enumerate() {
        let raw = format!("args.get({i})?");
        match &p.ty {
            TypeExpr::Bool => {
                let _ = writeln!(out, "            let a{i}: bool = bool::from_wire({raw})?;");
                call_args.push(format!("a{i}"));
            }
            TypeExpr::U8 => {
                let _ = writeln!(out, "            let a{i}: u8 = u8::from_wire({raw})?;");
                call_args.push(format!("a{i}"));
            }
            TypeExpr::U16 => {
                let _ = writeln!(out, "            let a{i}: u16 = u16::from_wire({raw})?;");
                call_args.push(format!("a{i}"));
            }
            TypeExpr::U32 => {
                let _ = writeln!(out, "            let a{i}: u32 = u32::from_wire({raw})?;");
                call_args.push(format!("a{i}"));
            }
            TypeExpr::U64 => {
                let _ = writeln!(out, "            let a{i}: u64 = u64::from_wire({raw})?;");
                call_args.push(format!("a{i}"));
            }
            TypeExpr::I64 => {
                let _ = writeln!(out, "            let a{i}: i64 = i64::from_wire({raw})?;");
                call_args.push(format!("a{i}"));
            }
            TypeExpr::U256 => {
                let _ = writeln!(
                    out,
                    "            let u{i} = spec::KayoU256::from_wire({raw})?;"
                );
                let _ = writeln!(
                    out,
                    "            let a{i} = (u{i}.0[0], u{i}.0[1], u{i}.0[2], u{i}.0[3]);"
                );
                call_args.push(format!("a{i}"));
            }
            TypeExpr::Int | TypeExpr::Str => {
                let _ = writeln!(out, "            let a{i}: &str = {raw}.as_str();");
                call_args.push(format!("a{i}"));
            }
            TypeExpr::Bytes => {
                let _ = writeln!(
                    out,
                    "            let b{i} = spec::KayoBytes::from_wire({raw})?;"
                );
                call_args.push(format!("&b{i}.0"));
            }
            TypeExpr::Named(ename, _) => {
                let wit_enum_path = format!("kayo::{pkg_snake}::{iface_snake}::{ename}");
                let _ = writeln!(out, "            let a{i} = match {raw}.as_str() {{");
                if let Some(ed) = core.enums.iter().find(|e| e.name == *ename) {
                    for v in &ed.variants {
                        let _ = writeln!(
                            out,
                            "                \"{}\" => {wit_enum_path}::{},",
                            v.name, v.name
                        );
                    }
                }
                out.push_str("                _ => return None,\n            };\n");
                call_args.push(format!("a{i}"));
            }
            _ => {
                call_args.push("()".to_owned());
            }
        }
    }
    let _ = writeln!(
        out,
        "            let res = kayo::{pkg_snake}::{iface_snake}::{fn_snake}({});",
        call_args.join(", ")
    );
    let ret_conv = match &f.ret_ty {
        TypeExpr::Unit => "String::new()".to_owned(),
        TypeExpr::U256 => "spec::KayoU256([res.0, res.1, res.2, res.3]).to_wire()".to_owned(),
        TypeExpr::Bytes => "spec::KayoBytes(res).to_wire()".to_owned(),
        TypeExpr::Int | TypeExpr::Str => "res".to_owned(),
        _ => "res.to_wire()".to_owned(),
    };
    let _ = writeln!(out, "            Some({ret_conv})\n        }}");
}

/// Type context of `core` with the parameter-passing mode of every internal function.
pub(crate) fn native_types(core: &CoreProgram) -> TypeCtx {
    let mut types = TypeCtx::from_core(core);
    places::infer_borrowed_params(core, &mut types);
    types
}

/// Argument expressions `args` as `__kayo_fn_<name>` takes them, from owned values.
pub(crate) fn pass_owned_args(types: &TypeCtx, name: &str, args: &mut [String]) {
    for (i, arg) in args.iter_mut().enumerate() {
        if types.param_by_ref(name, i) {
            arg.insert(0, '&');
        }
    }
}

fn emit_lib_rs_world1(
    out: &mut String,
    core: &CoreProgram,
    digest: &str,
    ctx: &TypeCtx,
    visibility: &str,
) {
    emit_prelude(out, digest, !core.consts.is_empty());

    if ctx.alternatives.is_some() {
        out.push_str("extern crate std;
std::thread_local! { pub static MUTANT_ID: core::cell::Cell<usize> = const { core::cell::Cell::new(0) }; }
");
    }
    if let Some(slots) = &ctx.coverage {
        slots.emit(out);
    }
    for c in &core.consts {
        let mut ectx = EmitCtx::new(ctx, TryMode::None);
        let val = ectx.emit_expr(&c.value, Some(&c.ty));
        let ty = rust_type(&c.ty, ctx);
        if ctx.lazy.contains(&c.name) {
            let _ = writeln!(
                out,
                "pub fn __kayo_const_{0}() -> Result<{ty}, &'static str> {{ __kayo_lazy_{0}(&__KayoHooks::default()) }}
fn __kayo_lazy_{0}(__kayo_hooks: &__KayoHooks) -> Result<{ty}, &'static str> {{
    __kayo_hooks.__constants.slot_{0}.resolve(\"const-cycle:{0}\", || Ok({val}))
}}",
                c.name
            );
            continue;
        }
        let _ = writeln!(
            out,
            "pub const __kayo_const_{}: {ty} = {val};",
            c.name
        );
    }
    if !core.consts.is_empty() {
        out.push('\n');
    }

    for s in &core.structs {
        emit_struct(out, s, ctx);
    }
    for e in &core.enums {
        emit_enum(out, e, ctx);
    }
    for h in core.hooks.iter().filter(|h| h.generic_params.is_empty()) {
        emit_hook(out, h, core, ctx);
    }
    emit_global_hooks_struct(out, &core.hooks, ctx);
    out.push_str(
        "#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Default)]\npub struct Span { pub start: u64, pub end: u64, pub line: u64, pub col: u64 }\nimpl KayoCanon for Span {\n    fn kayo_cmp(&self, rhs: &Self) -> core::cmp::Ordering {\n        self.start.kayo_cmp(&rhs.start).then_with(|| self.end.kayo_cmp(&rhs.end)).then_with(|| self.line.kayo_cmp(&rhs.line)).then_with(|| self.col.kayo_cmp(&rhs.col))\n    }\n    fn kayo_canon(&self) -> String {\n        format!(\"struct(Span{{col: {}, end: {}, line: {}, start: {}}})\", self.col.kayo_canon(), self.end.kayo_canon(), self.line.kayo_canon(), self.start.kayo_canon())\n    }\n}\nimpl KayoJson for Span {\n    fn kayo_json(&self, out: &mut alloc::string::String) {\n        out.push_str(\"{\\\"start\\\":\");\n        self.start.kayo_json(out);\n        out.push_str(\",\\\"end\\\":\");\n        self.end.kayo_json(out);\n        out.push_str(\",\\\"line\\\":\");\n        self.line.kayo_json(out);\n        out.push_str(\",\\\"col\\\":\");\n        self.col.kayo_json(out);\n        out.push('}');\n    }\n}\n",
    );
    out.push_str(
        "#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]\npub struct Cst<T> { pub ast: T, pub span: Span, pub text: String }\nimpl<T: KayoCanon> KayoCanon for Cst<T> {\n    fn kayo_cmp(&self, rhs: &Self) -> core::cmp::Ordering {\n        self.ast.kayo_cmp(&rhs.ast).then_with(|| self.span.kayo_cmp(&rhs.span)).then_with(|| self.text.kayo_cmp(&rhs.text))\n    }\n    fn kayo_canon(&self) -> String {\n        format!(\"struct(Cst{{ast: {}, span: {}, text: {}}})\", self.ast.kayo_canon(), self.span.kayo_canon(), self.text.kayo_canon())\n    }\n}\nimpl<T: KayoJson> KayoJson for Cst<T> {\n    fn kayo_json(&self, out: &mut alloc::string::String) {\n        out.push_str(\"{\\\"ast\\\":\");\n        self.ast.kayo_json(out);\n        out.push_str(\",\\\"span\\\":\");\n        self.span.kayo_json(out);\n        out.push_str(\",\\\"text\\\":\");\n        self.text.kayo_json(out);\n        out.push('}');\n    }\n}\n#[allow(dead_code)]\nfn __kayo_arena_node_span(a: &SyntaxArena, id: u64) -> Span {\n    let (start, end, line, col) = a.node_span(id);\n    Span { start, end, line, col }\n}\nimpl KayoCanon for SyntaxArenaNode {\n    fn kayo_cmp(&self, rhs: &Self) -> core::cmp::Ordering {\n        u64::from(self.child_len).kayo_cmp(&u64::from(rhs.child_len))\n            .then_with(|| u64::from(self.child_start).kayo_cmp(&u64::from(rhs.child_start)))\n            .then_with(|| self.col.kayo_cmp(&rhs.col))\n            .then_with(|| self.end.kayo_cmp(&rhs.end))\n            .then_with(|| self.is_leaf.kayo_cmp(&rhs.is_leaf))\n            .then_with(|| self.kind.kayo_cmp(&rhs.kind))\n            .then_with(|| self.line.kayo_cmp(&rhs.line))\n            .then_with(|| self.start.kayo_cmp(&rhs.start))\n    }\n    fn kayo_canon(&self) -> String {\n        format!(\"struct(SyntaxArenaNode{{child_len: {}, child_start: {}, col: {}, end: {}, is_leaf: {}, kind: {}, line: {}, start: {}}})\", u64::from(self.child_len).kayo_canon(), u64::from(self.child_start).kayo_canon(), self.col.kayo_canon(), self.end.kayo_canon(), self.is_leaf.kayo_canon(), self.kind.kayo_canon(), self.line.kayo_canon(), self.start.kayo_canon())\n    }\n}\nimpl KayoJson for SyntaxArenaNode {\n    fn kayo_json(&self, out: &mut alloc::string::String) {\n        out.push_str(\"{\\\"child_len\\\":\"); u64::from(self.child_len).kayo_json(out);\n        out.push_str(\",\\\"child_start\\\":\"); u64::from(self.child_start).kayo_json(out);\n        out.push_str(\",\\\"col\\\":\"); self.col.kayo_json(out);\n        out.push_str(\",\\\"end\\\":\"); self.end.kayo_json(out);\n        out.push_str(\",\\\"is_leaf\\\":\"); self.is_leaf.kayo_json(out);\n        out.push_str(\",\\\"kind\\\":\"); self.kind.kayo_json(out);\n        out.push_str(\",\\\"line\\\":\"); self.line.kayo_json(out);\n        out.push_str(\",\\\"start\\\":\"); self.start.kayo_json(out);\n        out.push('}');\n    }\n}\nimpl KayoCanon for SyntaxArena {\n    fn kayo_cmp(&self, rhs: &Self) -> core::cmp::Ordering {\n        self.children_pool().cmp(rhs.children_pool())\n            .then_with(|| {\n                for (a, b) in self.nodes().iter().zip(rhs.nodes().iter()) {\n                    let o = a.kayo_cmp(b);\n                    if o != core::cmp::Ordering::Equal { return o; }\n                }\n                self.nodes().len().cmp(&rhs.nodes().len())\n            })\n            .then_with(|| self.root().kayo_cmp(&rhs.root()))\n            .then_with(|| self.source().cmp(rhs.source()))\n    }\n    fn kayo_canon(&self) -> String {\n        let ch: Vec<String> = self.children_pool().iter().map(|c| c.kayo_canon()).collect();\n        let ns: Vec<String> = self.nodes().iter().map(|n| n.kayo_canon()).collect();\n        format!(\"struct(SyntaxArena{{children: list([{}]), nodes: list([{}]), root: {}, src: {}}})\", ch.join(\", \"), ns.join(\", \"), self.root().kayo_canon(), String::from(self.source()).kayo_canon())\n    }\n}\nimpl KayoJson for SyntaxArena {\n    fn kayo_json(&self, out: &mut alloc::string::String) {\n        out.push_str(\"{\\\"children\\\":[\");\n        for (i, c) in self.children_pool().iter().enumerate() { if i != 0 { out.push(','); } c.kayo_json(out); }\n        out.push_str(\"],\\\"nodes\\\":[\");\n        for (i, n) in self.nodes().iter().enumerate() { if i != 0 { out.push(','); } n.kayo_json(out); }\n        out.push_str(\"],\\\"root\\\":\");\n        self.root().kayo_json(out);\n        out.push_str(\",\\\"src\\\":\");\n        __kayo_json_escape_str(self.source(), out);\n        out.push('}');\n    }\n}\n",
    );
    if !core.grammars.is_empty() {
        out.push_str(
            "#[allow(dead_code)]\nfn __kayo_line_col_at(src: &str, byte_offset: usize) -> (u64, u64) {\n    let clamped = byte_offset.min(src.len());\n    let mut line: u64 = 1;\n    let mut col: u64 = 1;\n    for (idx, ch) in src.char_indices() {\n        if idx >= clamped { break; }\n        if ch == '\\n' { line += 1; col = 1; } else { col += 1; }\n    }\n    (line, col)\n}\n\n",
        );
    }
    for g in &core.grammars {
        if let Some(variants) = ctx
            .alternatives
            .as_ref()
            .and_then(|a| a.grammars.get(&g.name))
        {
            schemata::emit_grammar(out, g, variants, ctx);
        } else {
            emit_grammar_native(out, g, ctx);
        }
    }
    for f in &core.fns {
        emit_fn(out, f, ctx, visibility);
    }
    for m in &core.machines {
        emit_machine_native(out, m, ctx);
    }
}

/// Emits the instrumented library of `core`, the closed form of `source`, whose slots name the
/// declarations of `source`.
pub(crate) fn emit_coverage_lib(
    source: &CoreProgram,
    core: &CoreProgram,
) -> (String, coverage::Slots) {
    let mut ctx = native_types(core);
    ctx.coverage = Some(coverage::Slots::new(source, core));
    let mut out = String::new();
    emit_lib_rs_world1(&mut out, core, &core.semantic_digest, &ctx, "pub ");
    export_constants(&mut out, core);
    (out, ctx.coverage.expect("instrumented context"))
}

pub(crate) fn emit_runner_lib(core: &CoreProgram) -> String {
    let ctx = native_types(core);
    let mut out = String::new();
    emit_lib_rs_world1(&mut out, core, &core.semantic_digest, &ctx, "pub ");
    export_constants(&mut out, core);
    out
}

pub(crate) fn emit_json_runner_lib(core: &CoreProgram) -> String {
    let ctx = native_types(core);
    let mut out = String::new();
    emit_lib_rs_world1(&mut out, core, &core.semantic_digest, &ctx, "pub ");
    for q in &core.queries {
        emit_query(&mut out, q, &ctx, "pub ");
    }
    for l in &core.laws {
        emit_law(&mut out, l, &ctx);
    }
    export_constants(&mut out, core);
    out
}

fn emit_with_observers(out: &mut String, core: &CoreProgram, digest: &str, ctx: &TypeCtx) {
    emit_lib_rs_world1(out, core, digest, ctx, "");
    for q in &core.queries {
        emit_query(out, q, ctx, "");
    }
    for l in &core.laws {
        emit_law(out, l, ctx);
    }
}

fn emit_lib_rs(core: &CoreProgram, digest: &str) -> String {
    let ctx = native_types(core);
    let mut out = String::with_capacity(8192);
    emit_with_observers(&mut out, core, digest, &ctx);
    emit_test_main(&mut out, core, &ctx);
    export_constants(&mut out, core);
    out
}

/// Emit a single `#![no_std]` Rust library containing World-1 ONCE plus batch test dispatch
/// (`__kayo_batch_len()` / `__kayo_batch_run(idx, ext_cb)`) for all `tests`, avoiding $N\times$
/// recompilation of large specifications in `run_kayo_flow`.
#[must_use]
pub fn emit_batch_native_lib(
    core: &CoreProgram,
    tests: &[&crate::lang::core_ir::TestDecl],
) -> String {
    let cases: Vec<_> = tests.iter().map(|&t| (t, NormativeLimits::DEFAULT)).collect();
    emit_batch_native_lib_with_limits(core, &cases)
}

/// Like [`emit_batch_native_lib`], evaluating each test under its own normative limits.
#[must_use]
pub fn emit_batch_native_lib_with_limits(
    core: &CoreProgram,
    tests: &[(&crate::lang::core_ir::TestDecl, NormativeLimits)],
) -> String {
    let ctx = native_types(core);
    let mut out = String::with_capacity(16_384);
    emit_with_observers(&mut out, core, &core.semantic_digest, &ctx);
    for (idx, &(test, limits)) in tests.iter().enumerate() {
        emit_single_test_body(&mut out, &format!("__kayo_vec_{idx}"), test, core, &ctx, limits);
    }
    let _ = writeln!(
        out,
        "pub fn __kayo_batch_len() -> usize {{ {} }}\n",
        tests.len()
    );
    out.push_str(
        "pub fn __kayo_batch_run(idx: usize, __ext_cb: Option<KayoExtHookFn>) -> String {\n",
    );
    out.push_str("    match idx {\n");
    for idx in 0..tests.len() {
        let _ = writeln!(out, "        {idx} => __kayo_vec_{idx}(__ext_cb),");
    }
    out.push_str(
        "        _ => String::from(\"refused:batch-index-oob\"),\n    }\n}\n",
    );
    export_constants(&mut out, core);
    out
}

fn export_constants(out: &mut String, core: &CoreProgram) {
    if core.consts.is_empty() {
        return;
    }
    out.push_str("}\npub use __kayo_program::*;\n");
    for c in &core.consts {
        let _ = writeln!(
            out,
            "pub use __kayo_program::__kayo_const_{} as {};",
            c.name,
            bare_ident(&c.name)
        );
    }
}

/// Inner attributes of every `NativeLayer` crate root.
macro_rules! native_crate_attrs {
    () => {
        "#![no_std]\n#![forbid(unsafe_code)]\n#![allow(dead_code, unused_variables, unused_imports, unused_mut, unused_parens, unreachable_code, non_snake_case, non_camel_case_types, irrefutable_let_patterns, non_upper_case_globals, unused_comparisons, clippy::all)]\n"
    };
}

/// Crate-level header written first into every `NativeLayer` library by the emitter.
///
/// `#![forbid(unsafe_code)]` makes rustc reject any `unsafe` block, function, or impl in the
/// generated crate; a crate-level `forbid` cannot be relaxed by later `allow` attributes. The
/// textually scoped `todo!`/`unimplemented!` macros shadow the `core` prelude macros for the
/// whole file, so any stub that reaches the generated code is a compile error. String literals
/// are never inspected, so their contents cannot trip either check.
pub const NATIVE_LIB_HEADER: &str = concat!(native_crate_attrs!(), "#[allow(unused_macros)]\nmacro_rules! todo { ($($t:tt)*) => { compile_error!(\"kayo-native: todo! is forbidden in emitted code\") }; }\n#[allow(unused_macros)]\nmacro_rules! unimplemented { ($($t:tt)*) => { compile_error!(\"kayo-native: unimplemented! is forbidden in emitted code\") }; }\n");

/// Bundles emitted libraries into one crate with the module `__kayo_case_<i>` for `libs[i]`.
///
/// The inner attributes of [`NATIVE_LIB_HEADER`] move to the crate root, so `#![no_std]` and
/// `#![forbid(unsafe_code)]` still hold for every module, and the stub-rejecting macros stay in
/// each module. `None` when a library does not start with that header.
pub(crate) fn emit_shard_lib(libs: &[&str]) -> Option<String> {
    let mut out = String::with_capacity(libs.iter().map(|lib| lib.len() + 64).sum());
    out.push_str(native_crate_attrs!());
    out.push_str("extern crate alloc;\n");
    for (idx, lib) in libs.iter().enumerate() {
        if !NativeEmitReport::of_emitted(lib).forbid_unsafe {
            return None;
        }
        let module = lib.strip_prefix(native_crate_attrs!())?;
        let _ = writeln!(out, "pub mod __kayo_case_{idx} {{\n{module}\n}}");
    }
    Some(out)
}

/// Contract facts the `NativeLayer` emitter records about a generated library.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[expect(clippy::struct_excessive_bools, reason = "independent boolean emitter contract flags")]
pub struct NativeEmitReport {
    /// The library is `#![no_std]`.
    pub no_std: bool,
    /// rustc rejects `unsafe` code in the library (`#![forbid(unsafe_code)]`).
    pub forbid_unsafe: bool,
    /// A `todo!` stub may reach the compiled library.
    pub uses_todo: bool,
    /// An `unimplemented!` stub may reach the compiled library.
    pub uses_unimplemented: bool,
}

impl NativeEmitReport {
    /// Report for emitted library source `src`. Every library produced by the emitter starts
    /// with [`NATIVE_LIB_HEADER`]; any other source is reported as violating every flag.
    #[must_use]
    pub fn of_emitted(src: &str) -> Self {
        let emitted = src.starts_with(NATIVE_LIB_HEADER);
        Self {
            no_std: emitted,
            forbid_unsafe: emitted,
            uses_todo: !emitted,
            uses_unimplemented: !emitted,
        }
    }
}

/// Refuses programs whose identifiers collide after keyword mangling (for example a user
/// `self_` next to a `self` that is emitted as `self_`).
///
/// # Errors
/// Returns `native-ident-collision: ...` naming the first colliding pair.
pub fn check_native_idents(core: &CoreProgram) -> Result<(), String> {
    let mut names: Vec<&str> = Vec::new();
    names.extend(core.consts.iter().map(|c| c.name.as_str()));
    for s in &core.structs {
        names.extend(s.fields.iter().map(|f| f.name.as_str()));
    }
    for e in &core.enums {
        for v in &e.variants {
            if let VariantKind::Struct(fs) = &v.kind {
                names.extend(fs.iter().map(|f| f.name.as_str()));
            }
        }
    }
    for h in core.hooks.iter().filter(|h| h.generic_params.is_empty()) {
        names.push(h.name.as_str());
        for f in &h.fns {
            names.push(f.name.as_str());
            names.extend(f.params.iter().map(|p| p.name.as_str()));
        }
    }
    for f in &core.fns {
        names.push(f.name.as_str());
        names.extend(f.params.iter().map(|p| p.name.as_str()));
    }
    for q in &core.queries {
        names.extend(q.params.iter().map(|p| p.name.as_str()));
    }
    for l in &core.laws {
        if let LawBody::ForallVal { params, .. } = &l.body {
            names.extend(params.iter().map(|p| p.name.as_str()));
        }
    }
    let type_names = core
        .structs
        .iter()
        .map(|s| s.name.as_str())
        .chain(core.enums.iter().map(|e| e.name.as_str()));
    if let Some(reserved) = names
        .iter()
        .copied()
        .chain(type_names)
        .find(|n| is_emitter_reserved(n))
    {
        return Err(format!(
            "native-ident-collision: `{reserved}` uses the emitter-reserved `__v<digit>`/`__t<digit>` prefix"
        ));
    }
    match bare_ident_collisions(names).into_iter().next() {
        Some((mangled, clash)) => Err(format!(
            "native-ident-collision: `{mangled}` is emitted as `{clash}`, which is also a declared name"
        )),
        None => Ok(()),
    }
}

/// Whether `name` is spelled like a hygienic local (`__v<digit>…`) or emitter temporary
/// (`__t<digit>…`).
fn is_emitter_reserved(name: &str) -> bool {
    let b = name.as_bytes();
    b.len() > 3 && b.starts_with(b"__") && matches!(b[2], b'v' | b't') && b[3].is_ascii_digit()
}

fn emit_prelude(out: &mut String, digest: &str, scoped: bool) {
    out.push_str(NATIVE_LIB_HEADER);
    if scoped {
        out.push_str("mod __kayo_program {\n");
    }
    out.push_str("extern crate alloc;\n\n");
    out.push_str("use alloc::boxed::Box;\n");
    out.push_str("use alloc::collections::{BTreeMap, BTreeSet};\n");
    out.push_str("use alloc::format;\n");
    out.push_str("use alloc::string::String;\n");
    out.push_str("use alloc::vec;\n");
    out.push_str("use alloc::vec::Vec;\n\n");
    let _ = writeln!(out, "pub const SEMANTIC_DIGEST: &str = \"{digest}\";\n");
    let _ = writeln!(
        out,
        "const __KAYO_MAX_BYTES_ALLOC: u64 = {};\nconst __KAYO_MAX_LIST_ALLOC: u64 = {};\nconst __KAYO_BYTES_ALLOC_LIMIT: &str = \"__kayo_incomplete:{}\";\n",
        crate::lang::stdlib_pure::MAX_BYTES_ALLOC,
        crate::lang::stdlib_pure::MAX_LIST_ALLOC,
        crate::lang::stdlib_pure::BYTES_ALLOC_LIMIT_REASON,
    );
    out.push_str(PRELUDE_CANON_AND_MEASURE);
    emit_fail_codes(out);
    out.push_str(PRELUDE_INT_AND_HELPERS);
}

/// Emits the well-known failure-code table of [`crate::lang::val::prims::codes`] into the prelude.
fn emit_fail_codes(out: &mut String) {
    use crate::lang::val::prims::codes;
    out.push_str("pub const KAYO_FAIL_CODES: &[(u16, &str)] = &[");
    for (code, name) in codes::WELL_KNOWN {
        let _ = write!(out, "({code}, {name:?}), ");
    }
    out.push_str("];\n");
    for (ident, code) in [
        ("DIV_ZERO", codes::DIV_ZERO),
        ("UNDERFLOW", codes::UNDERFLOW),
        ("OVERFLOW", codes::OVERFLOW),
    ] {
        let _ = writeln!(out, "pub const KAYO_FAIL_{ident}: u16 = {code};");
    }
}

const PRELUDE_CANON_AND_MEASURE: &str = r#"pub trait KayoCanon: Ord {
    fn kayo_canon(&self) -> String;
    fn kayo_cmp(&self, rhs: &Self) -> core::cmp::Ordering { self.cmp(rhs) }
}

#[derive(PartialEq, Eq)]
struct __KayoOrdered<'a, T>(&'a T);
impl<T: KayoCanon> Ord for __KayoOrdered<'_, T> {
    fn cmp(&self, rhs: &Self) -> core::cmp::Ordering { self.0.kayo_cmp(rhs.0) }
}
impl<T: KayoCanon> PartialOrd for __KayoOrdered<'_, T> {
    fn partial_cmp(&self, rhs: &Self) -> Option<core::cmp::Ordering> { Some(self.cmp(rhs)) }
}
impl KayoCanon for () { fn kayo_canon(&self) -> String { String::from("unit") } }
impl KayoCanon for bool { fn kayo_canon(&self) -> String { format!("bool({self})") } }
impl KayoCanon for u8 { fn kayo_canon(&self) -> String { format!("int({self})") } }
impl KayoCanon for u16 { fn kayo_canon(&self) -> String { format!("int({self})") } }
impl KayoCanon for u32 { fn kayo_canon(&self) -> String { format!("int({self})") } }
impl KayoCanon for u64 { fn kayo_canon(&self) -> String { format!("int({self})") } }
impl KayoCanon for i32 { fn kayo_canon(&self) -> String { format!("int({self})") } }
impl KayoCanon for i64 { fn kayo_canon(&self) -> String { format!("int({self})") } }
impl KayoCanon for u128 { fn kayo_canon(&self) -> String { format!("int({self})") } }
impl KayoCanon for KayoInt { fn kayo_canon(&self) -> String { format!("int({self})") } }
fn __kayo_escape_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\0' => out.push_str("\\0"),
            c if (c as u32) < 0x20 || (c as u32) == 0x7f => {
                use core::fmt::Write as _;
                let _ = write!(out, "\\x{:02x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out
}
impl KayoCanon for String { fn kayo_canon(&self) -> String { format!("str(\"{}\")", __kayo_escape_str(self)) } }
impl<T: KayoCanon> KayoCanon for Box<T> {
    fn kayo_canon(&self) -> String { (**self).kayo_canon() }
    fn kayo_cmp(&self, rhs: &Self) -> core::cmp::Ordering { (**self).kayo_cmp(rhs) }
}
impl<T: KayoCanon> KayoCanon for Option<T> {
    fn kayo_cmp(&self, rhs: &Self) -> core::cmp::Ordering {
        match (self, rhs) {
            (Some(a), Some(b)) => a.kayo_cmp(b),
            _ => self.is_none().cmp(&rhs.is_none()),
        }
    }
    fn kayo_canon(&self) -> String {
        match self {
            Some(v) => format!("some({})", v.kayo_canon()),
            None => String::from("none"),
        }
    }
}
impl<T: KayoCanon, E: KayoCanon> KayoCanon for Result<T, E> {
    fn kayo_cmp(&self, rhs: &Self) -> core::cmp::Ordering {
        match (self, rhs) {
            (Ok(a), Ok(b)) => a.kayo_cmp(b),
            (Err(a), Err(b)) => a.kayo_cmp(b),
            _ => self.is_err().cmp(&rhs.is_err()),
        }
    }
    fn kayo_canon(&self) -> String {
        match self {
            Ok(v) => format!("ok({})", v.kayo_canon()),
            Err(e) => format!("err({})", e.kayo_canon()),
        }
    }
}
impl<A: KayoCanon, B: KayoCanon> KayoCanon for (A, B) {
    fn kayo_cmp(&self, rhs: &Self) -> core::cmp::Ordering {
        self.0.kayo_cmp(&rhs.0).then_with(|| self.1.kayo_cmp(&rhs.1))
    }
    fn kayo_canon(&self) -> String {
        format!("tuple({}, {})", self.0.kayo_canon(), self.1.kayo_canon())
    }
}
impl<T: KayoCanon> KayoCanon for Vec<T> {
    fn kayo_cmp(&self, rhs: &Self) -> core::cmp::Ordering {
        self.iter().map(__KayoOrdered).cmp(rhs.iter().map(__KayoOrdered))
    }
    fn kayo_canon(&self) -> String {
        let parts: Vec<String> = self.iter().map(KayoCanon::kayo_canon).collect();
        format!("list([{}])", parts.join(", "))
    }
}
fn __kayo_map_entries<K: KayoCanon, V>(m: &BTreeMap<K, V>) -> impl Iterator<Item = (&K, &V)> {
    let mut entries: Vec<_> = m.iter().collect();
    entries.sort_unstable_by(|(a, _), (b, _)| a.kayo_cmp(b));
    entries.into_iter()
}
fn __kayo_set_elements<T: KayoCanon>(s: &BTreeSet<T>) -> impl Iterator<Item = &T> {
    let mut keys: Vec<_> = s.iter().collect();
    keys.sort_unstable_by(|a, b| a.kayo_cmp(b));
    keys.into_iter()
}
impl<K: KayoCanon, V: KayoCanon> KayoCanon for BTreeMap<K, V> {
    fn kayo_cmp(&self, rhs: &Self) -> core::cmp::Ordering {
        __kayo_map_entries(self).map(|(k,v)| (__KayoOrdered(k), __KayoOrdered(v)))
            .cmp(__kayo_map_entries(rhs).map(|(k,v)| (__KayoOrdered(k), __KayoOrdered(v))))
    }
    fn kayo_canon(&self) -> String {
        let parts: Vec<String> = __kayo_map_entries(self).map(|(k, v)| format!("{} => {}", k.kayo_canon(), v.kayo_canon())).collect();
        format!("map({{{}}})", parts.join(", "))
    }
}
impl<T: KayoCanon> KayoCanon for BTreeSet<T> {
    fn kayo_cmp(&self, rhs: &Self) -> core::cmp::Ordering {
        __kayo_set_elements(self).map(__KayoOrdered).cmp(__kayo_set_elements(rhs).map(__KayoOrdered))
    }
    fn kayo_canon(&self) -> String {
        let parts: Vec<String> = __kayo_set_elements(self).map(KayoCanon::kayo_canon).collect();
        format!("set({{{}}})", parts.join(", "))
    }
}

pub fn __kayo_json_escape_str(s: &str, out: &mut alloc::string::String) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\x08' => out.push_str("\\b"),
            '\x0c' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                use core::fmt::Write as _;
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

pub trait KayoJson {
    fn kayo_json(&self, out: &mut alloc::string::String);
    fn __kayo_json_key_str(&self) -> Option<&str> { None }
}

impl KayoJson for () {
    fn kayo_json(&self, out: &mut alloc::string::String) { out.push_str("null"); }
}
impl KayoJson for bool {
    fn kayo_json(&self, out: &mut alloc::string::String) {
        out.push_str(if *self { "true" } else { "false" });
    }
}
macro_rules! __kayo_impl_json_num {
    ($($t:ty),*) => {$(
        impl KayoJson for $t {
            fn kayo_json(&self, out: &mut alloc::string::String) {
                use core::fmt::Write as _;
                let _ = write!(out, "{self}");
            }
        }
    )*};
}
__kayo_impl_json_num!(u8, u16, u32, u64, i32, i64);
impl KayoJson for u128 {
    fn kayo_json(&self, out: &mut alloc::string::String) {
        use core::fmt::Write as _;
        if *self <= u128::from(u64::MAX) {
            let _ = write!(out, "{self}");
        } else {
            out.push('"');
            let _ = write!(out, "{self}");
            out.push('"');
        }
    }
}
impl KayoJson for i128 {
    fn kayo_json(&self, out: &mut alloc::string::String) {
        use core::fmt::Write as _;
        if (*self >= i128::from(i64::MIN) && *self <= i128::from(i64::MAX))
            || (*self >= 0 && *self <= i128::from(u64::MAX))
        {
            let _ = write!(out, "{self}");
        } else {
            out.push('"');
            let _ = write!(out, "{self}");
            out.push('"');
        }
    }
}
impl KayoJson for KayoInt {
    fn kayo_json(&self, out: &mut alloc::string::String) {
        let s = format!("{self}");
        if s.parse::<i64>().is_ok() || s.parse::<u64>().is_ok() {
            out.push_str(&s);
        } else {
            __kayo_json_escape_str(&s, out);
        }
    }
}
impl KayoJson for str {
    fn kayo_json(&self, out: &mut alloc::string::String) { __kayo_json_escape_str(self, out); }
    fn __kayo_json_key_str(&self) -> Option<&str> { Some(self) }
}
impl KayoJson for &str {
    fn kayo_json(&self, out: &mut alloc::string::String) { __kayo_json_escape_str(self, out); }
    fn __kayo_json_key_str(&self) -> Option<&str> { Some(self) }
}
impl KayoJson for String {
    fn kayo_json(&self, out: &mut alloc::string::String) { __kayo_json_escape_str(self, out); }
    fn __kayo_json_key_str(&self) -> Option<&str> { Some(self.as_str()) }
}
impl<T: KayoJson> KayoJson for Box<T> {
    fn kayo_json(&self, out: &mut alloc::string::String) { (**self).kayo_json(out); }
    fn __kayo_json_key_str(&self) -> Option<&str> { (**self).__kayo_json_key_str() }
}
impl<T: KayoJson> KayoJson for alloc::sync::Arc<T> {
    fn kayo_json(&self, out: &mut alloc::string::String) { (**self).kayo_json(out); }
    fn __kayo_json_key_str(&self) -> Option<&str> { (**self).__kayo_json_key_str() }
}
impl<T: KayoJson> KayoJson for Option<T> {
    fn kayo_json(&self, out: &mut alloc::string::String) {
        match self {
            Some(v) => v.kayo_json(out),
            None => out.push_str("null"),
        }
    }
}
impl<T: KayoJson, E: KayoJson> KayoJson for Result<T, E> {
    fn kayo_json(&self, out: &mut alloc::string::String) {
        match self {
            Ok(v) => {
                out.push_str("{\"Ok\":");
                v.kayo_json(out);
                out.push('}');
            }
            Err(e) => {
                out.push_str("{\"Err\":");
                e.kayo_json(out);
                out.push('}');
            }
        }
    }
}
impl<A: KayoJson, B: KayoJson> KayoJson for (A, B) {
    fn kayo_json(&self, out: &mut alloc::string::String) {
        out.push('[');
        self.0.kayo_json(out);
        out.push(',');
        self.1.kayo_json(out);
        out.push(']');
    }
}
impl<T: KayoJson> KayoJson for Vec<T> {
    fn kayo_json(&self, out: &mut alloc::string::String) {
        out.push('[');
        for (i, item) in self.iter().enumerate() {
            if i != 0 { out.push(','); }
            item.kayo_json(out);
        }
        out.push(']');
    }
}
impl<T: KayoJson + KayoCanon> KayoJson for BTreeSet<T> {
    fn kayo_json(&self, out: &mut alloc::string::String) {
        out.push('[');
        for (i, item) in __kayo_set_elements(self).enumerate() {
            if i != 0 { out.push(','); }
            item.kayo_json(out);
        }
        out.push(']');
    }
}
impl<K: KayoJson + KayoCanon, V: KayoJson> KayoJson for BTreeMap<K, V> {
    fn kayo_json(&self, out: &mut alloc::string::String) {
        if self.keys().all(|k| k.__kayo_json_key_str().is_some()) {
            out.push('{');
            for (i, (k, v)) in __kayo_map_entries(self).enumerate() {
                if i != 0 { out.push(','); }
                if let Some(ks) = k.__kayo_json_key_str() {
                    __kayo_json_escape_str(ks, out);
                    out.push(':');
                    v.kayo_json(out);
                }
            }
            out.push('}');
        } else {
            out.push('[');
            for (i, (k, v)) in __kayo_map_entries(self).enumerate() {
                if i != 0 { out.push(','); }
                out.push('[');
                k.kayo_json(out);
                out.push(',');
                v.kayo_json(out);
                out.push(']');
            }
            out.push(']');
        }
    }
}

pub use kayo_native_rt::{
    KayoF32, KayoF64, KayoInt, KayoMeasure, LineIndex, SyntaxArena, SyntaxArenaNode,
};
"#;

const PRELUDE_INT_AND_HELPERS: &str = r#"
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct KayoU256(pub [u64; 4]);

impl KayoU256 {
    pub const ZERO: Self = Self([0, 0, 0, 0]);
    pub const ONE: Self = Self([1, 0, 0, 0]);
    pub const MAX: Self = Self([u64::MAX, u64::MAX, u64::MAX, u64::MAX]);
    pub const fn from_u64(v: u64) -> Self { Self([v, 0, 0, 0]) }
    pub const fn from_u128(v: u128) -> Self { Self([v as u64, (v >> 64) as u64, 0, 0]) }
    pub const fn from_i128(v: i128) -> Self {
        if v >= 0 { Self::from_u128(v as u128) } else { Self::ZERO.wrapping_sub(Self::from_u128(v.unsigned_abs())) }
    }
    pub const fn to_u8(self) -> u8 { self.0[0] as u8 }
    pub const fn to_u16(self) -> u16 { self.0[0] as u16 }
    pub const fn to_u32(self) -> u32 { self.0[0] as u32 }
    pub const fn to_u64(self) -> u64 { self.0[0] }
    pub const fn extract_bits(self, shift: u32, width: u32) -> Self {
        let v = self.shr_bits(shift);
        if width >= 256 { return v; }
        let m = Self::ONE.shl_bits(width).wrapping_sub(Self::ONE);
        Self([v.0[0] & m.0[0], v.0[1] & m.0[1], v.0[2] & m.0[2], v.0[3] & m.0[3]])
    }
    pub const fn to_i128(self) -> i128 { ((self.0[0] as u128) | ((self.0[1] as u128) << 64)) as i128 }
    pub const fn is_zero(self) -> bool { self.0[0] == 0 && self.0[1] == 0 && self.0[2] == 0 && self.0[3] == 0 }
    pub const fn overflowing_add(self, rhs: Self) -> (Self, bool) {
        let mut out = [0u64; 4]; let mut c = 0u128; let mut i = 0;
        while i < 4 { let s = (self.0[i] as u128) + (rhs.0[i] as u128) + c; out[i] = s as u64; c = s >> 64; i += 1; }
        (Self(out), c != 0)
    }
    pub const fn checked_add(self, rhs: Self) -> Option<Self> { let (v, c) = self.overflowing_add(rhs); if c { None } else { Some(v) } }
    pub const fn wrapping_add(self, rhs: Self) -> Self { self.overflowing_add(rhs).0 }
    pub const fn saturating_add(self, rhs: Self) -> Self { let (v, c) = self.overflowing_add(rhs); if c { Self::MAX } else { v } }
    pub const fn overflowing_sub(self, rhs: Self) -> (Self, bool) {
        let mut out = [0u64; 4]; let mut b = 0u128; let mut i = 0;
        while i < 4 {
            let a = self.0[i] as u128; let r = (rhs.0[i] as u128) + b;
            if a >= r { out[i] = (a - r) as u64; b = 0; } else { out[i] = ((1u128 << 64) + a - r) as u64; b = 1; }
            i += 1;
        }
        (Self(out), b != 0)
    }
    pub const fn checked_sub(self, rhs: Self) -> Option<Self> { let (v, b) = self.overflowing_sub(rhs); if b { None } else { Some(v) } }
    pub const fn wrapping_sub(self, rhs: Self) -> Self { self.overflowing_sub(rhs).0 }
    pub const fn saturating_sub(self, rhs: Self) -> Self { let (v, b) = self.overflowing_sub(rhs); if b { Self::ZERO } else { v } }
    pub const fn overflowing_mul(self, rhs: Self) -> (Self, bool) {
        let mut full = [0u64; 8]; let mut i = 0;
        while i < 4 {
            let mut c = 0u128; let mut j = 0;
            while j < 4 { let p = (self.0[i] as u128) * (rhs.0[j] as u128) + (full[i + j] as u128) + c; full[i + j] = p as u64; c = p >> 64; j += 1; }
            full[i + 4] = c as u64; i += 1;
        }
        let ov = full[4] != 0 || full[5] != 0 || full[6] != 0 || full[7] != 0;
        (Self([full[0], full[1], full[2], full[3]]), ov)
    }
    pub const fn checked_mul(self, rhs: Self) -> Option<Self> { let (v, ov) = self.overflowing_mul(rhs); if ov { None } else { Some(v) } }
    pub const fn wrapping_mul(self, rhs: Self) -> Self { self.overflowing_mul(rhs).0 }
    pub const fn saturating_mul(self, rhs: Self) -> Self { let (v, ov) = self.overflowing_mul(rhs); if ov { Self::MAX } else { v } }
    pub const fn bit(self, idx: u32) -> bool { if idx >= 256 { false } else { ((self.0[(idx / 64) as usize] >> (idx % 64)) & 1) != 0 } }
    pub const fn with_bit(mut self, idx: u32) -> Self { if idx < 256 { self.0[(idx / 64) as usize] |= 1u64 << (idx % 64); } self }
    pub const fn shl_bits(self, shift: u32) -> Self {
        if shift >= 256 { return Self::ZERO; }
        let ws = (shift / 64) as usize; let bs = shift % 64; let mut out = [0u64; 4]; let mut i = ws;
        while i < 4 {
            let src = i - ws; let mut val = self.0[src] << bs;
            if bs > 0 && src > 0 { val |= self.0[src - 1] >> (64 - bs); }
            out[i] = val; i += 1;
        }
        Self(out)
    }
    pub const fn shr_bits(self, shift: u32) -> Self {
        if shift >= 256 { return Self::ZERO; }
        let ws = (shift / 64) as usize; let bs = shift % 64; let mut out = [0u64; 4]; let mut i = 0;
        while i + ws < 4 {
            let src = i + ws; let mut val = self.0[src] >> bs;
            if bs > 0 && src + 1 < 4 { val |= self.0[src + 1] << (64 - bs); }
            out[i] = val; i += 1;
        }
        Self(out)
    }
    pub fn checked_div(self, rhs: Self) -> Option<Self> { if rhs.is_zero() { None } else { Some(self.div_rem(rhs).0) } }
    pub fn checked_rem(self, rhs: Self) -> Option<Self> { if rhs.is_zero() { None } else { Some(self.div_rem(rhs).1) } }
    pub fn div_rem(self, rhs: Self) -> (Self, Self) {
        if rhs.is_zero() || self < rhs { return (Self::ZERO, self); }
        if self == rhs { return (Self::ONE, Self::ZERO); }
        let mut q = Self::ZERO; let mut r = Self::ZERO;
        for bit_idx in (0..256u32).rev() {
            r = r.shl_bits(1); if self.bit(bit_idx) { r.0[0] |= 1; }
            if r >= rhs { r = r.wrapping_sub(rhs); q = q.with_bit(bit_idx); }
        }
        (q, r)
    }
    pub fn to_be_bytes(self) -> Vec<u8> {
        let mut out = vec![0u8; 32];
        out[0..8].copy_from_slice(&self.0[3].to_be_bytes());
        out[8..16].copy_from_slice(&self.0[2].to_be_bytes());
        out[16..24].copy_from_slice(&self.0[1].to_be_bytes());
        out[24..32].copy_from_slice(&self.0[0].to_be_bytes());
        out
    }
    pub fn from_be_bytes(bytes: &[u8]) -> Self {
        let mut buf = [0u8; 32];
        if bytes.len() >= 32 { buf.copy_from_slice(&bytes[bytes.len() - 32..]); }
        else { buf[32 - bytes.len()..].copy_from_slice(bytes); }
        Self([
            u64::from_be_bytes([buf[24], buf[25], buf[26], buf[27], buf[28], buf[29], buf[30], buf[31]]),
            u64::from_be_bytes([buf[16], buf[17], buf[18], buf[19], buf[20], buf[21], buf[22], buf[23]]),
            u64::from_be_bytes([buf[8], buf[9], buf[10], buf[11], buf[12], buf[13], buf[14], buf[15]]),
            u64::from_be_bytes([buf[0], buf[1], buf[2], buf[3], buf[4], buf[5], buf[6], buf[7]]),
        ])
    }
    pub fn to_dec_string(self) -> String {
        if self.is_zero() { return String::from("0"); }
        let ten = Self::from_u64(10); let mut cur = self; let mut digits = Vec::new();
        while !cur.is_zero() { let (q, r) = cur.div_rem(ten); digits.push(b'0' + r.to_u8()); cur = q; }
        digits.reverse();
        String::from_utf8(digits).unwrap_or_else(|_| String::from("0"))
    }
    pub fn from_dec_str(s: &str) -> Option<Self> {
        let mut acc = Self::ZERO;
        let ten = Self::from_u64(10);
        if s.is_empty() { return None; }
        for b in s.bytes() {
            if !b.is_ascii_digit() { return None; }
            acc = acc.checked_mul(ten)?.checked_add(Self::from_u64(u64::from(b - b'0')))?;
        }
        Some(acc)
    }
    pub fn to_hex_string(self) -> String {
        format!("{:016x}{:016x}{:016x}{:016x}", self.0[3], self.0[2], self.0[1], self.0[0])
    }
    pub fn from_hex_str(s: &str) -> Option<Self> {
        let body = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")).unwrap_or(s);
        let mut acc = Self::ZERO;
        let sixteen = Self::from_u64(16);
        let mut saw_digit = false;
        for b in body.bytes() {
            if b == b'_' { continue; }
            let d = match b {
                b'0'..=b'9' => b - b'0',
                b'a'..=b'f' => 10 + (b - b'a'),
                b'A'..=b'F' => 10 + (b - b'A'),
                _ => return None,
            };
            saw_digit = true;
            acc = acc.checked_mul(sixteen)?.checked_add(Self::from_u64(u64::from(d)))?;
        }
        if saw_digit { Some(acc) } else { None }
    }
}
impl core::cmp::Ord for KayoU256 {
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        for i in (0..4).rev() { match self.0[i].cmp(&other.0[i]) { core::cmp::Ordering::Equal => {} o => return o } }
        core::cmp::Ordering::Equal
    }
}
impl core::cmp::PartialOrd for KayoU256 { fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> { Some(self.cmp(other)) } }
impl core::ops::BitAnd for KayoU256 { type Output = Self; fn bitand(self, r: Self) -> Self { Self([self.0[0]&r.0[0], self.0[1]&r.0[1], self.0[2]&r.0[2], self.0[3]&r.0[3]]) } }
impl core::ops::BitOr for KayoU256 { type Output = Self; fn bitor(self, r: Self) -> Self { Self([self.0[0]|r.0[0], self.0[1]|r.0[1], self.0[2]|r.0[2], self.0[3]|r.0[3]]) } }
impl core::ops::BitXor for KayoU256 { type Output = Self; fn bitxor(self, r: Self) -> Self { Self([self.0[0]^r.0[0], self.0[1]^r.0[1], self.0[2]^r.0[2], self.0[3]^r.0[3]]) } }
impl KayoCanon for KayoU256 { fn kayo_canon(&self) -> String { format!("int({})", self.to_dec_string()) } }
impl KayoJson for KayoU256 {
    fn kayo_json(&self, out: &mut alloc::string::String) {
        out.push('"');
        out.push_str(&self.to_dec_string());
        out.push('"');
    }
}
impl KayoMeasure for KayoU256 { fn kayo_measure(&self) -> KayoInt { KayoInt::from_words(self.0) } }
impl KayoCanon for KayoF32 { fn kayo_canon(&self) -> String { format!("f32(0x{:08x})", self.to_bits()) } }
impl KayoJson for KayoF32 {
    fn kayo_json(&self, out: &mut alloc::string::String) {
        let v = f64::from(f32::from_bits(self.to_bits()));
        if v.is_finite() {
            use core::fmt::Write as _;
            let _ = write!(out, "{v:?}");
        } else {
            let s = format!("{v}");
            __kayo_json_escape_str(&s, out);
        }
    }
}
impl KayoCanon for KayoF64 { fn kayo_canon(&self) -> String { format!("f64(0x{:016x})", self.to_bits()) } }
impl KayoJson for KayoF64 {
    fn kayo_json(&self, out: &mut alloc::string::String) {
        let v = f64::from_bits(self.to_bits());
        if v.is_finite() {
            use core::fmt::Write as _;
            let _ = write!(out, "{v:?}");
        } else {
            let s = format!("{v}");
            __kayo_json_escape_str(&s, out);
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Default)]
pub struct KayoBytes(pub Vec<u8>);
impl KayoCanon for KayoBytes {
    fn kayo_canon(&self) -> String {
        let parts: Vec<String> = self.0.iter().map(|b| format!("{b}")).collect();
        format!("bytes([{}])", parts.join(", "))
    }
}
impl KayoJson for KayoBytes {
    fn kayo_json(&self, out: &mut alloc::string::String) {
        out.push('[');
        for (i, b) in self.0.iter().enumerate() {
            if i != 0 { out.push(','); }
            b.kayo_json(out);
        }
        out.push(']');
    }
}

pub trait KayoBitsCarrier { fn k_bits(&self) -> Option<KayoU256>; }
impl KayoBitsCarrier for u8 { fn k_bits(&self) -> Option<KayoU256> { Some(KayoU256::from_u64(u64::from(*self))) } }
impl KayoBitsCarrier for u16 { fn k_bits(&self) -> Option<KayoU256> { Some(KayoU256::from_u64(u64::from(*self))) } }
impl KayoBitsCarrier for u32 { fn k_bits(&self) -> Option<KayoU256> { Some(KayoU256::from_u64(u64::from(*self))) } }
impl KayoBitsCarrier for u64 { fn k_bits(&self) -> Option<KayoU256> { Some(KayoU256::from_u64(*self)) } }
impl KayoBitsCarrier for i64 { fn k_bits(&self) -> Option<KayoU256> { Some(KayoU256::from_u64(self.cast_unsigned())) } }
impl KayoBitsCarrier for KayoU256 { fn k_bits(&self) -> Option<KayoU256> { Some(*self) } }
impl KayoBitsCarrier for KayoInt { fn k_bits(&self) -> Option<KayoU256> { None } }

pub trait KayoShiftCount: Copy { fn k_shift_u32(self) -> u32; }
impl KayoShiftCount for u8 { fn k_shift_u32(self) -> u32 { u32::from(self) } }
impl KayoShiftCount for u16 { fn k_shift_u32(self) -> u32 { u32::from(self) } }
impl KayoShiftCount for u32 { fn k_shift_u32(self) -> u32 { self } }
impl KayoShiftCount for u64 { fn k_shift_u32(self) -> u32 { if self > u32::MAX as u64 { u32::MAX } else { self as u32 } } }
impl KayoShiftCount for i64 { fn k_shift_u32(self) -> u32 { if self < 0 { 0 } else if self > u32::MAX as i64 { u32::MAX } else { self as u32 } } }
impl KayoShiftCount for i128 { fn k_shift_u32(self) -> u32 { if self < 0 { 0 } else if self > u32::MAX as i128 { u32::MAX } else { self as u32 } } }
impl KayoShiftCount for KayoU256 { fn k_shift_u32(self) -> u32 { if self.0[1] == 0 && self.0[2] == 0 && self.0[3] == 0 && self.0[0] <= u32::MAX as u64 { self.0[0] as u32 } else { u32::MAX } } }

pub trait KayoArithmetic: Sized + Ord {
    fn k_add(self, rhs: Self) -> Result<Self, &'static str>;
    fn k_sub(self, rhs: Self) -> Result<Self, &'static str>;
    fn k_mul(self, rhs: Self) -> Result<Self, &'static str>;
    fn k_div(self, rhs: Self) -> Result<Self, &'static str>;
    fn k_rem(self, rhs: Self) -> Result<Self, &'static str>;
    fn k_checked_div(self, rhs: Self) -> Option<Self>;
    fn k_checked_rem(self, rhs: Self) -> Option<Self>;
    fn k_trunc_div(self, rhs: Self) -> Result<Self, &'static str>;
    fn k_trunc_rem(self, rhs: Self) -> Result<Self, &'static str>;
    fn k_neg(self) -> Result<Self, &'static str>;
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum KayoOut<T> { Ok(T) = 0, Fail(u16) = 1, Stuck = 2, Undef(u16) = 3 }
const _: () = assert!(core::mem::size_of::<KayoOut<u8>>() == 4);
impl<T> KayoOut<T> {
    pub const fn tag(&self) -> u8 { match self { Self::Ok(_) => 0, Self::Fail(_) => 1, Self::Stuck => 2, Self::Undef(_) => 3 } }
    pub fn into_result(self) -> Result<T, &'static str> {
        match self { Self::Ok(v) => Ok(v), Self::Fail(c) => Err(__kayo_fail_name(c)), Self::Stuck => Err("stuck"), Self::Undef(_) => Err("undef") }
    }
}
fn __kayo_fail_name(code: u16) -> &'static str {
    let mut i = 0;
    while i < KAYO_FAIL_CODES.len() { if KAYO_FAIL_CODES[i].0 == code { return KAYO_FAIL_CODES[i].1; } i += 1; }
    "fail"
}
fn __kayo_out<T>(v: Option<T>, code: u16) -> KayoOut<T> { match v { Some(v) => KayoOut::Ok(v), None => KayoOut::Fail(code) } }
pub trait KayoGuarded: Sized {
    fn g_add(self, rhs: Self) -> KayoOut<Self>;
    fn g_sub(self, rhs: Self) -> KayoOut<Self>;
    fn g_mul(self, rhs: Self) -> KayoOut<Self>;
    fn g_div(self, rhs: Self) -> KayoOut<Self>;
    fn g_rem(self, rhs: Self) -> KayoOut<Self>;
    fn g_trunc_div(self, rhs: Self) -> KayoOut<Self>;
    fn g_trunc_rem(self, rhs: Self) -> KayoOut<Self>;
}
impl KayoGuarded for KayoInt {
    fn g_add(self, rhs: Self) -> KayoOut<Self> { KayoOut::Ok(self + rhs) }
    fn g_sub(self, rhs: Self) -> KayoOut<Self> { KayoOut::Ok(self - rhs) }
    fn g_mul(self, rhs: Self) -> KayoOut<Self> { KayoOut::Ok(self * rhs) }
    fn g_div(self, rhs: Self) -> KayoOut<Self> { __kayo_out(self.checked_div_euclid(rhs), KAYO_FAIL_DIV_ZERO) }
    fn g_rem(self, rhs: Self) -> KayoOut<Self> { __kayo_out(self.checked_rem_euclid(rhs), KAYO_FAIL_DIV_ZERO) }
    fn g_trunc_div(self, rhs: Self) -> KayoOut<Self> { __kayo_out(self.trunc_div(rhs), KAYO_FAIL_DIV_ZERO) }
    fn g_trunc_rem(self, rhs: Self) -> KayoOut<Self> { __kayo_out(self.trunc_rem(rhs), KAYO_FAIL_DIV_ZERO) }
}
impl KayoArithmetic for KayoInt {
    fn k_add(self,rhs:Self)->Result<Self,&'static str>{self.g_add(rhs).into_result()}
    fn k_sub(self,rhs:Self)->Result<Self,&'static str>{self.g_sub(rhs).into_result()}
    fn k_mul(self,rhs:Self)->Result<Self,&'static str>{self.g_mul(rhs).into_result()}
    fn k_neg(self)->Result<Self,&'static str>{Ok(-self)}
    fn k_div(self,rhs:Self)->Result<Self,&'static str>{self.g_div(rhs).into_result()}
    fn k_rem(self,rhs:Self)->Result<Self,&'static str>{self.g_rem(rhs).into_result()}
    fn k_checked_div(self,rhs:Self)->Option<Self>{self.checked_div_euclid(rhs)}
    fn k_checked_rem(self,rhs:Self)->Option<Self>{self.checked_rem_euclid(rhs)}
    fn k_trunc_div(self,rhs:Self)->Result<Self,&'static str>{self.g_trunc_div(rhs).into_result()}
    fn k_trunc_rem(self,rhs:Self)->Result<Self,&'static str>{self.g_trunc_rem(rhs).into_result()}
}
pub trait KayoShift {
    fn k_shl(self, sh:u32)->Self;
    fn k_shr(self, sh: u32) -> Self;
}
impl KayoArithmetic for KayoF32 {
    fn k_add(self, rhs: Self) -> Result<Self, &'static str> { Ok(self.ieee_add(rhs)) }
    fn k_sub(self, rhs: Self) -> Result<Self, &'static str> { Ok(self.ieee_sub(rhs)) }
    fn k_mul(self, rhs: Self) -> Result<Self, &'static str> { Ok(self.ieee_mul(rhs)) }
    fn k_div(self, rhs: Self) -> Result<Self, &'static str> { Ok(self.ieee_div(rhs)) }
    fn k_rem(self, rhs: Self) -> Result<Self, &'static str> { Ok(self.ieee_rem(rhs)) }
    fn k_checked_div(self, rhs: Self) -> Option<Self> { Some(self.ieee_div(rhs)) }
    fn k_checked_rem(self, rhs: Self) -> Option<Self> { Some(self.ieee_rem(rhs)) }
    fn k_trunc_div(self, rhs: Self) -> Result<Self, &'static str> { Ok(self.ieee_div(rhs)) }
    fn k_trunc_rem(self, rhs: Self) -> Result<Self, &'static str> { Ok(self.ieee_rem(rhs)) }
    fn k_neg(self) -> Result<Self, &'static str> { Ok(self.ieee_neg()) }
}
impl KayoArithmetic for KayoF64 {
    fn k_add(self, rhs: Self) -> Result<Self, &'static str> { Ok(self.ieee_add(rhs)) }
    fn k_sub(self, rhs: Self) -> Result<Self, &'static str> { Ok(self.ieee_sub(rhs)) }
    fn k_mul(self, rhs: Self) -> Result<Self, &'static str> { Ok(self.ieee_mul(rhs)) }
    fn k_div(self, rhs: Self) -> Result<Self, &'static str> { Ok(self.ieee_div(rhs)) }
    fn k_rem(self, rhs: Self) -> Result<Self, &'static str> { Ok(self.ieee_rem(rhs)) }
    fn k_checked_div(self, rhs: Self) -> Option<Self> { Some(self.ieee_div(rhs)) }
    fn k_checked_rem(self, rhs: Self) -> Option<Self> { Some(self.ieee_rem(rhs)) }
    fn k_trunc_div(self, rhs: Self) -> Result<Self, &'static str> { Ok(self.ieee_div(rhs)) }
    fn k_trunc_rem(self, rhs: Self) -> Result<Self, &'static str> { Ok(self.ieee_rem(rhs)) }
    fn k_neg(self) -> Result<Self, &'static str> { Ok(self.ieee_neg()) }
}
impl KayoGuarded for KayoU256 {
    fn g_add(self, rhs: Self) -> KayoOut<Self> { __kayo_out(self.checked_add(rhs), KAYO_FAIL_OVERFLOW) }
    fn g_sub(self, rhs: Self) -> KayoOut<Self> { __kayo_out(self.checked_sub(rhs), KAYO_FAIL_UNDERFLOW) }
    fn g_mul(self, rhs: Self) -> KayoOut<Self> { __kayo_out(self.checked_mul(rhs), KAYO_FAIL_OVERFLOW) }
    fn g_div(self, rhs: Self) -> KayoOut<Self> { __kayo_out(self.checked_div(rhs), KAYO_FAIL_DIV_ZERO) }
    fn g_rem(self, rhs: Self) -> KayoOut<Self> { __kayo_out(self.checked_rem(rhs), KAYO_FAIL_DIV_ZERO) }
    fn g_trunc_div(self, rhs: Self) -> KayoOut<Self> { self.g_div(rhs) }
    fn g_trunc_rem(self, rhs: Self) -> KayoOut<Self> { self.g_rem(rhs) }
}
impl KayoArithmetic for KayoU256 {
    fn k_add(self, rhs: Self) -> Result<Self, &'static str> { self.g_add(rhs).into_result() }
    fn k_sub(self, rhs: Self) -> Result<Self, &'static str> { self.g_sub(rhs).into_result() }
    fn k_mul(self, rhs: Self) -> Result<Self, &'static str> { self.g_mul(rhs).into_result() }
    fn k_div(self, rhs: Self) -> Result<Self, &'static str> { self.g_div(rhs).into_result() }
    fn k_rem(self, rhs: Self) -> Result<Self, &'static str> { self.g_rem(rhs).into_result() }
    fn k_checked_div(self, rhs: Self) -> Option<Self> { self.checked_div(rhs) }
    fn k_checked_rem(self, rhs: Self) -> Option<Self> { self.checked_rem(rhs) }
    fn k_trunc_div(self, rhs: Self) -> Result<Self, &'static str> { self.g_trunc_div(rhs).into_result() }
    fn k_trunc_rem(self, rhs: Self) -> Result<Self, &'static str> { self.g_trunc_rem(rhs).into_result() }
    fn k_neg(self) -> Result<Self, &'static str> { Err("neg-non-int") }
}
impl KayoShift for KayoU256 {
    fn k_shl(self, sh: u32) -> Self { self.shl_bits(sh) }
    fn k_shr(self, sh: u32) -> Self { self.shr_bits(sh) }
}
macro_rules! __kayo_impl_unsigned {
    ($t:ty) => {
        impl KayoGuarded for $t {
            fn g_add(self, rhs: Self) -> KayoOut<Self> { __kayo_out(self.checked_add(rhs), KAYO_FAIL_OVERFLOW) }
            fn g_sub(self, rhs: Self) -> KayoOut<Self> { __kayo_out(self.checked_sub(rhs), KAYO_FAIL_UNDERFLOW) }
            fn g_mul(self, rhs: Self) -> KayoOut<Self> { __kayo_out(self.checked_mul(rhs), KAYO_FAIL_OVERFLOW) }
            fn g_div(self, rhs: Self) -> KayoOut<Self> { if rhs == 0 { KayoOut::Fail(KAYO_FAIL_DIV_ZERO) } else { KayoOut::Ok(self / rhs) } }
            fn g_rem(self, rhs: Self) -> KayoOut<Self> { if rhs == 0 { KayoOut::Fail(KAYO_FAIL_DIV_ZERO) } else { KayoOut::Ok(self % rhs) } }
            fn g_trunc_div(self, rhs: Self) -> KayoOut<Self> { self.g_div(rhs) }
            fn g_trunc_rem(self, rhs: Self) -> KayoOut<Self> { self.g_rem(rhs) }
        }
        impl KayoArithmetic for $t {
            fn k_add(self, rhs: Self) -> Result<Self, &'static str> { self.g_add(rhs).into_result() }
            fn k_sub(self, rhs: Self) -> Result<Self, &'static str> { self.g_sub(rhs).into_result() }
            fn k_mul(self, rhs: Self) -> Result<Self, &'static str> { self.g_mul(rhs).into_result() }
            fn k_div(self, rhs: Self) -> Result<Self, &'static str> { self.g_div(rhs).into_result() }
            fn k_rem(self, rhs: Self) -> Result<Self, &'static str> { self.g_rem(rhs).into_result() }
            fn k_checked_div(self, rhs: Self) -> Option<Self> { self.checked_div(rhs) }
            fn k_checked_rem(self, rhs: Self) -> Option<Self> { self.checked_rem(rhs) }
            fn k_trunc_div(self, rhs: Self) -> Result<Self, &'static str> { self.g_trunc_div(rhs).into_result() }
            fn k_trunc_rem(self, rhs: Self) -> Result<Self, &'static str> { self.g_trunc_rem(rhs).into_result() }
            fn k_neg(self) -> Result<Self, &'static str> { if self == 0 { Ok(0) } else { Err("int-underflow") } }
        }
        impl KayoShift for $t {
            fn k_shl(self, sh: u32) -> Self { self.checked_shl(sh).unwrap_or(0) }
            fn k_shr(self, sh: u32) -> Self { self.checked_shr(sh).unwrap_or(0) }
        }
    };
}
macro_rules! __kayo_impl_signed {
    ($t:ty) => {
        impl KayoGuarded for $t {
            fn g_add(self, rhs: Self) -> KayoOut<Self> { __kayo_out(self.checked_add(rhs), if rhs < 0 { KAYO_FAIL_UNDERFLOW } else { KAYO_FAIL_OVERFLOW }) }
            fn g_sub(self, rhs: Self) -> KayoOut<Self> { __kayo_out(self.checked_sub(rhs), if rhs > 0 { KAYO_FAIL_UNDERFLOW } else { KAYO_FAIL_OVERFLOW }) }
            fn g_mul(self, rhs: Self) -> KayoOut<Self> { __kayo_out(self.checked_mul(rhs), if (self < 0) != (rhs < 0) { KAYO_FAIL_UNDERFLOW } else { KAYO_FAIL_OVERFLOW }) }
            fn g_div(self, rhs: Self) -> KayoOut<Self> { if rhs == 0 { KayoOut::Fail(KAYO_FAIL_DIV_ZERO) } else { __kayo_out(self.checked_div_euclid(rhs), KAYO_FAIL_OVERFLOW) } }
            fn g_rem(self, rhs: Self) -> KayoOut<Self> { if rhs == 0 { KayoOut::Fail(KAYO_FAIL_DIV_ZERO) } else { KayoOut::Ok(self.wrapping_rem_euclid(rhs)) } }
            fn g_trunc_div(self, rhs: Self) -> KayoOut<Self> { if rhs == 0 { KayoOut::Fail(KAYO_FAIL_DIV_ZERO) } else { __kayo_out(self.checked_div(rhs), KAYO_FAIL_OVERFLOW) } }
            fn g_trunc_rem(self, rhs: Self) -> KayoOut<Self> { if rhs == 0 { KayoOut::Fail(KAYO_FAIL_DIV_ZERO) } else { KayoOut::Ok(self.wrapping_rem(rhs)) } }
        }
        impl KayoArithmetic for $t {
            fn k_add(self, rhs: Self) -> Result<Self, &'static str> { self.g_add(rhs).into_result() }
            fn k_sub(self, rhs: Self) -> Result<Self, &'static str> { self.g_sub(rhs).into_result() }
            fn k_mul(self, rhs: Self) -> Result<Self, &'static str> { self.g_mul(rhs).into_result() }
            fn k_div(self, rhs: Self) -> Result<Self, &'static str> { self.g_div(rhs).into_result() }
            fn k_rem(self, rhs: Self) -> Result<Self, &'static str> { self.g_rem(rhs).into_result() }
            fn k_checked_div(self, rhs: Self) -> Option<Self> { self.checked_div_euclid(rhs) }
            fn k_checked_rem(self, rhs: Self) -> Option<Self> { if rhs == 0 { None } else { Some(self.wrapping_rem_euclid(rhs)) } }
            fn k_trunc_div(self, rhs: Self) -> Result<Self, &'static str> { self.g_trunc_div(rhs).into_result() }
            fn k_trunc_rem(self, rhs: Self) -> Result<Self, &'static str> { self.g_trunc_rem(rhs).into_result() }
            fn k_neg(self) -> Result<Self, &'static str> { self.checked_neg().ok_or("int-overflow") }
        }
        impl KayoShift for $t {
            fn k_shl(self, sh: u32) -> Self { self.checked_shl(sh).unwrap_or(0) }
            fn k_shr(self, sh: u32) -> Self { self >> sh.min(<$t>::BITS - 1) }
        }
    };
}
__kayo_impl_unsigned!(u8);
__kayo_impl_unsigned!(u16);
__kayo_impl_unsigned!(u32);
__kayo_impl_unsigned!(u64);
__kayo_impl_unsigned!(u128);
__kayo_impl_signed!(i32);
__kayo_impl_signed!(i64);
__kayo_impl_signed!(i128);

pub trait KayoFixedWidth: Copy {
    fn k_clz(self) -> Self;
    fn k_ctz(self) -> Self;
    fn k_popcnt(self) -> Self;
    fn k_rotl(self, k: Self) -> Self;
    fn k_rotr(self, k: Self) -> Self;
    fn k_lt_s(self, b: Self) -> bool;
    fn k_le_s(self, b: Self) -> bool;
    fn k_gt_s(self, b: Self) -> bool;
    fn k_ge_s(self, b: Self) -> bool;
    fn k_div_s(self, b: Self) -> Result<Self, &'static str>;
    fn k_rem_s(self, b: Self) -> Result<Self, &'static str>;
    fn k_checked_div_s(self, b: Self) -> Option<Self>;
    fn k_checked_rem_s(self, b: Self) -> Option<Self>;
    fn k_shr_s_masked(self, k: Self) -> Self;
    fn k_shr_s_sat(self, k: Self) -> Self;
    fn k_sext(self, n: u32) -> Result<Self, &'static str>;
}
macro_rules! __kayo_impl_fixed_width {
    ($u:ty, $s:ty) => {
        impl KayoFixedWidth for $u {
            fn k_clz(self) -> Self { self.leading_zeros() as $u }
            fn k_ctz(self) -> Self { self.trailing_zeros() as $u }
            fn k_popcnt(self) -> Self { self.count_ones() as $u }
            fn k_rotl(self, k: Self) -> Self { self.rotate_left((k % (<$u>::BITS as $u)) as u32) }
            fn k_rotr(self, k: Self) -> Self { self.rotate_right((k % (<$u>::BITS as $u)) as u32) }
            fn k_lt_s(self, b: Self) -> bool { (self as $s) < (b as $s) }
            fn k_le_s(self, b: Self) -> bool { (self as $s) <= (b as $s) }
            fn k_gt_s(self, b: Self) -> bool { (self as $s) > (b as $s) }
            fn k_ge_s(self, b: Self) -> bool { (self as $s) >= (b as $s) }
            fn k_div_s(self, b: Self) -> Result<Self, &'static str> {
                if b == 0 { Err("div-by-zero") } else { (self as $s).checked_div(b as $s).map(|q| q as $u).ok_or("signed-div-overflow") }
            }
            fn k_rem_s(self, b: Self) -> Result<Self, &'static str> {
                if b == 0 { Err("div-by-zero") } else { Ok((self as $s).wrapping_rem(b as $s) as $u) }
            }
            fn k_checked_div_s(self, b: Self) -> Option<Self> { self.k_div_s(b).ok() }
            fn k_checked_rem_s(self, b: Self) -> Option<Self> { self.k_rem_s(b).ok() }
            fn k_shr_s_masked(self, k: Self) -> Self { ((self as $s).wrapping_shr((k % (<$u>::BITS as $u)) as u32)) as $u }
            fn k_shr_s_sat(self, k: Self) -> Self {
                let m = (<$u>::BITS - 1) as $u;
                ((self as $s) >> (if k > m { m } else { k }) as u32) as $u
            }
            fn k_sext(self, n: u32) -> Result<Self, &'static str> {
                if n == 0 { Err("sext-zero-width") } else if n >= <$u>::BITS { Ok(self) } else {
                    let sh = <$u>::BITS - n;
                    Ok((((self << sh) as $s) >> sh) as $u)
                }
            }
        }
    };
}
__kayo_impl_fixed_width!(u8, i8);
__kayo_impl_fixed_width!(u16, i16);
__kayo_impl_fixed_width!(u32, i32);
__kayo_impl_fixed_width!(u64, i64);
fn __kayo_u256_slt(a: KayoU256, b: KayoU256) -> bool {
    match (a.bit(255), b.bit(255)) { (true, false) => true, (false, true) => false, _ => a < b }
}
fn __kayo_u256_abs(a: KayoU256) -> KayoU256 { if a.bit(255) { KayoU256::ZERO.wrapping_sub(a) } else { a } }
fn __kayo_u256_sar(a: KayoU256, s: u32) -> KayoU256 {
    if !a.bit(255) { a.shr_bits(s) } else if s >= 256 { KayoU256::MAX } else if s == 0 { a } else { a.shr_bits(s) | KayoU256::MAX.shl_bits(256 - s) }
}
impl KayoFixedWidth for KayoU256 {
    fn k_clz(self) -> Self {
        let mut acc = 0u32;
        for i in (0..4).rev() { if self.0[i] != 0 { return Self::from_u64(u64::from(acc + self.0[i].leading_zeros())); } acc += 64; }
        Self::from_u64(256)
    }
    fn k_ctz(self) -> Self {
        let mut acc = 0u32;
        for i in 0..4 { if self.0[i] != 0 { return Self::from_u64(u64::from(acc + self.0[i].trailing_zeros())); } acc += 64; }
        Self::from_u64(256)
    }
    fn k_popcnt(self) -> Self { Self::from_u64(u64::from(self.0.iter().map(|w| w.count_ones()).sum::<u32>())) }
    fn k_rotl(self, k: Self) -> Self { let k = (k.0[0] % 256) as u32; if k == 0 { self } else { self.shl_bits(k) | self.shr_bits(256 - k) } }
    fn k_rotr(self, k: Self) -> Self { let k = (k.0[0] % 256) as u32; if k == 0 { self } else { self.shr_bits(k) | self.shl_bits(256 - k) } }
    fn k_lt_s(self, b: Self) -> bool { __kayo_u256_slt(self, b) }
    fn k_le_s(self, b: Self) -> bool { !__kayo_u256_slt(b, self) }
    fn k_gt_s(self, b: Self) -> bool { __kayo_u256_slt(b, self) }
    fn k_ge_s(self, b: Self) -> bool { !__kayo_u256_slt(self, b) }
    fn k_div_s(self, b: Self) -> Result<Self, &'static str> {
        if b.is_zero() { return Err("div-by-zero"); }
        if self == Self::ONE.shl_bits(255) && b == Self::MAX { return Err("signed-div-overflow"); }
        let q = __kayo_u256_abs(self).div_rem(__kayo_u256_abs(b)).0;
        Ok(if self.bit(255) == b.bit(255) { q } else { Self::ZERO.wrapping_sub(q) })
    }
    fn k_rem_s(self, b: Self) -> Result<Self, &'static str> {
        if b.is_zero() { return Err("div-by-zero"); }
        let r = __kayo_u256_abs(self).div_rem(__kayo_u256_abs(b)).1;
        Ok(if self.bit(255) { Self::ZERO.wrapping_sub(r) } else { r })
    }
    fn k_checked_div_s(self, b: Self) -> Option<Self> { self.k_div_s(b).ok() }
    fn k_checked_rem_s(self, b: Self) -> Option<Self> { self.k_rem_s(b).ok() }
    fn k_shr_s_masked(self, k: Self) -> Self { __kayo_u256_sar(self, (k.0[0] % 256) as u32) }
    fn k_shr_s_sat(self, k: Self) -> Self {
        let s = if k > Self::from_u64(255) { 255 } else { k.0[0] as u32 };
        __kayo_u256_sar(self, s)
    }
    fn k_sext(self, n: u32) -> Result<Self, &'static str> {
        if n == 0 { Err("sext-zero-width") } else if n >= 256 { Ok(self) } else {
            let sh = 256 - n;
            Ok(__kayo_u256_sar(self.shl_bits(sh), sh))
        }
    }
}

fn __kayo_add<T: KayoArithmetic>(a: T, b: T) -> Result<T, &'static str> { a.k_add(b) }
fn __kayo_sub<T: KayoArithmetic>(a: T, b: T) -> Result<T, &'static str> { a.k_sub(b) }
fn __kayo_mul<T: KayoArithmetic>(a: T, b: T) -> Result<T, &'static str> { a.k_mul(b) }
fn __kayo_div<T: KayoArithmetic>(a: T, b: T) -> Result<T, &'static str> { a.k_div(b) }
fn __kayo_rem<T: KayoArithmetic>(a: T, b: T) -> Result<T, &'static str> { a.k_rem(b) }
fn __kayo_checked_div<T: KayoArithmetic>(a: T, b: T) -> Option<T> { a.k_checked_div(b) }
fn __kayo_checked_rem<T: KayoArithmetic>(a: T, b: T) -> Option<T> { a.k_checked_rem(b) }
fn __kayo_trunc_div<T: KayoArithmetic>(a: T, b: T) -> Result<T, &'static str> { a.k_trunc_div(b) }
fn __kayo_trunc_rem<T: KayoArithmetic>(a: T, b: T) -> Result<T, &'static str> { a.k_trunc_rem(b) }
fn __kayo_neg<T: KayoArithmetic>(a: T) -> Result<T, &'static str> { a.k_neg() }
fn __kayo_shl<T: KayoShift, S: KayoShiftCount>(a: T, b: S) -> T { a.k_shl(b.k_shift_u32()) }
fn __kayo_shr<T: KayoShift, S: KayoShiftCount>(a: T, b: S) -> T { a.k_shr(b.k_shift_u32()) }

fn __kayo_parse_int_tok(s: &str) -> Option<KayoInt> { KayoInt::parse_int_token(s) }

fn __kayo_map_insert<K: Ord, V>(mut m: BTreeMap<K, V>, k: K, v: V) -> BTreeMap<K, V> { m.insert(k, v); m }
fn __kayo_map_get<K: Ord, V: Clone>(m: &BTreeMap<K, V>, k: &K) -> Option<V> { m.get(k).cloned() }
fn __kayo_map_get_or<K: Ord, V: Clone>(m: &BTreeMap<K, V>, k: &K, def: V) -> V { m.get(k).cloned().unwrap_or(def) }
fn __kayo_map_remove<K: Ord, V>(mut m: BTreeMap<K, V>, k: &K) -> BTreeMap<K, V> { m.remove(k); m }
fn __kayo_set_insert<T: Ord>(mut s: BTreeSet<T>, v: T) -> BTreeSet<T> { s.insert(v); s }
fn __kayo_list_tail<T>(mut v: Vec<T>) -> Vec<T> { if !v.is_empty() { v.remove(0); } v }
fn __kayo_list_push<T>(mut v: Vec<T>, x: T) -> Vec<T> { v.push(x); v }
fn __kayo_list_get<T: Clone>(v: &[T], idx: u64) -> Option<T> { usize::try_from(idx).ok().and_then(|i| v.get(i).cloned()) }
fn __kayo_list_get_or<T: Clone>(v: &[T], idx: u64, def: T) -> T { __kayo_list_get(v, idx).unwrap_or(def) }
fn __kayo_list_set<T>(mut v: Vec<T>, idx: u64, val: T) -> Vec<T> { if let Ok(i) = usize::try_from(idx) { if i < v.len() { v[i] = val; } } v }
fn __kayo_list_take<T: Clone>(v: Vec<T>, n: u64) -> Vec<T> { let k = usize::try_from(n).unwrap_or(usize::MAX); v.into_iter().take(k).collect() }
fn __kayo_list_drop<T: Clone>(v: Vec<T>, n: u64) -> Vec<T> { let k = usize::try_from(n).unwrap_or(usize::MAX); v.into_iter().skip(k).collect() }
fn __kayo_list_reverse<T>(mut v: Vec<T>) -> Vec<T> { v.reverse(); v }
fn __kayo_concat_cap(a: usize, b: usize, cap: u64) -> Result<(), &'static str> {
    match a.checked_add(b).and_then(|len| u64::try_from(len).ok()) {
        Some(len) if len <= cap => Ok(()),
        _ => Err(__KAYO_BYTES_ALLOC_LIMIT),
    }
}
fn __kayo_list_concat<T>(mut a: Vec<T>, mut b: Vec<T>) -> Result<Vec<T>, &'static str> { __kayo_concat_cap(a.len(), b.len(), __KAYO_MAX_LIST_ALLOC)?; a.append(&mut b); Ok(a) }
fn __kayo_to_str<T: core::fmt::Display>(v: T) -> String { format!("{v}") }
fn __kayo_str_concat(mut a: String, b: String) -> Result<String, &'static str> { __kayo_concat_cap(a.len(), b.len(), __KAYO_MAX_BYTES_ALLOC)?; a.push_str(&b); Ok(a) }
fn __kayo_str_starts_with(a: &str, b: &str) -> bool { a.starts_with(b) }
fn __kayo_str_ends_with(a: &str, b: &str) -> bool { a.ends_with(b) }
fn __kayo_str_strip_prefix(a: &str, b: &str) -> Option<String> { a.strip_prefix(b).map(String::from) }
fn __kayo_str_strip_suffix(a: &str, b: &str) -> Option<String> { a.strip_suffix(b).map(String::from) }
fn __kayo_str_slice(s: &str, start: u64, end: u64) -> String {
    let a = usize::try_from(start).unwrap_or(s.len()).min(s.len());
    let b = usize::try_from(end).unwrap_or(s.len()).min(s.len()).max(a);
    String::from(s.get(a..b).unwrap_or(""))
}
fn __kayo_str_byte_at(s: &str, idx: u64) -> Option<u8> {
    usize::try_from(idx).ok().and_then(|i| s.as_bytes().get(i).copied())
}
fn __kayo_str_unescape_lit(s: &str) -> String {
    let inner = s.strip_prefix('"').and_then(|r| r.strip_suffix('"')).unwrap_or(s);
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            match chars.next() {
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('t') => out.push('\t'),
                Some('\\') | None => out.push('\\'),
                Some('"') => out.push('"'),
                Some(other) => { out.push('\\'); out.push(other); }
            }
        } else {
            out.push(ch);
        }
    }
    out
}
fn __kayo_bytes_slice(b: &KayoBytes, off: u64, len: u64) -> KayoBytes {
    let s = usize::try_from(off).unwrap_or(b.0.len()).min(b.0.len());
    let l = usize::try_from(len).unwrap_or(b.0.len());
    let e = s.saturating_add(l).min(b.0.len());
    KayoBytes(b.0[s..e].to_vec())
}
fn __kayo_bytes_concat(mut a: KayoBytes, mut b: KayoBytes) -> Result<KayoBytes, &'static str> { __kayo_concat_cap(a.0.len(), b.0.len(), __KAYO_MAX_BYTES_ALLOC)?; a.0.append(&mut b.0); Ok(a) }
fn __kayo_bytes_get(b: &KayoBytes, idx: u64) -> Option<u8> { usize::try_from(idx).ok().and_then(|i| b.0.get(i).copied()) }
fn __kayo_bytes_get_or(b: &KayoBytes, idx: u64, def: u8) -> u8 { __kayo_bytes_get(b, idx).unwrap_or(def) }
fn __kayo_bytes_zeros(n: u64) -> Result<KayoBytes, &'static str> {
    match usize::try_from(n) {
        Ok(len) if n <= __KAYO_MAX_BYTES_ALLOC => Ok(KayoBytes(vec![0u8; len])),
        _ => Err(__KAYO_BYTES_ALLOC_LIMIT),
    }
}

pub type KayoExtHookFn = fn(&str, &str, &[String]) -> Option<String>;

#[derive(Debug, Clone, Copy, Default)]
pub struct KayoExtHookSlot(pub Option<KayoExtHookFn>);
impl PartialEq for KayoExtHookSlot { fn eq(&self, _: &Self) -> bool { true } }
impl Eq for KayoExtHookSlot {}
impl Ord for KayoExtHookSlot { fn cmp(&self, _: &Self) -> core::cmp::Ordering { core::cmp::Ordering::Equal } }
impl PartialOrd for KayoExtHookSlot { fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> { Some(self.cmp(other)) } }

pub trait KayoHookWire: Sized {
    fn to_wire(&self) -> String;
    fn from_wire(s: &str) -> Option<Self>;
}
impl KayoHookWire for () {
    fn to_wire(&self) -> String { String::new() }
    fn from_wire(_: &str) -> Option<Self> { Some(()) }
}
impl KayoHookWire for bool {
    fn to_wire(&self) -> String { if *self { String::from("true") } else { String::from("false") } }
    fn from_wire(s: &str) -> Option<Self> { match s { "true" => Some(true), "false" => Some(false), _ => None } }
}
impl KayoHookWire for u8 {
    fn to_wire(&self) -> String { format!("{self}") }
    fn from_wire(s: &str) -> Option<Self> { s.parse().ok() }
}
impl KayoHookWire for u16 {
    fn to_wire(&self) -> String { format!("{self}") }
    fn from_wire(s: &str) -> Option<Self> { s.parse().ok() }
}
impl KayoHookWire for u32 {
    fn to_wire(&self) -> String { format!("{self}") }
    fn from_wire(s: &str) -> Option<Self> { s.parse().ok() }
}
impl KayoHookWire for u64 {
    fn to_wire(&self) -> String { format!("{self}") }
    fn from_wire(s: &str) -> Option<Self> { s.parse().ok() }
}
impl KayoHookWire for i64 {
    fn to_wire(&self) -> String { format!("{self}") }
    fn from_wire(s: &str) -> Option<Self> { s.parse().ok() }
}
impl KayoHookWire for KayoInt {
    fn to_wire(&self) -> String { format!("{self}") }
    fn from_wire(s: &str) -> Option<Self> { s.parse().ok() }
}
impl KayoHookWire for String {
    fn to_wire(&self) -> String { self.clone() }
    fn from_wire(s: &str) -> Option<Self> { Some(String::from(s)) }
}
impl KayoHookWire for KayoU256 {
    fn to_wire(&self) -> String { self.to_dec_string() }
    fn from_wire(s: &str) -> Option<Self> { Self::from_dec_str(s) }
}
impl KayoHookWire for KayoF32 {
    fn to_wire(&self) -> String { format!("{:08x}", self.to_bits()) }
    fn from_wire(s: &str) -> Option<Self> { u32::from_str_radix(s.strip_prefix("0x").unwrap_or(s), 16).ok().map(Self::from_bits) }
}
impl KayoHookWire for KayoF64 {
    fn to_wire(&self) -> String { format!("{:016x}", self.to_bits()) }
    fn from_wire(s: &str) -> Option<Self> { u64::from_str_radix(s.strip_prefix("0x").unwrap_or(s), 16).ok().map(Self::from_bits) }
}
impl KayoHookWire for KayoBytes {
    fn to_wire(&self) -> String {
        let mut out = String::with_capacity(self.0.len() * 2);
        for &b in &self.0 {
            let hi = b >> 4;
            let lo = b & 0x0f;
            out.push(if hi < 10 { (b'0' + hi) as char } else { (b'a' + hi - 10) as char });
            out.push(if lo < 10 { (b'0' + lo) as char } else { (b'a' + lo - 10) as char });
        }
        out
    }
    fn from_wire(s: &str) -> Option<Self> {
        let bs = s.as_bytes();
        if bs.len() % 2 != 0 { return None; }
        let mut out = Vec::with_capacity(bs.len() / 2);
        let hex_nib = |c: u8| -> Option<u8> {
            match c { b'0'..=b'9' => Some(c - b'0'), b'a'..=b'f' => Some(c - b'a' + 10), b'A'..=b'F' => Some(c - b'A' + 10), _ => None }
        };
        let mut i = 0;
        while i < bs.len() {
            out.push((hex_nib(bs[i])? << 4) | hex_nib(bs[i + 1])?);
            i += 2;
        }
        Some(Self(out))
    }
}

"#;

fn emit_field_order(out: &mut String, fields: impl Iterator<Item = String>) {
    out.push_str(
        "fn kayo_cmp(&self, rhs: &Self) -> core::cmp::Ordering { core::cmp::Ordering::Equal",
    );
    for field in fields {
        let _ = write!(out, ".then_with(|| self.{field}.kayo_cmp(&rhs.{field}))");
    }
    out.push_str(" }\n");
}

fn emit_variant_order(out: &mut String, variants: &[VariantDecl]) {
    if variants.is_empty() {
        out.push_str("fn kayo_cmp(&self, _rhs: &Self) -> core::cmp::Ordering { match *self {} }\n");
        return;
    }
    out.push_str("fn kayo_cmp(&self, rhs: &Self) -> core::cmp::Ordering {\n");
    out.push_str("match (self, rhs) {\n");
    for v in variants {
        let count = match &v.kind {
            VariantKind::Unit => continue,
            VariantKind::Tuple(ts) => ts.len(),
            VariantKind::Struct(fs) => fs.len(),
        };
        let pattern = |prefix: char| {
            let fields = (0..count)
                .map(|i| match &v.kind {
                    VariantKind::Struct(fs) => format!("{}: {prefix}{i}", bare_ident(&fs[i].name)),
                    _ => format!("{prefix}{i}"),
                })
                .collect::<Vec<_>>()
                .join(", ");
            if matches!(v.kind, VariantKind::Struct(_)) {
                format!("Self::{} {{ {fields} }}", v.name)
            } else {
                format!("Self::{}({fields})", v.name)
            }
        };
        let _ = write!(
            out,
            "({}, {}) => core::cmp::Ordering::Equal",
            pattern('a'),
            pattern('b')
        );
        for i in 0..count {
            let _ = write!(out, ".then_with(|| a{i}.kayo_cmp(b{i}))");
        }
        out.push_str(",\n");
    }
    if variants.len() != 1 || matches!(variants[0].kind, VariantKind::Unit) {
        out.push_str("_ => self.cmp(rhs),\n");
    }
    out.push_str("}\n}\n");
}

fn format_type_params_json_bounded(tps: &[String]) -> String {
    if tps.is_empty() {
        String::new()
    } else {
        let bs: Vec<String> = tps
            .iter()
            .map(|t| format!("{t}: KayoJson + KayoCanon"))
            .collect();
        format!("<{}>", bs.join(", "))
    }
}

fn emit_struct(out: &mut String, s: &StructDecl, ctx: &TypeCtx) {
    let params = s.generic_param_names();
    let scoped_ctx;
    let ctx = if params.is_empty() {
        ctx
    } else {
        scoped_ctx = ctx.with_type_params(&params);
        &scoped_ctx
    };
    let rname = mangle_user_type(&s.name);
    let tps = format_type_params(&params);
    let tps_b = format_type_params_bounded(&params);
    let tps_json = format_type_params_json_bounded(&params);
    out.push_str("#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]\n");
    let _ = writeln!(out, "pub struct {rname}{tps} {{");
    for f in &s.fields {
        let mut rty = rust_type(&f.ty, ctx);
        if ctx.is_boxed_struct_field(&s.name, &f.name) {
            rty = format!("Box<{rty}>");
        }
        let _ = writeln!(out, "    pub {}: {rty},", bare_ident(&f.name));
    }
    out.push_str("}\n");

    let mut sorted: Vec<&crate::lang::core_ir::FieldDecl> = s.fields.iter().collect();
    sorted.sort_by(|a, b| a.name.cmp(&b.name));
    let parts: Vec<String> = sorted
        .iter()
        .map(|f| {
            format!(
                "format!(\"{}: {{}}\", self.{}.kayo_canon())",
                f.name,
                bare_ident(&f.name)
            )
        })
        .collect();
    let _ = writeln!(out, "impl{tps_b} KayoCanon for {rname}{tps} {{");
    emit_field_order(out, s.fields.iter().map(|f| bare_ident(&f.name)));
    let fields = if parts.is_empty() {
        "String::new()".to_owned()
    } else {
        format!("[{}].join(\", \")", parts.join(", "))
    };
    let _ = writeln!(
        out,
        "    fn kayo_canon(&self) -> String {{ format!(\"struct({}{{{{{{}}}}}})\", {fields}) }}\n}}\n",
        s.name,
    );
    let _ = writeln!(
        out,
        "impl{tps_json} KayoJson for {rname}{tps} {{\n    fn kayo_json(&self, out: &mut alloc::string::String) {{\n        out.push('{{');",
    );
    for (i, f) in sorted.iter().enumerate() {
        if i != 0 {
            out.push_str("        out.push(',');\n");
        }
        let _ = writeln!(
            out,
            "        __kayo_json_escape_str({:?}, out);\n        out.push(':');\n        self.{}.kayo_json(out);",
            f.name,
            bare_ident(&f.name)
        );
    }
    out.push_str("        out.push('}');\n    }\n}\n\n");
}

fn join_canon_parts(parts: &[String]) -> String {
    if parts.is_empty() {
        "\"\"".to_owned()
    } else {
        format!("[{}].join(\", \")", parts.join(", "))
    }
}

fn emit_enum(out: &mut String, e: &EnumDecl, ctx: &TypeCtx) {
    let params = e.generic_param_names();
    let scoped_ctx;
    let ctx = if params.is_empty() {
        ctx
    } else {
        scoped_ctx = ctx.with_type_params(&params);
        &scoped_ctx
    };
    let rname = mangle_user_type(&e.name);
    let tps = format_type_params(&params);
    let tps_b = format_type_params_bounded(&params);
    let tps_json = format_type_params_json_bounded(&params);
    out.push_str("#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]\n");
    let _ = writeln!(out, "pub enum {rname}{tps} {{");
    for v in &e.variants {
        emit_enum_variant(out, v, &e.name, ctx);
    }
    out.push_str("}\n");

    let _ = writeln!(out, "impl{tps_b} KayoCanon for {rname}{tps} {{");
    emit_variant_order(out, &e.variants);
    if e.variants.is_empty() {
        out.push_str("    fn kayo_canon(&self) -> String { match *self {} }\n}\n\n");
    } else {
        out.push_str("    fn kayo_canon(&self) -> String {\n        match self {\n");
        for v in &e.variants {
            match &v.kind {
                VariantKind::Unit => {
                    let _ = writeln!(
                        out,
                        "            Self::{} => String::from(\"ctor({}::{})\"),",
                        v.name, e.name, v.name
                    );
                }
                VariantKind::Tuple(ts) => {
                    let vars: Vec<String> = (0..ts.len()).map(|i| format!("v{i}")).collect();
                    let canons: Vec<String> =
                        vars.iter().map(|x| format!("{x}.kayo_canon()")).collect();
                    let joined = join_canon_parts(&canons);
                    let _ = writeln!(
                        out,
                        "            Self::{}({}) => format!(\"ctor({}::{}({{}}))\", {joined}),",
                        v.name,
                        vars.join(", "),
                        e.name,
                        v.name,
                    );
                }
                VariantKind::Struct(fs) => {
                    let mut sorted: Vec<&crate::lang::core_ir::FieldDecl> = fs.iter().collect();
                    sorted.sort_by(|a, b| a.name.cmp(&b.name));
                    let pats: Vec<String> = sorted.iter().map(|f| bare_ident(&f.name)).collect();
                    let canons: Vec<String> = sorted
                        .iter()
                        .map(|f| {
                            format!(
                                "format!(\"{}: {{}}\", {}.kayo_canon())",
                                f.name,
                                bare_ident(&f.name)
                            )
                        })
                        .collect();
                    let joined = join_canon_parts(&canons);
                    let _ = writeln!(
                        out,
                        "            Self::{} {{ {} }} => format!(\"ctor_struct({}::{}{{{{{{}}}}}})\", {joined}),",
                        v.name,
                        pats.join(", "),
                        e.name,
                        v.name,
                    );
                }
            }
        }
        out.push_str("        }\n    }\n}\n\n");
    }
    emit_enum_json(out, e, &rname, &tps, &tps_json);
    emit_enum_hook_wire(out, e, &rname);
}

fn emit_enum_hook_wire(out: &mut String, e: &EnumDecl, rname: &str) {
    let all_unit = e.generic_params.is_empty()
        && e.variants
            .iter()
            .all(|v| matches!(v.kind, VariantKind::Unit));
    if !all_unit {
        return;
    }
    let _ = writeln!(out, "impl KayoHookWire for {rname} {{");
    if e.variants.is_empty() {
        out.push_str("    fn to_wire(&self) -> String { match *self {} }\n");
    } else {
        out.push_str("    fn to_wire(&self) -> String {\n        match self {\n");
        for v in &e.variants {
            let _ = writeln!(
                out,
                "            Self::{} => String::from(\"{}\"),",
                v.name, v.name
            );
        }
        out.push_str("        }\n    }\n");
    }
    out.push_str("    fn from_wire(s: &str) -> Option<Self> {\n        match s {\n");
    for v in &e.variants {
        let _ = writeln!(out, "            \"{}\" => Some(Self::{}),", v.name, v.name);
    }
    out.push_str("            _ => None,\n        }\n    }\n}\n\n");
}

fn emit_enum_json(out: &mut String, e: &EnumDecl, rname: &str, tps: &str, tps_json: &str) {
    if e.variants.is_empty() {
        let _ = writeln!(
            out,
            "impl{tps_json} KayoJson for {rname}{tps} {{\n    fn kayo_json(&self, _out: &mut alloc::string::String) {{ match *self {{}} }}\n}}\n",
        );
        return;
    }
    let _ = writeln!(
        out,
        "impl{tps_json} KayoJson for {rname}{tps} {{\n    fn kayo_json(&self, __kayo_out: &mut alloc::string::String) {{\n        match self {{",
    );
    for v in &e.variants {
        match &v.kind {
            VariantKind::Unit => {
                let _ = writeln!(
                    out,
                    "            Self::{} => {{\n                __kayo_out.push_str(\"{{\\\"enum\\\":\");\n                __kayo_json_escape_str({:?}, __kayo_out);\n                __kayo_out.push_str(\",\\\"variant\\\":\");\n                __kayo_json_escape_str({:?}, __kayo_out);\n                __kayo_out.push('}}');\n            }}",
                    v.name, e.name, v.name
                );
            }
            VariantKind::Tuple(ts) => {
                let vars: Vec<String> = (0..ts.len()).map(|i| format!("v{i}")).collect();
                let _ = writeln!(
                    out,
                    "            Self::{}({}) => {{\n                __kayo_out.push_str(\"{{\\\"enum\\\":\");\n                __kayo_json_escape_str({:?}, __kayo_out);\n                __kayo_out.push_str(\",\\\"variant\\\":\");\n                __kayo_json_escape_str({:?}, __kayo_out);",
                    v.name,
                    vars.join(", "),
                    e.name,
                    v.name
                );
                if !vars.is_empty() {
                    out.push_str("                __kayo_out.push_str(\",\\\"args\\\":[\");\n");
                    for (i, var) in vars.iter().enumerate() {
                        if i != 0 {
                            out.push_str("                __kayo_out.push(',');\n");
                        }
                        let _ = writeln!(out, "                {var}.kayo_json(__kayo_out);");
                    }
                    out.push_str("                __kayo_out.push(']');\n");
                }
                out.push_str("                __kayo_out.push('}');\n            }\n");
            }
            VariantKind::Struct(fs) => {
                let mut sorted: Vec<&crate::lang::core_ir::FieldDecl> = fs.iter().collect();
                sorted.sort_by(|a, b| a.name.cmp(&b.name));
                let pats: Vec<String> = sorted.iter().map(|f| bare_ident(&f.name)).collect();
                let _ = writeln!(
                    out,
                    "            Self::{} {{ {} }} => {{\n                __kayo_out.push_str(\"{{\\\"enum\\\":\");\n                __kayo_json_escape_str({:?}, __kayo_out);\n                __kayo_out.push_str(\",\\\"variant\\\":\");\n                __kayo_json_escape_str({:?}, __kayo_out);\n                __kayo_out.push_str(\",\\\"fields\\\":{{\");",
                    v.name,
                    pats.join(", "),
                    e.name,
                    v.name
                );
                for (i, f) in sorted.iter().enumerate() {
                    if i != 0 {
                        out.push_str("                __kayo_out.push(',');\n");
                    }
                    let _ = writeln!(
                        out,
                        "                __kayo_json_escape_str({:?}, __kayo_out);\n                __kayo_out.push(':');\n                {}.kayo_json(__kayo_out);",
                        f.name,
                        bare_ident(&f.name)
                    );
                }
                out.push_str("                __kayo_out.push_str(\"}}\");\n            }\n");
            }
        }
    }
    out.push_str("        }\n    }\n}\n\n");
}

fn emit_enum_variant(out: &mut String, v: &VariantDecl, owner: &str, ctx: &TypeCtx) {
    match &v.kind {
        VariantKind::Unit => {
            let _ = writeln!(out, "    {},", v.name);
        }
        VariantKind::Tuple(ts) => {
            let mapped: Vec<String> = ts
                .iter()
                .map(|t| {
                    if ctx.is_boxed_field(owner, t) {
                        format!("Box<{}>", rust_type(t, ctx))
                    } else {
                        rust_type(t, ctx)
                    }
                })
                .collect();
            let _ = writeln!(out, "    {}({}),", v.name, mapped.join(", "));
        }
        VariantKind::Struct(fs) => {
            let _ = writeln!(out, "    {} {{", v.name);
            for f in fs {
                let rty = if ctx.is_boxed_field(owner, &f.ty) {
                    format!("Box<{}>", rust_type(&f.ty, ctx))
                } else {
                    rust_type(&f.ty, ctx)
                };
                let _ = writeln!(out, "        {}: {rty},", bare_ident(&f.name));
            }
            out.push_str("    },\n");
        }
    }
}

fn emit_hook(out: &mut String, h: &HookDecl, core: &CoreProgram, ctx: &TypeCtx) {
    let _ = writeln!(out, "pub trait {}Hooks {{", h.name);
    for f in &h.fns {
        let params: Vec<String> = f
            .params
            .iter()
            .map(|p| format!("{}: {}", bare_ident(&p.name), rust_type(&p.ty, ctx)))
            .collect();
        let _ = writeln!(
            out,
            "    fn {}(&self, {}) -> {};",
            bare_ident(&f.name),
            params.join(", "),
            rust_type(&f.ret_ty, ctx)
        );
    }
    out.push_str("}\n");

    // Concrete hook lookup table for `with { Hook::op(args...) => res }` execution!
    out.push_str("#[derive(Debug, Clone, Default, PartialEq, Eq, PartialOrd, Ord)]\n");
    let _ = writeln!(out, "pub struct {}HookTable {{", h.name);
    out.push_str("    pub __ext_dispatch: KayoExtHookSlot,\n");
    for f in &h.fns {
        let key_ty = hook_key_type(&f.params, ctx);
        let _ = writeln!(
            out,
            "    pub {}_entries: Vec<({key_ty}, {})>,",
            f.name,
            rust_type(&f.ret_ty, ctx)
        );
    }
    out.push_str("}\n");
    let _ = writeln!(out, "impl {}HookTable {{", h.name);
    for f in &h.fns {
        let params: Vec<String> = f
            .params
            .iter()
            .map(|p| format!("{}: {}", bare_ident(&p.name), rust_type(&p.ty, ctx)))
            .collect();
        let key_expr = hook_key_expr(&f.params);
        let fn_id = bare_ident(&f.name);
        let entries = format!("{}_entries", f.name);
        let effect = ctx.coverage.as_ref().map_or_else(String::new, |slots| {
            let id = slots.id(&format!("effect::{}::{}", h.name, f.name));
            format!("__cov::effect({id}); ")
        });
        let wire_supported = is_wire_supported(&f.ret_ty, core)
            && f.params.iter().all(|p| is_wire_supported(&p.ty, core));
        let ext_fallback = if wire_supported {
            let wire_args: Vec<String> = f
                .params
                .iter()
                .map(|p| format!("KayoHookWire::to_wire(&{})", bare_ident(&p.name)))
                .collect();
            format!(
                "        if let Some(__cb) = self.__ext_dispatch.0 {{\n            let __args = vec![{}];\n            if let Some(__raw) = __cb(\"{}\", \"{}\", &__args) {{\n                if let Some(__v) = <{} as KayoHookWire>::from_wire(&__raw) {{\n                    return Ok(__v);\n                }}\n            }}\n        }}\n",
                wire_args.join(", "),
                h.name,
                f.name,
                rust_type(&f.ret_ty, ctx)
            )
        } else {
            String::new()
        };
        let _ = writeln!(
            out,
            "    pub fn {fn_id}(&self, {}) -> Result<{}, &'static str> {{\n        {effect}let __key = {key_expr};\n        for (k, v) in &self.{entries} {{\n            if *k == __key {{ return Ok(v.clone()); }}\n        }}\n{ext_fallback}        Err(\"hook-unbound\")\n    }}",
            params.join(", "),
            rust_type(&f.ret_ty, ctx)
        );
    }
    out.push_str("}\n\n");
}

fn is_wire_supported(ty: &TypeExpr, core: &CoreProgram) -> bool {
    match ty {
        TypeExpr::Unit
        | TypeExpr::Bool
        | TypeExpr::U8
        | TypeExpr::U16
        | TypeExpr::U32
        | TypeExpr::U64
        | TypeExpr::I64
        | TypeExpr::U256
        | TypeExpr::Int
        | TypeExpr::Str
        | TypeExpr::Bytes => true,
        TypeExpr::Named(name, args) if args.is_empty() => core.enums.iter().any(|e| {
            e.name == *name
                && e.generic_params.is_empty()
                && e.variants
                    .iter()
                    .all(|v| matches!(v.kind, VariantKind::Unit))
        }),
        _ => false,
    }
}

fn hook_key_type(params: &[crate::lang::core_ir::Param], ctx: &TypeCtx) -> String {
    match params {
        [] => "()".to_owned(),
        [p] => rust_type(&p.ty, ctx),
        ps => format!(
            "({})",
            ps.iter()
                .map(|p| rust_type(&p.ty, ctx))
                .collect::<Vec<_>>()
                .join(", ")
        ),
    }
}

fn hook_key_expr(params: &[crate::lang::core_ir::Param]) -> String {
    match params {
        [] => "()".to_owned(),
        [p] => format!("{}.clone()", bare_ident(&p.name)),
        ps => format!(
            "({})",
            ps.iter()
                .map(|p| format!("{}.clone()", bare_ident(&p.name)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
    }
}

/// Whether `ty` mentions one of `params`; a const-generic argument counts as a mention.
fn mentions_type_param(ty: &TypeExpr, params: &[String]) -> bool {
    match ty {
        TypeExpr::Named(n, args) => {
            params.contains(n) || args.iter().any(|a| mentions_type_param(a, params))
        }
        TypeExpr::Option(t)
        | TypeExpr::List(t)
        | TypeExpr::Set(t)
        | TypeExpr::Trace(t)
        | TypeExpr::Pool(t)
        | TypeExpr::MachineStates(t, _) => mentions_type_param(t, params),
        TypeExpr::Result(a, b) | TypeExpr::Map(a, b) | TypeExpr::Tuple(a, b, _) => {
            mentions_type_param(a, params) || mentions_type_param(b, params)
        }
        TypeExpr::ConstNat(_) => true,
        _ => false,
    }
}

/// Hygienic Rust spelling of a declaration parameter.
fn param_ident(p: &crate::lang::core_ir::Param) -> String {
    local_ident(p.id, &p.name)
}

/// Body of `__kayo_fn_<f>`: a call-depth guard, then a `'__kayo_tail` loop whose every iteration
/// is one (fuel-charged) activation, so self tail calls rebind the parameters and `continue`
/// without growing the Rust stack.
fn fn_body(f: &FnDecl, ctx: &TypeCtx) -> String {
    let try_mode = TryMode::for_boundary(crate::lang::boundary::Boundary::Fn, &f.ret_ty);

    let mut ectx = EmitCtx::new(ctx, try_mode);
    let params: Vec<String> = f.params.iter().map(param_ident).collect();
    ectx.bind_params(f);
    if !f
        .params
        .iter()
        .enumerate()
        .any(|(i, _)| ctx.param_by_ref(&f.name, i))
    {
        let generics = f.generic_param_names();
        ectx.tail_self = Some(TailSelf {
            fn_name: f.name.clone(),
            params,
            used: false,
            generic_tys: f
                .params
                .iter()
                .map(|p| mentions_type_param(&p.ty, &generics).then(|| p.ty.clone()))
                .collect(),
        });
    }

    let mut outer_cov = String::new();
    let mut tail_cov = String::new();
    if let Some(slots) = &ctx.coverage
        && slots.schema.fn_id(&f.name).is_some()
    {
        ectx.local_sites = slots.schema.fn_local_sites(f);
        let id = slots.id(&format!("fn::{}", f.name));
        let _ = writeln!(outer_cov, "    let __cov_call = __cov::enter({id});");
        let _ = writeln!(
            tail_cov,
            "    if __cov_tail {{ __cov::tail_self({id}); }}\n    __cov_tail = true;"
        );
    }

    let mut extra_body = String::new();
    extra_body.push_str("    __kayo_hooks.__charge_call()?;\n");
    if let Some(req) = &f.requires {
        let r_expr = if let Some(slots) = &ctx.coverage
            && let Some(gid) = slots.guard_id(&format!("fn::{}", f.name))
        {
            emit_mcdc_guard_expr(&mut ectx, req, gid)
        } else {
            ectx.emit_expr(req, Some(&TypeExpr::Bool))
        };
        let _ = writeln!(
            extra_body,
            "    if !({r_expr}) {{ return Err(\"fn-requires-failed\"); }}"
        );
    }
    if let Some(dec) = &f.decreases {
        let d_expr = ectx.emit_expr(dec, None);
        let _ = writeln!(
            extra_body,
            "    let __kayo_cur_dec: KayoInt = ({d_expr}).kayo_measure();\n    if __kayo_cur_dec.negative() {{ return Err(\"decreases-negative\"); }}\n    if __kayo_prev_dec.as_ref().is_some_and(|prev| __kayo_cur_dec >= *prev) {{ return Err(\"decreases-not-decreasing\"); }}"
        );
        ectx.self_decreases = Some((f.measure_owner().to_owned(), "__kayo_cur_dec".to_owned()));
    }

    ectx.in_tail = true;
    let body = ectx.emit_expr(&f.body, Some(&f.ret_ty));
    let tail_used = ectx.tail_self.as_ref().is_some_and(|t| t.used);
    let ret = rust_type(&f.ret_ty, ctx);
    if tail_used {
        let tail_flag = if tail_cov.is_empty() {
            ""
        } else {
            "    let mut __cov_tail = false;\n"
        };
        format!(
            "    let __kayo_depth = __kayo_hooks.__enter_call()?;\n{outer_cov}{tail_flag}    #[allow(unreachable_code)]\n    let __kayo_ret: {ret} = {TAIL_LABEL}: loop {{\n{tail_cov}{extra_body}    break {TAIL_LABEL} ({body});\n    }};\n    core::mem::drop(__kayo_depth);\n    Ok(__kayo_ret)"
        )
    } else {
        format!(
            "    let __kayo_depth = __kayo_hooks.__enter_call()?;\n{outer_cov}{extra_body}    let __kayo_ret: {ret} = {body};\n    core::mem::drop(__kayo_depth);\n    Ok(__kayo_ret)"
        )
    }
}

pub(super) fn emit_mcdc_guard_expr(
    ectx: &mut EmitCtx<'_>,
    expr: &crate::lang::core_ir::Expr,
    guard_slot: usize,
) -> String {
    let atom_count = crate::lang::coverage::count_guard_atoms(expr);
    if atom_count == 0 {
        return ectx.emit_expr(expr, Some(&TypeExpr::Bool));
    }
    let record_atoms = atom_count <= crate::lang::coverage::MAX_MCDC_ATOMS;
    let vec_var = ectx.fresh("mcdc");
    let mut next_atom = 0usize;
    let body = emit_mcdc_rec(ectx, expr, &vec_var, &mut next_atom, record_atoms, true);
    let prefix: u64 = if record_atoms {
        (atom_count as u64) << 56
    } else {
        0
    };
    format!(
        "{{ let mut {vec_var}: u64 = {prefix}u64; let __mcdc_d: bool = ({body}); __cov::guard_mcdc({guard_slot}, {vec_var} | u64::from(__mcdc_d)); __mcdc_d }}"
    )
}

fn emit_mcdc_rec(
    ectx: &mut EmitCtx<'_>,
    expr: &crate::lang::core_ir::Expr,
    vec_var: &str,
    next_atom: &mut usize,
    record_atoms: bool,
    top_implies_pos: bool,
) -> String {
    use crate::lang::ast::{BinOp, UnOp};
    use crate::lang::core_ir::Expr;
    match expr {
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } => {
            let l = emit_mcdc_rec(ectx, lhs, vec_var, next_atom, record_atoms, false);
            let r = emit_mcdc_rec(ectx, rhs, vec_var, next_atom, record_atoms, false);
            format!("(({l}) && ({r}))")
        }
        Expr::Binary {
            op: BinOp::Or,
            lhs,
            rhs,
            ..
        } => {
            let l = emit_mcdc_rec(ectx, lhs, vec_var, next_atom, record_atoms, false);
            let r = emit_mcdc_rec(ectx, rhs, vec_var, next_atom, record_atoms, false);
            format!("(({l}) || ({r}))")
        }
        Expr::Binary {
            op: BinOp::Implies,
            lhs,
            rhs,
            ..
        } => {
            let l = emit_mcdc_rec(ectx, lhs, vec_var, next_atom, record_atoms, false);
            let r = emit_mcdc_rec(
                ectx,
                rhs,
                vec_var,
                next_atom,
                record_atoms,
                top_implies_pos,
            );
            if top_implies_pos {
                let vac_bit = crate::lang::coverage::GUARD_VACUOUS_BIT;
                format!("(if !({l}) {{ {vec_var} |= {vac_bit}u64; true }} else {{ {r} }})")
            } else {
                format!("(!({l}) || ({r}))")
            }
        }
        Expr::Unary {
            op: UnOp::Not,
            expr: inner,
            ..
        } => {
            let i = emit_mcdc_rec(ectx, inner, vec_var, next_atom, record_atoms, false);
            format!("!({i})")
        }
        leaf => {
            let idx = *next_atom;
            *next_atom += 1;
            let e = ectx.emit_expr(leaf, Some(&TypeExpr::Bool));
            if record_atoms && idx < crate::lang::coverage::MAX_MCDC_ATOMS {
                let shift = 1 + 2 * idx;
                format!(
                    "{{ let __a: bool = ({e}); {vec_var} |= (if __a {{ 2u64 }} else {{ 1u64 }}) << {shift}; __a }}"
                )
            } else {
                e
            }
        }
    }
}

fn emit_fn(out: &mut String, f: &FnDecl, ctx: &TypeCtx, visibility: &str) {
    let generics = f.generic_param_names();
    let scoped_ctx;
    let ctx = if generics.is_empty() {
        ctx
    } else {
        scoped_ctx = ctx.with_type_params(&generics);
        &scoped_ctx
    };
    let tps = format_type_params_bounded(&generics);
    let mut params: Vec<String> = f
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| {
            if ctx.param_by_ref(&f.name, i) {
                format!("{}: &{}", param_ident(p), rust_type(&p.ty, ctx))
            } else {
                format!("mut {}: {}", param_ident(p), rust_type(&p.ty, ctx))
            }
        })
        .collect();
    let mut call_args: Vec<String> = f.params.iter().map(|p| bare_ident(&p.name)).collect();
    pass_owned_args(ctx, &f.name, &mut call_args);
    let ret = rust_type(&f.ret_ty, ctx);
    params.push("__kayo_hooks: &__KayoHooks".to_owned());
    if f.decreases.is_some() {
        params.push("mut __kayo_prev_dec: Option<KayoInt>".to_owned());
    }
    let fn_id = bare_ident(&f.name);
    let inner_id = prefixed_ident("__kayo_fn_", &f.name);
    let _ = writeln!(
        out,
        "#[allow(unused_mut, unused_assignments)]\n{visibility}fn {inner_id}{tps}({}) -> Result<{ret}, &'static str> {{",
        params.join(", ")
    );
    if let Some(variants) = ctx
        .alternatives
        .as_ref()
        .and_then(|a| a.functions.get(&f.name))
    {
        for (id, variant) in variants {
            let _ = writeln!(
                out,
                "    if MUTANT_ID.get() == {id} {{ return {{
{}
    }}; }}",
                fn_body(variant, ctx)
            );
        }
    }
    let _ = writeln!(
        out,
        "{}
}}",
        fn_body(f, ctx)
    );

    // Ergonomic public Rust wrapper
    let pub_params: Vec<String> = f
        .params
        .iter()
        .map(|p| format!("{}: {}", bare_ident(&p.name), rust_type(&p.ty, ctx)))
        .collect();
    call_args.push("&__KayoHooks::default()".to_owned());
    if f.decreases.is_some() {
        call_args.push("None".to_owned());
    }
    let _ = writeln!(
        out,
        "pub fn {fn_id}{tps}({}) -> {ret} {{ {inner_id}({}).expect(\"kayo refusal\") }}\n",
        pub_params.join(", "),
        call_args.join(", ")
    );
}

fn emit_query(out: &mut String, q: &QueryDecl, ctx: &TypeCtx, visibility: &str) {
    let mut params: Vec<String> = q
        .params
        .iter()
        .map(|p| format!("{}: {}", param_ident(p), rust_type(&p.ty, ctx)))
        .collect();
    params.push("__kayo_hooks: &__KayoHooks".to_owned());
    let mut ectx = EmitCtx::new(
        ctx,
        TryMode::for_boundary(crate::lang::boundary::Boundary::Query, &q.ret_ty),
    );
    for p in &q.params {
        ectx.locals.insert(param_ident(p), p.ty.clone());
    }
    let body = ectx.emit_expr(&q.body, Some(&q.ret_ty));
    let qid = prefixed_ident("__kayo_query_", &q.name);
    let ret = rust_type(&q.ret_ty, ctx);
    let _ = writeln!(
        out,
        "{visibility}fn {qid}({}) -> Result<{ret}, &'static str> {{ Ok({body}) }}\n",
        params.join(", ")
    );
}

fn emit_law(out: &mut String, l: &LawDecl, ctx: &TypeCtx) {
    let lid = prefixed_ident("__kayo_law_", &l.name);
    let mut ectx = EmitCtx::new(ctx, TryMode::None);
    let input = |name: &str| {
        l.inputs
            .get(name)
            .map_or_else(|| bare_ident(name), |&id| local_ident(id, name))
    };
    match &l.body {
        LawBody::Expr(e) => {
            let b = ectx.emit_expr(e, Some(&TypeExpr::Bool));
            let _ = writeln!(
                out,
                "fn {lid}(__kayo_hooks: &__KayoHooks) -> Result<bool, &'static str> {{ Ok({b}) }}\n"
            );
        }
        LawBody::ForallVal { params, body } => {
            let mut ps: Vec<String> = params
                .iter()
                .map(|p| format!("{}: {}", param_ident(p), rust_type(&p.ty, ctx)))
                .collect();
            ps.push("__kayo_hooks: &__KayoHooks".to_owned());
            for p in params {
                ectx.locals.insert(param_ident(p), p.ty.clone());
            }
            let b = ectx.emit_expr(body, Some(&TypeExpr::Bool));
            let _ = writeln!(
                out,
                "fn {lid}({}) -> Result<bool, &'static str> {{ Ok({b}) }}\n",
                ps.join(", ")
            );
        }
        LawBody::Steps {
            s1,
            s2,
            machine,
            body,
            ..
        } => {
            let st_ty = TypeExpr::Named(format!("{machine}__Step"), Vec::new());
            let (s1, s2) = (input(s1), input(s2));
            ectx.locals.insert(s1.clone(), st_ty.clone());
            ectx.locals.insert(s2.clone(), st_ty);
            let b = ectx.emit_expr(body, Some(&TypeExpr::Bool));
            let _ = writeln!(
                out,
                "fn {lid}(__trace: {machine}Trace, __kayo_hooks: &__KayoHooks) -> Result<bool, &'static str> {{\n    for __w in __trace.steps().windows(2) {{\n        let {s1} = __w[0].clone();\n        let {s2} = __w[1].clone();\n        if !({b}) {{ return Ok(false); }}\n    }}\n    Ok(true)\n}}\n"
            );
        }
        LawBody::Runs {
            first,
            mid,
            last,
            machine,
            body,
            ..
        } => {
            let st_ty = TypeExpr::Named(format!("{machine}__Step"), Vec::new());
            let (first, last) = (input(first), input(last));
            let mid = mid.as_deref().map(input);
            ectx.locals.insert(first.clone(), st_ty.clone());
            ectx.locals.insert(last.clone(), st_ty.clone());
            if let Some(mvar) = &mid {
                ectx.locals
                    .insert(mvar.clone(), TypeExpr::List(Box::new(st_ty)));
            }
            let b = ectx.emit_expr(body, Some(&TypeExpr::Bool));
            let mid_bind = mid.as_ref().map_or_else(String::new, |mv| {
                format!(
                    "    let {mv} = if __n >= 2 {{ __trace.steps()[1..(__n - 1)].to_vec() }} else {{ Vec::new() }};\n"
                )
            });
            let _ = writeln!(
                out,
                "fn {lid}(__trace: {machine}Trace, __kayo_hooks: &__KayoHooks) -> Result<bool, &'static str> {{\n    let __n = __trace.steps().len();\n    if __n < 2 {{ return Ok(true); }}\n    let {first} = __trace.steps()[0].clone();\n    let {last} = __trace.steps()[__n - 1].clone();\n{mid_bind}    Ok({b})\n}}\n"
            );
        }
    }
}

fn emit_global_hooks_struct(out: &mut String, hooks: &[HookDecl], ctx: &TypeCtx) {
    if !ctx.lazy.is_empty() {
        out.push_str(r"#[derive(Debug)]
struct __KayoSlot<T> {
    value: core::cell::OnceCell<T>,
    active: core::cell::Cell<bool>,
}
impl<T> Default for __KayoSlot<T> {
    fn default() -> Self { Self { value: Default::default(), active: Default::default() } }
}
impl<T: Clone> __KayoSlot<T> {
    fn resolve(&self, cycle: &'static str, init: impl FnOnce() -> Result<T, &'static str>) -> Result<T, &'static str> {
        if let Some(v) = self.value.get() { return Ok(v.clone()); }
        if self.active.replace(true) { return Err(cycle); }
        let result = init();
        self.active.set(false);
        if let Ok(v) = &result { let _ = self.value.set(v.clone()); }
        result
    }
}
#[derive(Debug, Default)]
struct __KayoConstants {
");
        for name in &ctx.lazy {
            let _ = writeln!(
                out,
                "slot_{name}: __KayoSlot<{}>,",
                rust_type(&ctx.consts[name], ctx)
            );
        }
        out.push_str(r"}
impl PartialEq for __KayoConstants { fn eq(&self, _: &Self) -> bool { true } }
impl Eq for __KayoConstants {}
impl Ord for __KayoConstants { fn cmp(&self, _: &Self) -> core::cmp::Ordering { core::cmp::Ordering::Equal } }
impl PartialOrd for __KayoConstants { fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> { Some(self.cmp(other)) } }
");
    }
    out.push_str(r"#[derive(Debug, Clone, Default)]
pub struct __KayoDepth(alloc::rc::Rc<core::cell::Cell<usize>>);
impl PartialEq for __KayoDepth { fn eq(&self, _: &Self) -> bool { true } }
impl Eq for __KayoDepth {}
impl Ord for __KayoDepth { fn cmp(&self, _: &Self) -> core::cmp::Ordering { core::cmp::Ordering::Equal } }
impl PartialOrd for __KayoDepth { fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> { Some(self.cmp(other)) } }
pub struct __KayoCallFrame(alloc::rc::Rc<core::cell::Cell<usize>>);
impl Drop for __KayoCallFrame { fn drop(&mut self) { self.0.set(self.0.get() - 1); } }
");
    out.push_str("#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]\n");
    out.push_str(
        "pub struct __KayoHooks {\n    __fuel: Option<alloc::rc::Rc<core::cell::Cell<u64>>>,\n    __depth: __KayoDepth,\n    __depth_limit: usize,\n    __machine_steps: u64,\n",
    );
    let mut defaults = String::new();
    if !ctx.lazy.is_empty() {
        out.push_str("    __constants: alloc::rc::Rc<__KayoConstants>,\n");
        defaults.push_str(", __constants: Default::default()");
    }
    for h in hooks.iter().filter(|h| h.generic_params.is_empty()) {
        let _ = writeln!(
            out,
            "    pub {}: {}HookTable,",
            bare_ident(&h.name.to_ascii_lowercase()),
            h.name
        );
        let _ = write!(
            defaults,
            ", {}: Default::default()",
            bare_ident(&h.name.to_ascii_lowercase())
        );
    }
    out.push_str("}\n");
    emit_hooks_impl(out, &defaults);
}

/// Emits the evaluation limits of `__KayoHooks`; `defaults` initializes the remaining fields of
/// its `Default` impl.
fn emit_hooks_impl(out: &mut String, defaults: &str) {
    let limits = NormativeLimits::DEFAULT;
    let _ = writeln!(
        out,
        r#"impl Default for __KayoHooks {{
    fn default() -> Self {{
        Self {{ __fuel: None, __depth: Default::default(), __depth_limit: {depth_limit}, __machine_steps: {machine_steps}{defaults} }}
    }}
}}
impl __KayoHooks {{
    pub fn __evaluation() -> Self {{
        Self::__evaluation_with_limits({fuel}, {depth_limit}, {machine_steps})
    }}
    pub fn __evaluation_with_limits(call_fuel: u64, call_depth: usize, machine_steps: u64) -> Self {{
        Self {{ __fuel: Some(alloc::rc::Rc::new(core::cell::Cell::new(call_fuel))), __depth_limit: call_depth, __machine_steps: machine_steps, ..Self::default() }}
    }}
    pub fn __depth_limit(&self) -> usize {{ self.__depth_limit }}
    pub fn __machine_steps(&self) -> u64 {{ self.__machine_steps }}
    pub fn __format_err(&self, code: &'static str) -> String {{
        match code {{
            {depth_sentinel:?} => format!("incomplete:{depth_prefix}{{}}", self.__depth_limit),
            {steps_sentinel:?} => format!("incomplete:{steps_prefix}{{}}", self.__machine_steps),
            _ => match code.strip_prefix("__kayo_incomplete:") {{
                Some(reason) => format!("incomplete:{{reason}}"),
                None => format!("refused:{{code}}"),
            }},
        }}
    }}
    fn __enter_call(&self) -> Result<__KayoCallFrame, &'static str> {{
        let depth = self.__depth.0.get();
        if depth >= self.__depth_limit {{ return Err({depth_sentinel:?}); }}
        self.__depth.0.set(depth + 1);
        Ok(__KayoCallFrame(alloc::rc::Rc::clone(&self.__depth.0)))
    }}
    fn __charge_call(&self) -> Result<(), &'static str> {{
        if let Some(fuel) = &self.__fuel {{
            fuel.set(fuel.get().checked_sub(1).ok_or({fuel_reason:?})?);
        }}
        Ok(())
    }}
}}
"#,
        fuel = limits.call_fuel,
        depth_limit = limits.call_depth,
        machine_steps = limits.machine_steps,
        depth_sentinel = CALL_DEPTH_SENTINEL,
        steps_sentinel = MACHINE_STEPS_SENTINEL,
        depth_prefix = kayo_budget::CALL_DEPTH_LIMIT_REASON_PREFIX,
        steps_prefix = kayo_budget::FUEL_EXHAUSTED_REASON_PREFIX,
        fuel_reason = format!("__kayo_incomplete:{}", limits.call_fuel_exhausted_reason()),
    );
}

/// Static error of an exceeded call depth. `__KayoHooks::__format_err` appends the active limit,
/// because generated functions return `&'static str` and the limit is a run-time value.
const CALL_DEPTH_SENTINEL: &str = "__kayo_incomplete:call-depth-limit";

/// Static error of exhausted machine steps, completed like [`CALL_DEPTH_SENTINEL`].
const MACHINE_STEPS_SENTINEL: &str = "__kayo_incomplete:fuel-exhausted";

/// Emits `{fn_name}(ext_cb) -> String`, which evaluates `test` under `limits` and renders its
/// canonical line.
fn emit_single_test_body(
    out: &mut String,
    fn_name: &str,
    test: &crate::lang::core_ir::TestDecl,
    core: &CoreProgram,
    ctx: &TypeCtx,
    limits: NormativeLimits,
) {
    let mut ectx = EmitCtx::new(ctx, TryMode::None);
    let mut hook_init =
        String::from("    let mut __kayo_hooks_owned = __kayo_hooks.clone();\n");
    for hb in &test.hook_binds {
        if let Some((ptys, rty)) = ctx.hooks.get(&(hb.hook.clone(), hb.op.clone())).cloned() {
            let key = match hb.args.as_slice() {
                [] => "()".to_owned(),
                [a] => ectx.emit_expr(a, ptys.first()),
                xs => format!(
                    "({})",
                    xs.iter()
                        .enumerate()
                        .map(|(i, a)| ectx.emit_expr(a, ptys.get(i)))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            };
            let r = ectx.emit_expr(&hb.result, Some(&rty));
            let _ = writeln!(
                hook_init,
                "    __kayo_hooks_owned.{}.{}_entries.push(({key}, {r}));",
                bare_ident(&hb.hook.to_ascii_lowercase()),
                hb.op
            );
        }
    }
    let mut ext_bind = String::new();
    for h in core.hooks.iter().filter(|h| h.generic_params.is_empty()) {
        let _ = writeln!(
            ext_bind,
            "    __kayo_hooks_owned.{}.__ext_dispatch = KayoExtHookSlot(__ext_cb);",
            bare_ident(&h.name.to_ascii_lowercase())
        );
    }
    hook_init.push_str(&ext_bind);
    hook_init.push_str("    let __kayo_hooks = &__kayo_hooks_owned;\n");
    let body = ectx.emit_expr(&test.body, None);
    let _ = writeln!(
        out,
        "fn {fn_name}_result(__ext_cb: Option<KayoExtHookFn>, __kayo_hooks: &__KayoHooks) -> Result<String, &'static str> {{\n{hook_init}    let __res = {body};\n    Ok(format!(\"finished:{{}}\", __res.kayo_canon()))\n}}\n\nfn {fn_name}(__ext_cb: Option<KayoExtHookFn>) -> String {{\n    let hooks = __KayoHooks::__evaluation_with_limits({}, {}, {});\n    {fn_name}_result(__ext_cb, &hooks).unwrap_or_else(|code| hooks.__format_err(code))\n}}\n",
        limits.call_fuel, limits.call_depth, limits.machine_steps
    );
}

fn emit_test_main(out: &mut String, core: &CoreProgram, ctx: &TypeCtx) {
    let Some(test) = core.tests.first() else {
        return;
    };
    emit_single_test_body(out, "__kayo_test_body", test, core, ctx, NormativeLimits::DEFAULT);
    out.push_str(
        "pub fn __kayo_test_main_with_ext(__ext_cb: Option<KayoExtHookFn>) -> String {\n    __kayo_test_body(__ext_cb)\n}\n\npub fn __kayo_test_main() -> String {\n    __kayo_test_main_with_ext(None)\n}\n",
    );
}

#[cfg(test)]
mod tests {
    use super::{
        NATIVE_LIB_HEADER, TypeCtx, emit_batch_native_lib, emit_law, emit_lib_rs, emit_shard_lib,
    };
    use crate::lang::compare::{
        CanonicalOutcome, CompareLeg, RefusalPhase, evaluate_batch_with_limits,
        evaluate_core_leg_batch_with_hooks,
    };
    use crate::lang::core_eval::NormativeLimits;
    use crate::lang::stdlib_pure::{BYTES_ALLOC_LIMIT_REASON, MAX_BYTES_ALLOC, MAX_LIST_ALLOC};
    use std::collections::BTreeMap;

    #[test]
    fn shard_hoists_crate_attributes_and_keeps_the_stub_gates_per_module() {
        let core = crate::lang::elaborate_spec("const K: U8 = 1; test t { K }").expect("valid spec");
        let lib = emit_lib_rs(&core, &core.semantic_digest);
        let shard = emit_shard_lib(&[&lib, &lib]).expect("emitted libraries");
        let (root, modules) = shard.split_once("pub mod __kayo_case_0 {").expect("first module");
        assert!(root.starts_with("#![no_std]\n#![forbid(unsafe_code)]\n"), "{root}");
        assert!(!modules.contains("#!["));
        assert!(modules.contains("pub mod __kayo_case_1 {"));
        assert_eq!(modules.matches("macro_rules! todo {").count(), 2);
        assert_eq!(modules.matches("macro_rules! unimplemented {").count(), 2);
        assert!(lib.starts_with(NATIVE_LIB_HEADER));
        assert_eq!(emit_shard_lib(&[&lib, "fn main() {}"]), None);
    }

    #[test]
    fn runs_law_is_vacuous_below_two_steps() {
        let core = crate::lang::elaborate_spec(
            "machine C { tapes { n: U64 } rule tick { n: x => x + 1, } }
             law grows: forall [first, mid @ .., last] in C::runs.
                 first.tapes.n <= last.tapes.n && List::len(mid) >= 0;",
        )
        .expect("valid spec");
        let mut out = String::new();
        emit_law(&mut out, &core.laws[0], &TypeCtx::from_core(&core));
        assert!(out.contains("if __n < 2 { return Ok(true); }"), "{out}");
        assert!(!out.contains("__n == 0"), "{out}");
        assert!(
            !out.contains("_mid.steps()"),
            "runs mid slice is a Vec<Step>, not a Trace wrapper:\n{out}"
        );
    }

    fn assert_emits(decls: &str, expected: &[&str]) {
        let src = format!(
            "struct Theory {{ flag: Bool, hooks: Map<Str, Int>, rules: List<Int> }}\n{decls}"
        );
        let core = crate::lang::elaborate_spec(&src).expect("valid spec");
        let out = emit_batch_native_lib(&core, &[]);
        for code in expected {
            assert!(out.contains(code), "missing `{code}` in:\n{out}");
        }
    }

    #[test]
    fn reads_borrow_locals_and_clone_only_the_projected_field() {
        assert_emits(
            "fn flag(th: Theory) -> Bool { th.flag }
             fn size(th: Theory) -> U64 { List::len(th.rules) }
             fn count(xs: List<Int>) -> U64 { List::len(xs) }
             fn hook(th: Theory, k: Str) -> Option<Int> { Map::get(th.hooks, k) }
             fn same(a: Theory, b: Theory) -> Bool { a.rules == b.rules }",
            &[
                "let __kayo_ret: bool = (*__v0_th).flag.clone();",
                "let __kayo_ret: u64 = ((*__v0_th).rules.len() as u64);",
                "let __kayo_ret: u64 = ((*__v0_xs).len() as u64);",
                "__kayo_map_get(&(*__v0_th).hooks, &(*__v1_k));",
                "let __kayo_ret: bool = (((*__v0_a).rules) == ((*__v1_b).rules));",
            ],
        );
    }

    #[test]
    fn struct_update_clones_only_the_retained_fields() {
        assert_emits(
            "fn enable(th: Theory) -> Theory { new Theory { ..th, flag: true } }",
            &[
                "fn __kayo_fn_enable(mut __v0_th: KUser_Theory, ",
                "KUser_Theory { flag: __t0_field, ..__v0_th }",
            ],
        );
        assert_emits(
            "fn enable(th: Theory, on: Bool) -> Theory {
                 if on { new Theory { ..th, flag: true } } else { new Theory { flag: false, hooks: Map::empty(), rules: [] } }
             }",
            &["KUser_Theory { flag: __t0_field, hooks: (*__v0_th).hooks.clone(), rules: (*__v0_th).rules.clone() }"],
        );
    }

    #[test]
    fn read_only_params_are_borrowed_through_the_call_stack() {
        assert_emits(
            "fn leaf(th: Theory, n: Int) -> Bool { th.flag && n > 0 }
             fn mid(th: Theory, n: Int) -> Bool { leaf(th, n) || leaf(th, n + 1) }
             fn top(th: Theory) -> Bool { mid(new Theory { ..th, flag: true }, 1) && mid(th, 2) }",
            &[
                "fn __kayo_fn_leaf(__v0_th: &KUser_Theory, mut __v1_n: KayoInt, __kayo_hooks",
                "fn __kayo_fn_mid(__v0_th: &KUser_Theory, mut __v1_n: KayoInt, __kayo_hooks",
                "__kayo_fn_leaf(&(*__v0_th), ",
                "__kayo_fn_mid(&(*__v0_th), ",
                "__kayo_fn_mid(&({ let __t0_field = true; KUser_Theory { flag: __t0_field, hooks: ",
                "pub fn mid(th: KUser_Theory, n: KayoInt) -> bool { __kayo_fn_mid(&th, n, ",
            ],
        );
    }

    #[test]
    fn recursive_accumulators_stay_owned_and_are_moved() {
        assert_emits(
            "partial fn go(xs: List<Int>, n: U64, acc: List<Int>) -> List<Int> {
                 match List::get(xs, n) {
                     Option::Some(x) => if x > 0 { go(xs, n + 1, List::push(acc, x)) } else { skip(xs, n + 1, acc) },
                     Option::None => acc,
                 }
             }
             partial fn skip(xs: List<Int>, n: U64, acc: List<Int>) -> List<Int> { go(xs, n, acc) }",
            &[
                "fn __kayo_fn_go(mut __v0_xs: Vec<KayoInt>, mut __v1_n: u64, mut __v2_acc: Vec<KayoInt>, __kayo_hooks",
                "fn __kayo_fn_skip(mut __v0_xs: Vec<KayoInt>, mut __v1_n: u64, mut __v2_acc: Vec<KayoInt>, __kayo_hooks",
                "__kayo_list_push(__v2_acc, ",
                "__kayo_fn_go(__v0_xs, __v1_n, __v2_acc, __kayo_hooks)",
            ],
        );
    }

    #[test]
    fn an_argument_is_not_moved_while_the_same_call_borrows_it() {
        assert_emits(
            "fn size(xs: List<Int>, ys: List<Int>) -> List<Int> { if List::len(xs) > 0 { ys } else { ys } }
             fn both(xs: List<Int>) -> List<Int> { let ys = xs ++ xs; size(ys, ys) }",
            &[
                "fn __kayo_fn_size(__v0_xs: &Vec<KayoInt>, mut __v1_ys: Vec<KayoInt>, __kayo_hooks",
                "__kayo_fn_size(&__v1_ys, (__v1_ys).clone(), __kayo_hooks)",
            ],
        );
    }

    #[test]
    fn folds_borrow_the_list_and_move_the_accumulator() {
        assert_emits(
            "fn copy(xs: List<Int>) -> List<Int> { List::fold(xs, [], |acc, x| List::push(acc, x)) }
             fn extend(th: Theory, xs: List<Int>) -> Theory {
                 List::fold(xs, th, |acc, x| new Theory { ..acc, rules: List::push(acc.rules, x) })
             }
             fn twice(xs: List<Int>) -> List<Int> {
                 List::fold(xs, xs, |acc, x| if List::len(acc) == 0 { acc } else { acc ++ acc })
             }",
            &[
                "let __t0_items = (*__v0_xs).iter();",
                "for __v2_x in __t0_items { __kayo_hooks.__charge_call()?; __v1_acc = __kayo_list_push(__v1_acc, ((*__v2_x)).clone());",
                "fn __kayo_fn_extend(mut __v0_th: KUser_Theory, __v1_xs: &Vec<KayoInt>, ",
                "let __t0_field = __kayo_list_push(__v2_acc.rules, ((*__v3_x)).clone()); KUser_Theory { rules: __t0_field, ..__v2_acc }",
                "{ __v1_acc } else { __kayo_list_concat((__v1_acc).clone(), __v1_acc)? }",
            ],
        );
    }

    #[test]
    fn fold_list_is_evaluated_outside_the_accumulator_scope() {
        assert_emits(
            "fn total(acc: List<Int>) -> Int { List::fold(acc, 0, |acc, x| acc + x) }",
            &["let __t0_items = (*__v0_acc).iter(); let mut __v1_acc = "],
        );
    }

    fn run_at_limits(
        leg: CompareLeg,
        core: &crate::lang::core_ir::CoreProgram,
        limits: &[NormativeLimits],
    ) -> Vec<CanonicalOutcome> {
        let tests = vec![&core.tests[0]; limits.len()];
        let timeout = std::time::Duration::from_secs(60);
        evaluate_batch_with_limits(leg, core, &tests, &BTreeMap::new(), timeout, limits)
    }

    fn call_fuel_exhausted() -> CanonicalOutcome {
        CanonicalOutcome::Incomplete {
            reason: "call-fuel-exhausted".into(),
        }
    }

    #[test]
    fn fold_fuel_matches_core_eval_at_every_limit() {
        let core = crate::lang::elaborate_spec(
            "fn id(y: Int) -> Int { y }
             fn nest(xs: List<Int>) -> Int {
                 List::fold(xs, 0, |a, x| a + List::fold(xs, 0, |b, y| b + id(y)))
             }
             test t { nest([1, 2, 3]) }",
        )
        .expect("valid spec");
        let used = 1 + 3 * (1 + 3 * 2);
        let limits: Vec<_> = (0..=used)
            .map(|call_fuel| NormativeLimits {
                call_fuel,
                ..NormativeLimits::DEFAULT
            })
            .collect();
        let native = run_at_limits(CompareLeg::Native, &core, &limits);
        assert_eq!(native, run_at_limits(CompareLeg::CoreEval, &core, &limits));
        let (last, exhausted) = native.split_last().expect("one row per limit");
        assert!(exhausted.iter().all(|o| *o == call_fuel_exhausted()), "{native:?}");
        assert!(matches!(last, CanonicalOutcome::Finished { .. }), "{last:?}");
    }

    #[test]
    fn nested_folds_over_2048_elements_exhaust_call_fuel_quickly() {
        let core = crate::lang::elaborate_spec(
            "fn blowup() -> Int {
                 let xs: List<Int> = List::fold([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1], |a, i| a ++ a);
                 List::fold(xs, 0, |a, x| a + List::fold(xs, 0, |b, y| b + y))
             }
             test t { blowup() }",
        )
        .expect("valid spec");
        let limits = [NormativeLimits::DEFAULT];
        let exhausted = [call_fuel_exhausted()];
        assert_eq!(run_at_limits(CompareLeg::CoreEval, &core, &limits), exhausted);
        assert_eq!(run_at_limits(CompareLeg::Native, &core, &limits), exhausted);
        let started = std::time::Instant::now();
        assert_eq!(run_at_limits(CompareLeg::Native, &core, &limits), exhausted);
        let elapsed = started.elapsed();
        assert!(elapsed < std::time::Duration::from_millis(500), "{elapsed:?}");
    }

    #[test]
    fn machine_hook_binds_precede_outer_hooks() {
        let core = crate::lang::elaborate_spec(
            "effect Crypto { fn hash(x: U64) -> U64; }
             machine C [Crypto] { tapes { h: U64 } rule mix { h: x => Crypto::hash(x), } }
             test t { C::init({ h: 1 }) with { Crypto::hash(1) => 20, Crypto::hash(2) => 30 } }",
        )
        .expect("valid spec");
        let tests: Vec<_> = core.tests.iter().collect();
        let out = emit_batch_native_lib(&core, &tests);
        let first = out.find(".hash_entries.insert(0, (").expect("first bind is prepended");
        let second = out.find(".hash_entries.insert(1, (").expect("second bind follows it");
        assert!(first < second, "{out}");
        assert!(!out.contains(".hash_entries.push("), "{out}");
    }

    fn lib(src: &str) -> String {
        let core = crate::lang::elaborate_spec(src).expect("valid spec");
        emit_lib_rs(&core, &core.semantic_digest)
    }

    fn signature<'a>(out: &'a str, inner_fn: &str) -> &'a str {
        let at = out
            .find(&format!("fn {inner_fn}("))
            .unwrap_or_else(|| panic!("`{inner_fn}` emitted:\n{out}"));
        out[at..].lines().next().expect("signature line")
    }

    #[test]
    fn self_tail_calls_loop_and_only_tail_calls_do() {
        let out = lib(
            "#[decreases(n)] fn count(n: Int, acc: Int) -> Int { if n > 0 { count(n - 1, acc + 1) } else { acc } }
             #[decreases(n)] fn fact(n: Int) -> Int requires n >= 0 { if n == 0 { 1 } else { n * fact(n - 1) } }",
        );
        assert_eq!(out.matches("continue '__kayo_tail;").count(), 1, "{out}");
        assert!(out.contains("__kayo_prev_dec = Some("), "{out}");
        assert_eq!(out.matches("'__kayo_tail: loop {").count(), 1, "{out}");
        assert!(out.matches("__kayo_hooks.__enter_call()?").count() >= 2, "{out}");
        assert!(out.contains("\"__kayo_incomplete:call-depth-limit\""), "{out}");
        assert!(out.contains("\"__kayo_incomplete:call-fuel-exhausted\""), "{out}");
    }

    #[test]
    fn parameters_are_hygienic_and_reserved_spellings_refused() {
        let out = lib("fn add(n: Int, acc: Int) -> Int { n + acc }");
        let sig = signature(&out, "__kayo_fn_add");
        assert!(sig.contains("mut __v"), "{sig}");
        assert!(!sig.contains("mut n:") && !sig.contains("mut acc:"), "{sig}");
        // The public wrapper keeps the source names.
        assert!(out.contains("pub fn add(n: "), "{out}");

        assert!(super::is_emitter_reserved("__v1_x"));
        assert!(super::is_emitter_reserved("__t0"));
        assert!(!super::is_emitter_reserved("__v"));
        assert!(!super::is_emitter_reserved("__value"));
        let core = crate::lang::elaborate_spec("fn f(__v1_x: Int) -> Int { __v1_x }");
        if let Ok(core) = core {
            let err = super::check_native_idents(&core).expect_err("reserved spelling");
            assert!(err.starts_with("native-ident-collision:"), "{err}");
        }
    }

    #[test]
    fn machine_declares_its_own_state_enum() {
        let out = lib(
            "machine Sub {
                 tapes { n: U8 }
                 states { Idle, Busy, }
                 rule go: Idle -> Busy { n: x => x + 2, }
             }",
        );
        assert!(out.contains("pub enum SubState"), "{out}");
        assert!(!out.contains("pub type SubState ="), "{out}");
        assert!(out.contains("pub fn resume("), "{out}");
    }

    fn outcomes(src: &str, leg: CompareLeg) -> Vec<CanonicalOutcome> {
        let core = crate::lang::elaborate_spec(src).expect("valid spec");
        let tests: Vec<_> = core.tests.iter().collect();
        evaluate_core_leg_batch_with_hooks(leg, &core, &tests, &BTreeMap::new())
    }

    fn assert_parity(src: &str, expected: &[&str]) {
        let expected: Vec<_> = expected
            .iter()
            .map(|value| CanonicalOutcome::Finished {
                value: (*value).to_owned(),
            })
            .collect();
        assert_eq!(outcomes(src, CompareLeg::CoreEval), expected, "CoreEval");
        assert_eq!(outcomes(src, CompareLeg::Native), expected, "Native");
    }

    #[test]
    fn variant_fields_named_out_do_not_shadow_the_json_buffer() {
        assert_parity(
            "enum E { V { out: U64 } }
             fn get(e: E) -> U64 { match e { E::V { out } => out } }
             test t { get(E::V { out: 7 }) }",
            &["int(7)"],
        );
    }

    #[test]
    fn state_fields_named_out_do_not_shadow_the_json_buffer() {
        assert_parity(
            "machine M {
                 states { Idle, Busy { out: U8 } }
                 tapes { n: U8 }
                 rule go: Idle -> Busy { out: 3 } { n: x => x + 1 }
             }
             test t { M::init({ n: 1 }).last.tapes.n }",
            &["int(1)"],
        );
    }

    #[test]
    fn user_fn_named_drop_does_not_capture_the_depth_guard_release() {
        assert_parity(
            "#[decreases(n)] fn count(n: Int, acc: Int) -> Int { if n > 0 { count(n - 1, acc + 1) } else { acc } }
             fn drop(x: U64) -> U64 { x + 1 }
             test plain { drop(1) }
             test tail { count(3, 0) }",
            &["int(2)", "int(3)"],
        );
    }

    #[test]
    fn trace_operands_concatenate_as_step_lists() {
        assert_parity(
            "machine C { tapes { n: U64 } rule tick { n: x => x + 1 } where { requires x < 2; } }
             query both(a: Trace<C>, b: Trace<C>) -> U64 { List::len(a ++ b) }
             query twice(a: Trace<C>) -> U64 { List::len(a ++ a ++ a) }
             query qualified(a: Trace<C>, b: Trace<C>) -> U64 { List::len(List::concat(a, b)) }
             test t { both(C::run({ n: 0 }), C::init({ n: 0 })) }
             test u { twice(C::run({ n: 0 })) }
             test v { List::len(C::run({ n: 0 }) ++ C::run({ n: 1 })) }
             test w { qualified(C::run({ n: 0 }), C::init({ n: 0 })) }",
            &["int(4)", "int(9)", "int(5)", "int(4)"],
        );
    }

    #[test]
    fn tuple_state_patterns_type_their_integer_literals() {
        assert_parity(
            "machine M {
                 states { Start, Ready(U8) }
                 tapes { n: U8 }
                 rule go: Start -> Ready(3) { n: x => x + 1 }
             }
             query at(t: Trace<M>) -> U8 {
                 match t.last.state { M::Ready(2) => 20, M::Ready(3) => 30, _ => 0 }
             }
             test t { at(M::run({ n: 1 })) }",
            &["int(30)"],
        );
    }

    #[test]
    fn trace_equality_ignores_the_installed_hooks() {
        assert_parity(
            "effect Crypto { fn hash(x: U64) -> U64; }
             machine C [Crypto] { tapes { h: U64 } rule mix() { h: x => Crypto::hash(x) } }
             query same(a: Trace<C>, b: Trace<C>) -> Bool { a == b }
             test hooks {
                 same(C::init({ h: 1 }) with { Crypto::hash(1) => 20 }, C::init({ h: 1 }) with { Crypto::hash(1) => 30 })
             }
             test steps { same(C::init({ h: 1 }), C::init({ h: 2 })) }",
            &["bool(true)", "bool(false)"],
        );
    }

    const HOOK_SCOPE_MACHINE: &str = "effect H { fn read(k: Int) -> Int; }
         machine M [H] {
             states { Start, Wait, terminal Done }
             tapes { x: Int }
             rule go: Start -> Wait { x: v => v + H::read(1) }
             rule feed(k: Int): Wait -> Done { x: v => v + k + H::read(1) }
         }
         query rd(k: Int) -> Int { H::read(k) }
         query adv(t: Trace<M>) -> Int { t.resume().last.tapes.x }
         query adv_feed(t: Trace<M>) -> Int { t.feed(10).last.tapes.x }
         ";

    fn assert_hook_scope(tests: &str, expected: &[&str]) {
        assert_parity(&format!("{HOOK_SCOPE_MACHINE}{tests}"), expected);
    }

    fn assert_hook_scope_refused(tests: &str, code: &str) {
        let src = format!("{HOOK_SCOPE_MACHINE}{tests}");
        let expected = [CanonicalOutcome::Refused {
            code: code.to_owned(),
            phase: RefusalPhase::Runtime,
        }];
        assert_eq!(outcomes(&src, CompareLeg::CoreEval), expected, "CoreEval");
        assert_eq!(outcomes(&src, CompareLeg::Native), expected, "Native");
    }

    #[test]
    fn tape_initializers_read_the_local_hooks() {
        assert_hook_scope(
            "test init with { H::read(1) => 3 } {
                 let i = M::init({ x: H::read(1) }) with { H::read(1) => 7 }; i.first.tapes.x
             }
             test run with { H::read(1) => 3 } {
                 let r = M::run({ x: H::read(1) }) with { H::read(1) => 7 }; r.last.tapes.x
             }
             test through_query with { H::read(1) => 3 } {
                 let i = M::init({ x: rd(1) }) with { H::read(1) => 7 }; i.first.tapes.x
             }",
            &["int(7)", "int(14)", "int(7)"],
        );
    }

    #[test]
    fn handle_arm_arguments_read_the_local_hooks() {
        assert_hook_scope(
            "test direct with { H::read(1) => 3 } {
                 let r = M::run({ x: 0 }) handle { Wait => feed(H::read(1)) } with { H::read(1) => 7 };
                 r.last.tapes.x
             }
             test through_query with { H::read(1) => 3 } {
                 let r = M::run({ x: 0 }) handle { Wait => feed(rd(1)) } with { H::read(1) => 7 };
                 r.last.tapes.x
             }",
            &["int(21)", "int(21)"],
        );
    }

    #[test]
    fn nested_hook_overrides_extend_the_enclosing_local_hooks() {
        assert_hook_scope(
            "test in_tape with { H::read(1) => 3, H::read(2) => 5 } {
                 let o = M::init({ x: {
                     let i = M::init({ x: H::read(1) + H::read(2) }) with { H::read(1) => 100 };
                     i.first.tapes.x
                 } }) with { H::read(1) => 7, H::read(2) => 20 };
                 o.first.tapes.x
             }
             test in_handle_arm with { H::read(1) => 3, H::read(2) => 5 } {
                 let r = M::run({ x: 0 }) handle { Wait => feed({
                     let i = M::init({ x: H::read(1) + H::read(2) }) with { H::read(1) => 100 };
                     i.first.tapes.x
                 }) } with { H::read(1) => 7, H::read(2) => 20 };
                 r.last.tapes.x
             }",
            &["int(120)", "int(134)"],
        );
    }

    #[test]
    fn local_hooks_do_not_outlive_their_init_or_run() {
        assert_hook_scope(
            "test resume with { H::read(1) => 3 } {
                 let i = M::init({ x: 0 }) with { H::read(1) => 7 }; i.resume().last.tapes.x
             }
             test input_rule with { H::read(1) => 3 } {
                 let i = M::init({ x: 0 }) with { H::read(1) => 7 }; i.resume().feed(10).last.tapes.x
             }
             test after_run with { H::read(1) => 3 } {
                 let r = M::run({ x: 0 }) with { H::read(1) => 7 }; r.feed(10).last.tapes.x
             }",
            &["int(3)", "int(16)", "int(20)"],
        );
        assert_hook_scope_refused(
            "test unbound {
                 let i = M::init({ x: 0 }) with { H::read(1) => 7 }; i.resume().last.tapes.x
             }",
            "hook-unbound",
        );
    }

    #[test]
    fn trace_methods_use_the_hooks_of_the_calling_scope() {
        assert_hook_scope(
            "test resume with { H::read(1) => 3 } {
                 let t = M::init({ x: 0 });
                 let o = M::init({ x: adv(t) }) with { H::read(1) => 7 };
                 o.first.tapes.x
             }
             test input_rule with { H::read(1) => 3 } {
                 let t = M::run({ x: 0 });
                 let o = M::init({ x: adv_feed(t) }) with { H::read(1) => 7 };
                 o.first.tapes.x
             }",
            &["int(7)", "int(20)"],
        );
    }

    #[test]
    fn hook_binds_are_evaluated_before_tape_initializers() {
        assert_hook_scope_refused(
            "test t { let i = M::init({ x: 1 / 0 }) with { H::read(1) => H::read(9) }; i.first.tapes.x }",
            "hook-unbound",
        );
    }

    #[test]
    fn hook_binds_read_the_enclosing_hooks_and_the_first_duplicate_wins() {
        assert_hook_scope(
            "test independent with { H::read(2) => 4 } {
                 let r = M::run({ x: 0 }) with { H::read(2) => 7, H::read(1) => H::read(2) };
                 r.last.tapes.x
             }
             test duplicate with { H::read(1) => 3 } {
                 let r = M::run({ x: 0 }) with { H::read(1) => 7, H::read(1) => 8 };
                 r.last.tapes.x
             }",
            &["int(4)", "int(7)"],
        );
    }

    #[test]
    fn concatenation_over_the_allocation_cap_is_incomplete() {
        let over = CanonicalOutcome::Incomplete {
            reason: BYTES_ALLOC_LIMIT_REASON.to_owned(),
        };
        let cap = MAX_BYTES_ALLOC;
        let doublings = |cap: usize| (cap + 1).next_power_of_two().ilog2();
        let bytes = doublings(cap);
        let src = format!(
            r#"#[decreases(n)] fn dbl(n: Int, s: Str) -> Str requires n >= 0 {{ if n == 0 {{ s }} else {{ dbl(n - 1, s ++ s) }} }}
             #[decreases(n)] fn qdbl(n: Int, s: Str) -> Str requires n >= 0 {{ if n == 0 {{ s }} else {{ qdbl(n - 1, Str::concat(s, s)) }} }}
             fn half() -> Bytes {{ Bytes::zeros({half}) }}
             test bytes_at_cap {{ Bytes::len(half() ++ half()) }}
             test bytes_op {{ Bytes::len(half() ++ half() ++ Bytes::zeros(1)) }}
             test bytes_fn {{ Bytes::len(Bytes::concat(Bytes::zeros({cap}), Bytes::zeros(1))) }}
             test str_at_cap {{ Str::len(dbl({at}, "a")) }}
             test str_op {{ Str::len(dbl({bytes}, "a")) }}
             test str_fn {{ Str::len(qdbl({bytes}, "a")) }}"#,
            half = cap / 2,
            at = bytes - 1,
        );
        let at_cap = CanonicalOutcome::Finished {
            value: format!("int({cap})"),
        };
        let expected = [&at_cap, &over, &over, &at_cap, &over, &over].map(Clone::clone);
        assert_eq!(outcomes(&src, CompareLeg::CoreEval), expected);
        assert_eq!(outcomes(&src, CompareLeg::Native), expected);

        let lists = doublings(MAX_LIST_ALLOC);
        let src = format!(
            "#[decreases(n)] fn dbl(n: Int, s: List<Bool>) -> List<Bool> requires n >= 0 {{ if n == 0 {{ s }} else {{ dbl(n - 1, s ++ s) }} }}
             #[decreases(n)] fn qdbl(n: Int, s: List<Bool>) -> List<Bool> requires n >= 0 {{ if n == 0 {{ s }} else {{ qdbl(n - 1, List::concat(s, s)) }} }}
             test small {{ List::len(dbl(3, [true])) }}
             test op {{ List::len(dbl({lists}, [true])) }}
             test qualified {{ List::len(qdbl({lists}, [true])) }}"
        );
        let small = CanonicalOutcome::Finished {
            value: "int(8)".to_owned(),
        };
        let expected = [&small, &over, &over].map(Clone::clone);
        assert_eq!(outcomes(&src, CompareLeg::CoreEval), expected);
        assert_eq!(outcomes(&src, CompareLeg::Native), expected);
    }

    const NODE: &str = "struct Node { v: Int, next: Option<Node> }
        fn leaf(v: Int) -> Node { new Node { v: v, next: Option::None } }
        fn cons(v: Int, n: Node) -> Node { new Node { v: v, next: Option::Some(n) } }
        fn head(o: Option<Node>) -> Int { match o { Option::Some(n) => n.v, Option::None => 0 } }";

    fn assert_node_parity(decls: &str, expected: &[&str]) {
        assert_parity(&format!("{NODE}\n{decls}"), expected);
    }

    const LEAF_2: &str = "struct(Node{next: none, v: int(2)})";
    const LIST_1_2: &str =
        "struct(Node{next: some(struct(Node{next: none, v: int(2)})), v: int(1)})";
    const LIST_9_2: &str =
        "struct(Node{next: some(struct(Node{next: none, v: int(2)})), v: int(9)})";

    #[test]
    fn direct_recursive_struct_matches_core_eval() {
        assert_node_parity("test t { cons(1, leaf(2)) }", &[LIST_1_2]);
        let out = lib(NODE);
        assert!(out.contains("    pub next: Box<Option<KUser_Node>>,"), "{out}");
        assert!(out.contains("    pub v: KayoInt,"), "{out}");
    }

    #[test]
    fn mutual_recursive_structs_match_core_eval() {
        let src = "struct A { v: Int, b: Option<B> }
             struct B { a: A }
             fn mk() -> A {
                 new A { v: 1, b: Option::Some(new B { a: new A { v: 2, b: Option::None } }) }
             }
             fn inner(x: A) -> Int { match x.b { Option::Some(b) => b.a.v, Option::None => 0 } }
             test project { inner(mk()) }
             test whole { mk() }";
        assert_parity(
            src,
            &[
                "int(2)",
                "struct(A{b: some(struct(B{a: struct(A{b: none, v: int(2)})})), v: int(1)})",
            ],
        );
        let out = lib(src);
        assert!(out.contains("    pub b: Box<Option<KUser_B>>,"), "{out}");
        assert!(out.contains("    pub a: Box<KUser_A>,"), "{out}");
    }

    #[test]
    fn recursive_struct_fields_project_by_value() {
        assert_node_parity(
            "struct Pair { l: Option<Pair>, r: Option<Pair>, xs: List<Int> }
             fn twice(n: Node) -> Int { head(n.next) + head(n.next) }
             fn last_read(v: Int) -> Option<Node> { let n = cons(v, leaf(2)); n.next }
             fn siblings(v: Int) -> (Option<Node>, Int) { let n = cons(v, leaf(2)); (n.next, n.v) }
             fn parts() -> (Option<Pair>, (List<Int>, Option<Pair>)) {
                 let p = new Pair { l: Option::None, r: Option::None, xs: [3] };
                 (p.l, (p.xs, p.r))
             }
             test borrowed { twice(cons(1, leaf(2))) }
             test owned { last_read(1) }
             test temporary { cons(1, leaf(2)).next }
             test sibling { siblings(1) }
             test several { parts() }",
            &[
                "int(4)",
                &format!("some({LEAF_2})"),
                &format!("some({LEAF_2})"),
                &format!("tuple(some({LEAF_2}), int(1))"),
                "tuple(none, tuple(list([int(3)]), none))",
            ],
        );
    }

    #[test]
    fn nested_boxed_projections_move_out() {
        assert_parity(
            "struct A { v: Int, w: W }
             struct W { h: H }
             struct H { a: Option<A>, tag: Str }
             fn deep(s: Str) -> (Option<A>, Str) {
                 let a = new A { v: 1, w: new W { h: new H { a: Option::None, tag: s } } };
                 (a.w.h.a, a.w.h.tag)
             }
             fn borrowed(a: A) -> (Str, Str) { (a.w.h.tag, a.w.h.tag) }
             test t { deep(\"x\") }
             test u { borrowed(new A { v: 1, w: new W { h: new H { a: Option::None, tag: \"y\" } } }) }",
            &[
                "tuple(none, str(\"x\"))",
                "tuple(str(\"y\"), str(\"y\"))",
            ],
        );
    }

    #[test]
    fn recursive_struct_updates_match_core_eval() {
        assert_node_parity(
            "fn moved(n: Node) -> Node { new Node { ..n, v: 9 } }
             fn reused(n: Node) -> (Node, Int) { (new Node { ..n, v: 9 }, n.v) }
             fn wrapped(n: Node) -> Node { new Node { ..n, next: Option::Some(n) } }
             fn same_next(n: Node) -> Node { new Node { ..n, next: n.next } }
             fn cut() -> Node { new Node { ..cons(2, leaf(5)), next: Option::None } }
             fn retained() -> Node { new Node { ..cons(1, leaf(2)), v: 9 } }
             test a { moved(cons(1, leaf(2))) }
             test b { reused(cons(1, leaf(2))) }
             test c { wrapped(leaf(2)) }
             test d { same_next(cons(1, leaf(2))) }
             test e { cut() }
             test f { retained() }",
            &[
                LIST_9_2,
                &format!("tuple({LIST_9_2}, int(1))"),
                "struct(Node{next: some(struct(Node{next: none, v: int(2)})), v: int(2)})",
                LIST_1_2,
                LEAF_2,
                LIST_9_2,
            ],
        );
    }

    #[test]
    fn recursive_struct_patterns_match_core_eval() {
        assert_node_parity(
            "fn short(n: Node) -> Option<Node> { match n { Node { next, .. } => next } }
             fn nested(n: Node) -> Int {
                 match n {
                     Node { next: Option::Some(Node { v, .. }), .. } => v,
                     Node { next: Option::None, v } => v + 100,
                 }
             }
             fn bound(n: Node) -> Int { let Node { next, v } = n; head(next) + v }
             fn is_leaf(n: Node) -> Bool { n is Node { next: Option::None, .. } }
             test a { short(cons(1, leaf(2))) }
             test b { nested(cons(1, leaf(2))) }
             test c { nested(leaf(2)) }
             test d { bound(cons(1, leaf(2))) }
             test e { is_leaf(leaf(2)) }
             test f { is_leaf(cons(1, leaf(2))) }",
            &[
                &format!("some({LEAF_2})"),
                "int(2)",
                "int(102)",
                "int(3)",
                "bool(true)",
                "bool(false)",
            ],
        );
    }

    #[test]
    fn recursive_structs_compare_and_order_like_core_eval() {
        assert_node_parity(
            "test eq { cons(1, leaf(2)) == cons(1, leaf(2)) }
             test ne { cons(1, leaf(2)) == leaf(1) }
             test order { Set::insert(Set::insert(Set::empty(), leaf(1)), cons(1, leaf(2))) }",
            &[
                "bool(true)",
                "bool(false)",
                &format!("set({{{LIST_1_2}, struct(Node{{next: none, v: int(1)}})}})"),
            ],
        );
    }

    #[test]
    fn cycles_closed_by_a_type_argument_are_boxed() {
        let src = "enum G<T> { A(T), B }
             struct W<T> { inner: Option<T> }
             struct Node { v: Int, g: G<Node> }
             struct Tree { v: Int, w: W<Tree> }
             fn node() -> Node { new Node { v: 1, g: G::A(new Node { v: 2, g: G::B }) } }
             fn tree() -> Tree {
                 let t = new Tree { v: 4, w: new W { inner: Option::None } };
                 new Tree { v: 3, w: new W { inner: Option::Some(t) } }
             }
             test a { match node().g { G::A(n) => n.v, G::B => 0 } }
             test b { match tree().w.inner { Option::Some(t) => t.v, Option::None => 0 } }";
        assert_parity(src, &["int(2)", "int(4)"]);
        let out = lib(src);
        assert!(out.contains("    pub g: Box<KUser_G<KUser_Node>>,"), "{out}");
        assert!(out.contains("    pub w: Box<KUser_W<KUser_Tree>>,"), "{out}");
        assert!(out.contains("    pub inner: Option<T>,"), "{out}");
    }

    #[test]
    fn struct_fields_off_uncut_cycles_stay_unboxed() {
        let src = "struct A { v: Int, e: E }
             enum E { X(A), Y }
             struct Page<T> { items: List<T> }
             struct Doc { kids: Page<Doc> }
             struct Tree { kids: List<Tree> }
             struct Holder { t: Tree, a: A }
             fn mk() -> A { new A { v: 1, e: E::X(new A { v: 2, e: E::Y }) } }
             test t { match mk().e { E::X(a) => a.v, E::Y => 0 } }";
        let out = lib(src);
        for line in [
            "    pub e: KUser_E,",
            "    X(Box<KUser_A>),",
            "    pub items: Vec<T>,",
            "    pub kids: KUser_Page<KUser_Doc>,",
            "    pub kids: Vec<KUser_Tree>,",
            "    pub t: KUser_Tree,",
            "    pub a: KUser_A,",
        ] {
            assert!(out.contains(line), "missing `{line}` in:\n{out}");
        }
        assert_parity(src, &["int(2)"]);
    }

    #[test]
    fn recursive_struct_json_reads_through_the_box() {
        use crate::lang::native_runner::{NativeJsonOutcome, NativeJsonSession};
        use crate::lang::val::{StructVal, Val};

        let node = |v: i128, next: Val| {
            Val::Struct(std::sync::Arc::new(StructVal {
                name: "Node".to_owned(),
                fields: BTreeMap::from([
                    ("v".to_owned(), Val::Z(kayo_native_rt::KayoInt::from_i128(v))),
                    ("next".to_owned(), next),
                ]),
            }))
        };
        let arg = node(1, Val::Some(Box::new(node(2, Val::None))));
        let src = format!("{NODE}\nfn bump(n: Node) -> Node {{ new Node {{ ..n, v: n.v + 8 }} }}");
        let core = crate::lang::elaborate_spec(&src).expect("valid spec");
        let session = NativeJsonSession::compile(&core).expect("compiled session");
        let outcome = session
            .invoke_fn_json("bump", &[arg], super::NormativeLimits::DEFAULT)
            .expect("invoked");
        let NativeJsonOutcome::Finished { value } = outcome else {
            panic!("expected finished outcome, got {outcome:?}");
        };
        assert_eq!(
            value,
            serde_json::json!({"next": {"next": null, "v": 2}, "v": 9})
        );
    }

    #[test]
    fn generic_recursive_structs_and_folds_match_core_eval() {
        assert_node_parity(
            "struct L<T> { v: T, next: Option<L<T>> }
             fn rest(l: L<Int>) -> Option<L<Int>> { l.next }
             fn build(xs: List<Int>) -> Node {
                 List::fold(xs, leaf(0), |acc, x| new Node { v: x, next: Option::Some(acc) })
             }
             fn relink(xs: List<Int>, n: Node) -> Node {
                 List::fold(xs, n, |acc, x| new Node { ..acc, next: acc.next, v: acc.v + x })
             }
             test generic { rest(new L { v: 1, next: Option::Some(new L { v: 2, next: Option::None }) }) }
             test fold { build([2, 1]).next }
             test update { relink([3, 5], cons(1, leaf(2))) }",
            &[
                "some(struct(L{next: none, v: int(2)}))",
                "some(struct(Node{next: some(struct(Node{next: none, v: int(0)})), v: int(2)}))",
                LIST_9_2,
            ],
        );
    }

    #[test]
    fn user_types_do_not_collide_with_rust_builtins_or_machine_types() {
        use crate::lang::native_runner::{NativeJsonOutcome, NativeJsonSession};
        use crate::lang::val::{StructVal, Val};

        let src = r#"
struct Box { x: Int, next: Option<Box> }
struct Foo__Step { n: Int }
struct DoorTrace { tag: Int }
struct Span { custom: Int }
enum E { A(Int) }
tokens Lex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar G: Lex <-> E {
    E { Num(n) <-> E::A(n); }
}
machine Door {
    tapes { n: Int }
    states { Closed, Open }
    rule open: Closed -> Open { n: x => x + 1 }
}
fn wrap_box(x: Int) -> Box {
    new Box { x: x, next: Option::Some(new Box { x: x + 1, next: Option::None }) }
}
fn mk_step(n: Int) -> Foo__Step { new Foo__Step { n: n } }
fn mk_dt(tag: Int) -> DoorTrace { new DoorTrace { tag: tag } }
fn mk_span(c: Int) -> Span { new Span { custom: c } }
test t_box { wrap_box(1) }
test t_step { mk_step(7) }
test t_dt { (mk_dt(3), Door::run({ n: 0 }).last.tapes.n) }
test t_span { mk_span(9) }
test t_grammar { G_parse_cst("42") }
"#;
        assert_parity(
            src,
            &[
                "struct(Box{next: some(struct(Box{next: none, x: int(2)})), x: int(1)})",
                "struct(Foo__Step{n: int(7)})",
                "tuple(struct(DoorTrace{tag: int(3)}), int(1))",
                "struct(Span{custom: int(9)})",
                "some(struct(Cst{ast: ctor(E::A(int(42))), span: struct(Span{col: int(1), end: int(2), line: int(1), start: int(0)}), text: str(\"42\")}))",
            ],
        );
        assert_parity(
            "struct Cst { label: Str }
             struct Vec { n: Int }
             struct String { s: Str }
             test t { (new Cst { label: \"ok\" }, (new Vec { n: 1 }, new String { s: \"hi\" })) }",
            &["tuple(struct(Cst{label: str(\"ok\")}), tuple(struct(Vec{n: int(1)}), struct(String{s: str(\"hi\")})))"],
        );

        let core = crate::lang::elaborate_spec(
            "struct Box { x: Int }
             struct Foo__Step { n: Int }
             struct DoorTrace { tag: Int }
             machine Door { tapes { n: Int } states { Closed, Open } rule open: Closed -> Open { n: x => x + 1 } }
             fn echo_box(b: Box) -> Box { b }
             fn echo_step(s: Foo__Step) -> Foo__Step { s }
             fn echo_dt(d: DoorTrace) -> DoorTrace { d }",
        )
        .expect("valid spec");
        let session = NativeJsonSession::compile(&core).expect("compiled session");
        let make = |name: &str, field: &str, v: i128| {
            Val::Struct(std::sync::Arc::new(StructVal {
                name: name.to_owned(),
                fields: BTreeMap::from([(field.to_owned(), Val::Z(kayo_native_rt::KayoInt::from_i128(v)))]),
            }))
        };
        for (fname, arg, expected) in [
            ("echo_box", make("Box", "x", 5), serde_json::json!({"x": 5})),
            ("echo_step", make("Foo__Step", "n", 8), serde_json::json!({"n": 8})),
            ("echo_dt", make("DoorTrace", "tag", 11), serde_json::json!({"tag": 11})),
        ] {
            let outcome = session
                .invoke_fn_json(fname, &[arg], super::NormativeLimits::DEFAULT)
                .expect("invoked");
            assert_eq!(
                outcome,
                NativeJsonOutcome::Finished { value: expected },
                "{fname}"
            );
        }
    }

    #[test]
    fn struct_update_evaluates_fallible_base_before_fields() {
        let src = "struct S { a: Int, b: Int }
             fn div_update(xs: List<S>, d: Int) -> S { new S { ..xs.last, a: 1 / d } }
             fn try_update(xs: List<S>, o: Option<Int>) -> Option<S> { Option::Some(new S { ..xs.first, a: o? }) }
             test empty_div { div_update([], 0) }
             test nonempty_div { div_update([new S { a: 1, b: 2 }], 0) }
             test empty_try { try_update([], Option::None) }
             test nonempty_try { try_update([new S { a: 1, b: 2 }], Option::None) }
             test ok_try { try_update([new S { a: 1, b: 2 }], Option::Some(9)) }";
        let expected = outcomes(src, CompareLeg::CoreEval);
        assert_eq!(outcomes(src, CompareLeg::Native), expected);
        assert_eq!(
            expected[0],
            CanonicalOutcome::Refused {
                code: "missing-field".to_owned(),
                phase: RefusalPhase::Runtime,
            }
        );
        assert_eq!(
            expected[2],
            CanonicalOutcome::Refused {
                code: "missing-field".to_owned(),
                phase: RefusalPhase::Runtime,
            }
        );
        assert_eq!(
            expected[3],
            CanonicalOutcome::Finished {
                value: "none".to_owned(),
            }
        );
    }

    #[test]
    fn trace_operands_work_in_list_builtins() {
        assert_parity(
            "machine C { tapes { n: U64 } rule tick { n: x => x + 1 } where { requires x < 2; } }
             test len { List::len(C::run({ n: 0 })) }
             test get { match List::get(C::run({ n: 0 }), 1) { Option::Some(s) => s.tapes.n, Option::None => 99 } }
             test get_or { List::get_or(C::run({ n: 0 }), 9, C::init({ n: 7 }).first).tapes.n }
             test take { List::len(List::take(C::run({ n: 0 }), 2)) }
             test drop { List::len(List::drop(C::run({ n: 0 }), 1)) }
             test rev { List::reverse(C::run({ n: 0 })).first.tapes.n }
             test fold { List::fold(C::run({ n: 0 }), 0, |acc, s| acc + 1) }",
            &[
                "int(3)",
                "int(1)",
                "int(7)",
                "int(2)",
                "int(2)",
                "int(2)",
                "int(3)",
            ],
        );
    }

    #[test]
    fn tapeless_machines_empty_struct_variants_and_zero_variant_enums_match_core_eval() {
        assert_parity(
            "enum Never {}
             enum EmptyPayload { A, B {} }
             fn absurd(x: Never) -> Int { match x { _ => 0 } }
             fn opt_never(x: Option<Never>) -> Int { match x { Option::None => 0, Option::Some(n) => absurd(n) } }
             machine Idle {
                 tapes {}
                 states { A, B {} }
                 rule go: A -> B {} {}
             }
             machine Bare { tapes {} }
             test empty_variant { EmptyPayload::B {} }
             test never_opt { opt_never(Option::None) }
             test idle_run { Idle::run({}) }
             test bare_tapes { Bare::init({}).first.tapes }",
            &[
                "ctor_struct(EmptyPayload::B{})",
                "int(0)",
                "list([step(Idle, state=ctor(Idle::A), tapes={}, event=none), step(Idle, state=ctor_struct(Idle::B{}), tapes={}, event=none)])",
                "struct(Tapes{})",
            ],
        );
    }

    #[test]
    fn mangling_edge_cases_pool_door_tapes_and_step_type_param() {
        use crate::lang::native_runner::{NativeJsonOutcome, NativeJsonSession};
        use crate::lang::val::{StructVal, Val};

        assert_parity(
            "struct DoorTapes { x: Int }
             struct DoorState { y: Int }
             machine Door {
                 tapes { x: Str }
                 states { Closed, Open }
                 rule open: Closed -> Open { x: s => s ++ \"!\" }
             }
             fn read_user_tapes(t: DoorTapes) -> Int { match t { DoorTapes { x } => x } }
             fn read_user_state(s: DoorState) -> Int { match s { DoorState { y } => y } }
             fn id_step_param<Door__Step>(v: Door__Step) -> Door__Step { v }
             test pat_user_tapes { read_user_tapes(new DoorTapes { x: 41 }) }
             test pat_user_state { read_user_state(new DoorState { y: 42 }) }
             test machine_door { Door::run({ x: \"hi\" }).last.tapes.x }
             test generic_step_param { id_step_param(99) }",
            &["int(41)", "int(42)", "str(\"hi!\")", "int(99)"],
        );

        let pool_src = "machine Shot {
                 states { Live, terminal Done }
                 tapes { n: Int }
                 rule finish: Live -> Done { n: x => x + 1 }
             }
             machine Arena {
                 tapes { shots: Pool<Shot> }
             }
             fn id_pool(p: Pool<Shot>) -> Pool<Shot> { p }
             test pool_init { Arena::init({ shots: Pool::empty() }).first.tapes.shots }";
        let pool_out = lib(pool_src);
        assert!(pool_out.contains("pub struct KUser_Pool__Shot"), "{pool_out}");
        assert!(
            pool_out.contains("fn id_pool(p: KUser_Pool__Shot) -> KUser_Pool__Shot"),
            "{pool_out}"
        );
        let pool_expected = outcomes(pool_src, CompareLeg::CoreEval);
        assert_eq!(outcomes(pool_src, CompareLeg::Native), pool_expected);

        let decode_src = "struct DoorTapes { x: Int }
             struct DoorState { y: Int }
             machine Door {
                 tapes { x: Str }
                 states { Closed, Open }
                 rule open: Closed -> Open { x: s => s ++ \"!\" }
             }
             fn echo_user_tapes(t: DoorTapes) -> DoorTapes { t }
             fn echo_user_state(s: DoorState) -> DoorState { s }";
        let core = crate::lang::elaborate_spec(decode_src).expect("valid spec");
        let session = NativeJsonSession::compile(&core).expect("compiled session");
        let dt_val = Val::Struct(std::sync::Arc::new(StructVal {
            name: "DoorTapes".to_owned(),
            fields: BTreeMap::from([("x".to_owned(), Val::Z(kayo_native_rt::KayoInt::from_i128(7)))]),
        }));
        let out = session
            .invoke_fn_json("echo_user_tapes", &[dt_val], super::NormativeLimits::DEFAULT)
            .expect("invoked");
        assert_eq!(
            out,
            NativeJsonOutcome::Finished {
                value: serde_json::json!({"x": 7})
            }
        );
    }
}
