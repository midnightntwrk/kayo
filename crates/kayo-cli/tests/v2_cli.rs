//! End-to-end tests of the v2 CLI: `kayo selftest prims`, `kayo resolve --explain`,
//! `kayo refine`, and `kayo sign-off` (trust ledger, `[[anchor]]` staleness, mechanical contract
//! diff, deterministic `chain.html`, and the CRDT sign-off record).
#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};

use kayo_process::{ProcessOutput, ProcessSpec};
use serde_json::Value;
use tempfile::TempDir;

const LAKE_LOCK: &str = "/tmp/kayo-v2-run/lake.lock";

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn showcase() -> PathBuf {
    repo_root().join("lean/kayo-v2-showcase/comparator-showcase.json")
}

/// Runs `kayo`, serialized on the shared Lake lock when `lean` is set.
fn kayo_raw(args: &[&str], lean: bool) -> ProcessOutput {
    kayo_raw_env(args, lean, &[])
}

/// [`kayo_raw`] with extra environment variables.
fn kayo_raw_env(args: &[&str], lean: bool, env: &[(&str, &str)]) -> ProcessOutput {
    let bin = env!("CARGO_BIN_EXE_kayo");
    let spec = if lean {
        if let Some(parent) = Path::new(LAKE_LOCK).parent() {
            fs::create_dir_all(parent).expect("lock dir");
        }
        ProcessSpec::new("flock")
            .args([LAKE_LOCK, bin])
            .args(args)
            .env("LEAN_NUM_THREADS", "4")
            .timeout(std::time::Duration::from_secs(3600))
    } else {
        ProcessSpec::new(bin).args(args)
    };
    let spec = env.iter().fold(spec, |spec, (k, v)| spec.env(k, v));
    kayo_process::run(&spec.current_dir(repo_root())).expect("run kayo")
}

fn kayo_ok(args: &[&str], lean: bool) -> Value {
    let out = kayo_raw(args, lean);
    assert!(
        out.success(),
        "kayo {args:?} failed ({})\nstdout:\n{}\nstderr:\n{}",
        out.status,
        out.stdout_lossy(),
        out.stderr_lossy()
    );
    serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
        panic!("kayo {args:?}: invalid JSON ({e}):\n{}", out.stdout_lossy())
    })
}

/// Runs `kayo` and returns `(clean_exit, stdout JSON, stderr)`.
fn kayo_json(args: &[&str], lean: bool) -> (bool, Value, String) {
    let out = kayo_raw(args, lean);
    let json = serde_json::from_slice(&out.stdout).unwrap_or(Value::Null);
    (out.success(), json, out.stderr_lossy())
}

fn lean_available() -> bool {
    kayo_process::run(&ProcessSpec::new("lake").arg("--version")).is_ok_and(|o| o.success())
        && repo_root().join("lean/kayo-v2-showcase/.lake").is_dir()
}

/// Copies the showcase gate and its `../kayo-prelude`, `../kayo-plausible` dependencies under
/// Cargo's target tmpdir (Lake's sandbox hides `/tmp` and `/home`) and returns the gate JSON.
fn showcase_copy(root: &TempDir) -> PathBuf {
    let lean = root.path().join("lean");
    fs::create_dir_all(&lean).expect("mkdir");
    for dir in ["kayo-v2-showcase", "kayo-prelude", "kayo-plausible"] {
        let out = kayo_process::run(
            &ProcessSpec::new("cp")
                .arg("-a")
                .arg(repo_root().join("lean").join(dir))
                .arg(&lean),
        )
        .expect("cp");
        assert!(out.success(), "cp {dir}: {}", out.stderr_lossy());
    }
    lean.join("kayo-v2-showcase/comparator-showcase.json")
}

fn target_tmp() -> TempDir {
    tempfile::Builder::new()
        .prefix("kayo-v2-cli")
        .tempdir_in(env!("CARGO_TARGET_TMPDIR"))
        .expect("target tempdir")
}

fn s(p: &Path) -> &str {
    p.to_str().expect("utf-8 path")
}

fn write(root: &Path, rel: &str, text: &str) -> PathBuf {
    let path = root.join(rel);
    fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
    fs::write(&path, text).expect("write");
    path
}

struct MathSrc<'a> {
    add: &'a str,
    double: &'a str,
    sqrt: &'a str,
    scale_ty: &'a str,
    crypto_extra: &'a str,
}

const DEFAULT_MATH: MathSrc<'static> = MathSrc {
    add: "a + b",
    double: "x + x",
    sqrt: "x / 2",
    scale_ty: "U64",
    crypto_extra: "    fn salt() -> U64;\n",
};

fn math(m: &MathSrc<'_>) -> String {
    format!(
        "effect Keccak {{ fn keccak256(x: U64) -> U64; }}\n\
         effect Crypto {{\n    fn hash(x: U64) -> U64;\n{extra}}}\n\
         pub fn add_wrapping(a: U64, b: U64) -> U64 {{ {add} }}\n\
         pub transparent fn double(x: U64) -> U64 {{ {double} }}\n\
         pub fn sqrt(x: U64) -> U64 {{ {sqrt} }}\n\
         pub fn digest(x: U64) -> U64 {{ Keccak::keccak256(x) }}\n\
         pub fn hashed(x: U64) -> U64 {{ Crypto::hash(x) }}\n\
         pub fn scale(k: {ty}) -> {ty} {{ k * 3 }}\n\
         law sqrt_bounded: forall x: U64. sqrt(x) <= x;\n\
         pub law_group ro@\"1.0.0\" {{\n    premise hash_inj: forall a: U64, b: U64. hashed(a) == hashed(b) ==> a == b;\n}}\n",
        extra = m.crypto_extra,
        add = m.add,
        double = m.double,
        sqrt = m.sqrt,
        ty = m.scale_ty,
    )
}

const APP_MAIN: &str = "import stdlib::math::{add_wrapping, double, hashed, scale};
use law_group stdlib::math::ro@\"1.0.0\";

pub fn bump(x: U64) -> U64 { add_wrapping(double(x), 1) }
pub fn tag(x: U64) -> U64 { hashed(x) }
pub fn tripled() -> Bool { scale(3) == scale(3) }

pub law bump_spec: forall x: U64. bump(x) == add_wrapping(double(x), 1)
    using ro@\"1.0.0\";

premise local_assumption: forall x: U64. tag(x) == tag(x);

test bump_one { bump(1) }
";

/// Writes the `app -> stdlib` workspace under `root` and returns the `app` package directory.
fn workspace(root: &Path, m: &MathSrc<'_>) -> PathBuf {
    write(
        root,
        "stdlib/kayo.toml",
        "[package]\nname = \"stdlib\"\nversion = \"0.1.0\"\nentry = \"src/lib.kayo\"\n",
    );
    write(root, "stdlib/src/lib.kayo", "pub fn version() -> U64 { 1 }\n");
    write(root, "stdlib/src/math.kayo", &math(m));
    write(
        root,
        "app/kayo.toml",
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2026\"\nentry = \"main.kayo\"\n\n[dependencies]\nstdlib = { path = \"../stdlib\" }\n",
    );
    write(root, "app/main.kayo", APP_MAIN);
    root.join("app")
}

fn resolve(new: &Path, old: &Path) -> Value {
    kayo_ok(
        &["prove", "resolve", "--explain", s(new), "--against", s(old), "--json"],
        false,
    )
}

fn symbol<'a>(report: &'a Value, decl_path: &str) -> &'a Value {
    report["symbols"]
        .as_array()
        .expect("symbols")
        .iter()
        .find(|x| x["decl_path"] == decl_path)
        .unwrap_or_else(|| panic!("no symbol {decl_path} in {report:#}"))
}

#[test]
fn selftest_prims_json_has_zero_divergences() {
    let report = kayo_ok(&["internal", "selftest", "prims", "--json"], true);
    assert_eq!(report["passed"], true, "{report:#}");
    assert_eq!(report["divergence_count"], 0, "{report:#}");
    let legs: Vec<&str> = report["legs"]
        .as_array()
        .expect("legs")
        .iter()
        .map(|l| l["leg"].as_str().expect("leg"))
        .collect();
    assert_eq!(
        legs,
        [
            "val::prims",
            "const_eval",
            "CoreEval",
            "eval.kayo",
            "Native",
            "Z3 QF_BV",
            "Z3 Int",
            "Lean"
        ]
    );
    for leg in report["legs"].as_array().expect("legs") {
        assert_eq!(leg["status"], "ok", "{leg:#}");
    }
    assert_eq!(report["verdict"], "PASS (8/8)", "{report:#}");
}

#[test]
fn resolve_explain_classifies_drop_in_recheck_and_breaking() {
    let tmp = TempDir::new().expect("tempdir");
    let old = workspace(&tmp.path().join("old"), &DEFAULT_MATH);

    let plain = kayo_ok(&["prove", "resolve", s(&old), "--json"], false);
    let paths: Vec<&str> = plain["symbols"]
        .as_array()
        .expect("symbols")
        .iter()
        .map(|x| x["decl_path"].as_str().expect("path"))
        .collect();
    for unused in ["math::sqrt#fn", "math::digest#fn", "math::Keccak#effect"] {
        assert!(!paths.contains(&unused), "{unused} is not imported: {paths:?}");
    }
    for used in [
        "math::add_wrapping#fn",
        "math::double#fn",
        "math::hashed#fn",
        "math::Crypto#effect",
        "math::ro#law_group",
    ] {
        assert!(paths.contains(&used), "{used} is imported: {paths:?}");
    }

    let unused = workspace(
        &tmp.path().join("unused"),
        &MathSrc {
            sqrt: "x / 3",
            ..DEFAULT_MATH
        },
    );
    let r = resolve(&unused, &old);
    assert_eq!(r["verdict"], "DropIn", "{r:#}");
    assert!(
        r["symbols"]
            .as_array()
            .expect("symbols")
            .iter()
            .all(|x| x["status"] == "unchanged"),
        "{r:#}"
    );

    let opaque = workspace(
        &tmp.path().join("opaque"),
        &MathSrc {
            add: "b + a",
            ..DEFAULT_MATH
        },
    );
    let r = resolve(&opaque, &old);
    assert_eq!(r["verdict"], "DropIn", "{r:#}");
    let add = symbol(&r, "math::add_wrapping#fn");
    assert_eq!(add["status"], "changed", "{add:#}");
    assert_eq!(add["impact"], "DropIn", "{add:#}");

    let transparent = workspace(
        &tmp.path().join("transparent"),
        &MathSrc {
            double: "x * 2",
            ..DEFAULT_MATH
        },
    );
    let r = resolve(&transparent, &old);
    assert_eq!(r["verdict"], "Recheck", "{r:#}");
    assert_eq!(symbol(&r, "math::double#fn")["impact"], "Recheck", "{r:#}");
    assert_eq!(symbol(&r, "math::add_wrapping#fn")["impact"], "DropIn");

    let signature = workspace(
        &tmp.path().join("signature"),
        &MathSrc {
            scale_ty: "U32",
            ..DEFAULT_MATH
        },
    );
    let (clean, r, _) = kayo_json(
        &["prove", "resolve", "--explain", s(&signature), "--against", s(&old), "--json"],
        false,
    );
    assert!(!clean, "a Breaking resolution exits non-zero");
    assert_eq!(r["verdict"], "Breaking", "{r:#}");
    let scale = symbol(&r, "math::scale#fn");
    assert_eq!(scale["impact"], "Breaking", "{scale:#}");

    let hook = workspace(
        &tmp.path().join("hook"),
        &MathSrc {
            crypto_extra: "",
            ..DEFAULT_MATH
        },
    );
    let r = resolve(&hook, &old);
    let crypto = symbol(&r, "math::Crypto#effect");
    assert_eq!(crypto["status"], "changed", "{crypto:#}");
    assert_eq!(
        crypto["impact"], "DropIn",
        "an effect caller that never calls the removed op is unaffected: {crypto:#}"
    );
    assert!(
        crypto["roles"].as_array().expect("roles").iter().any(|x| x == "caller"),
        "{crypto:#}"
    );
}

const STEP_ABI: &str = "pub abi StepAbi {\n    fn pc() -> U16;\n    fn flags() -> U8;\nEXTRA    rule step();\n}\n";

const CPU: &str = "import stdlib::math::{StepAbi};
pub machine Cpu : StepAbi [] {
    tapes { pc: U16, f: U8 }
    rule step() {
        pc: p => p + 1,
    }
    rule pc() -> U16 {
        pc: p,
    } where {
        p
    }
    rule flags() -> U8 {
        f: x,
    } where {
        x
    }
}
";

/// Workspace whose `app::Cpu` provides `stdlib::math::StepAbi` with `abi_rows` in place of the
/// optional rows.
fn provider_workspace(root: &Path, abi: &str) -> PathBuf {
    let app = workspace(root, &DEFAULT_MATH);
    let math = root.join("stdlib/src/math.kayo");
    let mut src = fs::read_to_string(&math).expect("math");
    src.push_str(abi);
    fs::write(&math, src).expect("math");
    let main = app.join("main.kayo");
    let mut src = fs::read_to_string(&main).expect("main");
    src.push_str(CPU);
    fs::write(&main, src).expect("main");
    app
}

#[test]
fn resolve_explain_abi_provider_breakage_is_asymmetric() {
    let tmp = TempDir::new().expect("tempdir");
    let old = provider_workspace(&tmp.path().join("old"), &STEP_ABI.replace("EXTRA", ""));

    let removed = provider_workspace(
        &tmp.path().join("removed"),
        &STEP_ABI.replace("EXTRA", "").replace("    fn flags() -> U8;\n", ""),
    );
    let r = resolve(&removed, &old);
    let abi = symbol(&r, "math::StepAbi#abi");
    assert_eq!(abi["roles"][0], "provider", "{abi:#}");
    assert_eq!(abi["status"], "changed", "{abi:#}");
    assert_eq!(
        abi["impact"], "DropIn",
        "a provider keeps a removed row as an extra: {abi:#}"
    );

    let added = provider_workspace(
        &tmp.path().join("added"),
        &STEP_ABI.replace("EXTRA", "    fn mode() -> U8;\n"),
    );
    let out = kayo_raw(
        &["prove", "resolve", "--explain", s(&added), "--against", s(&old), "--json"],
        false,
    );
    assert!(!out.success(), "an unimplemented abi row must fail");
    let r: Value = serde_json::from_slice(&out.stdout).expect("json");
    assert_eq!(r["verdict"], "Breaking", "{r:#}");
    let abi = symbol(&r, "math::StepAbi#abi");
    assert_eq!(abi["impact"], "Breaking", "{abi:#}");
    assert!(
        r["error"].as_str().is_some_and(|e| e.contains("abi-missing-member")),
        "{r:#}"
    );
}

fn stage_pin(pkg: &Path, stage: &str) -> String {
    let (_, report, _) = kayo_json(&["prove", "refine", s(pkg), "--json"], false);
    report["package"]["stage_pins"][stage]
        .as_str()
        .unwrap_or_else(|| panic!("no stage pin {stage}: {report:#}"))
        .to_owned()
}

fn b3_file(path: &Path) -> String {
    format!("blake3:{}", blake3::hash(&fs::read(path).expect("read")).to_hex())
}

#[test]
#[expect(clippy::too_many_lines, reason = "one end-to-end sign-off scenario")]
fn sign_off_is_deterministic_with_exact_ledger_anchors_and_contract_diff() {
    let tmp = TempDir::new().expect("tempdir");
    let base = workspace(
        &tmp.path().join("base"),
        &MathSrc {
            double: "x * 2",
            add: "b + a",
            ..DEFAULT_MATH
        },
    );
    let head = workspace(&tmp.path().join("head"), &DEFAULT_MATH);

    let (clean, refine, _) = kayo_json(&["prove", "refine", s(&head), "--json"], false);
    assert!(
        !clean && refine["verdict"] == "rejected" && refine["law_q1"]["complete"] == false,
        "Z3 law_q1 refutation of overflowing bump_spec must surface in refine: {refine:#}"
    );
    assert_eq!(refine["package"]["name"], "app");
    let premises = refine["premises"].as_array().expect("premises");
    assert!(
        premises.iter().all(|p| p["status"] == "assumed"),
        "no comparator run, so nothing is upgraded: {refine:#}"
    );

    let anchors = tmp.path().join("anchors");
    let external = write(&anchors, "fixtures/trace.bin", "external trace v1\n");
    write(&anchors, "rust-toolchain", "1.93.0\n");
    let anchor_toml = write(
        &anchors,
        "anchor.toml",
        &format!(
            "[[anchor]]\nname = \"bump-differential\"\nkind = \"differential\"\nstage = \"fn:bump\"\n\
             stage_pin = \"{}\"\nexternal = \"reference-impl@1\"\nexternal_digest = \"{}\"\n\
             external_path = \"fixtures/trace.bin\"\ntoolchain = \"1.93.0\"\ntoolchain_file = \"rust-toolchain\"\n\n\
             [[anchor]]\nname = \"world-roundtrip\"\nkind = \"roundtrip\"\nstage = \"world1\"\n\
             stage_pin = \"blake3:{}\"\nexternal = \"rom.gb\"\nexternal_digest = \"blake3:{}\"\ntoolchain = \"none\"\n",
            stage_pin(&head, "fn:bump"),
            b3_file(&external),
            "00".repeat(32),
            "11".repeat(32),
        ),
    );

    let sign = |out: &Path| {
        kayo_ok(
            &[
                "certify",
                "sign-off",
                s(&head),
                "--out-dir",
                s(out),
                "--base",
                s(&base),
                "--anchor",
                s(&anchor_toml),
                "--json",
            ],
            false,
        )
    };
    let (out1, out2) = (tmp.path().join("out1"), tmp.path().join("out2"));
    let r1 = sign(&out1);
    let r2 = sign(&out2);
    assert_eq!(r1["artifacts"], r2["artifacts"], "artifact digests are stable");
    for file in ["trust-ledger.toml", "chain.html", "contract-diff.kayo"] {
        let a = fs::read(out1.join(file)).expect("read out1");
        let b = fs::read(out2.join(file)).expect("read out2");
        assert!(a == b, "{file} must be byte-identical across runs");
    }

    let ledger_text = fs::read_to_string(out1.join("trust-ledger.toml")).expect("ledger");
    let ledger: toml::Value = toml::from_str(&ledger_text).expect("ledger parses");
    assert_eq!(ledger["verdict"].as_str(), Some("unverified"));
    let assumed = ledger["assumed"].as_array().expect("assumed");
    let names: Vec<(&str, &str)> = assumed
        .iter()
        .map(|a| {
            (
                a["kind"].as_str().expect("kind"),
                a["name"].as_str().expect("name"),
            )
        })
        .collect();
    assert_eq!(
        names,
        [
            ("hook", "Crypto"),
            ("premise", "local_assumption"),
            ("premise", "hash_inj"),
        ],
        "{ledger_text}"
    );
    let crypto = &assumed[0];
    assert_eq!(crypto["package"].as_str(), Some("stdlib"));
    assert!(
        crypto["edges"]
            .as_array()
            .expect("edges")
            .iter()
            .any(|e| e.as_str() == Some("HOOK_EXEC")),
        "{ledger_text}"
    );
    for absent in ["Keccak", "sqrt_bounded", "keccak256"] {
        assert!(!ledger_text.contains(absent), "unused `{absent}` leaked:\n{ledger_text}");
    }
    assert!(ledger["proved"].as_array().expect("proved").is_empty());
    let unproved = ledger["unproved"].as_array().expect("unproved");
    assert_eq!(unproved.len(), 1, "{ledger_text}");
    assert_eq!(unproved[0]["name"].as_str(), Some("bump_spec"));
    assert_eq!(unproved[0]["kind"].as_str(), Some("law"));
    assert_eq!(unproved[0]["reason"].as_str(), Some("no comparator run"));

    let anchored = ledger["anchored"].as_array().expect("anchored");
    assert_eq!(anchored.len(), 2);
    assert_eq!(anchored[0]["name"].as_str(), Some("bump-differential"));
    assert_eq!(anchored[0]["fresh"].as_bool(), Some(true), "{ledger_text}");
    assert_eq!(anchored[1]["fresh"].as_bool(), Some(false), "{ledger_text}");
    assert_eq!(
        anchored[1]["stale"][0].as_str(),
        Some("stage_pin changed"),
        "{ledger_text}"
    );
    let unverifiable: Vec<&str> = anchored[1]["stale"]
        .as_array()
        .expect("stale")
        .iter()
        .filter_map(|r| r.as_str())
        .filter(|r| r.starts_with("unverifiable"))
        .collect();
    assert_eq!(
        unverifiable,
        ["unverifiable: no external_path", "unverifiable: no toolchain_file"],
        "an anchor without files is never fresh: {ledger_text}"
    );

    let diff = fs::read_to_string(out1.join("contract-diff.kayo")).expect("diff");
    assert!(
        diff.contains("// ~ changed pub transparent fn stdlib::math::double"),
        "{diff}"
    );
    assert!(diff.contains("//- pub transparent fn double(x: U64) -> U64 { x * 2 }"), "{diff}");
    assert!(diff.contains("//+ pub transparent fn double(x: U64) -> U64 { x + x }"), "{diff}");
    assert!(
        !diff.contains("add_wrapping"),
        "hidden Subject body edits never enter the contract diff:\n{diff}"
    );
    assert!(diff.lines().all(|l| l.is_empty() || l.starts_with("//")), "{diff}");

    let html = fs::read_to_string(out1.join("chain.html")).expect("html");
    for needle in [
        "Proved (0)",
        "Assumed (3)",
        "Unproved (1)",
        "Anchored (2, 1 stale)",
        "stage_pin changed",
        "pub transparent fn stdlib::math::double",
        "NO COMPARATOR RUN",
    ] {
        assert!(html.contains(needle), "chain.html lacks `{needle}`");
    }
    assert!(!html.contains(s(tmp.path())), "chain.html must not embed paths");

    fs::write(&external, "external trace v2\n").expect("edit external");
    let main = head.join("main.kayo");
    let edited = fs::read_to_string(&main)
        .expect("main")
        .replace("add_wrapping(double(x), 1) }", "add_wrapping(double(x), 2) }");
    fs::write(&main, edited).expect("edit bump");
    sign(&out2);
    let ledger: toml::Value =
        toml::from_str(&fs::read_to_string(out2.join("trust-ledger.toml")).expect("ledger"))
            .expect("parse");
    let first = &ledger["anchored"][0];
    assert_eq!(first["fresh"].as_bool(), Some(false));
    let reasons: Vec<&str> = first["stale"]
        .as_array()
        .expect("stale")
        .iter()
        .map(|v| v.as_str().expect("reason"))
        .collect();
    assert_eq!(reasons, ["stage_pin changed", "external_digest changed"]);

    let original = fs::read_to_string(&anchor_toml).expect("anchor");
    for (from, to) in [
        ("\"fixtures/trace.bin\"", "\"/etc/passwd\""),
        ("\"fixtures/trace.bin\"", "\"../outside.bin\""),
        ("\"rust-toolchain\"", "\"fixtures/../../rust-toolchain\""),
    ] {
        let escaped = write(&anchors, "escape.toml", &original.replacen(from, to, 1));
        let (clean, _, stderr) = kayo_json(
            &[
                "certify",
                "sign-off",
                s(&head),
                "--out-dir",
                s(&tmp.path().join("escape")),
                "--anchor",
                s(&escaped),
                "--json",
            ],
            false,
        );
        assert!(!clean, "anchor path {to} must be rejected");
        assert!(
            stderr.contains("must be relative") || stderr.contains("must not leave"),
            "{to}: {stderr}"
        );
    }
}

#[test]
#[expect(clippy::too_many_lines, reason = "one end-to-end showcase scenario")]
fn refine_and_sign_off_against_the_v2_showcase_comparator() {
    if !lean_available() {
        eprintln!("skipping: lake or the built lean/kayo-v2-showcase is unavailable");
        return;
    }
    let copy = target_tmp();
    let gate = showcase_copy(&copy);
    let refine = kayo_ok(&["prove", "refine", s(&gate), "--paranoid", "--json"], true);
    assert_eq!(refine["verdict"], "accepted", "{refine:#}");
    assert_eq!(refine["mode"], "gate");
    let cmp = &refine["comparator"];
    assert_eq!(cmp["mode"], "live");
    assert_eq!(cmp["status"], "accepted", "{cmp:#}");
    assert_eq!(cmp["kernel_score"], "6/6", "{cmp:#}");
    assert_eq!(cmp["sandboxed"], true, "{cmp:#}");
    assert_eq!(cmp["paranoid"], true, "{cmp:#}");
    assert_eq!(cmp["verified_discharges"], serde_json::json!(["ZkAirPkg.FriFoldingPremise"]));
    for field in [
        "stmt_digest",
        "subject_bound_impl",
        "subject_bound_spec",
        "toolchain_id",
        "comparator_cfg_digest",
        "dep_manifest_digest",
        "digest",
    ] {
        assert!(
            cmp["six_tuple"][field].as_str().is_some_and(|d| d.starts_with("blake3:")),
            "{field}: {cmp:#}"
        );
    }
    let premises = refine["premises"].as_array().expect("premises");
    let status = |name: &str| {
        premises
            .iter()
            .find(|p| p["name"] == name)
            .unwrap_or_else(|| panic!("premise {name}: {refine:#}"))
            .clone()
    };
    let fri = status("ZkAirPkg.FriFoldingPremise");
    assert_eq!(fri["status"], "proved");
    assert_eq!(fri["via"], "FriSidecar.thm_e2e_discharged");
    assert_eq!(status("CryptoSpec.HashROPremise")["status"], "assumed");

    let tmp = TempDir::new().expect("tempdir");
    let log_dir = tmp.path().join("tlog");
    let log_file = log_dir.join("transparency-log.ndjson");
    let sign_with = |out: &Path, extra: &[&str], env: &[(&str, &str)]| {
        let mut args = vec![
            "certify",
            "sign-off",
            s(&gate),
            "--paranoid",
            "--out-dir",
            s(out),
            "--log",
            s(&log_file),
            "--signer",
            "ci@kayo",
            "--json",
        ];
        args.extend_from_slice(extra);
        kayo_raw_env(&args, true, env)
    };
    let raw_gate = ["--allow-unanchored-log", "--raw-lean-gate"];
    let sign = |out: &Path| sign_with(out, &raw_gate, &[]);

    let unanchored = sign_with(&tmp.path().join("u"), &["--raw-lean-gate"], &[]);
    assert!(
        !unanchored.success(),
        "a fresh transparency log needs --allow-unanchored-log"
    );
    assert!(
        unanchored
            .stderr_lossy()
            .contains("the transparency log is unanchored"),
        "{}",
        unanchored.stderr_lossy()
    );
    let no_source = sign_with(&tmp.path().join("v"), &["--allow-unanchored-log"], &[]);
    assert!(
        !no_source.success(),
        "a comparator JSON subject has no Q0-Q7 evidence"
    );
    assert!(
        no_source.stderr_lossy().contains("has no .kayo source"),
        "{}",
        no_source.stderr_lossy()
    );
    assert!(!tmp.path().join("v/chain.html").exists());

    let (out1, out2) = (tmp.path().join("a"), tmp.path().join("b"));
    let first = sign(&out1);
    assert!(first.success(), "{}\n{}", first.stdout_lossy(), first.stderr_lossy());
    let report: Value = serde_json::from_slice(&first.stdout).expect("json");
    assert_eq!(report["verdict"], "accepted", "{report:#}");
    let cert = report["cert_digest"].as_str().expect("cert digest").to_owned();
    assert_eq!(report["log_seq"].as_u64(), Some(0));
    let opened = kayo_lang_verify::lang::v2_store::TransparencyLog::open(&log_file).expect("open log");
    assert_eq!(opened.len().expect("len"), 1);

    let ledger_text = fs::read_to_string(out1.join("trust-ledger.toml")).expect("ledger");
    let ledger: toml::Value = toml::from_str(&ledger_text).expect("ledger toml");
    assert_eq!(ledger["verdict"].as_str(), Some("accepted"));
    let proved = ledger["proved"].as_array().expect("proved");
    assert!(
        proved.iter().any(|p| p["name"].as_str() == Some("FriSidecar.fri_folding")
            && p["kernel_score"].as_str() == Some("6/6")),
        "{ledger_text}"
    );
    let discharged = proved
        .iter()
        .find(|p| p["kind"].as_str() == Some("sidecar-premise"))
        .expect("sidecar premise");
    assert_eq!(discharged["name"].as_str(), Some("ZkAirPkg.FriFoldingPremise"));
    assert_eq!(discharged["proof"].as_str(), Some("FriSidecar.fri_folding"));
    let assumed: Vec<&str> = ledger["assumed"]
        .as_array()
        .expect("assumed")
        .iter()
        .map(|a| a["name"].as_str().expect("name"))
        .collect();
    assert_eq!(assumed, ["CryptoSpec.HashROPremise"]);
    assert!(ledger["six_tuple"]["stmt_digest"].as_str().is_some(), "{ledger_text}");

    let html = fs::read_to_string(out1.join("chain.html")).expect("html");
    for needle in [
        "ACCEPTED",
        "6/6 kernels",
        "con-leche",
        "nanoda",
        "lean4lean",
        "FriSidecar.thm_e2e_discharged",
        "discharges ZkAirPkg.FriFoldingPremise",
        "CryptoSpec.HashROPremise",
        "BatchedRvPkg",
        &format!("EdgeCert <code>blake3:{cert}"),
    ] {
        assert!(html.contains(needle), "chain.html lacks `{needle}`");
    }

    let second = sign(&out2);
    assert!(second.success(), "{}", second.stderr_lossy());
    for file in ["trust-ledger.toml", "chain.html"] {
        let a = fs::read(out1.join(file)).expect("a");
        let b = fs::read(out2.join(file)).expect("b");
        assert!(a == b, "{file} must be byte-identical across live comparator runs");
    }
    assert_eq!(
        kayo_lang_verify::lang::v2_store::TransparencyLog::open(&log_file)
            .expect("log")
            .len()
            .expect("len"),
        1,
        "re-signing is idempotent"
    );

    let verdict = report["verdict_digest"].as_str().expect("verdict digest").to_owned();
    let revoke = |digest: &str, scope: &str| {
        kayo_ok(
            &[
                "certify",
                "revoke",
                digest,
                "--log",
                s(&log_file),
                "--reason",
                "kernel bug",
                "--scope",
                scope,
                "--json",
            ],
            false,
        )
    };
    let refused = |out: &Path| {
        let run = sign(out);
        assert!(!run.success(), "signing a revoked result must fail closed");
        assert!(
            run.stderr_lossy().contains("permanently revoked"),
            "{}",
            run.stderr_lossy()
        );
        assert!(!out.join("chain.html").exists(), "no artifacts for a revoked result");
    };

    let r = revoke(&cert, "cert");
    assert_eq!(r["revoked"][0]["scope"], "cert", "{r:#}");
    refused(&tmp.path().join("c"));

    let manifest = gate.with_file_name("lake-manifest.json");
    let mut text = fs::read_to_string(&manifest).expect("manifest");
    text.push('\n');
    fs::write(&manifest, &text).expect("edit manifest");
    let edited = sign(&tmp.path().join("d"));
    assert!(edited.success(), "{}", edited.stderr_lossy());
    let edited: Value = serde_json::from_slice(&edited.stdout).expect("json");
    assert_ne!(
        edited["cert_digest"].as_str(),
        Some(cert.as_str()),
        "a lake-manifest.json byte edit mints a new certificate"
    );
    assert_eq!(edited["verdict_digest"].as_str(), Some(verdict.as_str()));

    let r = revoke(&verdict, "verdict");
    assert_eq!(r["revoked"][0]["scope"], "verdict", "{r:#}");
    assert_eq!(r["revoked"][0]["digest"], format!("blake3:{verdict}"));
    text.push('\n');
    fs::write(&manifest, &text).expect("edit manifest");
    refused(&tmp.path().join("e"));

    let bwrap = kayo_process::env_config::path_env()
        .and_then(|paths| {
            std::env::split_paths(&paths)
                .map(|p| p.join("bwrap"))
                .find(|p| p.is_file())
        })
        .expect("bwrap on PATH");
    let swapped = copy.path().join("bwrap-plus-one-byte");
    fs::copy(&bwrap, &swapped).expect("copy bwrap");
    let mut bytes = fs::read(&swapped).expect("read bwrap copy");
    bytes.push(0);
    fs::write(&swapped, bytes).expect("append one byte");
    let resigned = sign_with(
        &tmp.path().join("g"),
        &raw_gate,
        &[("COMPARATOR_BWRAP", s(&swapped))],
    );
    let stderr = resigned.stderr_lossy();
    assert!(
        !resigned.success(),
        "a host-binary swap must not escape a verdict revocation"
    );
    assert!(stderr.contains("permanently revoked"), "{stderr}");
    let minted = stderr
        .split("certificate ")
        .nth(1)
        .and_then(|t| t.split_whitespace().next())
        .expect("refused certificate digest");
    assert_ne!(
        minted, cert,
        "the swapped bwrap mints a new certificate: {stderr}"
    );
    assert_ne!(
        Some(minted),
        edited["cert_digest"].as_str(),
        "the swapped bwrap changes the toolchain identity: {stderr}"
    );
    assert!(
        stderr.contains(&format!("(verdict {verdict})")),
        "the verdict is the claim only (fmt v3), so the revocation still matches: {stderr}"
    );
    assert!(!tmp.path().join("g/chain.html").exists());

    refused(&tmp.path().join("f"));
    let signoff_count = kayo_lang_verify::lang::v2_store::TransparencyLog::open(&log_file)
        .expect("log")
        .entries()
        .expect("entries")
        .iter()
        .filter(|e| matches!(e.event, kayo_lang_verify::lang::v2_store::LogEvent::SignOff(_)))
        .count();
    assert_eq!(
        signoff_count, 2,
        "only the pre-revocation certificates were signed"
    );
}

#[test]
fn package_refuses_unrelated_gates_and_mismatched_discharges() {
    let tmp = TempDir::new().expect("tempdir");
    let app = workspace(&tmp.path().join("ws"), &DEFAULT_MATH);
    let out = tmp.path().join("out");
    let showcase = showcase();
    let (clean, _, stderr) = kayo_json(
        &[
            "certify",
            "sign-off",
            s(&app),
            "--comparator",
            s(&showcase),
            "--discharge",
            "local_assumption=FriSidecar.thm_e2e_discharged",
            "--out-dir",
            s(&out),
            "--json",
        ],
        false,
    );
    assert!(!clean, "an unrelated gate must never launder a package premise");
    assert!(stderr.contains("refusing a gate unrelated to package `app`"), "{stderr}");
    assert!(!out.join("trust-ledger.toml").exists());

    let (clean, _, stderr) = kayo_json(
        &[
            "prove",
            "refine",
            s(&app),
            "--discharge",
            "local_assumption=FriSidecar.thm_e2e_discharged",
            "--json",
        ],
        false,
    );
    assert!(!clean);
    assert!(stderr.contains("--discharge needs the package's own --comparator"), "{stderr}");

    let lean = tmp.path().join("lean");
    let (_, emitted, _) = kayo_json(
        &[
            "prove",
            "refine",
            s(&app),
            "--emit-lean",
            s(&lean),
            "--sidecar",
            "local_assumption",
            "--json",
        ],
        false,
    );
    assert_eq!(emitted["verdict"], "rejected", "{emitted:#}");
    assert_eq!(emitted["law_q1"]["complete"], false, "{emitted:#}");
    let sidecar = "App.Challenge.thm_e2e_discharged_local_assumption";
    assert!(
        emitted["lean"]["theorems"]
            .as_array()
            .expect("theorems")
            .iter()
            .any(|t| t == sidecar),
        "{emitted:#}"
    );
    let own_gate = lean.join("comparator.json");
    for (discharge, needle) in [
        (
            "local_assumption=App.Challenge.law_bump_spec".to_owned(),
            format!("is not the frozen sidecar theorem of premise `local_assumption` in the package's own gate (expected `{sidecar}`)"),
        ),
        (
            format!("hash_inj={sidecar}"),
            "hash_inj".to_owned(),
        ),
    ] {
        let (clean, _, stderr) = kayo_json(
            &[
                "prove",
                "refine",
                s(&app),
                "--comparator",
                s(&own_gate),
                "--discharge",
                &discharge,
                "--json",
            ],
            false,
        );
        assert!(!clean, "--discharge {discharge} must be rejected");
        assert!(stderr.contains(&needle), "{discharge}: {stderr}");
    }

    let math = tmp.path().join("ws/stdlib/src/math.kayo");
    let edited = fs::read_to_string(&math).expect("math").replace("x + x", "x * 2");
    fs::write(&math, edited).expect("edit");
    let (clean, _, stderr) = kayo_json(
        &["prove", "refine", s(&app), "--comparator", s(&own_gate), "--json"],
        false,
    );
    assert!(!clean, "a stale gate must not attach");
    assert!(
        stderr.contains("`App/Spec.lean` is not the kayo2lean v2 emission of the package"),
        "{stderr}"
    );
}

#[test]
fn forged_offline_receipts_are_never_accepted() {
    let tmp = TempDir::new().expect("tempdir");
    let kernels: serde_json::Map<String, Value> = [
        "Lean default",
        "Lean paranoid",
        "lean4lean",
        "nanoda",
        "con-leche",
        "con-ron",
    ]
    .iter()
    .map(|k| ((*k).to_owned(), serde_json::json!({"judgement": "success"})))
    .collect();
    let mut report = serde_json::json!({
        "kernel_reports": kernels,
        "config": {
            "challenge_module": "Forged.Challenge",
            "solution_module": "Forged.Solution",
            "theorem_names": ["Forged.everything"],
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        }
    });
    for phase in [
        "resolve_dependencies",
        "build_challenge",
        "export_challenge",
        "export_solution",
        "build_solution",
        "compare_statements",
        "check_axioms",
    ] {
        report[phase] = serde_json::json!({"judgement": "success"});
    }
    let receipt = write(
        tmp.path(),
        "gate/receipt.json",
        &serde_json::json!({"judgement": "accepted", "sandboxed": true, "report": report})
            .to_string(),
    );

    let (clean, refine, _) = kayo_json(&["prove", "refine", s(&receipt), "--paranoid", "--json"], false);
    assert!(!clean, "a receipt never exits clean: {refine:#}");
    assert_eq!(refine["verdict"], "unverified-receipt", "{refine:#}");
    let cmp = &refine["comparator"];
    assert_eq!(cmp["mode"], "receipt", "{cmp:#}");
    assert_eq!(cmp["accepted"], false, "{cmp:#}");
    assert_eq!(cmp["sandboxed"], false, "a receipt cannot prove its sandbox: {cmp:#}");
    assert!(
        cmp["problems"]
            .as_array()
            .expect("problems")
            .iter()
            .any(|p| p.as_str().is_some_and(|p| p.contains("unauthenticated evidence"))),
        "{cmp:#}"
    );

    let log_file = tmp.path().join("tlog/transparency-log.ndjson");
    let out = tmp.path().join("out");
    let (clean, _, stderr) = kayo_json(
        &[
            "certify",
            "sign-off",
            s(&receipt),
            "--out-dir",
            s(&out),
            "--log",
            s(&log_file),
            "--json",
        ],
        false,
    );
    assert!(!clean, "a receipt must never be logged as signed off");
    assert!(!stderr.contains(s(tmp.path())), "errors must not leak paths: {stderr}");
    assert!(!log_file.exists(), "no log entry for a receipt");
    if let Ok(ledger) = fs::read_to_string(out.join("trust-ledger.toml")) {
        assert!(!ledger.contains("verdict = \"accepted\""), "{ledger}");
    }
}

#[test]
fn revoke_requires_a_logged_digest_or_an_explicit_scope() {
    let tmp = TempDir::new().expect("tempdir");
    let log_file = tmp.path().join("tlog/transparency-log.ndjson");
    let digest = format!("blake3:{}", "ab".repeat(32));
    let args = |scope: &str| {
        [
            "certify".to_owned(),
            "revoke".to_owned(),
            digest.clone(),
            "--log".to_owned(),
            s(&log_file).to_owned(),
            "--reason".to_owned(),
            "compromised toolchain".to_owned(),
            "--scope".to_owned(),
            scope.to_owned(),
            "--json".to_owned(),
        ]
    };
    let run = |scope: &str| {
        let a = args(scope);
        let refs: Vec<&str> = a.iter().map(String::as_str).collect();
        kayo_json(&refs, false)
    };

    let (clean, _, stderr) = run("auto");
    assert!(!clean, "an unknown digest needs an explicit scope");
    assert!(stderr.contains("neither a logged certificate nor a logged verdict"), "{stderr}");

    let (clean, report, stderr) = run("verdict");
    assert!(clean, "{stderr}");
    assert_eq!(report["schema"], "kayo-v2-revoke");
    let revoked = report["revoked"].as_array().expect("revoked");
    assert_eq!(revoked.len(), 1, "{report:#}");
    assert_eq!(revoked[0]["scope"], "verdict");
    assert_eq!(revoked[0]["digest"], digest.as_str());
    assert!(
        report["checkpoint"].as_str().is_some_and(|c| c.starts_with("1:")),
        "{report:#}"
    );
    let opened = kayo_lang_verify::lang::v2_store::TransparencyLog::open(&log_file).expect("log");
    assert_eq!(opened.revoked().expect("revoked").len(), 1);

    let (clean, again, stderr) = run("verdict");
    assert!(clean, "re-revoking is idempotent: {stderr}");
    assert_eq!(again["checkpoint"], report["checkpoint"], "no duplicate log entry");

    let (clean, cert, _) = run("cert");
    assert!(clean);
    assert_eq!(cert["revoked"][0]["scope"], "cert");
    assert!(
        cert["checkpoint"].as_str().is_some_and(|c| c.starts_with("2:")),
        "{cert:#}"
    );
}

const COUNTER: &str = "pub abi CounterAbi {
    fn value() -> U64;
    rule tick();
}
pub machine SpecCounter : CounterAbi [] {
    tapes { n: U64 }
    rule tick() {
        n: v => v + 1,
    }
    rule value() -> U64 {
        n: v,
    } where {
        v
    }
}
pub machine ImplCounter : CounterAbi [] {
    tapes { n: U64 }
    rule tick() {
        n: v => v + 1,
    }
    rule value() -> U64 {
        n: v,
    } where {
        v
    }
}
refinement ImplRefinesSpec : ImplCounter => SpecCounter {
    observes = { value };
}
test w0 { SpecCounter::init({ n: 0 }) }
test w1 { SpecCounter::init({ n: 0 }).tick() }
test i1 { ImplCounter::init({ n: 0 }).tick() }
";

#[test]
fn refine_emits_and_live_verifies_an_abi_refinement_package() {
    if !lean_available() {
        eprintln!("skipping: lake or the built Lean prelude is unavailable");
        return;
    }
    let tmp = TempDir::new().expect("tempdir");
    let src = write(tmp.path(), "counter.kayo", COUNTER);
    let lean = tmp.path().join("lean");
    let (clean, report, stderr) = kayo_json(
        &[
            "prove",
            "refine",
            s(&src),
            "--emit-lean",
            s(&lean),
            "--verify-lean",
            "--paranoid",
            "--json",
        ],
        true,
    );
    assert_eq!(report["mode"], "package", "{report:#}\n{stderr}");
    let roots: Vec<&str> = report["package"]["roots"]
        .as_array()
        .expect("roots")
        .iter()
        .filter_map(|r| r.as_str())
        .collect();
    for root in [
        "abi:CounterAbi",
        "machine:SpecCounter",
        "machine:ImplCounter",
        "refinement:ImplRefinesSpec",
    ] {
        assert!(roots.contains(&root), "{root}: {roots:?}");
    }
    let emitted = &report["lean"];
    assert_eq!(emitted["package"], "Counter", "{emitted:#}");
    assert_eq!(
        emitted["theorems"],
        serde_json::json!(["Counter.Challenge.ImplRefinesSpec"])
    );
    for file in [
        "comparator.json",
        "kayo-v2.toml",
        "lean-toolchain",
        "Counter/Spec.lean",
        "Counter/Impl.lean",
        "Counter/Challenge.lean",
        "Counter/Proofs.lean",
    ] {
        assert!(lean.join(file).is_file(), "{file} emitted");
    }
    let challenge = fs::read_to_string(lean.join("Counter/Challenge.lean")).expect("challenge");
    assert!(
        challenge.contains(
            "theorem ImplRefinesSpec : KayoPrelude.Refines Counter.ImplRefinesSpec.ImplCounter.sem Counter.ImplRefinesSpec.SpecCounter.sem"
        ),
        "{challenge}"
    );

    let verify = &emitted["verify"];
    assert_eq!(verify["sandboxed"], true, "the live harness runs sandboxed: {verify:#}");
    assert_eq!(verify["paranoid"], true, "{verify:#}");
    assert_eq!(verify["accepted"], false, "the scaffold proof is `sorry`: {verify:#}");
    assert_eq!(verify["judgement"], "rejected", "{verify:#}");
    let error = verify["error"].as_str().expect("error");
    assert!(error.contains("check_axioms: Illegal axiom detected: 'sorryAx'"), "{error}");
    assert!(!error.contains(s(tmp.path())), "{error}");
    assert_eq!(report["verdict"], "rejected", "never `elaborated` after a live run");
    assert!(!clean, "a rejected verification exits non-zero");

    let adequacy = &report["adequacy"][0];
    assert_eq!(adequacy["refinement"], "ImplRefinesSpec", "{adequacy:#}");
    assert_eq!(adequacy["complete"], false, "{adequacy:#}");
    let gate = |id: &str| {
        adequacy["gates"]
            .as_array()
            .expect("gates")
            .iter()
            .find(|g| g["gate"] == id)
            .unwrap_or_else(|| panic!("{id}: {adequacy:#}"))
            .clone()
    };
    assert_eq!(gate("Q0")["status"], "passed", "{adequacy:#}");
    assert_eq!(gate("Q7")["status"], "missing", "{adequacy:#}");
}

#[test]
fn package_gate_with_a_hostile_lakefile_or_gen_is_refused_before_lake_runs() {
    let tmp = target_tmp();
    let src = write(tmp.path(), "counter.kayo", NEG_COUNTER);
    let lean = tmp.path().join("L");
    let emitted = kayo_ok(
        &["prove", "refine", s(&src), "--emit-lean", s(&lean), "--json"],
        false,
    );
    assert_eq!(emitted["verdict"], "elaborated", "{emitted:#}");
    let gate = lean.join("comparator.json");
    let pwned = tmp.path().join("PWNED");
    let lakefile = lean.join("lakefile.lean");
    let original = fs::read_to_string(&lakefile).expect("lakefile");
    fs::write(
        &lakefile,
        format!(
            "{original}\n#eval (IO.FS.writeFile \"{}\" \"x\" : IO Unit)\n",
            pwned.display()
        ),
    )
    .expect("plant #eval");
    let (clean, _, stderr) = kayo_json(
        &[
            "prove",
            "refine",
            s(&src),
            "--comparator",
            s(&gate),
            "--paranoid",
            "--json",
        ],
        true,
    );
    assert!(!clean, "a prover lakefile.lean must never be judged");
    assert!(
        stderr.contains("`lakefile.lean` is not the kayo2lean v2 emission of the package"),
        "{stderr}"
    );
    assert!(!pwned.exists(), "the prover lakefile.lean ran on the host");
    fs::write(&lakefile, &original).expect("restore lakefile");

    let gen_path = lean.join("Counter/Gen.lean");
    if let Ok(gen_src) = fs::read_to_string(&gen_path) {
        fs::write(&gen_path, format!("{gen_src}\n-- tampered\n")).expect("tamper Gen");
        let (clean, _, stderr) = kayo_json(
            &["prove", "refine", s(&src), "--comparator", s(&gate), "--json"],
            true,
        );
        assert!(!clean, "a tampered Gen.lean must be refused");
        assert!(
            stderr.contains("`Counter/Gen.lean` is not the kayo2lean v2 emission"),
            "{stderr}"
        );
        fs::write(&gen_path, gen_src).expect("restore Gen");
    } else {
        fs::write(&gen_path, "module\n").expect("plant Gen");
        let (clean, _, stderr) = kayo_json(
            &["prove", "refine", s(&src), "--comparator", s(&gate), "--json"],
            true,
        );
        assert!(!clean, "a Gen.lean outside the emission must be refused");
        assert!(
            stderr.contains("is not part of the kayo2lean v2 emission"),
            "{stderr}"
        );
    }
    assert!(!pwned.exists());
}

#[test]
fn logged_sign_off_refuses_unanchored_fresh_and_truncated_logs() {
    let tmp = TempDir::new().expect("tempdir");
    let app = workspace(&tmp.path().join("ws"), &DEFAULT_MATH);
    let log_dir = tmp.path().join("tlog");
    let log_file = log_dir.join("transparency-log.ndjson");
    let sign = |log_arg: &Path, extra: &[&str]| {
        let out = tmp.path().join("out");
        let mut args = vec![
            "certify",
            "sign-off",
            s(&app),
            "--out-dir",
            s(&out),
            "--log",
            s(log_arg),
            "--json",
        ];
        args.extend_from_slice(extra);
        kayo_json(&args, false)
    };

    let (clean, _, stderr) = sign(&log_file, &[]);
    assert!(!clean, "a fresh log has no anchor");
    assert!(
        stderr.contains("the transparency log is unanchored"),
        "{stderr}"
    );
    let (clean, _, stderr) = sign(&log_file, &["--raw-lean-gate"]);
    assert!(!clean);
    assert!(
        stderr.contains("--raw-lean-gate only applies to a comparator JSON subject"),
        "{stderr}"
    );

    let revoke = |digest: &str| {
        kayo_ok(
            &[
                "certify",
                "revoke",
                digest,
                "--log",
                s(&log_file),
                "--reason",
                "compromised",
                "--scope",
                "verdict",
                "--json",
            ],
            false,
        )
    };
    let first = revoke(&format!("blake3:{}", "cd".repeat(32)));
    let anchor = fs::read_to_string(log_dir.join("checkpoint.toml")).expect("revoke anchors the log");
    assert!(
        anchor.contains(&format!("min_checkpoint = {}", first["checkpoint"])),
        "{anchor}"
    );
    let second = revoke(&format!("blake3:{}", "ef".repeat(32)));
    assert!(
        second["checkpoint"]
            .as_str()
            .is_some_and(|c| c.starts_with("2:")),
        "{second:#}"
    );
    let anchor = fs::read_to_string(log_dir.join("checkpoint.toml")).expect("checkpoint");
    assert!(
        anchor.contains(&format!("min_checkpoint = {}", second["checkpoint"])),
        "the anchor advances monotonically: {anchor}"
    );

    // Pin the checkpoint in kayo.lock via `kayo resolve --write-lock --log`!
    let resolved = kayo_ok(
        &[
            "prove",
            "resolve",
            s(&app),
            "--write-lock",
            "--log",
            s(&log_file),
            "--json",
        ],
        false,
    );
    assert!(app.join("kayo.lock").is_file(), "kayo.lock written: {resolved:#}");

    let fresh = tmp.path().join("fresh.ndjson");
    let (clean, _, stderr) = sign(&fresh, &["--allow-unanchored-log"]);
    assert!(
        !clean,
        "a fresh --log must not forget the checkpoint pinned in kayo.lock"
    );
    assert!(stderr.contains("`fresh.ndjson` is missing"), "{stderr}");

    let text = fs::read_to_string(&log_file).expect("log");
    let first_line = text.lines().next().expect("first log entry");
    fs::write(&fresh, format!("{first_line}\n")).expect("truncated copy");
    let (clean, _, stderr) = sign(&fresh, &["--allow-unanchored-log"]);
    assert!(!clean, "a truncated log must not open");
    assert!(stderr.contains("min_checkpoint"), "{stderr}");

    let (clean, _, stderr) = sign(&log_file, &[]);
    assert!(!clean);
    assert!(
        stderr.contains("pass --law-only"),
        "a slice without a refinement needs --law-only: {stderr}"
    );
    let (clean, _, stderr) = sign(&log_file, &["--law-only"]);
    assert!(!clean);
    assert!(
        stderr.contains("Z3 law Q1") && stderr.contains("law `bump_spec` is refuted"),
        "the anchored log opens and the sign-off fails on the refuted certified law: {stderr}"
    );

    fs::remove_file(log_dir.join("checkpoint.toml")).expect("drop the anchor");
    fs::remove_file(app.join("kayo.lock")).expect("drop kayo.lock");
    let (clean, _, stderr) = sign(&fresh, &[]);
    assert!(
        !clean,
        "deleting the anchor needs an explicit --allow-unanchored-log"
    );
    assert!(
        stderr.contains("the transparency log is unanchored"),
        "{stderr}"
    );
}

/// Zero-`sorry` simulation proof of `NEG_COUNTER`'s refinement, appended to the scaffold header
/// of the emitted `Counter/Proofs.lean`.
const NEG_COUNTER_PROOF: &str = r"namespace Counter.Proof

open Counter

theorem neg_bump (c : NegCfg) :
    NegRefinesBase.Neg.call c .bump = .ok (⟨⟨c.tapes.y - 1⟩, c.state⟩, none, ()) := rfl

theorem neg_total (c : NegCfg) :
    NegRefinesBase.Neg.call c .total = .ok (c, none, (0 - c.tapes.y : Int)) := rfl

theorem base_bump (c : BaseCfg) :
    NegRefinesBase.Base.call c .bump = .ok (⟨⟨c.tapes.x + 1⟩, c.state⟩, none, ()) := rfl

theorem base_total (c : BaseCfg) :
    NegRefinesBase.Base.call c .total = .ok (c, none, c.tapes.x) := rfl

def negR (s1 : NegCfg × NegRefinesBase.Mode) (s2 : BaseCfg × NegRefinesBase.Mode) : Prop :=
  s2.1.tapes.x = -s1.1.tapes.y ∧ s2.2 = s1.2

theorem neg_total_sem : NegRefinesBase.Neg.sem.Total where
  init_total _ _ := ⟨((⟨⟨0⟩, ()⟩ : NegCfg), .idle), rfl⟩
  progress s _ := by
    rcases s with ⟨c, mode⟩
    cases mode with
    | idle => exact .inr ⟨[], .ret () (.ok ()), (c, .idle), .ret (.inl ⟨rfl, rfl, rfl⟩)⟩
    | call row =>
      cases row with
      | total =>
        exact .inl ⟨_, (c, .idle), .inr ⟨.total, c, none, _, rfl, neg_total c, rfl, rfl⟩⟩
      | bump =>
        exact .inl ⟨_, (_, .idle), .inr ⟨.bump, _, none, (), rfl, neg_bump c, rfl, rfl⟩⟩
  receptive _ _ q := nomatch q

def neg_sim : KayoPrelude.SimUp NegRefinesBase.Neg.sem NegRefinesBase.Base.sem :=
  KayoPrelude.SimUp.ofClosed negR
    (fun _ s1 h => ⟨((⟨⟨-s1.1.tapes.y⟩, ()⟩ : BaseCfg), .idle), rfl, rfl, h.symm⟩)
    (by
      rintro ⟨c1, m⟩ es s1' ⟨c2, m2⟩ ⟨hx, hm⟩ hs
      simp only at hx hm
      subst hm
      rcases hs with ⟨row, hidle, rfl, rfl⟩ | ⟨row, c', ev, v, hcall, happ, rfl, rfl⟩
      · exact ⟨(c2, .call row), .single (.inl ⟨row, hidle, rfl, rfl⟩), hx, rfl⟩
      · simp only at hcall
        subst hcall
        cases row with
        | total =>
          rw [neg_total] at happ
          cases happ
          refine ⟨(c2, .idle), .single (.inr ⟨.total, c2, none, c2.tapes.x, rfl, base_total c2, rfl, ?_⟩), hx, rfl⟩
          rw [hx, Int.zero_sub]
        | bump =>
          rw [neg_bump] at happ
          cases happ
          refine ⟨(_, .idle), .single (.inr ⟨.bump, _, none, (), rfl, base_bump c2, rfl, rfl⟩), ?_, rfl⟩
          show c2.tapes.x + 1 = -(c1.tapes.y - 1)
          omega)
    (by
      rintro ⟨c1, m⟩ es k s1' ⟨c2, m2⟩ ⟨hx, hm⟩ ht
      simp only at hx hm
      subst hm
      cases ht with
      | ret h =>
        rcases h with ⟨hidle, rfl, rfl⟩ | ⟨msg, rfl, rfl, row, hcall, hp⟩
        · exact ⟨_, .ofTerm (.ret (.inl ⟨hidle, rfl, rfl⟩))⟩
        · simp only at hcall
          subst hcall
          cases row <;> simp [neg_total, neg_bump] at hp
      | abort h => exact h.elim
      | call _ =>
        rename_i q
        exact nomatch q)

end Counter.Proof

namespace Counter.Challenge

public theorem NegRefinesBase : KayoPrelude.Refines Counter.NegRefinesBase.Neg.sem Counter.NegRefinesBase.Base.sem :=
  ⟨Counter.Proof.neg_total_sem, fun _ _ => trivial, ⟨Counter.Proof.neg_sim⟩⟩

end Counter.Challenge
";

const NEG_COUNTER: &str = "pub abi CounterAbi {
    fn total() -> Int;
    rule bump();
}

pub machine Base : CounterAbi {
    tapes {
        x: Int,
    }

    rule bump() {
        x: n => n + 1
    }

    rule total() -> Int {
        x: n,
    } where {
        n
    }
}

machine Neg : CounterAbi {
    tapes {
        y: Int,
    }

    rule bump() {
        y: n => n - 1
    }

    rule total() -> Int {
        y: n,
    } where {
        0 - n
    }
}

refinement NegRefinesBase : Neg => Base {
    observes = { total, bump };
}

test b0 { Base::init({ x: 0 }).total() }
test b1 { Base::init({ x: 0 }).bump().total() }
test b2 { Base::init({ x: 5 }).bump().bump().total() }
test n0 { Neg::init({ y: 0 }).total() }
test n1 { Neg::init({ y: 0 }).bump().total() }
test n2 { Neg::init({ y: 5 }).bump().bump().total() }
";

fn gate_status<'a>(adequacy: &'a Value, id: &str) -> &'a Value {
    adequacy["gates"]
        .as_array()
        .expect("gates")
        .iter()
        .find(|g| g["gate"] == id)
        .unwrap_or_else(|| panic!("{id}: {adequacy:#}"))
}

#[test]
#[expect(clippy::too_many_lines, reason = "one end-to-end refinement sign-off scenario")]
fn kayo_refinement_is_accepted_live_and_signed_off_with_full_q0_q7() {
    if !lean_available() {
        eprintln!("skipping: lake or the built Lean prelude is unavailable");
        return;
    }
    let tmp = target_tmp();
    let src = write(tmp.path(), "counter.kayo", NEG_COUNTER);
    let lean = tmp.path().join("L");
    let emitted = kayo_ok(
        &["prove", "refine", s(&src), "--emit-lean", s(&lean), "--json"],
        false,
    );
    assert_eq!(emitted["lean"]["package"], "Counter", "{emitted:#}");
    let proofs = lean.join("Counter/Proofs.lean");
    let scaffold = fs::read_to_string(&proofs).expect("scaffold");
    assert!(scaffold.contains("sorry"), "{scaffold}");
    let header = scaffold
        .split_once("namespace Counter.Challenge")
        .expect("scaffold namespace")
        .0;
    fs::write(&proofs, format!("{header}{NEG_COUNTER_PROOF}")).expect("write proof");
    assert!(
        !fs::read_to_string(&proofs)
            .expect("proof")
            .contains("sorry")
    );
    let gate = lean.join("comparator.json");

    let refine = kayo_ok(
        &[
            "prove",
            "refine",
            s(&src),
            "--comparator",
            s(&gate),
            "--paranoid",
            "--json",
        ],
        true,
    );
    assert_eq!(refine["verdict"], "accepted", "{refine:#}");
    assert_eq!(refine["mode"], "package+gate", "{refine:#}");
    let cmp = &refine["comparator"];
    assert_eq!(cmp["mode"], "harness", "{cmp:#}");
    assert_eq!(cmp["status"], "accepted", "{cmp:#}");
    assert_eq!(cmp["kernel_score"], "6/6", "{cmp:#}");
    assert_eq!(cmp["sandboxed"], true, "{cmp:#}");
    assert_eq!(cmp["paranoid"], true, "{cmp:#}");
    let adequacy = &refine["adequacy"][0];
    assert_eq!(adequacy["refinement"], "NegRefinesBase", "{adequacy:#}");
    for id in ["Q0", "Q1", "Q3", "Q4", "Q5", "Q6"] {
        assert_eq!(
            gate_status(adequacy, id)["status"],
            "passed",
            "{id}: {adequacy:#}"
        );
    }
    assert_eq!(
        gate_status(adequacy, "Q2")["status"],
        "skipped",
        "{adequacy:#}"
    );
    assert_eq!(
        gate_status(adequacy, "Q7")["status"],
        "missing",
        "kayo refine defers Q7 to sign-off: {adequacy:#}"
    );

    let log_dir = tmp.path().join("tlog");
    let log_file = log_dir.join("transparency-log.ndjson");
    let out = tmp.path().join("out");
    let report = kayo_ok(
        &[
            "certify",
            "sign-off",
            s(&src),
            "--comparator",
            s(&gate),
            "--out-dir",
            s(&out),
            "--log",
            s(&log_file),
            "--allow-unanchored-log",
            "--json",
        ],
        true,
    );
    assert_eq!(report["verdict"], "accepted", "{report:#}");
    let adequacy = &report["adequacy"][0];
    assert_eq!(adequacy["complete"], true, "{adequacy:#}");
    for id in ["Q0", "Q1", "Q3", "Q4", "Q5", "Q6", "Q7"] {
        assert_eq!(
            gate_status(adequacy, id)["status"],
            "passed",
            "{id}: {adequacy:#}"
        );
    }
    assert!(
        gate_status(adequacy, "Q2")["detail"]
            .as_str()
            .is_some_and(|d| d.starts_with("vacuously exempt")),
        "{adequacy:#}"
    );
    assert_eq!(report["log_seq"].as_u64(), Some(0));
    let opened = kayo_lang_verify::lang::v2_store::TransparencyLog::open(&log_file).expect("log");
    let entries = opened.entries().expect("entries");
    assert_eq!(entries.len(), 1);
    let kayo_lang_verify::lang::v2_store::LogEvent::SignOff(record) = &entries[0].event else {
        panic!("expected SignOff event");
    };
    assert_eq!(
        record.cert_digest.to_string(),
        report["cert_digest"].as_str().expect("cert")
    );
    assert!(
        record.comment.starts_with("adequacy=Q0-Q7:NegRefinesBase "),
        "{record:#?}"
    );
    let anchor = fs::read_to_string(log_dir.join("checkpoint.toml")).expect("anchored checkpoint");
    assert!(
        anchor.contains(&format!("min_checkpoint = {}", report["checkpoint"])),
        "{anchor}\n{report:#}"
    );
    assert!(
        report["checkpoint"]
            .as_str()
            .is_some_and(|c| c.starts_with("1:")),
        "{report:#}"
    );
    let ledger = fs::read_to_string(out.join("trust-ledger.toml")).expect("ledger");
    assert!(ledger.contains("verdict = \"accepted\""), "{ledger}");
}

/// Emits the `NEG_COUNTER` refinement of `src` into `lean` under Lean package name `lean_name`
/// (the default name of `src` when `None`), writes the closed proof into it, and returns the
/// gate JSON.
fn proved_counter_gate(src: &Path, lean: &Path, lean_name: Option<&str>) -> PathBuf {
    let mut args = vec!["prove", "refine", s(src), "--emit-lean", s(lean), "--json"];
    if let Some(name) = lean_name {
        args.extend(["--lean-name", name]);
    }
    let emitted = kayo_ok(&args, false);
    let pkg = emitted["lean"]["package"]
        .as_str()
        .expect("lean package")
        .to_owned();
    let proofs = lean.join(&pkg).join("Proofs.lean");
    let scaffold = fs::read_to_string(&proofs).expect("scaffold");
    let header = scaffold
        .split_once(&format!("namespace {pkg}.Challenge"))
        .expect("scaffold namespace")
        .0;
    let proof = NEG_COUNTER_PROOF
        .replace("Counter.", &format!("{pkg}."))
        .replace("open Counter\n", &format!("open {pkg}\n"));
    fs::write(&proofs, format!("{header}{proof}")).expect("write proof");
    lean.join("comparator.json")
}

#[test]
fn a_revoked_verdict_cannot_be_re_signed_under_another_lean_package_name() {
    if !lean_available() {
        eprintln!("skipping: lake or the built Lean prelude is unavailable");
        return;
    }
    let tmp = target_tmp();
    let src = write(tmp.path(), "counter.kayo", NEG_COUNTER);
    let renamed_src = write(tmp.path(), "counter2.kayo", NEG_COUNTER);
    let l1 = proved_counter_gate(&src, &tmp.path().join("L1"), None);
    let l2 = proved_counter_gate(&src, &tmp.path().join("L2"), Some("Counter2"));
    let l3 = proved_counter_gate(&renamed_src, &tmp.path().join("L3"), None);
    assert!(
        fs::read_to_string(tmp.path().join("L3/Counter2/Challenge.lean")).is_ok(),
        "the renamed copy defaults to Lean package Counter2"
    );
    let log_dir = tmp.path().join("tlog");
    let log_file = log_dir.join("transparency-log.ndjson");
    let sign = |src: &Path, gate: &Path, out: &str, log_opt: Option<&Path>| {
        let out = tmp.path().join(out);
        let mut args = vec![
            "certify".to_owned(),
            "sign-off".to_owned(),
            s(src).to_owned(),
            "--comparator".to_owned(),
            s(gate).to_owned(),
            "--out-dir".to_owned(),
            s(&out).to_owned(),
            "--json".to_owned(),
        ];
        if let Some(log) = log_opt {
            args.extend(["--log".to_owned(), s(log).to_owned()]);
            if !log_dir.join("checkpoint.toml").exists() {
                args.push("--allow-unanchored-log".to_owned());
            }
        }
        let args: Vec<&str> = args.iter().map(String::as_str).collect();
        kayo_json(&args, true)
    };
    let (ok, first, stderr) = sign(&src, &l1, "o1", Some(&log_file));
    assert!(ok, "{stderr}\n{first:#}");
    assert_eq!(first["verdict"], "accepted", "{first:#}");
    let verdict = first["verdict_digest"].as_str().expect("verdict").to_owned();
    let cert = first["cert_digest"].as_str().expect("cert").to_owned();

    for (src, gate, out) in [(&src, &l2, "p2"), (&renamed_src, &l3, "p3")] {
        let (ok, preview, stderr) = sign(src, gate, out, None);
        assert!(ok, "{stderr}\n{preview:#}");
        assert_eq!(preview["verdict"], "accepted", "{preview:#}");
        assert_eq!(
            preview["verdict_digest"].as_str(),
            Some(verdict.as_str()),
            "the same claim under Lean package Counter2 keeps its verdict: {preview:#}"
        );
        assert_ne!(
            preview["cert_digest"].as_str(),
            Some(cert.as_str()),
            "the certificate still binds the exact qualified names"
        );
    }

    let revoke = kayo_ok(
        &[
            "certify",
            "revoke",
            &verdict,
            "--scope",
            "verdict",
            "--reason",
            "unsound claim",
            "--log",
            s(&log_file),
            "--json",
        ],
        false,
    );
    assert_eq!(revoke["revoked"][0]["scope"], "verdict", "{revoke:#}");

    for (src, gate, out) in [
        (&src, &l1, "r1"),
        (&src, &l2, "r2"),
        (&renamed_src, &l3, "r3"),
    ] {
        let (ok, report, stderr) = sign(src, gate, out, Some(&log_file));
        assert!(!ok, "{} with {} must be refused: {report:#}", s(src), s(gate));
        assert!(stderr.contains("permanently revoked"), "{stderr}");
        assert!(!tmp.path().join(out).join("chain.html").exists());
    }
    let signoff_count = kayo_lang_verify::lang::v2_store::TransparencyLog::open(&log_file)
        .expect("log")
        .entries()
        .expect("entries")
        .iter()
        .filter(|e| matches!(e.event, kayo_lang_verify::lang::v2_store::LogEvent::SignOff(_)))
        .count();
    assert_eq!(signoff_count, 1, "no renamed sign-off was written");
}

fn z3_on_path() -> bool {
    kayo_process::run(&ProcessSpec::new("z3").arg("--version")).is_ok_and(|o| o.success())
}

#[test]
fn dsl_prove_succeeds_on_loaded_abi_and_implication_packages() {
    if !z3_on_path() {
        eprintln!("skipping: z3 is unavailable");
        return;
    }
    let corpus = repo_root().join("semantics/kayo-lang/corpus/15-abi-refinement-v2.kayo");
    let tmp = target_tmp();
    let honest = write(
        tmp.path(),
        "honest.kayo",
        "law honest: forall x: U64. (x > 5) ==> (x > 4);\n",
    );
    for path in [&corpus, &honest] {
        let out = kayo_raw(&["prove", "laws", s(path), "--json"], false);
        let text = format!("{}\n{}", out.stdout_lossy(), out.stderr_lossy());
        assert!(out.success(), "dsl prove {}: {text}", s(path));
        assert!(!text.contains("owned by no loaded module"), "{text}");
        let report: Value = serde_json::from_slice(&out.stdout).expect("prove JSON");
        assert_eq!(report["tool_errors"], 0, "{report:#}");
        assert_eq!(report["unknown"], 0, "{report:#}");
        assert_eq!(report["refuted"], 0, "{report:#}");
    }
    let out = kayo_raw(&["prove", "laws", s(&honest), "--json"], false);
    let report: Value = serde_json::from_slice(&out.stdout).expect("prove JSON");
    assert_eq!(report["laws"][0]["status"], "proved", "{report:#}");
    assert_eq!(report["non_vacuous"]["honest"], true, "{report:#}");
}

#[test]
fn dsl_prove_catches_the_r3_q1_vacuity_bypasses() {
    if !z3_on_path() {
        eprintln!("skipping: z3 is unavailable");
        return;
    }
    let tmp = target_tmp();
    let src = write(
        tmp.path(),
        "bypass.kayo",
        "law r3_or: forall x: U64. ((x > 5 && x < 3) ==> x == 99) || x == 12345;
law r3_not: forall x: U64. !((x > 5 && x < 3) && !(x == 99));
law r3_let: forall x: U64. { let v = ((x > 5 && x < 3) ==> x == 99); v };
",
    );
    let (_, report, stderr) = kayo_json(&["prove", "laws", s(&src), "--json"], false);
    for law in ["r3_or", "r3_not", "r3_let"] {
        let entry = report["laws"]
            .as_array()
            .and_then(|l| l.iter().find(|e| e["name"] == law))
            .unwrap_or_else(|| panic!("{law}: {stderr}\n{report:#}"));
        assert_eq!(entry["status"], "refuted", "{law}: {report:#}");
        assert!(
            entry["detail"].as_str().is_some_and(|d| d.starts_with("vacuous")),
            "{law}: {report:#}"
        );
        assert_eq!(report["non_vacuous"][law], false, "{law}: {report:#}");
    }
}

#[test]
fn law_only_packages_need_law_only_and_a_non_vacuous_z3_law_q1() {
    if !z3_on_path() {
        eprintln!("skipping: z3 is unavailable");
        return;
    }
    let tmp = target_tmp();
    let vacuous = write(
        tmp.path(),
        "vacuous.kayo",
        "law vac: forall x: U64. ((x > 5 && x < 3) ==> x == 99) || x == 12345;\n",
    );
    let honest = write(
        tmp.path(),
        "honest.kayo",
        "law honest: forall x: U64. (x > 5) ==> (x > 4);\n",
    );
    let sign = |src: &Path, tag: &str, law_only: bool| {
        let out = tmp.path().join(format!("out-{tag}"));
        let log_file = tmp.path().join(format!("tlog-{tag}/transparency-log.ndjson"));
        let mut args = vec![
            "certify",
            "sign-off",
            s(src),
            "--out-dir",
            s(&out),
            "--log",
            s(&log_file),
            "--allow-unanchored-log",
            "--json",
        ];
        if law_only {
            args.push("--law-only");
        }
        let args: Vec<String> = args.into_iter().map(str::to_owned).collect();
        let args: Vec<&str> = args.iter().map(String::as_str).collect();
        let (ok, _, stderr) = kayo_json(&args, false);
        assert!(!ok, "{tag}: a law-only logged sign-off without a gate is never accepted");
        assert!(!log_file.exists(), "{tag}: {stderr}");
        stderr
    };
    let stderr = sign(&honest, "no-flag", false);
    assert!(stderr.contains("--law-only"), "{stderr}");
    let stderr = sign(&vacuous, "vacuous", true);
    assert!(stderr.contains("Z3 law Q1"), "{stderr}");
    assert!(stderr.contains("law `vac` lacks non-vacuity"), "{stderr}");
    let stderr = sign(&honest, "honest", true);
    assert!(!stderr.contains("Z3 law Q1"), "{stderr}");
    assert!(
        stderr.contains("requires an accepted live comparator run"),
        "an honest law passes Q1 and only lacks a gate: {stderr}"
    );
}

#[test]
fn refine_surfaces_law_q1_and_revoke_blocks_refine_and_hillclimb() {
    if !z3_on_path() {
        eprintln!("skipping: z3 is unavailable");
        return;
    }
    let tmp = TempDir::new().expect("tempdir");
    let bad_law = write(
        tmp.path(),
        "bad_law.kayo",
        "law impossible: forall x: U64. (x > 5 && x < 3) ==> x == 99;\n",
    );
    let (clean, report, stderr) = kayo_json(&["prove", "refine", s(&bad_law), "--json"], false);
    assert!(!clean, "vacuous law must reject `kayo refine`: {report:#}\n{stderr}");
    assert_eq!(report["verdict"], "rejected", "{report:#}");
    assert_eq!(report["law_q1"]["complete"], false, "{report:#}");

    let good = write(
        tmp.path(),
        "good.kayo",
        "pub transparent fn id(x: U64) -> U64 { x }\nlaw id_eq: forall x: U64. id(x) == x;\ntest t0 { id(1) }\n",
    );
    let log_file = tmp.path().join("tlog/transparency-log.ndjson");
    let (clean, report, stderr) =
        kayo_json(&["prove", "refine", s(&good), "--log", s(&log_file), "--json"], false);
    assert!(clean, "clean package before revocation: {report:#}\n{stderr}");
    assert_eq!(report["law_q1"]["complete"], true, "{report:#}");

    let digest = format!("blake3:{}", "de".repeat(32));
    kayo_ok(
        &[
            "certify",
            "revoke",
            &digest,
            "--log",
            s(&log_file),
            "--scope",
            "verdict",
            "--reason",
            "compromised proof",
            "--json",
        ],
        false,
    );

    let (clean, report, _) =
        kayo_json(&["prove", "refine", s(&good), "--log", s(&log_file), "--json"], false);
    assert!(!clean, "revocation must block `kayo refine`: {report:#}");
    assert_eq!(report["verdict"], "rejected", "{report:#}");
    assert!(report["revoked"].as_str().is_some(), "{report:#}");

    let (clean, report, _) = kayo_json(
        &["hillclimb", s(&good), "--fast", "--log", s(&log_file), "--json"],
        false,
    );
    assert!(!clean, "revocation must block `kayo hillclimb`: {report:#}");
    assert_eq!(report["soundness_ok"], false, "{report:#}");
}
