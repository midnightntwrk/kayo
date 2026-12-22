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
    let bin = env!("CARGO_BIN_EXE_kayo");
    let spec = if lean {
        if let Some(parent) = Path::new(LAKE_LOCK).parent() {
            fs::create_dir_all(parent).expect("lock dir");
        }
        ProcessSpec::new("flock")
            .args([LAKE_LOCK, bin])
            .args(args)
            .env("LEAN_NUM_THREADS", "4")
    } else {
        ProcessSpec::new(bin).args(args)
    };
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
        &["resolve", "--explain", s(new), "--against", s(old), "--json"],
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
    let report = kayo_ok(&["selftest", "prims", "--json"], true);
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

    let plain = kayo_ok(&["resolve", s(&old), "--json"], false);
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
        &["resolve", "--explain", s(&signature), "--against", s(&old), "--json"],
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
        &["resolve", "--explain", s(&added), "--against", s(&old), "--json"],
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
    let report = kayo_ok(&["refine", s(pkg), "--json"], false);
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

    let refine = kayo_ok(&["refine", s(&head), "--json"], false);
    assert_eq!(refine["verdict"], "elaborated", "{refine:#}");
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
    let refine = kayo_ok(&["refine", s(&gate), "--paranoid", "--json"], true);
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
    let crdt = tmp.path().join("crdt");
    let sign = |out: &Path| {
        kayo_raw(
            &[
                "sign-off",
                s(&gate),
                "--paranoid",
                "--out-dir",
                s(out),
                "--crdt-dir",
                s(&crdt),
                "--signer",
                "ci@kayo",
                "--json",
            ],
            true,
        )
    };
    let (out1, out2) = (tmp.path().join("a"), tmp.path().join("b"));
    let first = sign(&out1);
    assert!(first.success(), "{}\n{}", first.stdout_lossy(), first.stderr_lossy());
    let report: Value = serde_json::from_slice(&first.stdout).expect("json");
    assert_eq!(report["verdict"], "accepted", "{report:#}");
    let cert = report["cert_digest"].as_str().expect("cert digest").to_owned();
    let record_path = PathBuf::from(report["signoff"].as_str().expect("signoff path"));
    assert_eq!(record_path.parent(), Some(crdt.join("signoffs").as_path()));
    let record: toml::Value =
        toml::from_str(&fs::read_to_string(&record_path).expect("record")).expect("record toml");
    assert_eq!(record["schema"].as_str(), Some("kayo-v2-signoff"));
    assert_eq!(record["cert_digest"].as_str(), Some(format!("blake3:{cert}").as_str()));
    assert_eq!(record["signer"].as_str(), Some("ci@kayo"));
    let snapshot = kayo_cas_core::v2::read_crdt_dir(&crdt).expect("CRDT dir verifies");
    assert_eq!(snapshot.signoffs.len(), 1);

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
        kayo_cas_core::v2::read_crdt_dir(&crdt).expect("crdt").signoffs.len(),
        1,
        "re-signing is idempotent"
    );

    let verdict = report["verdict_digest"].as_str().expect("verdict digest").to_owned();
    let revoke = |digest: &str, scope: &str| {
        kayo_ok(
            &[
                "revoke",
                digest,
                "--crdt-dir",
                s(&crdt),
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

    fs::remove_dir_all(crdt.join("revocations")).expect("drop revocation files");
    refused(&tmp.path().join("f"));
    assert_eq!(
        kayo_cas_core::v2::read_crdt_dir(&crdt).expect("crdt").signoffs.len(),
        2,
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
    let emitted = kayo_ok(
        &[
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
    assert_eq!(emitted["verdict"], "elaborated", "{emitted:#}");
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
        &["refine", s(&app), "--comparator", s(&own_gate), "--json"],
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

    let (clean, refine, _) = kayo_json(&["refine", s(&receipt), "--paranoid", "--json"], false);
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

    let crdt = tmp.path().join("crdt");
    let out = tmp.path().join("out");
    let (clean, _, stderr) = kayo_json(
        &[
            "sign-off",
            s(&receipt),
            "--out-dir",
            s(&out),
            "--crdt-dir",
            s(&crdt),
            "--json",
        ],
        false,
    );
    assert!(!clean, "a receipt must never be CRDT-signed");
    assert!(!stderr.contains(s(tmp.path())), "errors must not leak paths: {stderr}");
    assert!(
        !crdt.join("signoffs").exists()
            || fs::read_dir(crdt.join("signoffs")).expect("signoffs").next().is_none(),
        "no sign-off record for a receipt"
    );
    if let Ok(ledger) = fs::read_to_string(out.join("trust-ledger.toml")) {
        assert!(!ledger.contains("verdict = \"accepted\""), "{ledger}");
    }
}

#[test]
fn revoke_requires_a_logged_digest_or_an_explicit_scope() {
    let tmp = TempDir::new().expect("tempdir");
    let crdt = tmp.path().join("crdt");
    let digest = format!("blake3:{}", "ab".repeat(32));
    let args = |scope: &str| {
        [
            "revoke".to_owned(),
            digest.clone(),
            "--crdt-dir".to_owned(),
            s(&crdt).to_owned(),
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
    let snapshot = kayo_cas_core::v2::read_crdt_dir(&crdt).expect("CRDT dir verifies");
    assert_eq!(snapshot.revocations.len(), 1);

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
