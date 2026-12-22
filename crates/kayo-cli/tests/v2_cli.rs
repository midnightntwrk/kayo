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

fn lean_available() -> bool {
    kayo_process::run(&ProcessSpec::new("lake").arg("--version")).is_ok_and(|o| o.success())
        && repo_root().join("lean/kayo-v2-showcase/.lake").is_dir()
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
    let r = resolve(&signature, &old);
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
}

#[test]
#[expect(clippy::too_many_lines, reason = "one end-to-end showcase scenario")]
fn refine_and_sign_off_against_the_v2_showcase_comparator() {
    if !lean_available() {
        eprintln!("skipping: lake or the built lean/kayo-v2-showcase is unavailable");
        return;
    }
    let gate = showcase();
    let refine = kayo_ok(&["refine", s(&gate), "--paranoid", "--json"], true);
    assert_eq!(refine["verdict"], "accepted", "{refine:#}");
    assert_eq!(refine["mode"], "gate");
    let cmp = &refine["comparator"];
    assert_eq!(cmp["mode"], "live");
    assert_eq!(cmp["kernel_score"], "6/6", "{cmp:#}");
    assert_eq!(cmp["sandboxed"], true, "{cmp:#}");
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

    let revocation = kayo_cas_core::v2::RevocationRecord {
        scope: kayo_cas_core::v2::RevocationScope::Cert(
            kayo_cas_core::v2::parse_blake3_digest(&format!("blake3:{cert}")).expect("digest"),
        ),
        revoker: "security@kayo".to_owned(),
        reason: "kernel bug".to_owned(),
        superseded_by: None,
    };
    kayo_cas_core::v2::write_revocation_crdt_toml(&crdt, &revocation).expect("revoke");
    let out3 = tmp.path().join("c");
    let revoked = sign(&out3);
    assert!(!revoked.success(), "signing a revoked cert must fail closed");
    assert!(
        revoked.stderr_lossy().contains("permanently revoked"),
        "{}",
        revoked.stderr_lossy()
    );
    assert!(!out3.join("chain.html").exists(), "no artifacts for a revoked cert");
    assert_eq!(
        kayo_cas_core::v2::read_crdt_dir(&crdt).expect("crdt").signoffs.len(),
        1
    );
}

#[test]
fn package_sign_off_attaches_a_comparator_and_discharges_premises() {
    if !lean_available() {
        eprintln!("skipping: lake or the built lean/kayo-v2-showcase is unavailable");
        return;
    }
    let tmp = TempDir::new().expect("tempdir");
    let app = workspace(&tmp.path().join("ws"), &DEFAULT_MATH);
    let gate = showcase();
    let out = tmp.path().join("out");
    let report = kayo_ok(
        &[
            "sign-off",
            s(&app),
            "--comparator",
            s(&gate),
            "--paranoid",
            "--discharge",
            "local_assumption=FriSidecar.thm_e2e_discharged",
            "--out-dir",
            s(&out),
            "--json",
        ],
        true,
    );
    assert_eq!(report["verdict"], "accepted", "{report:#}");
    let ledger_text = fs::read_to_string(out.join("trust-ledger.toml")).expect("ledger");
    let ledger: toml::Value = toml::from_str(&ledger_text).expect("toml");
    let proved_premises: Vec<&str> = ledger["proved"]
        .as_array()
        .expect("proved")
        .iter()
        .filter(|p| p["kind"].as_str() == Some("sidecar-premise"))
        .map(|p| p["name"].as_str().expect("name"))
        .collect();
    assert_eq!(proved_premises, ["ZkAirPkg.FriFoldingPremise", "local_assumption"]);
    let assumed: Vec<&str> = ledger["assumed"]
        .as_array()
        .expect("assumed")
        .iter()
        .map(|a| a["name"].as_str().expect("name"))
        .collect();
    assert_eq!(assumed, ["Crypto", "CryptoSpec.HashROPremise", "hash_inj"], "{ledger_text}");
}
