#![forbid(unsafe_code)]
//! Root-package scoping of default hillclimb obligations.
//!
//! An imported dependency package owns its own `hillclimb.toml` gates, so the default dynamic
//! rule/step obligations and the `[coverage]` semantic universe of a flow enumerate only
//! declarations of the package being compiled ([`QualKey::ROOT_PKG`]). Explicitly declared
//! `[[obligation]] rules = [...]` entries may still name dependency declarations.
//!
//! [`QualKey::ROOT_PKG`]: crate::lang::core_hash::QualKey::ROOT_PKG

use std::collections::BTreeSet;

use crate::lang::ast::DeclNamespace;
use crate::lang::core_ir::CoreProgram;
use crate::lang::coverage::CoverageSchema;
use crate::lang::hillclimb::is_root_package_decl;

/// Ownership view of one program's declarations.
#[derive(Clone, Copy)]
pub(crate) struct RootScope<'a> {
    core: &'a CoreProgram,
}

impl<'a> RootScope<'a> {
    pub(crate) const fn new(core: &'a CoreProgram) -> Self {
        Self { core }
    }

    fn owns(self, ns: DeclNamespace, name: &str) -> bool {
        is_root_package_decl(&self.core.decl_modules, ns, name)
    }

    pub(crate) fn owns_machine(self, name: &str) -> bool {
        self.owns(DeclNamespace::Machine, name)
    }

    pub(crate) fn owns_fn(self, name: &str) -> bool {
        self.owns(DeclNamespace::Value, name)
    }

    pub(crate) fn owns_grammar(self, name: &str) -> bool {
        self.owns(DeclNamespace::Grammar, name)
    }

    /// `[coverage]` obligation IDs of `schema` introduced by dependency-package declarations.
    ///
    /// `pool::<M>::*` obligations are attributed to the `Pool<M>` use site, which the schema
    /// does not record, so they are never classified as dependency-owned.
    pub(crate) fn foreign_obligations(self, schema: &CoverageSchema) -> BTreeSet<String> {
        let mut out = self.foreign_decl_obligations(schema);
        out.extend(self.foreign_static_obligations(schema));
        out
    }

    fn foreign_rule(self, schema: &CoverageSchema, rid: u32) -> bool {
        !self.owns_machine(&schema.rules[rid as usize].machine)
    }

    fn foreign_fn(self, schema: &CoverageSchema, fid: u32) -> bool {
        !self.owns_fn(&schema.fns[fid as usize].name)
    }

    /// Depth-1 rule, function, branch, guard, and effect obligations.
    fn foreign_decl_obligations(self, schema: &CoverageSchema) -> BTreeSet<String> {
        let rules = schema
            .rules
            .iter()
            .filter(|r| self.foreign_rule(schema, r.id));
        let fns = schema.fns.iter().filter(|f| self.foreign_fn(schema, f.id));
        let branches = schema.branches.iter().filter(|b| !self.owns_fn(&b.fn_name));
        let effects = schema
            .effect_ops
            .iter()
            .filter(|e| !self.owns(DeclNamespace::Effect, &e.effect));
        let guards = schema.guards.iter().filter(|g| {
            if let Some(f) = g.key.strip_prefix("fn::") {
                !self.owns_fn(f)
            } else if let Some(rest) = g.key.strip_prefix("rule::") {
                rest.split("::")
                    .next()
                    .is_some_and(|m| !self.owns_machine(m))
            } else {
                false
            }
        });
        rules
            .map(|r| &r.obligation_id)
            .chain(fns.map(|f| &f.obligation_id))
            .chain(branches.map(|b| &b.obligation_id))
            .chain(effects.map(|e| &e.obligation_id))
            .chain(guards.flat_map(|g| std::iter::once(&g.non_vacuous_id).chain(&g.mcdc_ids)))
            .cloned()
            .collect()
    }

    /// Grammar, `bits!`, and static depth-2 window/edge/path obligations.
    fn foreign_static_obligations(self, schema: &CoverageSchema) -> BTreeSet<String> {
        let foreign_grammar =
            |id: &str| id.split("::").next().is_none_or(|g| !self.owns_grammar(g));
        let foreign_kind_grammar = |id: &str| {
            id.split_once("::")
                .is_some_and(|(_, rest)| foreign_grammar(rest))
        };
        let foreign_bits = |id: &str| {
            id.strip_prefix("bits::")
                .and_then(|rest| rest.split('#').next())
                .is_some_and(|f| !self.owns_fn(f))
        };
        let mut out: BTreeSet<String> = schema
            .grammar_parse_obligations
            .iter()
            .chain(&schema.static_grammar_negatives)
            .chain(&schema.static_lexer_boundaries)
            .filter(|id| foreign_kind_grammar(id))
            .chain(
                schema
                    .static_bits_pairs
                    .iter()
                    .filter(|id| foreign_bits(id)),
            )
            .cloned()
            .collect();
        for &(r1, r2) in &schema.static_rule_windows {
            if self.foreign_rule(schema, r1) {
                out.insert(schema.rule_window_id(r1, r2));
            }
        }
        for &(caller, callee) in &schema.static_call_edges {
            if self.foreign_fn(schema, caller) {
                out.insert(schema.call_edge_id(caller, callee));
            }
        }
        for &(rid, eid) in &schema.static_effect_edges {
            if self.foreign_rule(schema, rid) {
                out.insert(schema.effect_edge_id(rid, eid));
            }
        }
        for (parent, child) in &schema.static_syntax_paths {
            if foreign_grammar(parent) {
                out.insert(CoverageSchema::syntax_path_id(parent, child));
            }
        }
        for (parent, slot, child) in &schema.static_syntax_slots {
            if foreign_grammar(parent) {
                out.insert(CoverageSchema::syntax_slot_id(parent, *slot, child));
            }
        }
        out
    }

    /// Removes every dependency-owned obligation of `schema` from `universe`.
    pub(crate) fn retain_root_obligations(
        self,
        schema: &CoverageSchema,
        universe: &mut BTreeSet<String>,
    ) {
        let foreign = self.foreign_obligations(schema);
        universe.retain(|id| !foreign.contains(id));
    }

    /// Whether the `law_antecedent::<law>` obligation `id` belongs to a root-package law.
    pub(crate) fn owns_law_obligation(self, id: &str) -> bool {
        id.strip_prefix("law_antecedent::")
            .is_none_or(|law| self.owns(DeclNamespace::Law, law))
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;
    use std::path::Path;

    use super::RootScope;
    use crate::lang::audit::{AuditOptions, run_audit};
    use crate::lang::compare::CompareLeg;
    use crate::lang::coverage::{CoverageConfig, CoverageFamilyConfig, CoverageSchema};

    const DEP: &str = "pub fn d0(x: Int) -> Int { x - 1 }\n\
        pub fn d1(x: Int) -> Int { x * 2 + 3 }\n\
        pub fn d2(x: Int) -> Int { d0(x) + d1(x) }\n\
        pub fn d3(x: Int) -> Int { if x > 0 { x - 1 } else { x + 1 } }\n\
        pub machine Counter {\n    tapes { n: Int }\n    rule bump(v: Int) {\n        n: c => c + v + 1,\n    }\n    rule reset() {\n        n: _ => 0,\n    }\n}\n";

    const APP: &str = "import dep::m::{d0, d1, d3, Counter};\n\
        const K: Int = 4;\n\
        fn r0(x: Int) -> Int { d0(x) + d1(x) - 1 }\n\
        fn r1(x: Int) -> Int { d1(x) * 2 }\n\
        machine Acc {\n    tapes { total: Int }\n    rule add(v: Int) {\n        total: t => t + r0(v) + K,\n    }\n}\n\
        fn eval_src(s: Str) -> Int { r0(2) + r1(4) + d3(2) }\n\
        test acc { Acc::init({ total: 0 }).add(2).last.tapes.total == 11 }\n\
        test counter { Counter::init({ n: 0 }).bump(5).last.tapes.n == 6 }\n";

    const DEP_NAMES: [&str; 5] = ["d0", "d1", "d2", "d3", "Counter"];

    fn write(root: &Path, rel: &str, contents: &str) {
        let path = root.join(rel);
        std::fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
        std::fs::write(path, contents).expect("write");
    }

    fn workspace(root: &Path) {
        write(
            root,
            "dep/kayo.toml",
            "[package]\nname = \"dep\"\nversion = \"0.1.0\"\nentry = \"m.kayo\"\n",
        );
        write(root, "dep/m.kayo", DEP);
        write(
            root,
            "app/kayo.toml",
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n\n[dependencies]\ndep = { path = \"../dep\" }\n",
        );
        write(root, "app/main.kayo", APP);
        write(root, "a.txt", "a");
        write(
            root,
            "hillclimb.toml",
            "[spec]\nentry = \"app/kayo.toml\"\ndriver = \"source\"\neval = \"eval_src\"\n\n[[case]]\nid = \"a\"\nfile = \"a.txt\"\nexpect = \"ok:int(30)\"\n",
        );
    }

    fn names_dep_decl(id: &str) -> bool {
        id.split(|c: char| !c.is_alphanumeric() && c != '_')
            .any(|token| DEP_NAMES.contains(&token))
    }

    #[test]
    fn coverage_universe_excludes_dependency_owned_obligations() {
        let dir = tempfile::tempdir().expect("tempdir");
        workspace(dir.path());
        let core = crate::lang::elaborate_project_or_path(&dir.path().join("app/kayo.toml"))
            .expect("elaborate app -> dep");
        let schema = CoverageSchema::from_program(&core);
        let depth2 = CoverageFamilyConfig {
            depth: Some(2),
            ..CoverageFamilyConfig::default()
        };
        let cfg = CoverageConfig {
            depth: 2,
            rule_windows: depth2.clone(),
            call_edges: depth2.clone(),
            effect_edges: depth2,
            ..CoverageConfig::default()
        };
        let full = schema.obligations_for_config(&cfg);
        let scope = RootScope::new(&core);
        let foreign = scope.foreign_obligations(&schema);
        let mut universe = full.clone();
        scope.retain_root_obligations(&schema, &mut universe);

        for dep in ["fn::d0", "fn::d1", "fn::d3"] {
            assert!(
                full.contains(dep),
                "{dep} must exist before scoping: {full:?}"
            );
        }
        assert!(full.iter().any(|id| id.contains("Counter")), "{full:?}");
        assert!(
            foreign.iter().any(|id| id.starts_with("fn_if::")),
            "{foreign:?}"
        );
        assert!(
            foreign
                .iter()
                .any(|id| id.starts_with("rule_win::Counter::")),
            "{foreign:?}"
        );
        assert!(universe.is_disjoint(&foreign));
        let leaked: Vec<&String> = universe
            .iter()
            .filter(|id| !id.starts_with("call_edge::") && names_dep_decl(id))
            .collect();
        assert!(
            leaked.is_empty(),
            "dependency obligations leaked: {leaked:?}"
        );
        for id in universe.iter().filter(|id| id.starts_with("call_edge::")) {
            let caller = id
                .trim_start_matches("call_edge::")
                .split("->")
                .next()
                .expect("caller");
            assert!(!DEP_NAMES.contains(&caller), "{id}");
        }
        let root_rules: BTreeSet<&str> = schema
            .rules
            .iter()
            .filter(|r| r.machine == "Acc")
            .map(|r| r.obligation_id.as_str())
            .chain(
                schema
                    .fns
                    .iter()
                    .filter(|f| ["r0", "r1", "eval_src"].contains(&f.name.as_str()))
                    .map(|f| f.obligation_id.as_str()),
            )
            .collect();
        assert_eq!(root_rules.len(), 4, "{root_rules:?}");
        for id in root_rules {
            assert!(universe.contains(id), "{id} missing from {universe:?}");
        }

        let uncovered = crate::lang::audit::patterns::uncovered_obligations_for_fuzzing(
            &core,
            &cfg,
            &crate::lang::coverage::RichCaseCoverage::default(),
        );
        assert!(!uncovered.is_empty());
        assert!(
            uncovered.iter().all(|id| !foreign.contains(id)),
            "{uncovered:?}"
        );
    }

    #[test]
    fn hillclimb_audit_scopes_obligations_coverage_and_mutants_to_the_root_package() {
        let dir = tempfile::tempdir().expect("tempdir");
        workspace(dir.path());
        let opts = AuditOptions {
            legs: vec![CompareLeg::CoreEval],
            run_mutations: true,
            mutation_cap: 512,
            run_prove: false,
            run_fuzz: false,
            ..AuditOptions::default()
        };
        let report = run_audit(&dir.path().join("hillclimb.toml"), &opts).expect("audit");
        let case = report.cases.iter().find(|c| c.id == "a").expect("case a");
        assert!(case.parity_ok, "{case:?}");

        let rules: BTreeSet<&str> = report
            .coverage
            .rules
            .iter()
            .map(|r| r.rule.as_str())
            .collect();
        assert_eq!(
            rules,
            BTreeSet::from(["Acc::add", "fn::eval_src", "fn::r0", "fn::r1"]),
            "{:?}",
            report.coverage.rules
        );
        assert!(
            report.coverage.rules.iter().all(|r| r.hits > 0),
            "{:?}",
            report.coverage.rules
        );

        let semantic = report
            .axes
            .iter()
            .find(|a| a.key == "semantic-depth-coverage")
            .expect("semantic coverage axis");
        assert!(semantic.total > 0);
        assert_eq!(
            (semantic.passed, semantic.uncovered),
            (semantic.total, 0),
            "{semantic:?} gaps: {:?}",
            report.gaps
        );

        let mutations = &report.mutations;
        let tags: Vec<&String> = mutations
            .killed_tags
            .iter()
            .chain(&mutations.survived)
            .chain(mutations.inconclusive.keys())
            .collect();
        assert_eq!(tags.len(), mutations.total, "{tags:?}");
        let owners: BTreeSet<&str> = tags
            .iter()
            .filter_map(|tag| tag.rsplit("::").next()?.split('.').nth(1))
            .collect();
        assert_eq!(
            owners,
            BTreeSet::from(["Acc", "K", "eval_src", "r0", "r1"]),
            "{tags:?}"
        );
    }

    #[test]
    #[expect(clippy::too_many_lines, reason = "end-to-end workspace setup verifying law, grammar, and entry-transform caching")]
    fn dependency_implication_laws_and_grammars_do_not_leak_and_entry_transforms_cache() {
        let dir = tempfile::tempdir().expect("tempdir");
        let root = dir.path();
        write(
            root,
            "dep/kayo.toml",
            "[package]\nname = \"dep\"\nversion = \"0.1.0\"\nentry = \"m.kayo\"\n",
        );
        write(
            root,
            "dep/m.kayo",
            r#"
pub fn dep_positive(x: Int) -> Bool { x > 0 }
law dep_imp: forall x: Int. dep_positive(x) ==> x >= 1;
pub enum DepVal { One(Int) }
tokens DepLex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
pub grammar DepLang: DepLex <-> DepVal {
    DepVal {
        "a" n:Num <-> DepVal::One(n);
    }
}
"#,
        );
        write(
            root,
            "app/kayo.toml",
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\nentry = \"main.kayo\"\n\n[dependencies]\ndep = { path = \"../dep\" }\n",
        );
        write(
            root,
            "app/main.kayo",
            r#"
import dep::m::{dep_positive};
enum RootVal { Two(Int) }
tokens RootLex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar RootLang: RootLex <-> RootVal {
    RootVal {
        "b" n:Num <-> RootVal::Two(n);
    }
}
fn eval_src(s: Str) -> Str {
    if dep_positive(1) && s == "b 2" { "ok:2" } else { "refused:bad" }
}
"#,
        );
        write(root, "b.txt", "b 2");
        write(
            root,
            "hillclimb.toml",
            r#"
[spec]
entry = "app/kayo.toml"
driver = "source"
eval = "eval_src"

[hillclimb]
grammar_class = "lr1"

[coverage]
non_vacuous = "strict"

[[subject]]
kind = "core-eval"

[[subject]]
kind = "native"

[[case]]
id = "b"
file = "b.txt"
expect = "ok:2"
"#,
        );

        let cache = crate::lang::cache::MemoryCache::new();
        let opts = AuditOptions {
            run_mutations: false,
            run_prove: false,
            run_fuzz: true,
            gate: true,
            ..AuditOptions::default()
        };
        let objects = crate::lang::audit::ObjectOptions {
            cache: Some(&cache),
            ..Default::default()
        };
        let manifest = root.join("hillclimb.toml");
        let report =
            crate::lang::audit::run_audit_with_objects(&manifest, &opts, &objects).expect("audit");

        // 1. Dependency implication law must not leak into unverified_law_antecedents / gate_failures / gaps.
        assert!(
            !report
                .gate_failures
                .iter()
                .any(|f| f.contains("dep_imp")),
            "dependency implication law leaked into gate_failures: {:?}",
            report.gate_failures
        );
        assert!(
            !report
                .gaps
                .iter()
                .any(|g| g.id.contains("dep_imp")),
            "dependency implication law leaked into gaps: {:?}",
            report.gaps
        );

        // 2. Dependency grammar must not leak into proofs.grammars, GrammarToolingAxis, or GrammarGenParityAxis.
        let proof_grammars: Vec<&str> = report
            .proofs
            .grammars
            .iter()
            .map(|g| g.grammar_name.as_str())
            .collect();
        assert_eq!(proof_grammars, ["RootLang"]);
        let tooling_ax = report
            .axes
            .iter()
            .find(|a| a.key == "grammar-tooling")
            .expect("grammar-tooling axis");
        assert_eq!((tooling_ax.passed, tooling_ax.total), (1, 1));
        let gf = report.grammar_fuzz.as_deref().expect("grammar fuzz");
        assert_eq!(gf.grammars_checked, ["RootLang"]);
        assert!(report.soundness_ok, "{:?}", report.soundness_failures);

        // 3. Second audit with the same cache hits the `entry-transforms` CAS entry.
        let report2 =
            crate::lang::audit::run_audit_with_objects(&manifest, &opts, &objects).expect("warm audit");
        assert!(report2.cache_hits > 0, "warm run should record CAS hits");
        assert_eq!(
            report2.cache_misses, 0,
            "warm run should have zero misses (including entry-transforms): hits={}, misses={}",
            report2.cache_hits, report2.cache_misses
        );

        // 4. When root declares no grammar of its own, dependency grammar must not activate grammar axes.
        write(
            root,
            "app/main.kayo",
            "import dep::m::{dep_positive};\nfn eval_src(s: Str) -> Str {\n    if dep_positive(1) && s == \"b 2\" { \"ok:2\" } else { \"refused:bad\" }\n}\n",
        );
        let report3 =
            crate::lang::audit::run_audit_with_objects(&manifest, &opts, &objects).expect("no-root-grammar audit");
        assert!(report3.proofs.grammars.is_empty(), "{:?}", report3.proofs.grammars);
        assert!(report3.grammar_fuzz.is_none(), "{:?}", report3.grammar_fuzz);
        assert!(
            !report3.axes.iter().any(|a| a.key == "grammar-tooling"),
            "{:?}",
            report3.axes
        );
    }
}
