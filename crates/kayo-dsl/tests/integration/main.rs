#![forbid(unsafe_code)]
//! Consolidated integration test binary for `kayo-dsl` (1 ELF instead of 32).

mod support;

mod audit_lighthouse;
mod backends_verify;
mod certify_bridge;
mod compare_harness;
mod compiler_guarantees;
mod compose_and_meta;
mod compose_and_soacs;
mod core_ir_oracle;
mod core_ir_stability;
mod corpus_oracle;
mod dense_coverage;
mod diagnostics_explain;
mod dogfood_proofs;
mod editor_and_composition;
mod external_spec_canary;
mod fixed_width_builtins;
mod float_parity;
mod flow_oracles_and_prove;
mod fmt_throughput_bench;
mod hillclimb_depth2_and_patterns;
mod hillclimb_projections;
mod kore_diff_ports;
mod lean_obligations;
mod lean_proofs;
mod lean_v2;
mod match_parity;
mod match_usefulness_selfscan;
mod normative_cross_leg;
mod portfolio_nightly;
mod production_features;
mod redteam_fixes_lean_compose;
mod redteam_fixes_sym_lang;
mod rule_else;
mod seeded_differential;
mod self_hosted_lowering;
mod self_hosted_spec;
mod self_hosting;
mod smt_soundness;
mod spec_properties;
mod symbolic_kore_lean;
mod trailing_sep_and_variants;
