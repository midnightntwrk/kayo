//! Runner-only slot layout. Edges use row-major pairs after the dense counters,
//! including dynamic edges absent from the static obligation universe.
use crate::lang::core_ir::CoreProgram;
use crate::lang::coverage::{CoverageSchema, RichCaseCoverage};
use crate::lang::grammar_lr::cached_lalr1_table;
use std::collections::BTreeMap;
use std::fmt::Write as _;

#[derive(Debug, Clone)]
pub(crate) struct Slots {
    pub schema: CoverageSchema,
    names: Vec<String>,
    index: BTreeMap<String, usize>,
    guards: Vec<String>,
    guard_index: BTreeMap<String, usize>,
}

impl Slots {
    pub fn new(core: &CoreProgram) -> Self {
        let schema = CoverageSchema::from_program(core);
        let mut names = Vec::new();
        names.extend(schema.fns.iter().map(|e| e.obligation_id.clone()));
        for r in &schema.rules {
            names.push(r.obligation_id.clone());
            names.push(format!("matched::{}", r.key));
        }
        names.extend(schema.branches.iter().map(|e| e.obligation_id.clone()));
        names.extend(schema.effect_ops.iter().map(|e| e.obligation_id.clone()));
        names.extend_from_slice(&schema.static_bits_pairs);
        names.extend_from_slice(&schema.pool_obligations);
        for g in &core.grammars {
            names.extend(
                cached_lalr1_table(g)
                    .user_production_keys(&g.name)
                    .into_iter()
                    .map(|(_, key)| key),
            );
        }
        for key in &schema.grammar_parse_obligations {
            names.push(key.clone());
            names.push(key.replacen("grammar_parse::", "grammar_unparse::", 1));
        }
        for (parent, slot, child) in &schema.static_syntax_slots {
            names.push(CoverageSchema::syntax_slot_id(parent, *slot, child));
        }
        names.extend_from_slice(&schema.static_grammar_negatives);
        names.extend_from_slice(&schema.static_lexer_boundaries);
        names.sort();
        names.dedup();
        let index = names
            .iter()
            .enumerate()
            .map(|(i, k)| (k.clone(), i))
            .collect();
        let guards: Vec<String> = schema.guards.iter().map(|g| g.key.clone()).collect();
        let guard_index = guards
            .iter()
            .enumerate()
            .map(|(i, k)| (k.clone(), i))
            .collect();
        Self {
            schema,
            names,
            index,
            guards,
            guard_index,
        }
    }

    pub fn id(&self, name: &str) -> usize {
        self.index[name]
    }

    pub fn try_id(&self, name: &str) -> Option<usize> {
        self.index.get(name).copied()
    }

    pub fn guard_id(&self, key: &str) -> Option<usize> {
        self.guard_index.get(key).copied()
    }

    pub fn branch(&self, id: u32) -> usize {
        self.id(&self.schema.branches[id as usize].obligation_id)
    }

    pub fn digest(&self) -> String {
        let mut h = blake3::Hasher::new();
        for name in &self.names {
            kayo_cas_core::update_len_prefixed(&mut h, name.as_bytes());
        }
        kayo_cas_core::update_len_prefixed(&mut h, b"__guards__");
        for g in &self.guards {
            kayo_cas_core::update_len_prefixed(&mut h, g.as_bytes());
        }
        h.finalize().to_hex().to_string()
    }

    pub fn emit(&self, out: &mut String) {
        let _ = writeln!(
            out,
            "pub mod __cov {{ const N: usize = {};",
            self.names.len()
        );
        out.push_str(include_str!("counters.rs"));
        out.push_str("\n}\n");
    }

    pub fn decode(
        &self,
        hits: Vec<(usize, u32)>,
        mcdc: Vec<(usize, u64)>,
    ) -> Option<RichCaseCoverage> {
        let mut c = RichCaseCoverage::default();
        let n = self.names.len();
        for (slot, count) in hits {
            if count == 0 {
                return None;
            }
            if let Some(key) = self.names.get(slot) {
                let (prefix, name) = key.split_once("::")?;
                match prefix {
                    "fn" => c.fn_hits.insert(name.to_owned(), count),
                    "rule" => c.rule_fired.insert(name.to_owned(), count),
                    "matched" => c.rule_matched.insert(name.to_owned(), count),
                    "fn_if" | "fn_arm" => c.branch_hits.insert(key.clone(), count),
                    "effect" => c.effect_op_hits.insert(key.clone(), count),
                    "grammar" => c.grammar_label_hits.insert(key.clone(), count),
                    "grammar_parse" => c.grammar_parse_hits.insert(name.to_owned(), count),
                    "grammar_unparse" => c.grammar_unparse_hits.insert(name.to_owned(), count),
                    "bits" => {
                        c.bits_hits.insert(key.clone());
                        continue;
                    }
                    "pool" => {
                        c.pool_hits.insert(key.clone());
                        continue;
                    }
                    "syntax_slot" => {
                        c.syntax_slots_hit.insert(key.clone());
                        continue;
                    }
                    "lr_non_assoc" | "lr_error" | "lex_prefix" => {
                        c.grammar_negatives_hit.insert(key.clone());
                        continue;
                    }
                    "tok_boundary" => {
                        c.lexer_boundaries_hit.insert(key.clone());
                        continue;
                    }
                    _ => return None,
                };
            } else {
                let edge = slot - n;
                let (kind, a) = self.names.get(edge.checked_div(n)?)?.split_once("::")?;
                let (target, b) = self.names.get(edge % n)?.split_once("::")?;
                match (kind, target) {
                    ("fn", "fn") => c.call_edges_hit.insert(
                        self.schema
                            .call_edge_id(self.schema.fn_index[a], self.schema.fn_index[b]),
                    ),
                    ("grammar_parse", "grammar_parse") => c
                        .syntax_paths_hit
                        .insert(CoverageSchema::syntax_path_id(a, b)),
                    ("rule", "rule") => {
                        let r1 = self.rule(a)?;
                        let r2 = self.rule(b)?;
                        if self.schema.rules[r1 as usize].machine
                            != self.schema.rules[r2 as usize].machine
                        {
                            return None;
                        }
                        c.rule_windows_hit.insert(self.schema.rule_window_id(r1, r2))
                    }
                    ("rule", "effect") => {
                        let (effect, op) = b.split_once("::")?;
                        let id = self
                            .schema
                            .effect_op_index
                            .get(&(effect.to_owned(), op.to_owned()))?;
                        c.effect_edges_hit
                            .insert(self.schema.effect_edge_id(self.rule(a)?, *id))
                    }
                    _ => return None,
                };
            }
        }
        for (gid, vec_bits) in mcdc {
            let gkey = self.guards.get(gid)?;
            c.guard_mcdc_vectors
                .entry(gkey.clone())
                .or_default()
                .insert(vec_bits);
        }
        Some(c)
    }

    fn rule(&self, key: &str) -> Option<u32> {
        let (m, r) = key.split_once("::")?;
        self.schema
            .rule_index
            .get(&(m.to_owned(), r.to_owned()))
            .copied()
    }
}
