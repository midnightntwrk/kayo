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
        names.sort();
        names.dedup();
        let index = names
            .iter()
            .enumerate()
            .map(|(i, k)| (k.clone(), i))
            .collect();
        Self {
            schema,
            names,
            index,
        }
    }

    pub fn id(&self, name: &str) -> usize {
        self.index[name]
    }

    pub fn branch(&self, id: u32) -> usize {
        self.id(&self.schema.branches[id as usize].obligation_id)
    }

    pub fn digest(&self) -> String {
        let mut h = blake3::Hasher::new();
        for name in &self.names {
            kayo_cas_core::update_len_prefixed(&mut h, name.as_bytes());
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

    pub fn decode(&self, hits: Vec<(usize, u32)>) -> Option<RichCaseCoverage> {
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
                    ("rule", "rule") => c
                        .rule_windows_hit
                        .insert(self.schema.rule_window_id(self.rule(a)?, self.rule(b)?)),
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

// Rust derives None < Some, including inside enum payloads. Map::entries
// traversal is observable in branch counts even when the final value is sorted.
pub(super) fn map_entries(
    ctx: &super::TypeCtx,
    map: &str,
    ty: Option<crate::lang::core_ir::TypeExpr>,
) -> Option<String> {
    use crate::lang::core_ir::TypeExpr;
    let TypeExpr::Map(key, _) = ty? else {
        return None;
    };
    let TypeExpr::Named(name, _) = *key else {
        return None;
    };
    let mut arms = String::new();
    for ((owner, variant), fields) in &ctx.enum_tuples {
        if owner != &name || !fields.iter().any(|t| matches!(t, TypeExpr::Option(_))) {
            continue;
        }
        let pattern = |prefix| {
            (0..fields.len())
                .map(|i| format!("{prefix}{i}"))
                .collect::<Vec<_>>()
                .join(",")
        };
        let _ = write!(
            arms,
            "({name}::{variant}({}),{name}::{variant}({})) => core::cmp::Ordering::Equal",
            pattern("x"),
            pattern("y")
        );
        for (i, field) in fields.iter().enumerate() {
            if matches!(field, TypeExpr::Option(_)) {
                let _ = write!(arms, ".then_with(|| x{i}.is_none().cmp(&y{i}.is_none()))");
            }
            let _ = write!(arms, ".then_with(|| x{i}.cmp(y{i}))");
        }
        arms.push(',');
    }
    if arms.is_empty() {
        return None;
    }
    Some(format!(
        "{{ let mut entries = ({map}).into_iter().collect::<Vec<_>>(); entries.sort_by(|(a,_),(b,_)| match (a,b) {{ {arms} _ => a.cmp(b) }}); entries }}"
    ))
}
