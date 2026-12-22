//! Full native [`SymbolicEngine`] implementation internalizing `kayo-kore` definitions and
//! patterns directly into [`NativeTheory`] and executing via [`RewriteEngine`],
//! [`crate::native::simplify::Simplifier`], [`BucketTaggedNormalFormCache`], and streaming
//! [`AstKoreSink`] externalization.

use std::borrow::Cow;
use std::sync::{Arc, Mutex, PoisonError};

use kayo_hooks::lookup_hook;
use kayo_kore::{
    Attributes, ContentDigest, Definition, Identifier, Module, Pattern, Sentence, Sort as KoreSort,
    Variable, VariableKind, digest_definition,
};
use kayo_telemetry::{MonotonicClock, TelemetryEvent, TelemetrySink};
use rustc_hash::{FxHashMap, FxHashSet};

#[cfg(not(target_arch = "wasm32"))]
use crate::config::SmtMode;
use crate::config::{RuntimeConfig, TelemetryVerbosity};
use crate::engine::{SymbolicEngine, filter_trace_for_coverage};
use crate::external_hooks::ExternalHookRegistry;
use crate::native::externalize::{
    AstKoreSink, KoreSink, TextKoreSink, externalize_state_with_vars,
    state_to_kore_pattern_with_vars,
};
use crate::native::index::{CompiledRule, RuleId, RulePriority};
use crate::native::matcher::conjoin_predicates;
use crate::native::predicate::{PatternState, Predicate};
use crate::native::prune::{BucketTaggedNormalFormCache, TheoryEditSummary};
use crate::native::rewrite::{NativeTheory, RewriteEngine, UnsupportedAxiom};
#[cfg(not(target_arch = "wasm32"))]
use crate::native::smt::{DEFAULT_SMT_CACHE_CAPACITY, ValidityDecider};
#[cfg(target_arch = "wasm32")]
use crate::native::smt::ValidityDecider;
#[cfg(not(target_arch = "wasm32"))]
use crate::native::smt_subprocess::{SubprocessSmtConfig, SubprocessSmtFactory};
use crate::native::symbol::{
    CollectionRole, CollectionSymbols, SortId, Symbol, SymbolFlags, SymbolTable,
};
use crate::native::term::Term;
use crate::native::tls::{ExecutionTlsState, with_execution_scope};
use crate::request::{
    ConsultedBucket, CoverageConfig, EvalTrace, ExecutionBudget, ReadingPolicy, RunOutcome,
    RunRequest, SearchMode, StopReason, SymbolicError, TheoryKind,
};

const STRUCTURAL_AXIOM_ATTRS: &[&str] = &[
    "subsort",
    "overload",
    "symbol-overload",
    "no-junk",
    "no-confusion",
    "constructor",
    "functional",
    "total",
    "assoc",
    "comm",
    "idem",
    "unit",
    "element",
    "concat",
];

#[derive(Default)]
struct VarAllocator {
    ids: FxHashMap<(String, SortId, bool), u32>,
    next_id: u32,
}

impl VarAllocator {
    fn starting_at(next_id: u32) -> Self {
        Self {
            ids: FxHashMap::default(),
            next_id,
        }
    }

    fn intern(&mut self, name: &str, sort: SortId, is_set: bool) -> Result<u32, SymbolicError> {
        let key = (name.to_owned(), sort, is_set);
        if let Some(&id) = self.ids.get(&key) {
            return Ok(id);
        }
        let id = self.next_id;
        self.next_id = self.next_id.checked_add(1).ok_or_else(|| {
            SymbolicError::InvalidRequest("variable id space exhausted".to_owned())
        })?;
        self.ids.insert(key, id);
        Ok(id)
    }

    fn register_names(&self, table: &mut SymbolTable) {
        for ((name, _, _), &id) in &self.ids {
            table.register_variable_name(id, name.as_str());
        }
    }

    fn into_name_map(self) -> FxHashMap<u32, String> {
        let mut out = FxHashMap::default();
        for ((name, _, _), id) in self.ids {
            out.insert(id, name);
        }
        out
    }
}

#[derive(Clone, Debug)]
struct AliasDef {
    sort_vars: Box<[Identifier]>,
    param_vars: Box<[(String, bool)]>,
    body: Pattern,
}

type AliasTable = FxHashMap<String, AliasDef>;

fn collect_module_aliases(modules: &[&Module]) -> AliasTable {
    let mut table = AliasTable::default();
    for module in modules {
        for sentence in &module.sentences {
            let Sentence::AliasDecl {
                alias,
                sort_vars,
                left,
                right,
                ..
            } = sentence
            else {
                continue;
            };
            let Pattern::Application { args, .. } = left.as_ref() else {
                continue;
            };
            let mut params = Vec::with_capacity(args.len());
            let mut valid = true;
            for arg in args.as_ref() {
                match arg {
                    Pattern::ElementVariable { name, .. } => {
                        params.push((name.as_str().to_owned(), false));
                    }
                    Pattern::SetVariable { name, .. } => {
                        params.push((name.as_str().to_owned(), true));
                    }
                    _ => {
                        valid = false;
                        break;
                    }
                }
            }
            if valid {
                table.insert(
                    alias.as_str().to_owned(),
                    AliasDef {
                        sort_vars: sort_vars.clone(),
                        param_vars: params.into_boxed_slice(),
                        body: right.as_ref().clone(),
                    },
                );
            }
        }
    }
    table
}

fn subst_kore_sort(sort: &KoreSort, sort_map: &FxHashMap<&str, KoreSort>) -> KoreSort {
    if sort_map.is_empty() {
        return sort.clone();
    }
    match sort {
        KoreSort::Variable(name) => sort_map
            .get(name.as_str())
            .cloned()
            .unwrap_or_else(|| sort.clone()),
        KoreSort::Actual { name, args } => KoreSort::Actual {
            name: name.clone(),
            args: args
                .iter()
                .map(|a| subst_kore_sort(a, sort_map))
                .collect(),
        },
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "structural substitution across all KORE Pattern AST variants"
)]
fn subst_kore_pattern(
    pat: &Pattern,
    sort_map: &FxHashMap<&str, KoreSort>,
    var_map: &FxHashMap<(&str, bool), Pattern>,
    bound: &FxHashSet<(String, bool)>,
) -> Pattern {
    match pat {
        Pattern::ElementVariable { name, sort } => {
            if !bound.contains(&(name.as_str().to_owned(), false))
                && let Some(rep) = var_map.get(&(name.as_str(), false))
            {
                return rep.clone();
            }
            Pattern::ElementVariable {
                name: name.clone(),
                sort: subst_kore_sort(sort, sort_map),
            }
        }
        Pattern::SetVariable { name, sort } => {
            if !bound.contains(&(name.as_str().to_owned(), true))
                && let Some(rep) = var_map.get(&(name.as_str(), true))
            {
                return rep.clone();
            }
            Pattern::SetVariable {
                name: name.clone(),
                sort: subst_kore_sort(sort, sort_map),
            }
        }
        Pattern::Application {
            symbol,
            sort_args,
            args,
        } => Pattern::Application {
            symbol: symbol.clone(),
            sort_args: sort_args
                .iter()
                .map(|s| subst_kore_sort(s, sort_map))
                .collect(),
            args: args
                .iter()
                .map(|a| subst_kore_pattern(a, sort_map, var_map, bound))
                .collect(),
        },
        Pattern::Top { sort } => Pattern::Top {
            sort: subst_kore_sort(sort, sort_map),
        },
        Pattern::Bottom { sort } => Pattern::Bottom {
            sort: subst_kore_sort(sort, sort_map),
        },
        Pattern::Not { sort, arg } => Pattern::Not {
            sort: subst_kore_sort(sort, sort_map),
            arg: Box::new(subst_kore_pattern(arg, sort_map, var_map, bound)),
        },
        Pattern::And { sort, args } => Pattern::And {
            sort: subst_kore_sort(sort, sort_map),
            args: args
                .iter()
                .map(|a| subst_kore_pattern(a, sort_map, var_map, bound))
                .collect(),
        },
        Pattern::Or { sort, args } => Pattern::Or {
            sort: subst_kore_sort(sort, sort_map),
            args: args
                .iter()
                .map(|a| subst_kore_pattern(a, sort_map, var_map, bound))
                .collect(),
        },
        Pattern::Implies { sort, left, right } => Pattern::Implies {
            sort: subst_kore_sort(sort, sort_map),
            left: Box::new(subst_kore_pattern(left, sort_map, var_map, bound)),
            right: Box::new(subst_kore_pattern(right, sort_map, var_map, bound)),
        },
        Pattern::Iff { sort, left, right } => Pattern::Iff {
            sort: subst_kore_sort(sort, sort_map),
            left: Box::new(subst_kore_pattern(left, sort_map, var_map, bound)),
            right: Box::new(subst_kore_pattern(right, sort_map, var_map, bound)),
        },
        Pattern::Exists {
            sort,
            variable,
            body,
        } => {
            let needs_alpha = !var_map.is_empty()
                && var_map
                    .values()
                    .any(|rep| pattern_mentions_var(rep, variable.name.as_str(), false));
            if needs_alpha {
                let fresh = format!("__kayo_cap_{}_{}", variable.name.as_str(), bound.len());
                let fresh_id = Identifier::new(fresh.as_str());
                let mut inner_map = var_map.clone();
                inner_map.insert(
                    (variable.name.as_str(), false),
                    Pattern::ElementVariable {
                        name: fresh_id.clone(),
                        sort: subst_kore_sort(&variable.sort, sort_map),
                    },
                );
                let mut next_bound = bound.clone();
                next_bound.insert((fresh, false));
                return Pattern::Exists {
                    sort: subst_kore_sort(sort, sort_map),
                    variable: Box::new(Variable {
                        kind: variable.kind,
                        name: fresh_id,
                        sort: subst_kore_sort(&variable.sort, sort_map),
                    }),
                    body: Box::new(subst_kore_pattern(body, sort_map, &inner_map, &next_bound)),
                };
            }
            let mut next_bound = bound.clone();
            next_bound.insert((variable.name.as_str().to_owned(), false));
            Pattern::Exists {
                sort: subst_kore_sort(sort, sort_map),
                variable: Box::new(Variable {
                    kind: variable.kind,
                    name: variable.name.clone(),
                    sort: subst_kore_sort(&variable.sort, sort_map),
                }),
                body: Box::new(subst_kore_pattern(body, sort_map, var_map, &next_bound)),
            }
        }
        Pattern::Forall {
            sort,
            variable,
            body,
        } => {
            let needs_alpha = !var_map.is_empty()
                && var_map
                    .values()
                    .any(|rep| pattern_mentions_var(rep, variable.name.as_str(), false));
            if needs_alpha {
                let fresh = format!("__kayo_cap_{}_{}", variable.name.as_str(), bound.len());
                let fresh_id = Identifier::new(fresh.as_str());
                let mut inner_map = var_map.clone();
                inner_map.insert(
                    (variable.name.as_str(), false),
                    Pattern::ElementVariable {
                        name: fresh_id.clone(),
                        sort: subst_kore_sort(&variable.sort, sort_map),
                    },
                );
                let mut next_bound = bound.clone();
                next_bound.insert((fresh, false));
                return Pattern::Forall {
                    sort: subst_kore_sort(sort, sort_map),
                    variable: Box::new(Variable {
                        kind: variable.kind,
                        name: fresh_id,
                        sort: subst_kore_sort(&variable.sort, sort_map),
                    }),
                    body: Box::new(subst_kore_pattern(body, sort_map, &inner_map, &next_bound)),
                };
            }
            let mut next_bound = bound.clone();
            next_bound.insert((variable.name.as_str().to_owned(), false));
            Pattern::Forall {
                sort: subst_kore_sort(sort, sort_map),
                variable: Box::new(Variable {
                    kind: variable.kind,
                    name: variable.name.clone(),
                    sort: subst_kore_sort(&variable.sort, sort_map),
                }),
                body: Box::new(subst_kore_pattern(body, sort_map, var_map, &next_bound)),
            }
        }
        Pattern::Mu { variable, body } => {
            let needs_alpha = !var_map.is_empty()
                && var_map
                    .values()
                    .any(|rep| pattern_mentions_var(rep, variable.name.as_str(), true));
            if needs_alpha {
                let raw = variable
                    .name
                    .as_str()
                    .strip_prefix('@')
                    .unwrap_or(variable.name.as_str());
                let fresh = format!("@__kayo_cap_{raw}_{}", bound.len());
                let fresh_id = Identifier::new(fresh.as_str());
                let mut inner_map = var_map.clone();
                inner_map.insert(
                    (variable.name.as_str(), true),
                    Pattern::SetVariable {
                        name: fresh_id.clone(),
                        sort: subst_kore_sort(&variable.sort, sort_map),
                    },
                );
                let mut next_bound = bound.clone();
                next_bound.insert((fresh, true));
                return Pattern::Mu {
                    variable: Box::new(Variable {
                        kind: variable.kind,
                        name: fresh_id,
                        sort: subst_kore_sort(&variable.sort, sort_map),
                    }),
                    body: Box::new(subst_kore_pattern(body, sort_map, &inner_map, &next_bound)),
                };
            }
            let mut next_bound = bound.clone();
            next_bound.insert((variable.name.as_str().to_owned(), true));
            Pattern::Mu {
                variable: Box::new(Variable {
                    kind: variable.kind,
                    name: variable.name.clone(),
                    sort: subst_kore_sort(&variable.sort, sort_map),
                }),
                body: Box::new(subst_kore_pattern(body, sort_map, var_map, &next_bound)),
            }
        }
        Pattern::Nu { variable, body } => {
            let needs_alpha = !var_map.is_empty()
                && var_map
                    .values()
                    .any(|rep| pattern_mentions_var(rep, variable.name.as_str(), true));
            if needs_alpha {
                let raw = variable
                    .name
                    .as_str()
                    .strip_prefix('@')
                    .unwrap_or(variable.name.as_str());
                let fresh = format!("@__kayo_cap_{raw}_{}", bound.len());
                let fresh_id = Identifier::new(fresh.as_str());
                let mut inner_map = var_map.clone();
                inner_map.insert(
                    (variable.name.as_str(), true),
                    Pattern::SetVariable {
                        name: fresh_id.clone(),
                        sort: subst_kore_sort(&variable.sort, sort_map),
                    },
                );
                let mut next_bound = bound.clone();
                next_bound.insert((fresh, true));
                return Pattern::Nu {
                    variable: Box::new(Variable {
                        kind: variable.kind,
                        name: fresh_id,
                        sort: subst_kore_sort(&variable.sort, sort_map),
                    }),
                    body: Box::new(subst_kore_pattern(body, sort_map, &inner_map, &next_bound)),
                };
            }
            let mut next_bound = bound.clone();
            next_bound.insert((variable.name.as_str().to_owned(), true));
            Pattern::Nu {
                variable: Box::new(Variable {
                    kind: variable.kind,
                    name: variable.name.clone(),
                    sort: subst_kore_sort(&variable.sort, sort_map),
                }),
                body: Box::new(subst_kore_pattern(body, sort_map, var_map, &next_bound)),
            }
        }
        Pattern::Ceil {
            operand_sort,
            result_sort,
            arg,
        } => Pattern::Ceil {
            operand_sort: Box::new(subst_kore_sort(operand_sort, sort_map)),
            result_sort: subst_kore_sort(result_sort, sort_map),
            arg: Box::new(subst_kore_pattern(arg, sort_map, var_map, bound)),
        },
        Pattern::Floor {
            operand_sort,
            result_sort,
            arg,
        } => Pattern::Floor {
            operand_sort: Box::new(subst_kore_sort(operand_sort, sort_map)),
            result_sort: subst_kore_sort(result_sort, sort_map),
            arg: Box::new(subst_kore_pattern(arg, sort_map, var_map, bound)),
        },
        Pattern::Equals {
            operand_sort,
            result_sort,
            left,
            right,
        } => Pattern::Equals {
            operand_sort: Box::new(subst_kore_sort(operand_sort, sort_map)),
            result_sort: subst_kore_sort(result_sort, sort_map),
            left: Box::new(subst_kore_pattern(left, sort_map, var_map, bound)),
            right: Box::new(subst_kore_pattern(right, sort_map, var_map, bound)),
        },
        Pattern::In {
            operand_sort,
            result_sort,
            left,
            right,
        } => Pattern::In {
            operand_sort: Box::new(subst_kore_sort(operand_sort, sort_map)),
            result_sort: subst_kore_sort(result_sort, sort_map),
            left: Box::new(subst_kore_pattern(left, sort_map, var_map, bound)),
            right: Box::new(subst_kore_pattern(right, sort_map, var_map, bound)),
        },
        Pattern::Next { sort, arg } => Pattern::Next {
            sort: subst_kore_sort(sort, sort_map),
            arg: Box::new(subst_kore_pattern(arg, sort_map, var_map, bound)),
        },
        Pattern::Rewrites { sort, left, right } => Pattern::Rewrites {
            sort: subst_kore_sort(sort, sort_map),
            left: Box::new(subst_kore_pattern(left, sort_map, var_map, bound)),
            right: Box::new(subst_kore_pattern(right, sort_map, var_map, bound)),
        },
        Pattern::DomainValue { sort, value } => Pattern::DomainValue {
            sort: subst_kore_sort(sort, sort_map),
            value: value.clone(),
        },
        Pattern::LeftAssoc {
            symbol,
            sort_args,
            args,
        } => Pattern::LeftAssoc {
            symbol: symbol.clone(),
            sort_args: sort_args
                .iter()
                .map(|s| subst_kore_sort(s, sort_map))
                .collect(),
            args: args
                .iter()
                .map(|a| subst_kore_pattern(a, sort_map, var_map, bound))
                .collect(),
        },
        Pattern::RightAssoc {
            symbol,
            sort_args,
            args,
        } => Pattern::RightAssoc {
            symbol: symbol.clone(),
            sort_args: sort_args
                .iter()
                .map(|s| subst_kore_sort(s, sort_map))
                .collect(),
            args: args
                .iter()
                .map(|a| subst_kore_pattern(a, sort_map, var_map, bound))
                .collect(),
        },
        Pattern::StringLiteral(s) => Pattern::StringLiteral(s.clone()),
    }
}

#[inline(never)]
fn expand_alias_application(
    symbol: &kayo_kore::Identifier,
    sort_args: &[KoreSort],
    args: &[Pattern],
    aliases: &AliasTable,
    depth: u8,
) -> Result<Pattern, SymbolicError> {
    let expanded_args: Vec<Pattern> = args
        .iter()
        .map(|a| expand_aliases(a, aliases, depth))
        .collect::<Result<_, _>>()?;
    if let Some(alias) = aliases.get(symbol.as_str())
        && alias.sort_vars.len() == sort_args.len()
        && alias.param_vars.len() == expanded_args.len()
    {
        let mut sort_map: FxHashMap<&str, KoreSort> = FxHashMap::default();
        for (sv, sa) in alias.sort_vars.iter().zip(sort_args.iter()) {
            sort_map.insert(sv.as_str(), sa.clone());
        }
        let mut var_map: FxHashMap<(&str, bool), Pattern> = FxHashMap::default();
        for ((pname, is_set), arg) in alias.param_vars.iter().zip(expanded_args.iter()) {
            var_map.insert((pname.as_str(), *is_set), arg.clone());
        }
        let substituted =
            subst_kore_pattern(&alias.body, &sort_map, &var_map, &FxHashSet::default());
        return expand_aliases(&substituted, aliases, depth + 1);
    }
    Ok(Pattern::Application {
        symbol: symbol.clone(),
        sort_args: sort_args.to_vec().into_boxed_slice(),
        args: expanded_args.into_boxed_slice(),
    })
}

#[inline(never)]
fn expand_alias_assoc(
    symbol: &kayo_kore::Identifier,
    sort_args: &[KoreSort],
    args: &[Pattern],
    is_left: bool,
    aliases: &AliasTable,
    depth: u8,
) -> Result<Pattern, SymbolicError> {
    if args.len() == 1 {
        return expand_aliases(&args[0], aliases, depth);
    }
    let expanded_args: Vec<Pattern> = args
        .iter()
        .map(|a| expand_aliases(a, aliases, depth))
        .collect::<Result<_, _>>()?;
    if aliases.contains_key(symbol.as_str()) {
        if is_left {
            let mut iter = expanded_args.into_iter();
            let mut acc = iter.next().ok_or_else(|| {
                SymbolicError::InvalidRequest("empty left-assoc alias application".to_owned())
            })?;
            for item in iter {
                let app = Pattern::Application {
                    symbol: symbol.clone(),
                    sort_args: sort_args.to_vec().into_boxed_slice(),
                    args: Box::new([acc, item]),
                };
                acc = expand_aliases(&app, aliases, depth + 1)?;
            }
            return Ok(acc);
        }
        let mut rev = expanded_args.into_iter().rev();
        let mut acc = rev.next().ok_or_else(|| {
            SymbolicError::InvalidRequest("empty right-assoc alias application".to_owned())
        })?;
        for item in rev {
            let app = Pattern::Application {
                symbol: symbol.clone(),
                sort_args: sort_args.to_vec().into_boxed_slice(),
                args: Box::new([item, acc]),
            };
            acc = expand_aliases(&app, aliases, depth + 1)?;
        }
        return Ok(acc);
    }
    if is_left {
        Ok(Pattern::LeftAssoc {
            symbol: symbol.clone(),
            sort_args: sort_args.to_vec().into_boxed_slice(),
            args: expanded_args.into_boxed_slice(),
        })
    } else {
        Ok(Pattern::RightAssoc {
            symbol: symbol.clone(),
            sort_args: sort_args.to_vec().into_boxed_slice(),
            args: expanded_args.into_boxed_slice(),
        })
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "recursive alias expansion across all KORE Pattern AST variants"
)]
fn expand_aliases(
    pat: &Pattern,
    aliases: &AliasTable,
    depth: u8,
) -> Result<Pattern, SymbolicError> {
    if aliases.is_empty() {
        return Ok(pat.clone());
    }
    if depth > 64 {
        return Err(SymbolicError::InvalidRequest(
            "recursive KORE alias expansion exceeded depth limit".to_owned(),
        ));
    }
    match pat {
        Pattern::Application {
            symbol,
            sort_args,
            args,
        } => expand_alias_application(symbol, sort_args, args, aliases, depth),
        Pattern::LeftAssoc {
            symbol,
            sort_args,
            args,
        } => expand_alias_assoc(symbol, sort_args, args, true, aliases, depth),
        Pattern::RightAssoc {
            symbol,
            sort_args,
            args,
        } => expand_alias_assoc(symbol, sort_args, args, false, aliases, depth),
        Pattern::Not { sort, arg } => Ok(Pattern::Not {
            sort: sort.clone(),
            arg: Box::new(expand_aliases(arg, aliases, depth)?),
        }),
        Pattern::And { sort, args } => Ok(Pattern::And {
            sort: sort.clone(),
            args: args
                .iter()
                .map(|a| expand_aliases(a, aliases, depth))
                .collect::<Result<Vec<_>, _>>()?
                .into_boxed_slice(),
        }),
        Pattern::Or { sort, args } => Ok(Pattern::Or {
            sort: sort.clone(),
            args: args
                .iter()
                .map(|a| expand_aliases(a, aliases, depth))
                .collect::<Result<Vec<_>, _>>()?
                .into_boxed_slice(),
        }),
        Pattern::Implies { sort, left, right } => Ok(Pattern::Implies {
            sort: sort.clone(),
            left: Box::new(expand_aliases(left, aliases, depth)?),
            right: Box::new(expand_aliases(right, aliases, depth)?),
        }),
        Pattern::Iff { sort, left, right } => Ok(Pattern::Iff {
            sort: sort.clone(),
            left: Box::new(expand_aliases(left, aliases, depth)?),
            right: Box::new(expand_aliases(right, aliases, depth)?),
        }),
        Pattern::Exists {
            sort,
            variable,
            body,
        } => Ok(Pattern::Exists {
            sort: sort.clone(),
            variable: variable.clone(),
            body: Box::new(expand_aliases(body, aliases, depth)?),
        }),
        Pattern::Forall {
            sort,
            variable,
            body,
        } => Ok(Pattern::Forall {
            sort: sort.clone(),
            variable: variable.clone(),
            body: Box::new(expand_aliases(body, aliases, depth)?),
        }),
        Pattern::Mu { variable, body } => Ok(Pattern::Mu {
            variable: variable.clone(),
            body: Box::new(expand_aliases(body, aliases, depth)?),
        }),
        Pattern::Nu { variable, body } => Ok(Pattern::Nu {
            variable: variable.clone(),
            body: Box::new(expand_aliases(body, aliases, depth)?),
        }),
        Pattern::Ceil {
            operand_sort,
            result_sort,
            arg,
        } => Ok(Pattern::Ceil {
            operand_sort: operand_sort.clone(),
            result_sort: result_sort.clone(),
            arg: Box::new(expand_aliases(arg, aliases, depth)?),
        }),
        Pattern::Floor {
            operand_sort,
            result_sort,
            arg,
        } => Ok(Pattern::Floor {
            operand_sort: operand_sort.clone(),
            result_sort: result_sort.clone(),
            arg: Box::new(expand_aliases(arg, aliases, depth)?),
        }),
        Pattern::Equals {
            operand_sort,
            result_sort,
            left,
            right,
        } => Ok(Pattern::Equals {
            operand_sort: operand_sort.clone(),
            result_sort: result_sort.clone(),
            left: Box::new(expand_aliases(left, aliases, depth)?),
            right: Box::new(expand_aliases(right, aliases, depth)?),
        }),
        Pattern::In {
            operand_sort,
            result_sort,
            left,
            right,
        } => Ok(Pattern::In {
            operand_sort: operand_sort.clone(),
            result_sort: result_sort.clone(),
            left: Box::new(expand_aliases(left, aliases, depth)?),
            right: Box::new(expand_aliases(right, aliases, depth)?),
        }),
        Pattern::Next { sort, arg } => Ok(Pattern::Next {
            sort: sort.clone(),
            arg: Box::new(expand_aliases(arg, aliases, depth)?),
        }),
        Pattern::Rewrites { sort, left, right } => Ok(Pattern::Rewrites {
            sort: sort.clone(),
            left: Box::new(expand_aliases(left, aliases, depth)?),
            right: Box::new(expand_aliases(right, aliases, depth)?),
        }),
        other => Ok(other.clone()),
    }
}

/// Internalizes a parsed `kayo-kore` [`Definition`] starting from `main_module` (following all
/// transitive `import` declarations) into an immutable, indexed [`NativeTheory`].
///
/// # Errors
/// Returns [`SymbolicError::Engine`] if `main_module` or an imported module is missing, or if a
/// sort/symbol declaration cannot be internalized.
pub fn internalize_kore_definition(
    def: &Definition,
    main_module: &str,
) -> Result<NativeTheory, SymbolicError> {
    let (theory, _) = internalize_kore_definition_with_aliases(def, main_module)?;
    Ok(theory)
}

/// Applies a rule-level overlay from `mutant_def` onto an already-internalized `base`
/// [`NativeTheory`] (matching `base_def`), sharing `base.symbol_table` and rebuilding ONLY touched
/// rule indices when non-axiom declarations and structural axioms are unchanged.
///
/// Returns `(mutant_theory, edit_summary, overlaid_incrementally)`. Whenever any sort/symbol/alias
/// declaration or structural axiom changed (or a diffed axiom cannot be cleanly matched), falls
/// back to full [`internalize_kore_definition`] with [`TheoryEditSummary::conservative_rerun_all`]
/// so downstream mutant pruning fails closed cleanly.
///
/// # Errors
/// Returns [`SymbolicError`] if full fallback internalization fails.
#[expect(
    clippy::too_many_lines,
    reason = "verifies declaration invariance, diffs reachable axioms, compiles changed axioms, and builds symbol-name-keyed edit summary"
)]
pub fn overlay_kore_definition_rules(
    base: &NativeTheory,
    base_def: &Definition,
    mutant_def: &Definition,
    main_module: &str,
) -> Result<(Arc<NativeTheory>, TheoryEditSummary, bool), SymbolicError> {
    let fallback = || -> Result<(Arc<NativeTheory>, TheoryEditSummary, bool), SymbolicError> {
        let full = internalize_kore_definition(mutant_def, main_module)?;
        Ok((Arc::new(full), TheoryEditSummary::conservative_rerun_all(), false))
    };

    let Ok(base_mods) = collect_reachable_modules(base_def, main_module) else {
        return fallback();
    };
    let Ok(mut_mods) = collect_reachable_modules(mutant_def, main_module) else {
        return fallback();
    };
    if base_mods.len() != mut_mods.len() {
        return fallback();
    }

    let mut base_axioms: Vec<(&[kayo_kore::Identifier], &Pattern, &Attributes)> = Vec::new();
    let mut mut_axioms: Vec<(&[kayo_kore::Identifier], &Pattern, &Attributes)> = Vec::new();
    let aliases = collect_module_aliases(&base_mods);

    for (bm, mm) in base_mods.iter().zip(mut_mods.iter()) {
        if bm.name != mm.name {
            return fallback();
        }
        let mut b_non_ax = Vec::new();
        let mut m_non_ax = Vec::new();
        for s in &bm.sentences {
            match s {
                Sentence::Axiom {
                    sort_vars,
                    pattern,
                    attributes,
                } => base_axioms.push((&sort_vars[..], pattern.as_ref(), attributes)),
                _ => b_non_ax.push(s),
            }
        }
        for s in &mm.sentences {
            match s {
                Sentence::Axiom {
                    sort_vars,
                    pattern,
                    attributes,
                } => mut_axioms.push((&sort_vars[..], pattern.as_ref(), attributes)),
                _ => m_non_ax.push(s),
            }
        }
        if b_non_ax != m_non_ax {
            return fallback();
        }
    }

    // Diff axiom lists: fast 1-to-1 scan when lengths match, else prefix/suffix trim.
    let mut removed_axioms = Vec::new();
    let mut added_axioms = Vec::new();
    if base_axioms.len() == mut_axioms.len() {
        for (ba, ma) in base_axioms.iter().zip(mut_axioms.iter()) {
            if ba != ma {
                removed_axioms.push(*ba);
                added_axioms.push(*ma);
            }
        }
    } else {
        let prefix = base_axioms
            .iter()
            .zip(mut_axioms.iter())
            .take_while(|(a, b)| a == b)
            .count();
        let b_rem = &base_axioms[prefix..];
        let m_rem = &mut_axioms[prefix..];
        let suffix = b_rem
            .iter()
            .rev()
            .zip(m_rem.iter().rev())
            .take_while(|(a, b)| a == b)
            .count();
        removed_axioms.extend_from_slice(&b_rem[..b_rem.len() - suffix]);
        added_axioms.extend_from_slice(&m_rem[..m_rem.len() - suffix]);
    }

    let mutant_digest = digest_definition(mutant_def);
    if removed_axioms.is_empty() && added_axioms.is_empty() {
        let (overlaid, summary) = base.with_rule_overlay(&[], Vec::new(), mutant_digest, None);
        return Ok((overlaid, summary, true));
    }

    // Collect high-priority (>200) equation heads once if any diffed axiom is an equation.
    let mut high_prio_eq_heads: FxHashSet<String> = FxHashSet::default();
    for (_, pat, attrs) in base_axioms.iter().chain(mut_axioms.iter()) {
        if find_structural_axiom_attr(attrs).is_some() || is_builtin_injection_collapse_axiom(pat) {
            continue;
        }
        let Ok((prio, _, _)) = effective_rule_priority(attrs) else {
            return fallback();
        };
        if prio.raw() > crate::native::index::OWISE_PRIORITY
            && let Pattern::Implies { right, .. } = pat
            && let Some((lhs_pat, _, _)) = extract_equation_body(right)
            && let Some((lhs_term_pat, _)) = split_term_and_predicates(lhs_pat)
            && let Pattern::Application { symbol, .. } = lhs_term_pat
        {
            high_prio_eq_heads.insert(symbol.as_str().to_owned());
        }
    }

    // Reject any structural, injection-collapse, high-priority-tier-crossing, or no-junk axiom edit.
    let is_overlay_safe_axiom = |pat: &Pattern, attrs: &Attributes| -> bool {
        if find_structural_axiom_attr(attrs).is_some()
            || is_builtin_injection_collapse_axiom(pat)
            || attrs.find_by_symbol("smt-lemma").is_some()
            || matches!(pat, Pattern::Or { .. })
        {
            return false;
        }
        matches!(
            effective_rule_priority(attrs),
            Ok((prio, _, None)) if prio.raw() <= crate::native::index::OWISE_PRIORITY
        )
    };
    for &(_, pat, attrs) in removed_axioms.iter().chain(added_axioms.iter()) {
        if !is_overlay_safe_axiom(pat, attrs) {
            return fallback();
        }
    }

    // Compile ONLY the diffed axioms against a scratch clone of `base.symbol_table`.
    let mut scratch_table = (*base.symbol_table).clone();
    let orig_sorts = scratch_table.sorts().len();
    let orig_symbols = scratch_table.symbols().len();

    let mut removed_rule_ids: Vec<RuleId> = Vec::with_capacity(removed_axioms.len());
    let mut used_base_slots: FxHashSet<RuleId> = FxHashSet::default();
    for &(sort_vars, pat, attrs) in &removed_axioms {
        for sv in sort_vars {
            let _ = scratch_table.intern_sort_variable(sv.as_str());
        }
        let Ok(expanded) = expand_aliases(pat, &aliases, 0) else {
            return fallback();
        };
        let mut vars = VarAllocator::default();
        let Ok(CompiledAxiom::Rule(compiled, None)) = try_compile_axiom(
            &expanded,
            attrs,
            0,
            &high_prio_eq_heads,
            &mut scratch_table,
            &mut vars,
        ) else {
            return fallback();
        };
        if compiled.theory == TheoryKind::Rewrite
            && compiled.lhs.is_ground()
            && matches!(
                compiled.rhs.kind(),
                crate::native::term::TermKind::Variable { is_set: false, .. }
            )
        {
            return fallback();
        }
        let matched_id = base
            .rules
            .iter()
            .find(|r| {
                !used_base_slots.contains(&r.id)
                    && r.theory == compiled.theory
                    && r.priority == compiled.priority
                    && r.is_otherwise == compiled.is_otherwise
                    && r.lhs == compiled.lhs
                    && r.rhs == compiled.rhs
                    && r.requires == compiled.requires
                    && r.ensures == compiled.ensures
            })
            .map(|r| r.id);
        let Some(rid) = matched_id else {
            return fallback();
        };
        used_base_slots.insert(rid);
        removed_rule_ids.push(rid);
    }

    let mut added_rules: Vec<CompiledRule> = Vec::with_capacity(added_axioms.len());
    for &(sort_vars, pat, attrs) in &added_axioms {
        for sv in sort_vars {
            let _ = scratch_table.intern_sort_variable(sv.as_str());
        }
        let Ok(expanded) = expand_aliases(pat, &aliases, 0) else {
            return fallback();
        };
        let mut vars = VarAllocator::default();
        let Ok(CompiledAxiom::Rule(compiled, None)) = try_compile_axiom(
            &expanded,
            attrs,
            0,
            &high_prio_eq_heads,
            &mut scratch_table,
            &mut vars,
        ) else {
            return fallback();
        };
        if compiled.theory == TheoryKind::Rewrite
            && compiled.lhs.is_ground()
            && matches!(
                compiled.rhs.kind(),
                crate::native::term::TermKind::Variable { is_set: false, .. }
            )
        {
            return fallback();
        }
        vars.register_names(&mut scratch_table);
        added_rules.push(compiled);
    }

    let override_table = if scratch_table.sorts().len() == orig_sorts
        && scratch_table.symbols().len() == orig_symbols
    {
        None
    } else {
        Some(Arc::new(scratch_table))
    };
    let (overlaid, summary) =
        base.with_rule_overlay(&removed_rule_ids, added_rules, mutant_digest, override_table);
    Ok((overlaid, summary, true))
}

fn pattern_mentions_var(pat: &Pattern, target: &str, is_set: bool) -> bool {
    match pat {
        Pattern::ElementVariable { name, .. } => !is_set && name.as_str() == target,
        Pattern::SetVariable { name, .. } => is_set && name.as_str() == target,
        Pattern::Application { args, .. }
        | Pattern::And { args, .. }
        | Pattern::Or { args, .. }
        | Pattern::LeftAssoc { args, .. }
        | Pattern::RightAssoc { args, .. } => {
            args.iter().any(|a| pattern_mentions_var(a, target, is_set))
        }
        Pattern::Not { arg, .. }
        | Pattern::Next { arg, .. }
        | Pattern::Ceil { arg, .. }
        | Pattern::Floor { arg, .. } => pattern_mentions_var(arg, target, is_set),
        Pattern::Implies { left, right, .. }
        | Pattern::Iff { left, right, .. }
        | Pattern::Rewrites { left, right, .. }
        | Pattern::Equals { left, right, .. }
        | Pattern::In { left, right, .. } => {
            pattern_mentions_var(left, target, is_set)
                || pattern_mentions_var(right, target, is_set)
        }
        Pattern::Exists { variable, body, .. } | Pattern::Forall { variable, body, .. } => {
            if !is_set && variable.name.as_str() == target {
                false
            } else {
                pattern_mentions_var(body, target, is_set)
            }
        }
        Pattern::Mu { variable, body } | Pattern::Nu { variable, body } => {
            if is_set && variable.name.as_str() == target {
                false
            } else {
                pattern_mentions_var(body, target, is_set)
            }
        }
        _ => false,
    }
}

fn pattern_contains_top(pat: &Pattern) -> bool {
    let mut stack = vec![pat];
    while let Some(node) = stack.pop() {
        match node {
            Pattern::Top { .. } => return true,
            Pattern::Application { args, .. }
            | Pattern::And { args, .. }
            | Pattern::Or { args, .. }
            | Pattern::LeftAssoc { args, .. }
            | Pattern::RightAssoc { args, .. } => stack.extend(args.iter()),
            Pattern::Not { arg, .. }
            | Pattern::Next { arg, .. }
            | Pattern::Ceil { arg, .. }
            | Pattern::Floor { arg, .. }
            | Pattern::Exists { body: arg, .. }
            | Pattern::Forall { body: arg, .. }
            | Pattern::Mu { body: arg, .. }
            | Pattern::Nu { body: arg, .. } => stack.push(arg),
            Pattern::Implies { left, right, .. }
            | Pattern::Iff { left, right, .. }
            | Pattern::Rewrites { left, right, .. }
            | Pattern::Equals { left, right, .. }
            | Pattern::In { left, right, .. } => {
                stack.push(left);
                stack.push(right);
            }
            _ => {}
        }
    }
    false
}

fn pattern_contains_string_literal(pat: &Pattern) -> bool {
    let mut stack = vec![pat];
    while let Some(node) = stack.pop() {
        match node {
            Pattern::StringLiteral(_) => return true,
            Pattern::Application { args, .. }
            | Pattern::And { args, .. }
            | Pattern::Or { args, .. }
            | Pattern::LeftAssoc { args, .. }
            | Pattern::RightAssoc { args, .. } => stack.extend(args.iter()),
            Pattern::Not { arg, .. }
            | Pattern::Next { arg, .. }
            | Pattern::Ceil { arg, .. }
            | Pattern::Floor { arg, .. }
            | Pattern::Exists { body: arg, .. }
            | Pattern::Forall { body: arg, .. }
            | Pattern::Mu { body: arg, .. }
            | Pattern::Nu { body: arg, .. } => stack.push(arg),
            Pattern::Implies { left, right, .. }
            | Pattern::Iff { left, right, .. }
            | Pattern::Rewrites { left, right, .. }
            | Pattern::Equals { left, right, .. }
            | Pattern::In { left, right, .. } => {
                stack.push(left);
                stack.push(right);
            }
            Pattern::ElementVariable { .. }
            | Pattern::SetVariable { .. }
            | Pattern::Top { .. }
            | Pattern::Bottom { .. }
            | Pattern::DomainValue { .. } => {}
        }
    }
    false
}

fn validate_bound_var_sorts(
    pat: &Pattern,
    bound: &FxHashMap<(String, bool), KoreSort>,
) -> Result<(), SymbolicError> {
    match pat {
        Pattern::ElementVariable { name, sort } => {
            if let Some(expected) = bound.get(&(name.as_str().to_owned(), false))
                && expected != sort
            {
                return Err(SymbolicError::InvalidRequest(format!(
                    "bound element variable `{name}` used with conflicting sort"
                )));
            }
            Ok(())
        }
        Pattern::SetVariable { name, sort } => {
            if let Some(expected) = bound.get(&(name.as_str().to_owned(), true))
                && expected != sort
            {
                return Err(SymbolicError::InvalidRequest(format!(
                    "bound set variable `{name}` used with conflicting sort"
                )));
            }
            Ok(())
        }
        Pattern::StringLiteral(_) => Err(SymbolicError::InvalidRequest(
            "string literal is not valid in KORE pattern position".to_owned(),
        )),
        Pattern::Application { args, .. }
        | Pattern::And { args, .. }
        | Pattern::Or { args, .. }
        | Pattern::LeftAssoc { args, .. }
        | Pattern::RightAssoc { args, .. } => {
            for a in args {
                validate_bound_var_sorts(a, bound)?;
            }
            Ok(())
        }
        Pattern::Not { arg, .. }
        | Pattern::Next { arg, .. }
        | Pattern::Ceil { arg, .. }
        | Pattern::Floor { arg, .. } => validate_bound_var_sorts(arg, bound),
        Pattern::Implies { left, right, .. }
        | Pattern::Iff { left, right, .. }
        | Pattern::Rewrites { left, right, .. }
        | Pattern::Equals { left, right, .. }
        | Pattern::In { left, right, .. } => {
            validate_bound_var_sorts(left, bound)?;
            validate_bound_var_sorts(right, bound)
        }
        Pattern::Exists { variable, body, .. } | Pattern::Forall { variable, body, .. } => {
            let mut next = bound.clone();
            next.insert((variable.name.as_str().to_owned(), false), variable.sort.clone());
            validate_bound_var_sorts(body, &next)
        }
        Pattern::Mu { variable, body } | Pattern::Nu { variable, body } => {
            let mut next = bound.clone();
            next.insert((variable.name.as_str().to_owned(), true), variable.sort.clone());
            validate_bound_var_sorts(body, &next)
        }
        Pattern::Top { .. } | Pattern::Bottom { .. } | Pattern::DomainValue { .. } => Ok(()),
    }
}

fn validate_kore_modules(modules: &[&Module]) -> Result<(), SymbolicError> {
    for module in modules {
        for sentence in &module.sentences {
            match sentence {
                Sentence::Axiom {
                    pattern,
                    attributes,
                    ..
                }
                | Sentence::Claim {
                    pattern,
                    attributes,
                    ..
                } => {
                    if attributes.find_by_symbol("simplification").is_none()
                        && pattern_contains_string_literal(pattern)
                    {
                        return Err(SymbolicError::InvalidRequest(
                            "string literal is not valid in KORE axiom pattern position".to_owned(),
                        ));
                    }
                }
                Sentence::AliasDecl {
                    alias,
                    sort_vars,
                    arg_sorts,
                    result_sort,
                    left,
                    right,
                    ..
                } => {
                    if pattern_contains_string_literal(left)
                        || pattern_contains_string_literal(right)
                    {
                        return Err(SymbolicError::InvalidRequest(format!(
                            "alias `{alias}` contains illegal string literal in pattern position"
                        )));
                    }
                    let Pattern::Application {
                        symbol,
                        sort_args,
                        args,
                    } = left.as_ref()
                    else {
                        return Err(SymbolicError::InvalidRequest(format!(
                            "alias `{alias}` left-hand side must be an application"
                        )));
                    };
                    if symbol != alias
                        || sort_args.len() != sort_vars.len()
                        || args.len() != arg_sorts.len()
                    {
                        return Err(SymbolicError::InvalidRequest(format!(
                            "alias `{alias}` left-hand side does not match declaration signature"
                        )));
                    }
                    for (sa, sv) in sort_args.iter().zip(sort_vars.iter()) {
                        if !matches!(sa, KoreSort::Variable(v) if v == sv) {
                            return Err(SymbolicError::InvalidRequest(format!(
                                "alias `{alias}` left-hand side sort arguments must match declared sort variables"
                            )));
                        }
                    }
                    if let Pattern::Mu { variable, .. } | Pattern::Nu { variable, .. } =
                        right.as_ref()
                        && &variable.sort != result_sort
                    {
                        return Err(SymbolicError::InvalidRequest(format!(
                            "alias `{alias}` fixpoint body sort does not match declared result sort"
                        )));
                    }
                }
                _ => {}
            }
        }
    }
    Ok(())
}

fn collect_explicit_overloaded_symbols(modules: &[&Module]) -> FxHashSet<String> {
    let mut overloaded = FxHashSet::default();
    for module in modules {
        for sentence in &module.sentences {
            let Sentence::Axiom { attributes, .. } = sentence else {
                continue;
            };
            for attr_name in ["overload", "symbol-overload"] {
                if let Some(Pattern::Application { args, .. }) = attributes.find_by_symbol(attr_name)
                {
                    for arg in args.as_ref() {
                        if let Pattern::Application { symbol, .. } = arg {
                            overloaded.insert(symbol.as_str().to_owned());
                        }
                    }
                }
            }
        }
    }
    overloaded
}

fn collect_valid_unit_symbols(modules: &[&Module]) -> FxHashSet<String> {
    let mut nullary_result: FxHashMap<String, KoreSort> = FxHashMap::default();
    for module in modules {
        for sentence in &module.sentences {
            if let Sentence::SymbolDecl {
                symbol,
                sort_vars,
                arg_sorts,
                result_sort,
                ..
            } = sentence
                && sort_vars.is_empty()
                && arg_sorts.is_empty()
            {
                nullary_result.insert(symbol.as_str().to_owned(), result_sort.clone());
            }
        }
    }
    let mut valid_units = FxHashSet::default();
    for module in modules {
        for sentence in &module.sentences {
            if let Sentence::SymbolDecl {
                symbol,
                sort_vars,
                arg_sorts,
                result_sort,
                attributes,
            } = sentence
                && sort_vars.is_empty()
                && attributes.string_arg("hook").is_none()
                && arg_sorts.len() == 2
                && let Some(unit_name) = extract_attr_symbol_name(attributes, "unit")
                && let Some(unit_sort) = nullary_result.get(unit_name.as_ref())
                && arg_sorts.iter().any(|s| s == unit_sort)
                && arg_sorts.iter().any(|s| s == result_sort)
            {
                valid_units.insert(symbol.as_str().to_owned());
            }
        }
    }
    valid_units
}

fn internalize_kore_definition_with_aliases(
    def: &Definition,
    main_module: &str,
) -> Result<(NativeTheory, AliasTable), SymbolicError> {
    let ordered_modules = collect_reachable_modules(def, main_module)?;
    validate_kore_modules(&ordered_modules)?;
    let mut table = SymbolTable::with_fresh_epoch();
    let aliases = collect_module_aliases(&ordered_modules);

    intern_module_sorts(&ordered_modules, &mut table);
    let explicit_functional = collect_explicit_functional_symbols(&ordered_modules);
    let explicit_injective = collect_explicit_injective_symbols(&ordered_modules);
    let explicit_overloaded = collect_explicit_overloaded_symbols(&ordered_modules);
    let valid_unit_symbols = collect_valid_unit_symbols(&ordered_modules);
    intern_module_symbols(
        &ordered_modules,
        &explicit_functional,
        &explicit_injective,
        &explicit_overloaded,
        &valid_unit_symbols,
        &mut table,
    )?;
    register_explicit_functional_instances(&ordered_modules, &mut table)?;
    preinstantiate_polymorphic_nat_symbols(&ordered_modules, &mut table);
    preinstantiate_concrete_symbol_apps(&ordered_modules, &mut table);
    register_explicit_apartness_axioms(&ordered_modules, &mut table);
    let compiled = compile_module_axioms(&ordered_modules, &aliases, &mut table)?;

    let definition_digest = digest_definition(def);
    Ok((
        NativeTheory::with_unsupported_axioms(
            Arc::new(table),
            compiled.rules,
            definition_digest,
            compiled.unsupported_axioms,
        )
        .with_incompleteness(compiled.incomplete_heads, compiled.rewrites_incomplete),
        aliases,
    ))
}

fn intern_module_sorts(modules: &[&Module], table: &mut SymbolTable) {
    let mut unary_sort_ctors: Vec<String> = Vec::new();
    let mut nat_sort_ids: Vec<SortId> = Vec::new();
    for module in modules {
        for sentence in &module.sentences {
            match sentence {
                Sentence::SortDecl {
                    name,
                    sort_vars,
                    attributes,
                } => {
                    if sort_vars.is_empty() {
                        let sort_id = table.intern_sort(name.as_str()).id();
                        if let Some(raw_nat) = attributes.string_arg("nat")
                            && let Ok(width) = raw_nat.trim().parse::<u32>()
                        {
                            table.register_nat_sort(sort_id, width);
                            nat_sort_ids.push(sort_id);
                        } else if let Some(digits) = name.as_str().strip_prefix("Sort")
                            && !digits.is_empty()
                            && digits.bytes().all(|b| b.is_ascii_digit())
                        {
                            nat_sort_ids.push(sort_id);
                        }
                    } else if sort_vars.len() == 1 {
                        unary_sort_ctors.push(name.as_str().to_owned());
                    }
                }
                Sentence::HookedSortDecl {
                    name,
                    sort_vars,
                    attributes,
                } => {
                    if sort_vars.is_empty() {
                        let sort_id = table.intern_sort(name.as_str()).id();
                        if let Some(hook_name) = extract_hook_name(attributes) {
                            if let Some(desc) = lookup_hook(hook_name) {
                                table.register_sort_hook(sort_id, desc.id);
                            }
                            register_hooked_collection_sort(table, sort_id, hook_name, attributes);
                        }
                    } else {
                        if let Some(hook_name) = extract_hook_name(attributes)
                            && let Some(desc) = lookup_hook(hook_name)
                        {
                            table.register_sort_ctor_hook(name.as_str(), desc.id);
                        }
                        if sort_vars.len() == 1 {
                            unary_sort_ctors.push(name.as_str().to_owned());
                        }
                    }
                }
                _ => {}
            }
        }
    }
    for ctor in &unary_sort_ctors {
        for &nat_id in &nat_sort_ids {
            let _ = table.intern_parameterized_sort(ctor, &[nat_id]);
        }
    }
}

fn preinstantiate_polymorphic_nat_symbols(modules: &[&Module], table: &mut SymbolTable) {
    let mut nat_sorts: Vec<SortId> = Vec::new();
    let mut concrete_sorts: Vec<SortId> = Vec::new();
    for sort in table.sorts() {
        if !sort.is_variable() && sort.params().is_empty() {
            concrete_sorts.push(sort.id());
        }
        if table.nat_sort_width(sort.id()).is_some()
            || sort
                .name()
                .strip_prefix("Sort")
                .is_some_and(|d| !d.is_empty() && d.bytes().all(|b| b.is_ascii_digit()))
        {
            nat_sorts.push(sort.id());
        }
    }
    let inst_all_one_param = concrete_sorts.len() <= 32;
    if nat_sorts.is_empty() && !inst_all_one_param {
        return;
    }
    for module in modules {
        for sentence in &module.sentences {
            let (sym_name, sort_vars) = match sentence {
                Sentence::SymbolDecl {
                    symbol, sort_vars, ..
                }
                | Sentence::HookedSymbolDecl {
                    symbol, sort_vars, ..
                } => (symbol.as_str(), sort_vars.as_ref()),
                _ => continue,
            };
            if sym_name == "inj" {
                continue;
            }
            if sort_vars.len() == 1 {
                let targets = if inst_all_one_param {
                    &concrete_sorts
                } else {
                    &nat_sorts
                };
                for &sort_id in targets {
                    let _ = table.instantiate_symbol(sym_name, &[sort_id]);
                }
            } else if sort_vars.len() == 2 && nat_sorts.len() <= 8 {
                for &n1 in &nat_sorts {
                    for &n2 in &nat_sorts {
                        let _ = table.instantiate_symbol(sym_name, &[n1, n2]);
                    }
                }
            }
        }
    }
}

fn preinstantiate_concrete_symbol_apps(modules: &[&Module], table: &mut SymbolTable) {
    fn sort_is_concrete(sort: &KoreSort) -> bool {
        match sort {
            KoreSort::Variable(_) => false,
            KoreSort::Actual { args, .. } => args.iter().all(sort_is_concrete),
        }
    }

    let mut stack: Vec<&Pattern> = Vec::new();
    for module in modules {
        for sentence in &module.sentences {
            match sentence {
                Sentence::Axiom { pattern, .. } | Sentence::Claim { pattern, .. } => {
                    stack.push(pattern.as_ref());
                }
                Sentence::AliasDecl { right, .. } => {
                    stack.push(right.as_ref());
                }
                _ => {}
            }
        }
    }
    while let Some(pat) = stack.pop() {
        match pat {
            Pattern::Application {
                symbol,
                sort_args,
                args,
            } => {
                if !sort_args.is_empty()
                    && symbol.as_str() != "inj"
                    && sort_args.iter().all(sort_is_concrete)
                {
                    let mut resolved = Vec::with_capacity(sort_args.len());
                    let mut ok = true;
                    for s in sort_args.as_ref() {
                        if let Ok(id) = intern_kore_sort_mut(s, table) {
                            resolved.push(id);
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    if ok {
                        let _ = table.instantiate_symbol(symbol.as_str(), &resolved);
                    }
                }
                stack.extend(args.iter());
            }
            Pattern::And { args, .. }
            | Pattern::Or { args, .. }
            | Pattern::LeftAssoc { args, .. }
            | Pattern::RightAssoc { args, .. } => stack.extend(args.iter()),
            Pattern::Not { arg, .. }
            | Pattern::Ceil { arg, .. }
            | Pattern::Floor { arg, .. }
            | Pattern::Next { arg, .. } => stack.push(arg.as_ref()),
            Pattern::Implies { left, right, .. }
            | Pattern::Iff { left, right, .. }
            | Pattern::Equals { left, right, .. }
            | Pattern::In { left, right, .. }
            | Pattern::Rewrites { left, right, .. } => {
                stack.push(left.as_ref());
                stack.push(right.as_ref());
            }
            Pattern::Exists { body, .. }
            | Pattern::Forall { body, .. }
            | Pattern::Mu { body, .. }
            | Pattern::Nu { body, .. } => stack.push(body.as_ref()),
            Pattern::Top { .. }
            | Pattern::Bottom { .. }
            | Pattern::ElementVariable { .. }
            | Pattern::SetVariable { .. }
            | Pattern::DomainValue { .. }
            | Pattern::StringLiteral(_) => {}
        }
    }
}

fn collect_explicit_functional_symbols(modules: &[&Module]) -> FxHashSet<String> {
    let mut functional = FxHashSet::default();
    for module in modules {
        for sentence in &module.sentences {
            let Sentence::Axiom { pattern, .. } = sentence else {
                continue;
            };
            let Pattern::Exists { variable, body, .. } = pattern.as_ref() else {
                continue;
            };
            let Pattern::Equals { left, right, .. } = body.as_ref() else {
                continue;
            };
            let candidate = match (left.as_ref(), right.as_ref()) {
                (Pattern::ElementVariable { name, .. }, other) if name == &variable.name => other,
                (other, Pattern::ElementVariable { name, .. }) if name == &variable.name => other,
                _ => continue,
            };
            if let Pattern::Application {
                symbol,
                sort_args,
                args,
            } = candidate
                && sort_args.is_empty()
                && all_distinct_element_vars(args, Some(variable.name.as_str()))
            {
                functional.insert(symbol.as_str().to_owned());
            }
        }
    }
    functional
}

fn register_explicit_functional_instances(
    modules: &[&Module],
    table: &mut SymbolTable,
) -> Result<(), SymbolicError> {
    for module in modules {
        for sentence in &module.sentences {
            let Sentence::Axiom {
                pattern,
                attributes,
                ..
            } = sentence
            else {
                continue;
            };
            if attributes.find_by_symbol("simplification").is_some() {
                continue;
            }
            let Pattern::Exists { variable, body, .. } = pattern.as_ref() else {
                continue;
            };
            let Pattern::Equals { left, right, .. } = body.as_ref() else {
                continue;
            };
            let candidate = match (left.as_ref(), right.as_ref()) {
                (Pattern::ElementVariable { name, .. }, other) if name == &variable.name => other,
                (other, Pattern::ElementVariable { name, .. }) if name == &variable.name => other,
                _ => continue,
            };
            if let Pattern::Application {
                symbol,
                sort_args,
                args,
            } = candidate
                && !sort_args.is_empty()
                && sort_args
                    .iter()
                    .all(|s| !matches!(s, kayo_kore::Sort::Variable(_)))
                && all_distinct_element_vars(args, Some(variable.name.as_str()))
            {
                let mut sort_ids = Vec::with_capacity(sort_args.len());
                for sa in sort_args {
                    sort_ids.push(intern_kore_sort_mut(sa, table)?);
                }
                table.register_functional_instance(symbol.as_str(), &sort_ids);
            }
        }
    }
    Ok(())
}

fn all_distinct_element_vars(args: &[Pattern], forbidden: Option<&str>) -> bool {
    let mut seen: FxHashSet<&str> = FxHashSet::default();
    for arg in args {
        let Pattern::ElementVariable { name, .. } = arg else {
            return false;
        };
        if forbidden.is_some_and(|f| f == name.as_str()) {
            return false;
        }
        if !seen.insert(name.as_str()) {
            return false;
        }
    }
    true
}

fn register_explicit_apartness_axioms(modules: &[&Module], table: &mut SymbolTable) {
    for module in modules {
        for sentence in &module.sentences {
            let Sentence::Axiom { pattern, .. } = sentence else {
                continue;
            };
            let Pattern::Not { arg, .. } = pattern.as_ref() else {
                continue;
            };
            let Pattern::And { args: items, .. } = arg.as_ref() else {
                continue;
            };
            if items.len() != 2 {
                continue;
            }
            let (
                Pattern::Application {
                    symbol: sa,
                    sort_args: sargs_a,
                    args: args_a,
                },
                Pattern::Application {
                    symbol: sb,
                    sort_args: sargs_b,
                    args: args_b,
                },
            ) = (&items[0], &items[1])
            else {
                continue;
            };
            if sa == sb || !sargs_a.is_empty() || !sargs_b.is_empty() {
                continue;
            }
            if !all_distinct_element_vars(args_a.as_ref(), None)
                || !all_distinct_element_vars(args_b.as_ref(), None)
            {
                continue;
            }
            let mut vars_a: FxHashSet<&str> = FxHashSet::default();
            for p in args_a {
                if let Pattern::ElementVariable { name, .. } = p {
                    vars_a.insert(name.as_str());
                }
            }
            let disjoint_vars = args_b.iter().all(|p| match p {
                Pattern::ElementVariable { name, .. } => !vars_a.contains(name.as_str()),
                _ => false,
            });
            if !disjoint_vars {
                continue;
            }
            if let (Some(sym_a), Some(sym_b)) = (
                table.symbol_by_name(sa.as_str()).cloned(),
                table.symbol_by_name(sb.as_str()).cloned(),
            ) {
                table.register_apart_symbols(sym_a.id(), sym_b.id());
            }
        }
    }
}

fn collect_explicit_injective_symbols(modules: &[&Module]) -> FxHashSet<String> {
    let mut injective = FxHashSet::default();
    for module in modules {
        for sentence in &module.sentences {
            let Sentence::Axiom { pattern, .. } = sentence else {
                continue;
            };
            let mut pat = pattern.as_ref();
            while let Pattern::Forall { body, .. } = pat {
                pat = body.as_ref();
            }
            let Pattern::Implies { left, right, .. } = pat else {
                continue;
            };
            let Pattern::And { args: lhs_items, .. } = left.as_ref() else {
                continue;
            };
            if lhs_items.len() != 2 {
                continue;
            }
            let (
                Pattern::Application {
                    symbol: sa,
                    sort_args: sargs_a,
                    args: args_a,
                },
                Pattern::Application {
                    symbol: sb,
                    sort_args: sargs_b,
                    args: args_b,
                },
                Pattern::Application {
                    symbol: sr,
                    sort_args: sargs_r,
                    args: args_r,
                },
            ) = (&lhs_items[0], &lhs_items[1], right.as_ref())
            else {
                continue;
            };
            if sa != sb
                || sa != sr
                || !sargs_a.is_empty()
                || !sargs_b.is_empty()
                || !sargs_r.is_empty()
                || args_a.is_empty()
                || args_a.len() != args_b.len()
                || args_a.len() != args_r.len()
            {
                continue;
            }
            if !all_distinct_element_vars(args_a, None) || !all_distinct_element_vars(args_b, None)
            {
                continue;
            }
            let mut seen_a: FxHashSet<&str> = FxHashSet::default();
            for p in args_a {
                if let Pattern::ElementVariable { name, .. } = p {
                    seen_a.insert(name.as_str());
                }
            }
            let disjoint = args_b.iter().all(|p| match p {
                Pattern::ElementVariable { name, .. } => !seen_a.contains(name.as_str()),
                _ => false,
            });
            if !disjoint {
                continue;
            }
            let pairwise_and = args_a
                .iter()
                .zip(args_b.iter())
                .zip(args_r.iter())
                .all(|((pa, pb), pr)| {
                    let (
                        Pattern::ElementVariable { name: na, .. },
                        Pattern::ElementVariable { name: nb, .. },
                        Pattern::And { args: r_args, .. },
                    ) = (pa, pb, pr)
                    else {
                        return false;
                    };
                    if r_args.len() != 2 {
                        return false;
                    }
                    matches!(
                        (&r_args[0], &r_args[1]),
                        (
                            Pattern::ElementVariable { name: r0, .. },
                            Pattern::ElementVariable { name: r1, .. }
                        ) if (r0 == na && r1 == nb) || (r0 == nb && r1 == na)
                    )
                });
            if pairwise_and {
                injective.insert(sa.as_str().to_owned());
            }
        }
    }
    injective
}

fn intern_module_symbols(
    modules: &[&Module],
    explicit_functional: &FxHashSet<String>,
    explicit_injective: &FxHashSet<String>,
    explicit_overloaded: &FxHashSet<String>,
    valid_unit_symbols: &FxHashSet<String>,
    table: &mut SymbolTable,
) -> Result<(), SymbolicError> {
    for module in modules {
        for sentence in &module.sentences {
            match sentence {
                Sentence::SymbolDecl {
                    symbol,
                    sort_vars,
                    arg_sorts,
                    result_sort,
                    attributes,
                } => {
                    intern_symbol_sentence(
                        table,
                        symbol.as_str(),
                        sort_vars,
                        arg_sorts,
                        result_sort,
                        attributes,
                        false,
                        explicit_functional.contains(symbol.as_str()),
                        explicit_injective.contains(symbol.as_str()),
                        explicit_overloaded.contains(symbol.as_str()),
                        valid_unit_symbols.contains(symbol.as_str()),
                    )?;
                }
                Sentence::HookedSymbolDecl {
                    symbol,
                    sort_vars,
                    arg_sorts,
                    result_sort,
                    attributes,
                } => {
                    intern_symbol_sentence(
                        table,
                        symbol.as_str(),
                        sort_vars,
                        arg_sorts,
                        result_sort,
                        attributes,
                        true,
                        explicit_functional.contains(symbol.as_str()),
                        explicit_injective.contains(symbol.as_str()),
                        explicit_overloaded.contains(symbol.as_str()),
                        false,
                    )?;
                }
                _ => {}
            }
        }
    }
    Ok(())
}

#[expect(
    clippy::too_many_lines,
    reason = "module axiom compilation handles subsorts, no-junk coverage, symmetric unit rules, and priority compilation"
)]
fn compile_module_axioms(
    modules: &[&Module],
    aliases: &AliasTable,
    table: &mut SymbolTable,
) -> Result<CompiledModuleAxioms, SymbolicError> {
    let mut compiled_rules = Vec::new();
    let mut next_rule_id = 0_u32;

    let mut has_subsort_axioms = false;
    let mut has_inj_collapse_axiom = false;
    let mut sort_injection_count = 0usize;
    for module in modules {
        for sentence in &module.sentences {
            match sentence {
                Sentence::SymbolDecl { attributes, .. }
                | Sentence::HookedSymbolDecl { attributes, .. } => {
                    if attributes.find_by_symbol("sortInjection").is_some() {
                        sort_injection_count += 1;
                    }
                }
                Sentence::Axiom {
                    pattern,
                    attributes,
                    ..
                } => {
                    if is_builtin_injection_collapse_axiom(pattern) {
                        has_inj_collapse_axiom = true;
                    }
                    if let Some(Pattern::Application { sort_args, .. }) =
                        attributes.find_by_symbol("subsort")
                        && sort_args.len() == 2
                    {
                        has_subsort_axioms = true;
                        let sub = intern_kore_sort_mut(&sort_args[0], table)?;
                        let sup = intern_kore_sort_mut(&sort_args[1], table)?;
                        table.register_subsort(sub, sup);
                    }
                }
                _ => {}
            }
        }
    }
    table.set_inj_collapse_enabled(
        has_inj_collapse_axiom || (has_subsort_axioms && sort_injection_count <= 1),
    );
    table.finalize_subsorts();

    let mut high_prio_eq_heads: FxHashSet<String> = FxHashSet::default();
    for module in modules {
        for sentence in &module.sentences {
            let Sentence::Axiom {
                pattern,
                attributes,
                ..
            } = sentence
            else {
                continue;
            };
            if find_structural_axiom_attr(attributes).is_some()
                || is_builtin_injection_collapse_axiom(pattern)
            {
                continue;
            }
            let (prio, _, _) = effective_rule_priority(attributes)?;
            if prio.raw() > crate::native::index::OWISE_PRIORITY
                && let Pattern::Implies { right, .. } = pattern.as_ref()
                && let Some((lhs_pat, _, _)) = extract_equation_body(right)
                && let Some((lhs_term_pat, _)) = split_term_and_predicates(lhs_pat)
                && let Pattern::Application { symbol, .. } = lhs_term_pat
            {
                high_prio_eq_heads.insert(symbol.as_str().to_owned());
            }
        }
    }

    let mut nullary_nojunk_sorts: FxHashMap<SortId, Vec<Symbol>> = FxHashMap::default();
    for module in modules {
        for sentence in &module.sentences {
            let Sentence::Axiom {
                pattern,
                attributes,
                ..
            } = sentence
            else {
                continue;
            };
            if attributes.find_by_symbol("simplification").is_some() {
                continue;
            }
            if let Pattern::Or { sort, args } = pattern.as_ref() {
                let mut ctors = Vec::new();
                let mut all_nullary = true;
                for arg in args {
                    match arg {
                        Pattern::Bottom { .. } => {}
                        Pattern::Application {
                            symbol,
                            sort_args,
                            args: app_args,
                        } if sort_args.is_empty() && app_args.is_empty() => {
                            if let Some(sym) = table.symbol_by_name(symbol.as_str()).cloned() {
                                ctors.push(sym);
                            } else {
                                all_nullary = false;
                                break;
                            }
                        }
                        _ => {
                            all_nullary = false;
                            break;
                        }
                    }
                }
                if all_nullary
                    && !ctors.is_empty()
                    && let Ok(sort_id) = resolve_kore_sort(sort, table)
                {
                    let prefer = nullary_nojunk_sorts
                        .get(&sort_id)
                        .is_none_or(|prev| ctors.len() < prev.len());
                    if prefer {
                        nullary_nojunk_sorts.insert(sort_id, ctors);
                    }
                }
            }
        }
    }

    let mut unsupported_axioms: Vec<UnsupportedAxiom> = Vec::new();
    let mut incomplete_heads: FxHashMap<Arc<str>, RulePriority> = FxHashMap::default();
    let mut rewrites_incomplete = false;
    let mut axiom_index = 0_usize;
    for module in modules {
        for sentence in &module.sentences {
            let Sentence::Axiom {
                sort_vars,
                pattern,
                attributes,
            } = sentence
            else {
                continue;
            };
            let current_axiom_idx = axiom_index;
            axiom_index = axiom_index.saturating_add(1);
            if is_builtin_injection_collapse_axiom(pattern) {
                continue;
            }
            if let Some(structural_attr) = find_structural_axiom_attr(attributes) {
                if structural_axiom_body_valid(structural_attr, pattern) {
                    continue;
                }
                if matches!(strip_forall(pattern), Pattern::Rewrites { .. }) {
                    rewrites_incomplete = true;
                }
                unsupported_axioms.push(UnsupportedAxiom {
                    axiom_index: current_axiom_idx,
                    reason: format!(
                        "axiom carrying structural attribute `{structural_attr}` has non-structural body"
                    ),
                });
                continue;
            }
            for sv in sort_vars {
                let _ = table.intern_sort_variable(sv.as_str());
            }
            let expanded = expand_aliases(pattern, aliases, 0)?;
            let mut vars = VarAllocator::default();
            match try_compile_axiom(
                &expanded,
                attributes,
                next_rule_id,
                &high_prio_eq_heads,
                table,
                &mut vars,
            )? {
                CompiledAxiom::Structural => {}
                CompiledAxiom::Unsupported(reason) => {
                    match dropped_axiom_taint(&expanded, attributes) {
                        DroppedAxiomTaint::None => {}
                        DroppedAxiomTaint::Heads(heads, priority) => {
                            for head in heads {
                                incomplete_heads
                                    .entry(head)
                                    .and_modify(|prev| *prev = (*prev).min(priority))
                                    .or_insert(priority);
                            }
                        }
                        DroppedAxiomTaint::Rewrites => rewrites_incomplete = true,
                    }
                    unsupported_axioms.push(UnsupportedAxiom {
                        axiom_index: current_axiom_idx,
                        reason,
                    });
                }
                CompiledAxiom::Rule(rule, warning) => {
                    if let Some(reason) = warning {
                        unsupported_axioms.push(UnsupportedAxiom {
                            axiom_index: current_axiom_idx,
                            reason,
                        });
                    }
                    vars.register_names(table);
                    if rule.theory == TheoryKind::Rewrite
                        && rule.requires.is_true()
                        && rule.ensures.is_true()
                        && rule.lhs.is_ground()
                        && let crate::native::term::TermKind::Variable {
                            sort: rhs_sort,
                            is_set: false,
                            ..
                        } = rule.rhs.kind()
                        && let Some(ctors) = nullary_nojunk_sorts.get(rhs_sort)
                    {
                        for ctor in ctors {
                            let inst = CompiledRule::new(
                                RuleId::new(next_rule_id),
                                TheoryKind::Rewrite,
                                rule.lhs.clone(),
                                Term::application(ctor.clone(), Vec::new()),
                            )
                            .with_otherwise(rule.is_otherwise)
                            .with_priority(rule.priority);
                            compiled_rules.push(inst);
                            next_rule_id = next_rule_id.saturating_add(1);
                        }
                    } else {
                        compiled_rules.push(rule);
                        next_rule_id = next_rule_id.saturating_add(1);
                    }
                }
            }
        }
    }

    for module in modules {
        for sentence in &module.sentences {
            let Sentence::SymbolDecl {
                symbol,
                sort_vars,
                attributes,
                ..
            } = sentence
            else {
                continue;
            };
            if !sort_vars.is_empty() || attributes.string_arg("hook").is_some() {
                continue;
            }
            let Some(unit_name) = extract_attr_symbol_name(attributes, "unit") else {
                continue;
            };
            let (Some(op_sym), Some(unit_sym)) = (
                table.symbol_by_name(symbol.as_str()).cloned(),
                table.symbol_by_name(unit_name.as_ref()).cloned(),
            ) else {
                continue;
            };
            let res_sort = op_sym.result_sort();
            if op_sym.arity() != 2
                || op_sym.arg_sorts()[0] != res_sort
                || op_sym.arg_sorts()[1] != res_sort
                || unit_sym.arity() != 0
                || unit_sym.result_sort() != res_sort
            {
                continue;
            }
            let unit_term = Term::application(unit_sym, Vec::new());
            let x_var = Term::variable(0, res_sort, false);
            let lhs_right = Term::application(op_sym.clone(), vec![x_var.clone(), unit_term.clone()]);
            compiled_rules.push(CompiledRule::new(
                RuleId::new(next_rule_id),
                TheoryKind::Simplification,
                lhs_right,
                x_var.clone(),
            ));
            next_rule_id = next_rule_id.saturating_add(1);
            let lhs_left = Term::application(op_sym, vec![unit_term, x_var.clone()]);
            compiled_rules.push(CompiledRule::new(
                RuleId::new(next_rule_id),
                TheoryKind::Simplification,
                lhs_left,
                x_var,
            ));
            next_rule_id = next_rule_id.saturating_add(1);
        }
    }
    Ok(CompiledModuleAxioms {
        rules: compiled_rules,
        unsupported_axioms,
        incomplete_heads,
        rewrites_incomplete,
    })
}

struct CompiledModuleAxioms {
    rules: Vec<CompiledRule>,
    unsupported_axioms: Vec<UnsupportedAxiom>,
    incomplete_heads: FxHashMap<Arc<str>, RulePriority>,
    rewrites_incomplete: bool,
}

/// Execution coverage lost by dropping an unsupported axiom.
enum DroppedAxiomTaint {
    /// Simplification, `\ceil`, and SMT-lemma equations are optional: dropping one loses
    /// completeness of simplification only.
    None,
    /// Function or anywhere equation on the named heads, at the given priority.
    Heads(Vec<Arc<str>>, RulePriority),
    /// Rewrite rule or unclassifiable axiom.
    Rewrites,
}

fn strip_forall(mut pattern: &Pattern) -> &Pattern {
    while let Pattern::Forall { body, .. } = pattern {
        pattern = body.as_ref();
    }
    pattern
}

fn pattern_contains_rewrites(pattern: &Pattern) -> bool {
    match pattern {
        Pattern::Rewrites { .. } => true,
        Pattern::Not { arg: inner, .. }
        | Pattern::Ceil { arg: inner, .. }
        | Pattern::Floor { arg: inner, .. }
        | Pattern::Exists { body: inner, .. }
        | Pattern::Forall { body: inner, .. }
        | Pattern::Mu { body: inner, .. }
        | Pattern::Nu { body: inner, .. } => pattern_contains_rewrites(inner),
        Pattern::Implies { left, right, .. }
        | Pattern::Iff { left, right, .. }
        | Pattern::Equals { left, right, .. }
        | Pattern::In { left, right, .. } => {
            pattern_contains_rewrites(left) || pattern_contains_rewrites(right)
        }
        Pattern::And { args, .. }
        | Pattern::Or { args, .. }
        | Pattern::Application { args, .. } => args.iter().any(pattern_contains_rewrites),
        _ => false,
    }
}

fn dropped_axiom_taint(pattern: &Pattern, attributes: &Attributes) -> DroppedAxiomTaint {
    if pattern_contains_rewrites(pattern) {
        return DroppedAxiomTaint::Rewrites;
    }
    let lhs_sides: [Option<&Pattern>; 2] = match strip_forall(pattern) {
        Pattern::Implies { right, .. } => match extract_equation_body(right) {
            Some((lhs, _, _)) => [Some(lhs), None],
            None => return DroppedAxiomTaint::None,
        },
        Pattern::Equals { left, right, .. } => [Some(left.as_ref()), Some(right.as_ref())],
        // Structural axioms (`\exists` functional, `\not(\and(...))` no-confusion, `\or(...)`
        // no-junk, `\ceil`, etc.) without `\rewrites` or top-level `\equals` are not dropped
        // rewrite rules.
        _ => return DroppedAxiomTaint::None,
    };
    let mut heads: Vec<Arc<str>> = Vec::new();
    for side in lhs_sides.into_iter().flatten() {
        if matches!(
            classify_equation_theory(attributes, side),
            TheoryKind::Simplification | TheoryKind::Ceil | TheoryKind::Predicate
        ) {
            return DroppedAxiomTaint::None;
        }
        let term = split_term_and_predicates(side).map_or(side, |(term, _)| term);
        if let Pattern::Application { symbol, .. } = term {
            heads.push(Arc::from(symbol.as_str()));
        }
    }
    if heads.is_empty() {
        return DroppedAxiomTaint::None;
    }
    let priority = effective_rule_priority(attributes)
        .map_or(RulePriority::new(0), |(priority, _, _)| priority);
    DroppedAxiomTaint::Heads(heads, priority)
}

fn is_builtin_injection_collapse_axiom(pattern: &Pattern) -> bool {
    let Pattern::Equals { left, .. } = pattern else {
        return false;
    };
    matches!(
        left.as_ref(),
        Pattern::Application { symbol, .. } if symbol.as_str() == "inj"
    )
}

/// Internalizes a `kayo-kore` [`Pattern`] into a compact native [`Term`] against an immutable
/// [`SymbolTable`].
///
/// # Errors
/// Returns [`SymbolicError::InvalidRequest`] if `pat` references an undeclared sort or symbol or
/// is not a term pattern.
pub fn internalize_kore_pattern(
    pat: &Pattern,
    table: &SymbolTable,
) -> Result<Term, SymbolicError> {
    let mut vars = VarAllocator::default();
    internalize_term_with_vars(pat, table, &mut vars)
}

/// Full native symbolic execution engine implementing [`SymbolicEngine`] with zero legacy backend
/// dependency.
#[derive(Clone, Debug)]
pub struct NativeSymbolicEngine {
    theory: Arc<NativeTheory>,
    config: Arc<RuntimeConfig>,
    normal_form_cache: Arc<Mutex<BucketTaggedNormalFormCache>>,
    smt_decider: Option<Arc<Mutex<ValidityDecider>>>,
    external_hooks: Option<Arc<ExternalHookRegistry>>,
    aliases: Arc<AliasTable>,
}

#[cfg(not(target_arch = "wasm32"))]
fn build_smt_decider(
    theory: &NativeTheory,
    config: &RuntimeConfig,
) -> Result<Option<Arc<Mutex<ValidityDecider>>>, SymbolicError> {
    let SmtMode::Z3 { rlimit, timeout_ms } = config.smt_mode else {
        return Ok(None);
    };
    let Some(smt_cfg) = SubprocessSmtConfig::discover_z3() else {
        return Err(SymbolicError::Engine(
            "SmtMode::Z3 requested but no `z3` executable was found".to_owned(),
        ));
    };
    let smt_cfg = smt_cfg.with_rlimit(rlimit).with_timeout_ms(timeout_ms);
    let factory = SubprocessSmtFactory::new(smt_cfg)
        .with_symbol_table(Arc::clone(&theory.symbol_table));
    let decider = ValidityDecider::with_rlimit(
        theory.symbol_table.epoch(),
        rlimit,
        Arc::new(factory),
        DEFAULT_SMT_CACHE_CAPACITY,
    );
    Ok(Some(Arc::new(Mutex::new(decider))))
}

#[cfg(target_arch = "wasm32")]
fn build_smt_decider(
    _theory: &NativeTheory,
    config: &RuntimeConfig,
) -> Result<Option<Arc<Mutex<ValidityDecider>>>, SymbolicError> {
    if matches!(config.smt_mode, crate::config::SmtMode::Z3 { .. }) {
        return Err(SymbolicError::Engine(
            "SmtMode::Z3 is unavailable on wasm32 targets".to_owned(),
        ));
    }
    Ok(None)
}

impl NativeSymbolicEngine {
    /// Creates a native engine bound to `theory`, `config`, and a fresh
    /// [`BucketTaggedNormalFormCache`].
    #[must_use]
    pub fn new(theory: Arc<NativeTheory>, config: Arc<RuntimeConfig>) -> Self {
        let smt_decider = build_smt_decider(&theory, &config).ok().flatten();
        Self {
            theory,
            config,
            normal_form_cache: Arc::new(Mutex::new(BucketTaggedNormalFormCache::new())),
            smt_decider,
            external_hooks: None,
            aliases: Arc::new(AliasTable::default()),
        }
    }

    /// Internalizes `def` starting at `main_module` and constructs a [`NativeSymbolicEngine`].
    ///
    /// # Errors
    /// Returns [`SymbolicError`] if definition internalization fails or if `SmtMode::Z3` was
    /// requested without an installed `z3` executable.
    pub fn from_kore_definition(
        def: &Definition,
        main_module: &str,
        config: Arc<RuntimeConfig>,
    ) -> Result<Self, SymbolicError> {
        let (theory, aliases) = internalize_kore_definition_with_aliases(def, main_module)?;
        let smt_decider = build_smt_decider(&theory, &config)?;
        Ok(Self {
            theory: Arc::new(theory),
            config,
            normal_form_cache: Arc::new(Mutex::new(BucketTaggedNormalFormCache::new())),
            smt_decider,
            external_hooks: None,
            aliases: Arc::new(aliases),
        })
    }

    /// Reuse the compiled theory and aliases with independent per-request state.
    #[must_use]
    pub fn isolated(&self, config: Arc<RuntimeConfig>) -> Self {
        let mut engine = Self::new(Arc::clone(&self.theory), config);
        engine.aliases = Arc::clone(&self.aliases);
        engine
    }

    /// Creates a native engine sharing an existing [`BucketTaggedNormalFormCache`].
    #[must_use]
    pub fn with_normal_form_cache(
        theory: Arc<NativeTheory>,
        config: Arc<RuntimeConfig>,
        normal_form_cache: Arc<Mutex<BucketTaggedNormalFormCache>>,
    ) -> Self {
        let smt_decider = build_smt_decider(&theory, &config).ok().flatten();
        Self {
            theory,
            config,
            normal_form_cache,
            smt_decider,
            external_hooks: None,
            aliases: Arc::new(AliasTable::default()),
        }
    }

    /// Attaches an [`ExternalHookRegistry`] for in-process Rust and guest hook dispatch.
    ///
    /// Records the registry's deterministic [`ContentDigest`] inside the engine's
    /// [`RuntimeConfig`] when non-empty and resets the normal-form cache so previously cached
    /// unevaluated hook applications are never served stale.
    #[must_use]
    pub fn with_external_hooks(mut self, hooks: Arc<ExternalHookRegistry>) -> Self {
        let mut updated_cfg = (*self.config).clone();
        if hooks.is_empty() {
            updated_cfg.external_hooks_digest = None;
            self.external_hooks = None;
        } else {
            updated_cfg.external_hooks_digest = Some(hooks.content_digest());
            self.external_hooks = Some(hooks);
        }
        self.config = Arc::new(updated_cfg);
        self.normal_form_cache = Arc::new(Mutex::new(BucketTaggedNormalFormCache::new()));
        self
    }

    /// Borrows the attached [`ExternalHookRegistry`], if any.
    #[must_use]
    pub const fn external_hooks(&self) -> Option<&Arc<ExternalHookRegistry>> {
        self.external_hooks.as_ref()
    }

    /// Borrows the compiled [`NativeTheory`] backing this engine.
    #[must_use]
    pub const fn theory(&self) -> &Arc<NativeTheory> {
        &self.theory
    }

    /// Borrows the shared [`BucketTaggedNormalFormCache`] handle.
    #[must_use]
    pub const fn normal_form_cache(&self) -> &Arc<Mutex<BucketTaggedNormalFormCache>> {
        &self.normal_form_cache
    }

    /// Selectively invalidates cached normal forms whose consulted buckets intersect `touched`.
    #[must_use]
    pub fn invalidate_normal_form_buckets(&self, touched: &[ConsultedBucket]) -> usize {
        let mut guard = self
            .normal_form_cache
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        guard.invalidate_buckets(touched)
    }

    fn cache_lookup(
        &self,
        term: &Term,
        policy: ReadingPolicy,
    ) -> Option<OwnedCacheHit> {
        let guard = self
            .normal_form_cache
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        guard
            .lookup_for_theory(self.theory.definition_digest, term, policy)
            .map(|hit| OwnedCacheHit {
                normal_form: hit.normal_form.clone(),
                consulted_buckets: hit.consulted_buckets.to_vec(),
                hit_rules: hit.hit_rules.to_vec(),
                polls: hit.polls,
                allocated_bytes: hit.allocated_bytes,
            })
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "stores exact replay metadata (term, policy, normal form, buckets, hits, polls, bytes)"
    )]
    fn cache_insert(
        &self,
        term: Term,
        policy: ReadingPolicy,
        normal_form: Term,
        consulted_buckets: Box<[ConsultedBucket]>,
        hit_rules: Box<[u32]>,
        polls: u64,
        allocated_bytes: u64,
    ) {
        let mut guard = self
            .normal_form_cache
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        guard.insert_for_theory(
            self.theory.definition_digest,
            term,
            policy,
            normal_form,
            consulted_buckets,
            hit_rules,
            polls,
            allocated_bytes,
        );
    }

    fn run_simplify_only(
        &self,
        request: &RunRequest,
        initial_state: &PatternState,
        extra_var_names: Option<&FxHashMap<u32, String>>,
        effective_budget: ExecutionBudget,
        effective_coverage: CoverageConfig,
    ) -> Result<RunOutcome, SymbolicError> {
        request.reading_policy.require_proof_safe()?;

        let cacheable = initial_state.predicate.is_true() && initial_state.substitution.is_empty();
        if cacheable
            && !effective_coverage.profile_polls
            && let Some(cached) = self.cache_lookup(&initial_state.term, request.reading_policy)
            && effective_budget
                .max_polls
                .is_none_or(|limit| cached.polls <= limit)
            && effective_budget
                .max_memory_bytes
                .is_none_or(|limit| cached.allocated_bytes <= limit)
        {
            let state_pat = state_to_kore_pattern_with_vars(
                &PatternState::from_term(cached.normal_form),
                &self.theory.symbol_table,
                extra_var_names,
            )
            .map_err(|err| SymbolicError::Engine(err.to_string()))?;
            let raw_trace = request.coverage.map(|cov| EvalTrace {
                hit_rules: cached.hit_rules,
                consulted_buckets: cached.consulted_buckets,
                retained_states: if cov.retain_trace {
                    vec![state_pat.clone()]
                } else {
                    Vec::new()
                },
                poll_profile: None,
            });
            return Ok(RunOutcome {
                states: vec![state_pat],
                stop_reason: StopReason::Finished,
                stop_detail: None,
                steps: 0,
                polls: cached.polls,
                trace: filter_trace_for_coverage(raw_trace, request.coverage),
            });
        }

        let simplify_cov = CoverageConfig {
            track_rule_hits: true,
            track_consulted_buckets: true,
            retain_trace: false,
            profile_polls: effective_coverage.profile_polls,
        };
        let tls_state =
            ExecutionTlsState::from_coverage_config(request.reading_policy, simplify_cov);
        let (simplify_result, _) = with_execution_scope(tls_state, || {
            self.theory
                .simplifier()
                .with_smt(self.smt_decider.as_deref())
                .with_external_hooks(self.external_hooks.as_deref())
                .simplify_state(
                    initial_state,
                    request.reading_policy,
                    effective_budget,
                    simplify_cov,
                )
        });
        let simplify_out = simplify_result?;

        if cacheable
            && simplify_out.stop_reason == StopReason::Finished
            && simplify_out.state.predicate.is_true()
        {
            self.cache_insert(
                initial_state.term.clone(),
                request.reading_policy,
                simplify_out.state.term.clone(),
                simplify_out.consulted_buckets.clone().into_boxed_slice(),
                simplify_out.hit_rules.clone().into_boxed_slice(),
                simplify_out.polls,
                0,
            );
        }

        let state_pat = externalize_state_ast(
            &simplify_out.state,
            &self.theory.symbol_table,
            extra_var_names,
        )?;
        let raw_trace = request.coverage.map(|cov| EvalTrace {
            hit_rules: simplify_out.hit_rules,
            consulted_buckets: simplify_out.consulted_buckets,
            retained_states: if cov.retain_trace {
                vec![state_pat.clone()]
            } else {
                Vec::new()
            },
            poll_profile: simplify_out.poll_profile,
        });
        Ok(RunOutcome {
            states: vec![state_pat],
            stop_reason: simplify_out.stop_reason,
            stop_detail: simplify_out.stop_detail,
            steps: 0,
            polls: simplify_out.polls,
            trace: filter_trace_for_coverage(raw_trace, request.coverage),
        })
    }

    fn emit_telemetry(
        &self,
        telemetry: &dyn TelemetrySink,
        started: MonotonicClock,
        steps: u64,
        polls: u64,
    ) {
        let duration_micros = started.elapsed_micros();
        telemetry.record(TelemetryEvent {
            stage: "symbolic.run".to_owned(),
            duration_micros,
            count: Some(steps),
        });
        if self.config.observational.telemetry_verbosity == TelemetryVerbosity::Detailed {
            telemetry.record(TelemetryEvent {
                stage: "symbolic.polls".to_owned(),
                duration_micros,
                count: Some(polls),
            });
        }
    }

    /// Executes `request` and streams every resulting state directly into `sink_factory` without
    /// building intermediate KORE [`Pattern`] AST trees.
    ///
    /// # Errors
    /// Returns [`SymbolicError`] if internalization, execution, or externalization fails.
    pub fn run_to_sink<S, F>(
        &self,
        request: &RunRequest,
        telemetry: &dyn TelemetrySink,
        mut on_state: F,
    ) -> Result<StreamingRunMeta, SymbolicError>
    where
        S: KoreSink,
        F: FnMut(&mut dyn FnMut(&mut S) -> Result<(), SymbolicError>) -> Result<(), SymbolicError>,
    {
        let started = MonotonicClock::now();
        let mut effective_budget = self.config.effective_budget(request.budget);
        effective_budget.wall_deadline = self.config.effective_wall_deadline(request.budget);
        let effective_coverage = request.effective_coverage();

        validate_bound_var_sorts(&request.initial, &FxHashMap::default())?;
        let expanded_initial = expand_aliases(&request.initial, &self.aliases, 0)?;
        let (initial_state, initial_var_names) =
            internalize_kore_state(&expanded_initial, &self.theory.symbol_table)?;
        let extra_var_names = (!initial_var_names.is_empty()).then_some(&initial_var_names);

        let (states, stop_reason, stop_detail, steps, polls) = if effective_budget.max_steps
            == Some(0)
            && request.search_mode == SearchMode::SinglePath
            && request.state_matches.is_empty()
        {
            request.reading_policy.require_proof_safe()?;
            let simplify_cov = CoverageConfig {
                track_rule_hits: effective_coverage.track_rule_hits,
                track_consulted_buckets: effective_coverage.track_consulted_buckets,
                retain_trace: false,
                profile_polls: effective_coverage.profile_polls,
            };
            let tls_state =
                ExecutionTlsState::from_coverage_config(request.reading_policy, simplify_cov);
            let (simplify_result, _) = with_execution_scope(tls_state, || {
                self.theory
                    .simplifier()
                    .with_smt(self.smt_decider.as_deref())
                    .with_external_hooks(self.external_hooks.as_deref())
                    .simplify_state(
                        &initial_state,
                        request.reading_policy,
                        effective_budget,
                        simplify_cov,
                    )
            });
            let out = simplify_result?;
            (
                vec![out.state],
                out.stop_reason,
                out.stop_detail,
                0,
                out.polls,
            )
        } else {
            let mut match_terms = Vec::with_capacity(request.state_matches.len());
            for target in &request.state_matches {
                let expanded = expand_aliases(target, &self.aliases, 0)?;
                match_terms.push(internalize_kore_pattern(&expanded, &self.theory.symbol_table)?);
            }
            let tls_state =
                ExecutionTlsState::from_coverage_config(request.reading_policy, effective_coverage);
            let (run_result, _) = with_execution_scope(tls_state, || {
                let engine = RewriteEngine::new(Arc::clone(&self.theory))
                    .with_smt(self.smt_decider.clone())
                    .with_external_hooks(self.external_hooks.clone());
                engine.search_bfs(
                    initial_state,
                    request.search_mode,
                    &match_terms,
                    request.reading_policy,
                    effective_budget,
                    effective_coverage,
                )
            });
            let out = run_result?;
            (
                out.states,
                out.stop_reason,
                out.stop_detail,
                out.steps,
                out.polls,
            )
        };

        for state in &states {
            let mut emitter = |sink: &mut S| {
                externalize_state_with_vars(
                    state,
                    &self.theory.symbol_table,
                    extra_var_names,
                    sink,
                )
                .map_err(|err| SymbolicError::Engine(err.to_string()))
            };
            on_state(&mut emitter)?;
        }

        self.emit_telemetry(telemetry, started, steps, polls);
        Ok(StreamingRunMeta {
            state_count: states.len(),
            stop_reason,
            stop_detail,
            steps,
            polls,
        })
    }

    /// Executes `request` and renders every resulting state directly to KORE text via
    /// [`TextKoreSink`] without allocating intermediate KORE [`Pattern`] AST nodes.
    ///
    /// # Errors
    /// Returns [`SymbolicError`] if internalization, execution, or externalization fails.
    pub fn run_to_text(
        &self,
        request: &RunRequest,
        telemetry: &dyn TelemetrySink,
    ) -> Result<TextRunOutcome, SymbolicError> {
        let mut states = Vec::new();
        let meta = self.run_to_sink::<TextKoreSink<String>, _>(request, telemetry, |emit| {
            let mut sink = TextKoreSink::new(String::new());
            emit(&mut sink)?;
            let rendered = sink
                .finish()
                .map_err(|err| SymbolicError::Engine(err.to_string()))?;
            states.push(rendered);
            Ok(())
        })?;
        Ok(TextRunOutcome {
            states,
            stop_reason: meta.stop_reason,
            stop_detail: meta.stop_detail,
            steps: meta.steps,
            polls: meta.polls,
        })
    }
}

struct OwnedCacheHit {
    normal_form: Term,
    consulted_buckets: Vec<ConsultedBucket>,
    hit_rules: Vec<u32>,
    polls: u64,
    allocated_bytes: u64,
}

/// Summary metadata returned by [`NativeSymbolicEngine::run_to_sink`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StreamingRunMeta {
    /// Number of states streamed into the caller's sink.
    pub state_count: usize,
    /// Why execution terminated.
    pub stop_reason: StopReason,
    /// Optional diagnostic detail for non-`Finished` stop reasons.
    pub stop_detail: Option<String>,
    /// Total rewrite steps performed.
    pub steps: u64,
    /// Total polls consumed.
    pub polls: u64,
}

/// Direct-to-text execution outcome returned by [`NativeSymbolicEngine::run_to_text`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TextRunOutcome {
    /// Rendered KORE text for every resulting symbolic state.
    pub states: Vec<String>,
    /// Why execution terminated.
    pub stop_reason: StopReason,
    /// Optional diagnostic detail for non-`Finished` stop reasons.
    pub stop_detail: Option<String>,
    /// Total rewrite steps performed.
    pub steps: u64,
    /// Total polls consumed.
    pub polls: u64,
}

impl SymbolicEngine for NativeSymbolicEngine {
    fn definition_digest(&self) -> ContentDigest {
        self.theory.definition_digest
    }

    fn config(&self) -> &Arc<RuntimeConfig> {
        &self.config
    }

    fn run(
        &self,
        request: &RunRequest,
        telemetry: &dyn TelemetrySink,
    ) -> Result<RunOutcome, SymbolicError> {
        let started = MonotonicClock::now();
        let mut effective_budget = self.config.effective_budget(request.budget);
        effective_budget.wall_deadline = self.config.effective_wall_deadline(request.budget);
        let effective_coverage = request.effective_coverage();

        validate_bound_var_sorts(&request.initial, &FxHashMap::default())?;
        let expanded_initial = expand_aliases(&request.initial, &self.aliases, 0)?;
        let (initial_state, initial_var_names) =
            internalize_kore_state(&expanded_initial, &self.theory.symbol_table)?;
        let extra_var_names = (!initial_var_names.is_empty()).then_some(&initial_var_names);

        if effective_budget.max_steps == Some(0)
            && request.search_mode == SearchMode::SinglePath
            && request.state_matches.is_empty()
        {
            let outcome = self.run_simplify_only(
                request,
                &initial_state,
                extra_var_names,
                effective_budget,
                effective_coverage,
            )?;
            self.emit_telemetry(telemetry, started, outcome.steps, outcome.polls);
            return Ok(outcome);
        }

        let mut match_terms = Vec::with_capacity(request.state_matches.len());
        for target in &request.state_matches {
            let expanded = expand_aliases(target, &self.aliases, 0)?;
            match_terms.push(internalize_kore_pattern(&expanded, &self.theory.symbol_table)?);
        }

        let tls_state =
            ExecutionTlsState::from_coverage_config(request.reading_policy, effective_coverage);
        let (run_result, _) = with_execution_scope(tls_state, || {
            let engine = RewriteEngine::new(Arc::clone(&self.theory))
                .with_smt(self.smt_decider.clone())
                .with_external_hooks(self.external_hooks.clone());
            engine.search_bfs(
                initial_state,
                request.search_mode,
                &match_terms,
                request.reading_policy,
                effective_budget,
                effective_coverage,
            )
        });
        let native_outcome = run_result?;

        let mut outcome = native_outcome
            .to_run_outcome_with_vars(&self.theory.symbol_table, extra_var_names)
            .map_err(|err| SymbolicError::Engine(err.to_string()))?;
        outcome.trace = filter_trace_for_coverage(outcome.trace, request.coverage);

        self.emit_telemetry(telemetry, started, outcome.steps, outcome.polls);
        Ok(outcome)
    }
}

fn externalize_state_ast(
    state: &PatternState,
    table: &SymbolTable,
    extra_var_names: Option<&FxHashMap<u32, String>>,
) -> Result<Pattern, SymbolicError> {
    let mut sink = AstKoreSink::new();
    externalize_state_with_vars(state, table, extra_var_names, &mut sink)
        .map_err(|err| SymbolicError::Engine(err.to_string()))?;
    sink.finish()
        .map_err(|err| SymbolicError::Engine(err.to_string()))
}

fn collect_reachable_modules<'a>(
    def: &'a Definition,
    main_module: &str,
) -> Result<Vec<&'a Module>, SymbolicError> {
    let mut by_name: FxHashMap<&'a str, &'a Module> = FxHashMap::default();
    for module in &def.modules {
        by_name.insert(module.name.as_str(), module);
    }
    let Some((&main_key, _)) = by_name.get_key_value(main_module) else {
        return Err(SymbolicError::Engine(format!(
            "main module `{main_module}` not found in KORE definition"
        )));
    };

    let mut ordered = Vec::new();
    let mut visited: FxHashSet<&'a str> = FxHashSet::default();
    let mut stack: Vec<(&'a str, bool)> = vec![(main_key, false)];

    while let Some((name, expanded)) = stack.pop() {
        let Some(module) = by_name.get(name).copied() else {
            return Err(SymbolicError::Engine(format!(
                "imported module `{name}` not found in KORE definition"
            )));
        };
        if expanded {
            ordered.push(module);
            continue;
        }
        if !visited.insert(name) {
            continue;
        }
        stack.push((name, true));
        for sentence in module.sentences.iter().rev() {
            if let Sentence::Import {
                module: imported, ..
            } = sentence
            {
                let target_name = imported.as_str();
                if !by_name.contains_key(target_name) {
                    return Err(SymbolicError::Engine(format!(
                        "imported module `{target_name}` not found in KORE definition"
                    )));
                }
                if let Some((&interned_name, _)) = by_name.get_key_value(target_name)
                    && !visited.contains(interned_name)
                {
                    stack.push((interned_name, false));
                }
            }
        }
    }

    Ok(ordered)
}

fn extract_hook_name(attributes: &Attributes) -> Option<&str> {
    let mut first: Option<&str> = None;
    for attr in attributes {
        if let Pattern::Application { symbol, args, .. } = attr
            && symbol.as_str() == "hook"
            && let [Pattern::StringLiteral(name)] = args.as_ref()
        {
            if lookup_hook(name.as_str()).is_some() {
                return Some(name.as_str());
            }
            if first.is_none() {
                first = Some(name.as_str());
            }
        }
    }
    first
}

fn register_hooked_collection_sort(
    table: &mut SymbolTable,
    sort_id: SortId,
    hook_name: &str,
    attributes: &Attributes,
) {
    let defaults = match hook_name {
        "LIST.List" => CollectionSymbols::default_list(),
        "SET.Set" => CollectionSymbols::default_set(),
        "MAP.Map" => CollectionSymbols::default_map(),
        _ => return,
    };
    let explicit_unit = extract_attr_symbol_name(attributes, "unit");
    let explicit_element = extract_attr_symbol_name(attributes, "element");
    let explicit_concat = extract_attr_symbol_name(attributes, "concat");
    let mask = u8::from(explicit_unit.is_some())
        | (u8::from(explicit_element.is_some()) << 1)
        | (u8::from(explicit_concat.is_some()) << 2);
    let unit = explicit_unit.unwrap_or(defaults.unit);
    let element = explicit_element.unwrap_or(defaults.element);
    let concat = explicit_concat.unwrap_or(defaults.concat);
    table.register_collection_symbols_with_mask(
        sort_id,
        CollectionSymbols::new(unit, element, concat),
        mask,
    );
}

fn extract_attr_symbol_name(attributes: &Attributes, attr_name: &str) -> Option<Arc<str>> {
    let Pattern::Application { args, .. } = attributes.find_by_symbol(attr_name)? else {
        return None;
    };
    match args.as_ref() {
        [Pattern::Application { symbol, .. }] => Some(Arc::from(symbol.as_str())),
        [Pattern::StringLiteral(name)] => Some(Arc::from(name.as_str())),
        _ => None,
    }
}

#[expect(
    clippy::too_many_arguments,
    clippy::fn_params_excessive_bools,
    reason = "KORE symbol sentence fields plus hooked and explicit axiom-derived flags"
)]
fn intern_symbol_sentence(
    table: &mut SymbolTable,
    name: &str,
    sort_vars: &[kayo_kore::Identifier],
    arg_sorts: &[KoreSort],
    result_sort: &KoreSort,
    attributes: &Attributes,
    is_hooked_decl: bool,
    has_explicit_functional_axiom: bool,
    has_explicit_injective_axiom: bool,
    has_explicit_overload_axiom: bool,
    has_valid_unit: bool,
) -> Result<(), SymbolicError> {
    let mut sort_arg_ids = Vec::with_capacity(sort_vars.len());
    for sv in sort_vars {
        sort_arg_ids.push(table.intern_sort_variable(sv.as_str()).id());
    }

    let mut arg_sort_ids = Vec::with_capacity(arg_sorts.len());
    for sort in arg_sorts {
        arg_sort_ids.push(intern_kore_sort_mut(sort, table)?);
    }
    let result_sort_id = intern_kore_sort_mut(result_sort, table)?;

    let mut flags = parse_symbol_flags(attributes);
    if has_valid_unit {
        flags = flags.difference(SymbolFlags::CONSTRUCTOR);
    }
    if arg_sort_ids.len() == 3
        && table
            .sort(result_sort_id)
            .is_some_and(|s| s.name() == "SortArray")
        && table.sort_hook_name(result_sort_id).is_none()
    {
        flags = flags.difference(SymbolFlags::CONSTRUCTOR | SymbolFlags::INJECTIVE);
    }
    if has_explicit_functional_axiom {
        flags |= SymbolFlags::FUNCTIONAL;
    }
    if has_explicit_injective_axiom {
        flags |= SymbolFlags::INJECTIVE;
    }
    if has_explicit_overload_axiom {
        flags |= SymbolFlags::OVERLOADED;
    }
    let mut hook_id = None;
    let mut hook_name_opt: Option<&str> = None;
    let mut external_hook_opt: Option<&str> = None;
    if let Some(hook_name) = extract_hook_name(attributes)
        && (is_hooked_decl || !hook_name.is_empty())
    {
        hook_name_opt = Some(hook_name);
        if let Some(desc) = lookup_hook(hook_name) {
            hook_id = Some(desc.id);
            flags |= SymbolFlags::HOOKED | SymbolFlags::FUNCTION;
        } else {
            external_hook_opt = Some(hook_name);
            flags |= SymbolFlags::HOOKED;
            if !flags.contains(SymbolFlags::CONSTRUCTOR) {
                flags |= SymbolFlags::FUNCTION;
            }
        }
    }

    let sym = table.intern_polymorphic_symbol_with_external_hook(
        name,
        &sort_arg_ids,
        &arg_sort_ids,
        result_sort_id,
        flags,
        hook_id,
        external_hook_opt,
    );
    if let Some(keyword) = attributes.string_arg("symbol'Kywd'") {
        table.register_symbol_keyword(sym.clone(), keyword);
    }
    if let Some(hook_name) = hook_name_opt {
        let role = match hook_name {
            "LIST.unit" => Some(CollectionRole::ListUnit(result_sort_id)),
            "LIST.element" => Some(CollectionRole::ListElement(result_sort_id)),
            "LIST.concat" => Some(CollectionRole::ListConcat(result_sort_id)),
            "SET.unit" => Some(CollectionRole::SetUnit(result_sort_id)),
            "SET.element" => Some(CollectionRole::SetElement(result_sort_id)),
            "SET.concat" => Some(CollectionRole::SetConcat(result_sort_id)),
            "MAP.unit" => Some(CollectionRole::MapUnit(result_sort_id)),
            "MAP.element" => Some(CollectionRole::MapElement(result_sort_id)),
            "MAP.concat" => Some(CollectionRole::MapConcat(result_sort_id)),
            _ => None,
        };
        if let Some(collection_role) = role {
            table.register_collection_role(sym.id(), collection_role);
            table.update_collection_symbol_from_hook(collection_role, sym.name_arc());
        }
    }
    Ok(())
}

fn parse_symbol_flags(attributes: &Attributes) -> SymbolFlags {
    let mut flags = SymbolFlags::NONE;
    for attr in attributes {
        let Pattern::Application { symbol, .. } = attr else {
            continue;
        };
        match symbol.as_str() {
            "constructor" => flags |= SymbolFlags::CONSTRUCTOR,
            "function" => flags |= SymbolFlags::FUNCTION,
            "functional" => flags |= SymbolFlags::FUNCTIONAL,
            "total" => flags |= SymbolFlags::TOTAL,
            "injective" => flags |= SymbolFlags::INJECTIVE,
            "comm" => flags |= SymbolFlags::COMMUTATIVE,
            "assoc" => flags |= SymbolFlags::ASSOCIATIVE,
            "idem" => flags |= SymbolFlags::IDEMPOTENT,
            "overload" => flags |= SymbolFlags::OVERLOADED,
            "macro" | "macro-rec" | "alias" | "alias-rec" => flags |= SymbolFlags::MACRO,
            _ => {}
        }
    }
    flags
}

enum CompiledAxiom {
    Rule(CompiledRule, Option<String>),
    Structural,
    Unsupported(String),
}

fn find_structural_axiom_attr(attributes: &Attributes) -> Option<&'static str> {
    STRUCTURAL_AXIOM_ATTRS
        .iter()
        .copied()
        .find(|attr| attributes.find_by_symbol(attr).is_some())
}

fn structural_axiom_body_valid(attr: &str, mut pattern: &Pattern) -> bool {
    while let Pattern::Forall { body, .. } = pattern {
        pattern = body.as_ref();
    }
    match attr {
        "subsort" => match pattern {
            Pattern::Exists { body, .. } => matches!(
                body.as_ref(),
                Pattern::Equals { left, .. }
                    if matches!(left.as_ref(), Pattern::Application { symbol, .. } if symbol.as_str() == "inj")
            ),
            Pattern::Equals { left, .. } => {
                matches!(left.as_ref(), Pattern::Application { symbol, .. } if symbol.as_str() == "inj")
            }
            Pattern::Implies { right, .. } => matches!(
                right.as_ref(),
                Pattern::Equals { .. } | Pattern::Exists { .. } | Pattern::In { .. }
            ),
            _ => false,
        },
        "functional" | "total" => matches!(
            pattern,
            Pattern::Exists { .. }
                | Pattern::Implies { .. }
                | Pattern::Ceil { .. }
                | Pattern::Equals { .. }
        ),
        "constructor" | "no-confusion" | "no-junk" => !matches!(pattern, Pattern::Rewrites { .. }),
        "assoc" | "comm" | "idem" | "unit" | "element" | "concat" | "overload"
        | "symbol-overload" => matches!(
            pattern,
            Pattern::Equals { .. }
                | Pattern::Implies { .. }
                | Pattern::Exists { .. }
                | Pattern::Ceil { .. }
                | Pattern::Top { .. }
        ),
        _ => !matches!(pattern, Pattern::Rewrites { .. }),
    }
}

fn effective_rule_priority(
    attributes: &Attributes,
) -> Result<(RulePriority, bool, Option<String>), SymbolicError> {
    let is_otherwise = attributes.find_by_symbol("owise").is_some();
    let mut best: Option<u32> = if is_otherwise {
        Some(RulePriority::OWISE.raw())
    } else {
        None
    };
    let mut warning: Option<String> = None;
    for attr in attributes {
        let Pattern::Application { symbol, args, .. } = attr else {
            continue;
        };
        if symbol.as_str() == "priority" {
            let [Pattern::StringLiteral(raw)] = args.as_ref() else {
                return Err(SymbolicError::InvalidRequest(
                    "malformed `priority` attribute: expected a single string literal argument"
                        .to_owned(),
                ));
            };
            let trimmed = raw.trim();
            if let Some(val) = trimmed
                .parse::<i64>()
                .ok()
                .and_then(|v| u32::try_from(v).ok())
            {
                best = Some(best.map_or(val, |cur| cur.min(val)));
            } else {
                // KORE priority-attribute rule: a string literal priority that is not an unsigned
                // decimal numeral (e.g. `"-1"` or `""`) is an unstated priority. Record it in
                // `unsupported_axioms` rather than aborting load so standalone rules still execute.
                warning = Some(format!(
                    "non-numeral `priority` attribute `{raw}` (unstated priority)"
                ));
            }
        }
    }
    Ok((
        best.map_or(RulePriority::DEFAULT, RulePriority::new),
        is_otherwise,
        warning,
    ))
}

fn extract_axiom_label(attributes: &Attributes) -> Option<Arc<str>> {
    for attr in attributes {
        let Pattern::Application { symbol, args, .. } = attr else {
            continue;
        };
        if symbol.as_str() == "label"
            && let [Pattern::StringLiteral(raw)] = args.as_ref()
            && !raw.is_empty()
        {
            return Some(Arc::from(raw.as_str()));
        }
    }
    None
}

#[expect(
    clippy::too_many_lines,
    reason = "axiom compilation covering rewrites, conditional equations, and bare equalities"
)]
fn try_compile_axiom(
    pattern: &Pattern,
    attributes: &Attributes,
    rule_id: u32,
    high_prio_eq_heads: &FxHashSet<String>,
    table: &mut SymbolTable,
    vars: &mut VarAllocator,
) -> Result<CompiledAxiom, SymbolicError> {
    let (priority, is_otherwise, prio_warning) = effective_rule_priority(attributes)?;
    let label = extract_axiom_label(attributes);

    let mut pattern = pattern;
    while let Pattern::Forall { body, .. } = pattern {
        pattern = body.as_ref();
    }

    match pattern {
        Pattern::Rewrites { left, right, .. } => {
            let Some((norm_lhs, req_pats)) = normalize_rewrite_lhs(left) else {
                return Ok(CompiledAxiom::Unsupported(
                    "rewrite rule LHS has no extractable term".to_owned(),
                ));
            };
            let renamed_right = rename_captured_rhs_binders(left, right);
            let unwrapped_right = unwrap_exists(&renamed_right);
            let Some((rhs_pat, ens_pats)) = split_term_and_predicates(unwrapped_right) else {
                return Ok(CompiledAxiom::Unsupported(
                    "rewrite rule RHS has no extractable term".to_owned(),
                ));
            };
            let lhs = internalize_term_mut(&norm_lhs, table, vars)?;
            let rhs = internalize_term_mut(rhs_pat, table, vars)?;
            let all_reqs: Vec<&Pattern> = req_pats.iter().collect();
            let requires = internalize_predicate_conjunction_mut(&all_reqs, table, vars)?;
            let ensures = internalize_predicate_conjunction_mut(&ens_pats, table, vars)?;
            Ok(CompiledAxiom::Rule(
                CompiledRule::new(RuleId::new(rule_id), TheoryKind::Rewrite, lhs, rhs)
                    .with_otherwise(is_otherwise)
                    .with_priority(priority)
                    .with_requires(requires)
                    .with_ensures(ensures)
                    .with_label(label),
                prio_warning,
            ))
        }
        Pattern::Implies { left, right, .. } => {
            let Some((lhs_pat, rhs_pat, extra_ens)) = extract_equation_body(right) else {
                return Ok(CompiledAxiom::Unsupported(
                    "implication axiom RHS is not a supported equation shape".to_owned(),
                ));
            };
            let theory = classify_equation_theory(attributes, lhs_pat);
            if theory == TheoryKind::Ceil {
                return Ok(CompiledAxiom::Structural);
            }
            let Some((lhs_term_pat, lhs_preds)) = split_term_and_predicates(lhs_pat) else {
                return Ok(CompiledAxiom::Unsupported(
                    "equation LHS has no extractable term".to_owned(),
                ));
            };
            if pattern_contains_top(lhs_term_pat) {
                return Ok(CompiledAxiom::Unsupported(
                    "equation LHS contains `\\top` in term position".to_owned(),
                ));
            }
            let (rhs_term_opt, mut rhs_preds) =
                if let Some((t, preds)) = split_term_and_predicates(rhs_pat) {
                    (Some(t), preds)
                } else {
                    let Some(only_preds) = split_pure_predicates(rhs_pat) else {
                        return Ok(CompiledAxiom::Unsupported(
                            "equation RHS is neither a term nor a pure predicate".to_owned(),
                        ));
                    };
                    (None, only_preds)
                };
            rhs_preds.extend(extra_ens);

            let keep_exclusion = matches!(
                lhs_term_pat,
                Pattern::Application { symbol, .. } if high_prio_eq_heads.contains(symbol.as_str())
            );
            let (lhs, extra_req_pats) = compile_equation_lhs_and_antecedent(
                lhs_term_pat,
                left,
                rhs_term_opt.unwrap_or(rhs_pat),
                &rhs_preds,
                keep_exclusion,
                table,
                vars,
            )?;
            let mut req_list = Vec::with_capacity(extra_req_pats.len() + lhs_preds.len());
            for pred_pat in extra_req_pats {
                req_list.push(internalize_predicate_mut(pred_pat, table, vars)?);
            }
            for pred_pat in lhs_preds {
                req_list.push(internalize_predicate_mut(pred_pat, table, vars)?);
            }
            let requires = conjoin_predicates(req_list);
            let (rhs, ensures, is_self_eq) = if let Some(rhs_term_pat) = rhs_term_opt {
                let ensures = internalize_predicate_conjunction_mut(&rhs_preds, table, vars)?;
                let rhs = internalize_term_mut(rhs_term_pat, table, vars)?;
                let is_self_eq =
                    (lhs == rhs || lhs_term_pat == rhs_term_pat) && ensures.is_true();
                (rhs, ensures, is_self_eq)
            } else {
                let Ok(ensures) = internalize_predicate_conjunction_mut(&rhs_preds, table, vars)
                else {
                    return Ok(CompiledAxiom::Unsupported(
                        "equation predicate-only RHS could not be internalized".to_owned(),
                    ));
                };
                if predicate_is_provably_false(&ensures, table) {
                    (Term::bottom(lhs.sort()), Predicate::truth(), false)
                } else {
                    return Ok(CompiledAxiom::Unsupported(
                        "equation predicate-only RHS is not provably false".to_owned(),
                    ));
                }
            };

            Ok(CompiledAxiom::Rule(
                CompiledRule::new(RuleId::new(rule_id), theory, lhs, rhs)
                    .with_otherwise(is_otherwise)
                    .with_priority(priority)
                    .with_requires(requires)
                    .with_ensures(ensures)
                    .with_self_equation(is_self_eq)
                    .with_label(label),
                prio_warning,
            ))
        }
        Pattern::Equals { left, right, .. } => {
            let mut left_vars: FxHashSet<&str> = FxHashSet::default();
            let mut right_vars: FxHashSet<&str> = FxHashSet::default();
            collect_elem_var_names(left, &mut left_vars);
            collect_elem_var_names(right, &mut right_vars);
            let right_sub_left = right_vars.is_subset(&left_vars);
            let left_sub_right = left_vars.is_subset(&right_vars);
            if !right_sub_left && !left_sub_right {
                return Ok(CompiledAxiom::Unsupported(
                    "unoriented equality axiom has incomparable free variables on left and right"
                        .to_owned(),
                ));
            }
            let left_is_ctor_only = matches!(
                left.as_ref(),
                Pattern::Application { symbol, .. }
                    if table
                        .symbol_by_name(symbol.as_str())
                        .is_some_and(|s| s.is_constructor() && !s.is_function())
            );
            let right_is_fn = matches!(
                right.as_ref(),
                Pattern::Application { symbol, .. }
                    if table
                        .symbol_by_name(symbol.as_str())
                        .is_some_and(Symbol::is_function)
            );
            let (orient_left, orient_right) = match (left.as_ref(), right.as_ref()) {
                (Pattern::ElementVariable { .. }, Pattern::Application { .. }) => {
                    (right.as_ref(), left.as_ref())
                }
                (Pattern::ElementVariable { .. }, _) => {
                    return Ok(CompiledAxiom::Unsupported(
                        "equality axiom with bare variable LHS and non-application RHS".to_owned(),
                    ));
                }
                (_, Pattern::ElementVariable { .. }) if !right_sub_left => {
                    return Ok(CompiledAxiom::Unsupported(
                        "equality axiom RHS variable is not bound by LHS".to_owned(),
                    ));
                }
                _ if !right_sub_left && left_sub_right => (right.as_ref(), left.as_ref()),
                _ if left_is_ctor_only && right_is_fn && left_sub_right => {
                    (right.as_ref(), left.as_ref())
                }
                _ => (left.as_ref(), right.as_ref()),
            };
            let theory = classify_equation_theory(attributes, orient_left);
            if theory == TheoryKind::Ceil {
                return Ok(CompiledAxiom::Structural);
            }
            let Some((lhs_term_pat, lhs_preds)) = split_term_and_predicates(orient_left) else {
                return Ok(CompiledAxiom::Unsupported(
                    "oriented equality LHS has no extractable term".to_owned(),
                ));
            };
            if pattern_contains_top(lhs_term_pat) {
                return Ok(CompiledAxiom::Unsupported(
                    "oriented equality LHS contains `\\top` in term position".to_owned(),
                ));
            }
            let Some((rhs_term_pat, rhs_preds)) = split_term_and_predicates(orient_right) else {
                return Ok(CompiledAxiom::Unsupported(
                    "oriented equality RHS has no extractable term".to_owned(),
                ));
            };
            let lhs = internalize_term_mut(lhs_term_pat, table, vars)?;
            let rhs = internalize_term_mut(rhs_term_pat, table, vars)?;
            let requires = internalize_predicate_conjunction_mut(&lhs_preds, table, vars)?;
            let ensures = internalize_predicate_conjunction_mut(&rhs_preds, table, vars)?;
            let is_self_eq = (lhs == rhs || lhs_term_pat == rhs_term_pat) && ensures.is_true();

            Ok(CompiledAxiom::Rule(
                CompiledRule::new(RuleId::new(rule_id), theory, lhs, rhs)
                    .with_otherwise(is_otherwise)
                    .with_priority(priority)
                    .with_requires(requires)
                    .with_ensures(ensures)
                    .with_self_equation(is_self_eq)
                    .with_label(label),
                prio_warning,
            ))
        }
        Pattern::Top { .. } => Ok(CompiledAxiom::Structural),
        _ => Ok(CompiledAxiom::Unsupported(
            "top-level axiom pattern is not a rewrite, conditional equation, or equality"
                .to_owned(),
        )),
    }
}

fn compile_equation_lhs_and_antecedent<'a>(
    lhs_term_pat: &'a Pattern,
    antecedent: &'a Pattern,
    rhs_term_pat: &'a Pattern,
    rhs_preds: &[&'a Pattern],
    keep_exclusion_guard: bool,
    table: &mut SymbolTable,
    vars: &mut VarAllocator,
) -> Result<(Term, Vec<&'a Pattern>), SymbolicError> {
    let mut flat_conjuncts: Vec<&'a Pattern> = Vec::new();
    flatten_and_conjuncts(antecedent, &mut flat_conjuncts);

    let Pattern::Application {
        symbol,
        sort_args,
        args,
    } = lhs_term_pat
    else {
        let lhs = internalize_term_mut(lhs_term_pat, table, vars)?;
        return Ok((lhs, flat_conjuncts));
    };

    if symbol.as_str() == "inj" && sort_args.len() == 2 && args.len() == 1 {
        let lhs = internalize_term_mut(lhs_term_pat, table, vars)?;
        return Ok((lhs, flat_conjuncts));
    }

    let mut lhs_arg_var_names: FxHashSet<&'a str> = FxHashSet::default();
    for arg in args.as_ref() {
        if let Pattern::ElementVariable { name, .. } = arg {
            lhs_arg_var_names.insert(name.as_str());
        }
    }

    if lhs_arg_var_names.is_empty() {
        let lhs = internalize_term_mut(lhs_term_pat, table, vars)?;
        return Ok((lhs, flat_conjuncts));
    }

    let mut arg_in_bindings: FxHashMap<&'a str, &'a Pattern> = FxHashMap::default();
    let mut remaining_reqs: Vec<&'a Pattern> = Vec::new();
    for conjunct in flat_conjuncts {
        if let Pattern::In { left, right, .. } = conjunct
            && let Pattern::ElementVariable { name, .. } = left.as_ref()
            && lhs_arg_var_names.contains(name.as_str())
            && !arg_in_bindings.contains_key(name.as_str())
        {
            arg_in_bindings.insert(name.as_str(), right.as_ref());
            continue;
        }
        if !keep_exclusion_guard
            && let Pattern::Not { arg, .. } = conjunct
            && is_priority_exclusion_guard(arg.as_ref(), &lhs_arg_var_names)
        {
            continue;
        }
        remaining_reqs.push(conjunct);
    }

    if arg_in_bindings.is_empty() {
        let lhs = internalize_term_mut(lhs_term_pat, table, vars)?;
        return Ok((lhs, remaining_reqs));
    }

    let mut referenced_elsewhere: FxHashSet<&'a str> = FxHashSet::default();
    collect_elem_var_names(rhs_term_pat, &mut referenced_elsewhere);
    for p in rhs_preds {
        collect_elem_var_names(p, &mut referenced_elsewhere);
    }
    for p in &remaining_reqs {
        collect_elem_var_names(p, &mut referenced_elsewhere);
    }

    let sym = if sort_args.is_empty() {
        table
            .symbol_by_name(symbol.as_str())
            .ok_or_else(|| SymbolicError::InvalidRequest(format!("unknown KORE symbol `{symbol}`")))?
            .clone()
    } else {
        let mut resolved = Vec::with_capacity(sort_args.len());
        for s in sort_args.as_ref() {
            resolved.push(intern_kore_sort_mut(s, table)?);
        }
        table
            .instantiate_symbol(symbol.as_str(), &resolved)
            .ok_or_else(|| SymbolicError::InvalidRequest(format!("unknown KORE symbol `{symbol}`")))?
    };

    let mut built_args = Vec::with_capacity(args.len());
    for arg in args.as_ref() {
        if let Pattern::ElementVariable { name, sort } = arg
            && let Some(&bound_pat) = arg_in_bindings.get(name.as_str())
        {
            let inner = internalize_term_mut(bound_pat, table, vars)?;
            if referenced_elsewhere.contains(name.as_str()) {
                let sort_id = intern_kore_sort_mut(sort, table)?;
                let var_id = vars.intern(name.as_str(), sort_id, false)?;
                built_args.push(Term::as_pattern(var_id, sort_id, inner));
            } else {
                built_args.push(inner);
            }
        } else {
            built_args.push(internalize_term_mut(arg, table, vars)?);
        }
    }

    Ok((Term::application(sym, built_args), remaining_reqs))
}

fn flatten_and_conjuncts<'a>(root: &'a Pattern, out: &mut Vec<&'a Pattern>) {
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        match node {
            Pattern::Top { .. } => {}
            Pattern::And { args, .. } => {
                for item in args.iter().rev() {
                    stack.push(item);
                }
            }
            other => out.push(other),
        }
    }
}

fn is_priority_exclusion_guard(pat: &Pattern, lhs_arg_vars: &FxHashSet<&str>) -> bool {
    let mut disjuncts = Vec::new();
    let mut stack = vec![pat];
    while let Some(node) = stack.pop() {
        match node {
            Pattern::Or { args, .. } => {
                for item in args.iter().rev() {
                    stack.push(item);
                }
            }
            Pattern::Bottom { .. } => {}
            other => disjuncts.push(other),
        }
    }
    if disjuncts.is_empty() {
        return false;
    }
    disjuncts.iter().all(|branch| {
        let body = unwrap_exists(branch);
        let mut conjuncts = Vec::new();
        flatten_and_conjuncts(body, &mut conjuncts);
        conjuncts.iter().any(|c| {
            matches!(
                c,
                Pattern::In { left, .. }
                    if matches!(
                        left.as_ref(),
                        Pattern::ElementVariable { name, .. } if lhs_arg_vars.contains(name.as_str())
                    )
            )
        })
    })
}

fn collect_elem_var_names<'a>(root: &'a Pattern, out: &mut FxHashSet<&'a str>) {
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        match node {
            Pattern::ElementVariable { name, .. } => {
                out.insert(name.as_str());
            }
            Pattern::Application { args, .. }
            | Pattern::And { args, .. }
            | Pattern::Or { args, .. }
            | Pattern::LeftAssoc { args, .. }
            | Pattern::RightAssoc { args, .. } => {
                stack.extend(args.iter());
            }
            Pattern::Not { arg, .. }
            | Pattern::Ceil { arg, .. }
            | Pattern::Floor { arg, .. }
            | Pattern::Next { arg, .. } => stack.push(arg),
            Pattern::Implies { left, right, .. }
            | Pattern::Iff { left, right, .. }
            | Pattern::Equals { left, right, .. }
            | Pattern::In { left, right, .. }
            | Pattern::Rewrites { left, right, .. } => {
                stack.push(left);
                stack.push(right);
            }
            Pattern::Exists { body, .. }
            | Pattern::Forall { body, .. }
            | Pattern::Mu { body, .. }
            | Pattern::Nu { body, .. } => stack.push(body),
            Pattern::SetVariable { .. }
            | Pattern::Top { .. }
            | Pattern::Bottom { .. }
            | Pattern::DomainValue { .. }
            | Pattern::StringLiteral(_) => {}
        }
    }
}

fn classify_equation_theory(attributes: &Attributes, lhs_pat: &Pattern) -> TheoryKind {
    if attributes.find_by_symbol("anywhere").is_some() {
        TheoryKind::Anywhere
    } else if attributes.find_by_symbol("simplification").is_some() {
        TheoryKind::Simplification
    } else if matches!(lhs_pat, Pattern::Ceil { .. }) {
        TheoryKind::Ceil
    } else if attributes.find_by_symbol("smt-lemma").is_some()
        && !matches!(lhs_pat, Pattern::Application { .. })
    {
        TheoryKind::Predicate
    } else {
        TheoryKind::Function
    }
}

fn unwrap_exists(mut pattern: &Pattern) -> &Pattern {
    while let Pattern::Exists { body, .. } = pattern {
        pattern = body;
    }
    pattern
}

/// Splits a rewrite LHS into its term and its `requires` conjuncts.
///
/// Several term conjuncts (the KORE shape `\and(X:S, t)` of a K `#as` alias) are intersected by
/// [`normalize_lhs_pattern`] instead of being rejected.
fn normalize_rewrite_lhs(left: &Pattern) -> Option<(Pattern, Vec<Pattern>)> {
    let mut preds: Vec<Pattern> = Vec::new();
    let mut top_counter = 0usize;
    if let Some((term, req_pats)) = split_term_and_predicates(left) {
        preds.extend(req_pats.into_iter().cloned());
        let norm = normalize_lhs_pattern(term, &mut preds, &mut top_counter);
        return Some((norm, preds));
    }
    let mut conjuncts: Vec<&Pattern> = Vec::new();
    flatten_and_conjuncts(left, &mut conjuncts);
    let term_conjuncts = conjuncts
        .iter()
        .filter(|item| !matches!(item, Pattern::Top { .. }) && !is_predicate_pattern(item))
        .count();
    if term_conjuncts < 2 {
        return None;
    }
    let norm = normalize_lhs_pattern(left, &mut preds, &mut top_counter);
    Some((norm, preds))
}

/// Alpha-renames every leading `\exists` binder of a rewrite RHS whose name is also a variable
/// of the LHS or `requires`.
///
/// The binders are stripped before internalization, and variables are identified by
/// `(name, sort)`, so an unrenamed binder would be captured by the same-named LHS variable.
fn rename_captured_rhs_binders<'a>(left: &Pattern, right: &'a Pattern) -> Cow<'a, Pattern> {
    let mut reserved: FxHashSet<&str> = FxHashSet::default();
    collect_elem_var_names(left, &mut reserved);
    let mut node = right;
    let mut captured = false;
    while let Pattern::Exists { variable, body, .. } = node {
        captured |= variable.kind == VariableKind::Element
            && reserved.contains(variable.name.as_str());
        node = body;
    }
    if !captured {
        return Cow::Borrowed(right);
    }
    let mut right_names: FxHashSet<&str> = FxHashSet::default();
    collect_elem_var_names(right, &mut right_names);
    let mut taken: FxHashSet<String> = reserved
        .iter()
        .chain(right_names.iter())
        .map(|name| (*name).to_owned())
        .collect();
    Cow::Owned(rename_exists_chain(right, &reserved, &mut taken))
}

fn rename_exists_chain(
    pattern: &Pattern,
    reserved: &FxHashSet<&str>,
    taken: &mut FxHashSet<String>,
) -> Pattern {
    let Pattern::Exists {
        sort,
        variable,
        body,
    } = pattern
    else {
        return pattern.clone();
    };
    let inner = rename_exists_chain(body, reserved, taken);
    if variable.kind != VariableKind::Element || !reserved.contains(variable.name.as_str()) {
        return Pattern::Exists {
            sort: sort.clone(),
            variable: variable.clone(),
            body: Box::new(inner),
        };
    }
    let base = variable.name.as_str();
    let fresh_name = (0_u32..=u32::MAX)
        .map(|n| format!("{base}'KayoRhs{n}"))
        .find(|candidate| !taken.contains(candidate))
        .unwrap_or_else(|| format!("{base}'KayoRhs"));
    taken.insert(fresh_name.clone());
    let fresh = Identifier::new(fresh_name.as_str());
    let mut var_map: FxHashMap<(&str, bool), Pattern> = FxHashMap::default();
    var_map.insert(
        (base, false),
        Pattern::ElementVariable {
            name: fresh.clone(),
            sort: variable.sort.clone(),
        },
    );
    let renamed_body =
        subst_kore_pattern(&inner, &FxHashMap::default(), &var_map, &FxHashSet::default());
    Pattern::Exists {
        sort: sort.clone(),
        variable: Box::new(Variable {
            kind: variable.kind,
            name: fresh,
            sort: variable.sort.clone(),
        }),
        body: Box::new(renamed_body),
    }
}

fn extract_equation_body(pattern: &Pattern) -> Option<(&Pattern, &Pattern, Vec<&Pattern>)> {
    match pattern {
        Pattern::Equals { left, right, .. } => Some((left, right, Vec::new())),
        Pattern::And { args, .. } => {
            let mut eq: Option<(&Pattern, &Pattern)> = None;
            let mut extra = Vec::new();
            for item in args.as_ref() {
                if eq.is_none()
                    && let Pattern::Equals { left, right, .. } = item
                {
                    eq = Some((left, right));
                } else if !matches!(item, Pattern::Top { .. }) {
                    extra.push(item);
                }
            }
            eq.map(|(left, right)| (left, right, extra))
        }
        _ => None,
    }
}

fn is_predicate_pattern(pat: &Pattern) -> bool {
    matches!(
        pat,
        Pattern::Top { .. }
            | Pattern::Not { .. }
            | Pattern::Or { .. }
            | Pattern::Implies { .. }
            | Pattern::Iff { .. }
            | Pattern::Exists { .. }
            | Pattern::Forall { .. }
            | Pattern::Ceil { .. }
            | Pattern::Floor { .. }
            | Pattern::Equals { .. }
            | Pattern::In { .. }
    )
}

fn split_term_and_predicates(pattern: &Pattern) -> Option<(&Pattern, Vec<&Pattern>)> {
    if !matches!(pattern, Pattern::And { .. }) {
        return (!is_predicate_pattern(pattern)).then_some((pattern, Vec::new()));
    }

    let mut term_candidate: Option<&Pattern> = None;
    let mut predicates = Vec::new();
    let mut stack = vec![pattern];

    while let Some(node) = stack.pop() {
        match node {
            Pattern::And { args, .. } => {
                for item in args.iter().rev() {
                    stack.push(item);
                }
            }
            Pattern::Top { .. } => {}
            other if is_predicate_pattern(other) => predicates.push(other),
            other => {
                if term_candidate.is_some() {
                    return None;
                }
                term_candidate = Some(other);
            }
        }
    }

    term_candidate.map(|term| (term, predicates))
}

fn split_pure_predicates(pattern: &Pattern) -> Option<Vec<&Pattern>> {
    let mut predicates = Vec::new();
    let mut stack = vec![pattern];
    while let Some(node) = stack.pop() {
        match node {
            Pattern::And { args, .. } => {
                for item in args.iter().rev() {
                    stack.push(item);
                }
            }
            Pattern::Top { .. } => {}
            other if is_predicate_pattern(other) => predicates.push(other),
            _ => return None,
        }
    }
    (!predicates.is_empty()).then_some(predicates)
}

fn predicate_is_provably_false(pred: &Predicate, table: &SymbolTable) -> bool {
    if pred.is_false() {
        return true;
    }
    match pred.kind() {
        crate::native::predicate::PredicateKind::Not(inner) => inner.is_true(),
        crate::native::predicate::PredicateKind::And(items) => {
            items.iter().any(|p| predicate_is_provably_false(p, table))
        }
        crate::native::predicate::PredicateKind::Ceil(t) => {
            crate::native::simplify::is_directly_bottom(t, table, 0)
        }
        _ => false,
    }
}

fn internalize_kore_state(
    pat: &Pattern,
    table: &SymbolTable,
) -> Result<(PatternState, FxHashMap<u32, String>), SymbolicError> {
    let mut vars = VarAllocator::starting_at(table.next_variable_id().ok_or_else(|| {
        SymbolicError::InvalidRequest("variable id space exhausted".to_owned())
    })?);
    if let Some((term_pat, pred_pats)) = split_term_and_predicates(pat) {
        let term = internalize_term_with_vars(term_pat, table, &mut vars)?;
        let predicate = internalize_predicate_conjunction(&pred_pats, table, &mut vars)?;
        return Ok((
            PatternState::from_term(term).with_predicate(predicate),
            vars.into_name_map(),
        ));
    }
    let term = internalize_term_with_vars(pat, table, &mut vars)?;
    Ok((PatternState::from_term(term), vars.into_name_map()))
}

fn intern_kore_sort_mut(
    sort: &KoreSort,
    table: &mut SymbolTable,
) -> Result<SortId, SymbolicError> {
    struct Frame<'a> {
        name: &'a str,
        args: &'a [KoreSort],
        built: Vec<SortId>,
    }

    match sort {
        KoreSort::Variable(name) => return Ok(table.intern_sort_variable(name.as_str()).id()),
        KoreSort::Actual { name, args } if args.is_empty() => {
            return Ok(table.intern_sort(name.as_str()).id());
        }
        KoreSort::Actual { .. } => {}
    }

    let KoreSort::Actual { name, args } = sort else {
        return Err(SymbolicError::Engine("invalid KORE sort".to_owned()));
    };
    let mut stack = vec![Frame {
        name: name.as_str(),
        args,
        built: Vec::with_capacity(args.len()),
    }];

    while let Some(last_idx) = stack.len().checked_sub(1) {
        let next_arg = {
            let frame = &stack[last_idx];
            frame.args.get(frame.built.len())
        };
        if let Some(arg) = next_arg {
            match arg {
                KoreSort::Variable(var_name) => {
                    let id = table.intern_sort_variable(var_name.as_str()).id();
                    stack[last_idx].built.push(id);
                }
                KoreSort::Actual {
                    name: child_name,
                    args: child_args,
                } if child_args.is_empty() => {
                    let id = table.intern_sort(child_name.as_str()).id();
                    stack[last_idx].built.push(id);
                }
                KoreSort::Actual {
                    name: child_name,
                    args: child_args,
                } => {
                    stack.push(Frame {
                        name: child_name.as_str(),
                        args: child_args,
                        built: Vec::with_capacity(child_args.len()),
                    });
                }
            }
            continue;
        }
        if let Some(done) = stack.pop() {
            let sort_ref = table
                .intern_parameterized_sort(done.name, &done.built)
                .ok_or_else(|| {
                    SymbolicError::Engine(format!(
                        "failed to intern parameterized sort `{}`",
                        done.name
                    ))
                })?;
            let id = sort_ref.id();
            if let Some(parent) = stack.last_mut() {
                parent.built.push(id);
            } else {
                return Ok(id);
            }
        }
    }

    Err(SymbolicError::Engine(
        "unexpected empty stack while interning KORE sort".to_owned(),
    ))
}

fn resolve_kore_sort(sort: &KoreSort, table: &SymbolTable) -> Result<SortId, SymbolicError> {
    table
        .lookup_kore_sort(sort)
        .ok_or_else(|| SymbolicError::InvalidRequest(format!("unknown KORE sort `{sort:?}`")))
}

enum TermBuildFrame<'a> {
    Application {
        symbol: Symbol,
        args: &'a [Pattern],
        next_idx: usize,
        built: Vec<Term>,
    },
    Injection {
        from: SortId,
        to: SortId,
    },
    As {
        var_id: u32,
        sort: SortId,
    },
    Assoc {
        symbol: Symbol,
        args: &'a [Pattern],
        next_idx: usize,
        built: Vec<Term>,
        right_assoc: bool,
    },
}

enum TermDescend<'a> {
    Leaf(Term),
    Push(TermBuildFrame<'a>, &'a Pattern),
    PushMany(Vec<TermBuildFrame<'a>>, &'a Pattern),
}

fn internalize_term_with_vars(
    root: &Pattern,
    table: &SymbolTable,
    vars: &mut VarAllocator,
) -> Result<Term, SymbolicError> {
    internalize_term_core(root, table, None, vars)
}

fn internalize_term_mut(
    root: &Pattern,
    table: &mut SymbolTable,
    vars: &mut VarAllocator,
) -> Result<Term, SymbolicError> {
    intern_pattern_sorts_mut(root, table)?;
    internalize_term_core(root, table, None, vars)
}

#[expect(
    clippy::too_many_lines,
    reason = "iterative AST traversal interning all concrete and parameterized KORE sorts"
)]
fn intern_pattern_sorts_mut(root: &Pattern, table: &mut SymbolTable) -> Result<(), SymbolicError> {
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        match node {
            Pattern::ElementVariable { sort, .. }
            | Pattern::SetVariable { sort, .. }
            | Pattern::Top { sort }
            | Pattern::Bottom { sort }
            | Pattern::DomainValue { sort, .. } => {
                let _ = intern_kore_sort_mut(sort, table)?;
            }
            Pattern::Application {
                symbol,
                sort_args,
                args,
            } => {
                if !sort_args.is_empty() {
                    let mut resolved = Vec::with_capacity(sort_args.len());
                    for s in sort_args.as_ref() {
                        resolved.push(intern_kore_sort_mut(s, table)?);
                    }
                    if symbol.as_str() != "inj" {
                        let _ = table.instantiate_symbol(symbol.as_str(), &resolved);
                    }
                }
                stack.extend(args.iter());
            }
            Pattern::And { sort, args } | Pattern::Or { sort, args } => {
                let _ = intern_kore_sort_mut(sort, table)?;
                stack.extend(args.iter());
            }
            Pattern::LeftAssoc {
                sort_args, args, ..
            }
            | Pattern::RightAssoc {
                sort_args, args, ..
            } => {
                for s in sort_args.as_ref() {
                    let _ = intern_kore_sort_mut(s, table)?;
                }
                stack.extend(args.iter());
            }
            Pattern::Not { sort, arg } | Pattern::Next { sort, arg } => {
                let _ = intern_kore_sort_mut(sort, table)?;
                stack.push(arg);
            }
            Pattern::Implies { sort, left, right }
            | Pattern::Iff { sort, left, right }
            | Pattern::Rewrites { sort, left, right } => {
                let _ = intern_kore_sort_mut(sort, table)?;
                stack.push(left);
                stack.push(right);
            }
            Pattern::Ceil {
                operand_sort,
                result_sort,
                arg,
            }
            | Pattern::Floor {
                operand_sort,
                result_sort,
                arg,
            } => {
                let _ = intern_kore_sort_mut(operand_sort, table)?;
                let _ = intern_kore_sort_mut(result_sort, table)?;
                stack.push(arg);
            }
            Pattern::Equals {
                operand_sort,
                result_sort,
                left,
                right,
            }
            | Pattern::In {
                operand_sort,
                result_sort,
                left,
                right,
            } => {
                let _ = intern_kore_sort_mut(operand_sort, table)?;
                let _ = intern_kore_sort_mut(result_sort, table)?;
                stack.push(left);
                stack.push(right);
            }
            Pattern::Exists {
                sort,
                variable,
                body,
            }
            | Pattern::Forall {
                sort,
                variable,
                body,
            } => {
                let _ = intern_kore_sort_mut(sort, table)?;
                let _ = intern_kore_sort_mut(&variable.sort, table)?;
                stack.push(body);
            }
            Pattern::Mu { variable, body } | Pattern::Nu { variable, body } => {
                let _ = intern_kore_sort_mut(&variable.sort, table)?;
                stack.push(body);
            }
            Pattern::StringLiteral(_) => {}
        }
    }
    Ok(())
}

fn internalize_term_core(
    root: &Pattern,
    table: &SymbolTable,
    _unused: Option<()>,
    vars: &mut VarAllocator,
) -> Result<Term, SymbolicError> {
    let mut stack: Vec<TermBuildFrame<'_>> = Vec::new();
    let mut current = root;

    loop {
        let mut finished = loop {
            match descend_term_pattern(current, table, vars)? {
                TermDescend::Leaf(term) => break term,
                TermDescend::Push(frame, next_pat) => {
                    stack.push(frame);
                    current = next_pat;
                }
                TermDescend::PushMany(frames, next_pat) => {
                    stack.extend(frames);
                    current = next_pat;
                }
            }
        };

        loop {
            let Some(frame) = stack.last_mut() else {
                return Ok(finished);
            };
            match frame {
                TermBuildFrame::Application {
                    symbol,
                    args,
                    next_idx,
                    built,
                } => {
                    built.push(finished);
                    if *next_idx < args.len() {
                        let next_pat = &args[*next_idx];
                        *next_idx += 1;
                        current = next_pat;
                        break;
                    }
                    let rebuilt = Term::application(symbol.clone(), std::mem::take(built));
                    stack.pop();
                    finished = rebuilt;
                }
                TermBuildFrame::Injection { from, to } => {
                    let rebuilt = Term::injection(*from, *to, finished);
                    stack.pop();
                    finished = rebuilt;
                }
                TermBuildFrame::As { var_id, sort } => {
                    let rebuilt = Term::as_pattern(*var_id, *sort, finished);
                    stack.pop();
                    finished = rebuilt;
                }
                TermBuildFrame::Assoc {
                    symbol,
                    args,
                    next_idx,
                    built,
                    right_assoc,
                } => {
                    built.push(finished);
                    if *next_idx < args.len() {
                        let next_pat = &args[*next_idx];
                        *next_idx += 1;
                        current = next_pat;
                        break;
                    }
                    let items = std::mem::take(built);
                    let sym = symbol.clone();
                    let is_right = *right_assoc;
                    stack.pop();
                    finished = fold_assoc_application(&sym, items, is_right)?;
                }
            }
        }
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "iterative term-pattern lowering across all KORE AST variants"
)]
fn descend_term_pattern<'a>(
    pat: &'a Pattern,
    table: &SymbolTable,
    vars: &mut VarAllocator,
) -> Result<TermDescend<'a>, SymbolicError> {
    match pat {
        Pattern::ElementVariable { name, sort } => {
            let sort_id = resolve_kore_sort(sort, table)?;
            let var_id = vars.intern(name.as_str(), sort_id, false)?;
            Ok(TermDescend::Leaf(Term::element_variable(var_id, sort_id)))
        }
        Pattern::SetVariable { name, sort } => {
            let sort_id = resolve_kore_sort(sort, table)?;
            let var_id = vars.intern(name.as_str(), sort_id, true)?;
            Ok(TermDescend::Leaf(Term::set_variable(var_id, sort_id)))
        }
        Pattern::DomainValue { sort, value } => {
            let sort_id = resolve_kore_sort(sort, table)?;
            Ok(TermDescend::Leaf(internalize_domain_value(
                sort_id, value, table,
            )))
        }
        Pattern::Bottom { sort } => {
            let sort_id = resolve_kore_sort(sort, table)?;
            Ok(TermDescend::Leaf(Term::bottom(sort_id)))
        }
        Pattern::Application {
            symbol,
            sort_args,
            args,
        } => {
            if symbol.as_str() == "inj" && sort_args.len() == 2 && args.len() == 1 {
                let from = resolve_kore_sort(&sort_args[0], table)?;
                let to = resolve_kore_sort(&sort_args[1], table)?;
                return Ok(TermDescend::Push(
                    TermBuildFrame::Injection { from, to },
                    &args[0],
                ));
            }
            let sym = if sort_args.is_empty() {
                table.symbol_by_name(symbol.as_str())
            } else {
                let mut resolved = Vec::with_capacity(sort_args.len());
                for s in sort_args.as_ref() {
                    resolved.push(resolve_kore_sort(s, table)?);
                }
                table
                    .lookup_instantiated_symbol(symbol.as_str(), &resolved)
                    .or_else(|| table.symbol_by_name(symbol.as_str()))
            }
            .ok_or_else(|| {
                SymbolicError::InvalidRequest(format!("unknown KORE symbol `{symbol}`"))
            })?;
            if args.is_empty() {
                if let Some(role) = table.collection_role(sym.id()) {
                    return match role {
                        CollectionRole::ListUnit(s) => {
                            Ok(TermDescend::Leaf(Term::builtin_list(s, [])))
                        }
                        CollectionRole::SetUnit(s) => {
                            Ok(TermDescend::Leaf(Term::builtin_set(s, [])))
                        }
                        CollectionRole::MapUnit(s) => {
                            Ok(TermDescend::Leaf(Term::builtin_map(s, [])))
                        }
                        _ => Ok(TermDescend::Leaf(Term::application(sym.clone(), []))),
                    };
                }
                return Ok(TermDescend::Leaf(Term::application(sym.clone(), [])));
            }
            Ok(TermDescend::Push(
                TermBuildFrame::Application {
                    symbol: sym.clone(),
                    args,
                    next_idx: 1,
                    built: Vec::with_capacity(args.len()),
                },
                &args[0],
            ))
        }
        Pattern::LeftAssoc { symbol, args, .. } => {
            descend_assoc_pattern(symbol.as_str(), args, false, table)
        }
        Pattern::RightAssoc { symbol, args, .. } => {
            descend_assoc_pattern(symbol.as_str(), args, true, table)
        }
        Pattern::And { .. } => {
            let mut items = Vec::new();
            flatten_and_conjuncts(pat, &mut items);
            let mut alias_vars: Vec<(&str, &KoreSort)> = Vec::new();
            let mut non_vars: Vec<&Pattern> = Vec::new();
            for item in items {
                if is_predicate_pattern(item) {
                    return Err(SymbolicError::InvalidRequest(
                        "conjunction pattern with predicate cannot be internalized as a standalone term"
                            .to_owned(),
                    ));
                }
                if let Pattern::ElementVariable { name, sort } = item {
                    alias_vars.push((name.as_str(), sort));
                } else {
                    non_vars.push(item);
                }
            }
            if non_vars.len() == 1 && alias_vars.is_empty() {
                return descend_term_pattern(non_vars[0], table, vars);
            }
            if non_vars.len() == 1 && !alias_vars.is_empty() {
                let mut frames = Vec::with_capacity(alias_vars.len());
                for (name, sort) in alias_vars {
                    let sort_id = resolve_kore_sort(sort, table)?;
                    let var_id = vars.intern(name, sort_id, false)?;
                    frames.push(TermBuildFrame::As {
                        var_id,
                        sort: sort_id,
                    });
                }
                return Ok(TermDescend::PushMany(frames, non_vars[0]));
            }
            if non_vars.is_empty() && alias_vars.len() >= 2 {
                let (base_name, base_sort) = alias_vars[0];
                let base_sort_id = resolve_kore_sort(base_sort, table)?;
                let base_var_id = vars.intern(base_name, base_sort_id, false)?;
                let mut term = Term::element_variable(base_var_id, base_sort_id);
                for (name, sort) in &alias_vars[1..] {
                    let sort_id = resolve_kore_sort(sort, table)?;
                    let var_id = vars.intern(name, sort_id, false)?;
                    term = Term::as_pattern(var_id, sort_id, term);
                }
                return Ok(TermDescend::Leaf(term));
            }
            Err(SymbolicError::InvalidRequest(
                "conjunction pattern cannot be internalized as a standalone term".to_owned(),
            ))
        }
        Pattern::Not { sort: s1, arg } => {
            if let Pattern::Not {
                sort: s2,
                arg: inner,
            } = arg.as_ref()
                && s1 == s2
            {
                return descend_term_pattern(inner, table, vars);
            }
            Err(SymbolicError::InvalidRequest(format!(
                "unsupported KORE pattern in term position: {pat:?}"
            )))
        }
        other => Err(SymbolicError::InvalidRequest(format!(
            "unsupported KORE pattern in term position: {other:?}"
        ))),
    }
}

fn descend_assoc_pattern<'a>(
    symbol_name: &str,
    args: &'a [Pattern],
    right_assoc: bool,
    table: &SymbolTable,
) -> Result<TermDescend<'a>, SymbolicError> {
    if args.is_empty() {
        return Err(SymbolicError::InvalidRequest(format!(
            "associative application of `{symbol_name}` requires at least one argument"
        )));
    }
    let sym = table.symbol_by_name(symbol_name).ok_or_else(|| {
        SymbolicError::InvalidRequest(format!("unknown KORE symbol `{symbol_name}`"))
    })?;
    Ok(TermDescend::Push(
        TermBuildFrame::Assoc {
            symbol: sym.clone(),
            args,
            next_idx: 1,
            built: Vec::with_capacity(args.len()),
            right_assoc,
        },
        &args[0],
    ))
}

fn fold_assoc_application(
    symbol: &Symbol,
    items: Vec<Term>,
    right_assoc: bool,
) -> Result<Term, SymbolicError> {
    let expected = symbol.arg_sorts();
    if expected.len() != 2 && items.len() > 1 {
        return Err(SymbolicError::InvalidRequest(format!(
            "associative application of `{}` requires binary symbol",
            symbol.name()
        )));
    }
    let mut iter = items.into_iter();
    if right_assoc {
        let mut rev = iter.rev();
        let mut acc = rev.next().ok_or_else(|| {
            SymbolicError::InvalidRequest("empty associative argument list".to_owned())
        })?;
        for item in rev {
            if item.sort() != expected[0] || acc.sort() != expected[1] {
                return Err(SymbolicError::InvalidRequest(format!(
                    "sort mismatch in right-associative application of `{}`",
                    symbol.name()
                )));
            }
            acc = Term::application(symbol.clone(), [item, acc]);
        }
        Ok(acc)
    } else {
        let mut acc = iter.next().ok_or_else(|| {
            SymbolicError::InvalidRequest("empty associative argument list".to_owned())
        })?;
        for item in iter {
            if acc.sort() != expected[0] || item.sort() != expected[1] {
                return Err(SymbolicError::InvalidRequest(format!(
                    "sort mismatch in left-associative application of `{}`",
                    symbol.name()
                )));
            }
            acc = Term::application(symbol.clone(), [acc, item]);
        }
        Ok(acc)
    }
}

fn internalize_domain_value(sort_id: SortId, value: &str, table: &SymbolTable) -> Term {
    Term::canonical_domain_value(sort_id, value, table)
}

fn normalize_lhs_pattern(
    pat: &Pattern,
    lifted_preds: &mut Vec<Pattern>,
    top_counter: &mut usize,
) -> Pattern {
    match pat {
        Pattern::Top { sort } => {
            let id = *top_counter;
            *top_counter += 1;
            Pattern::ElementVariable {
                name: Identifier::new(format!("__kayo_top_{id}").as_str()),
                sort: sort.clone(),
            }
        }
        Pattern::Application {
            symbol,
            sort_args,
            args,
        } => Pattern::Application {
            symbol: symbol.clone(),
            sort_args: sort_args.clone(),
            args: args
                .iter()
                .map(|a| normalize_lhs_pattern(a, lifted_preds, top_counter))
                .collect(),
        },
        Pattern::And { sort, .. } => {
            let mut flat = Vec::new();
            flatten_and_conjuncts(pat, &mut flat);
            let mut vars_list: Vec<Pattern> = Vec::new();
            let mut terms_list: Vec<Pattern> = Vec::new();
            for item in flat {
                if is_predicate_pattern(item) {
                    lifted_preds.push(item.clone());
                } else if matches!(item, Pattern::ElementVariable { .. }) {
                    vars_list.push(item.clone());
                } else {
                    terms_list.push(normalize_lhs_pattern(item, lifted_preds, top_counter));
                }
            }
            let merged_term = if terms_list.is_empty() {
                None
            } else {
                let mut acc = terms_list.remove(0);
                for other in terms_list {
                    acc = intersect_lhs_terms(acc, other, sort, lifted_preds, top_counter);
                }
                Some(acc)
            };
            match (merged_term, vars_list.is_empty()) {
                (Some(term), true) => term,
                (Some(term), false) => {
                    let mut all = vars_list;
                    all.push(term);
                    Pattern::And {
                        sort: sort.clone(),
                        args: all.into_boxed_slice(),
                    }
                }
                (None, false) => {
                    if vars_list.len() == 1 {
                        vars_list.remove(0)
                    } else {
                        Pattern::And {
                            sort: sort.clone(),
                            args: vars_list.into_boxed_slice(),
                        }
                    }
                }
                (None, true) => pat.clone(),
            }
        }
        _ => pat.clone(),
    }
}

fn intersect_lhs_terms(
    left: Pattern,
    right: Pattern,
    sort: &KoreSort,
    lifted_preds: &mut Vec<Pattern>,
    top_counter: &mut usize,
) -> Pattern {
    if left == right {
        return left;
    }
    match (&left, &right) {
        (
            Pattern::Application {
                symbol: sa,
                sort_args: sargs_a,
                args: args_a,
            },
            Pattern::Application {
                symbol: sb,
                sort_args: sargs_b,
                args: args_b,
            },
        ) if sa == sb && sargs_a == sargs_b && args_a.len() == args_b.len() => {
            let mut merged_args = Vec::with_capacity(args_a.len());
            for (a, b) in args_a.iter().zip(args_b.iter()) {
                let combined = Pattern::And {
                    sort: sort.clone(),
                    args: Box::new([a.clone(), b.clone()]),
                };
                merged_args.push(normalize_lhs_pattern(&combined, lifted_preds, top_counter));
            }
            Pattern::Application {
                symbol: sa.clone(),
                sort_args: sargs_a.clone(),
                args: merged_args.into_boxed_slice(),
            }
        }
        _ => {
            lifted_preds.push(Pattern::Equals {
                operand_sort: Box::new(sort.clone()),
                result_sort: sort.clone(),
                left: Box::new(left.clone()),
                right: Box::new(right),
            });
            left
        }
    }
}

fn internalize_predicate_conjunction(
    patterns: &[&Pattern],
    table: &SymbolTable,
    vars: &mut VarAllocator,
) -> Result<Predicate, SymbolicError> {
    let mut preds = Vec::with_capacity(patterns.len());
    for pat in patterns {
        preds.push(internalize_predicate_with_vars(pat, table, vars)?);
    }
    Ok(conjoin_predicates(preds))
}

fn internalize_predicate_conjunction_mut(
    patterns: &[&Pattern],
    table: &mut SymbolTable,
    vars: &mut VarAllocator,
) -> Result<Predicate, SymbolicError> {
    let mut preds = Vec::with_capacity(patterns.len());
    for pat in patterns {
        preds.push(internalize_predicate_mut(pat, table, vars)?);
    }
    Ok(conjoin_predicates(preds))
}

fn internalize_predicate_mut(
    root: &Pattern,
    table: &mut SymbolTable,
    vars: &mut VarAllocator,
) -> Result<Predicate, SymbolicError> {
    intern_pattern_sorts_mut(root, table)?;
    internalize_predicate_with_vars(root, table, vars)
}

enum PredBuildFrame<'a> {
    Not,
    And {
        items: &'a [Pattern],
        next_idx: usize,
        built: Vec<Predicate>,
    },
    Or {
        items: &'a [Pattern],
        next_idx: usize,
        built: Vec<Predicate>,
    },
    Implies {
        right: &'a Pattern,
        left_result: Option<Predicate>,
    },
    Exists {
        var_id: u32,
        sort: SortId,
    },
}

enum PredDescend<'a> {
    Leaf(Predicate),
    Push(PredBuildFrame<'a>, &'a Pattern),
}

fn internalize_predicate_with_vars(
    root: &Pattern,
    table: &SymbolTable,
    vars: &mut VarAllocator,
) -> Result<Predicate, SymbolicError> {
    let mut stack: Vec<PredBuildFrame<'_>> = Vec::new();
    let mut current = root;

    loop {
        let mut finished = loop {
            match descend_predicate_pattern(current, table, vars)? {
                PredDescend::Leaf(pred) => break pred,
                PredDescend::Push(frame, next_pat) => {
                    stack.push(frame);
                    current = next_pat;
                }
            }
        };

        loop {
            let Some(frame) = stack.last_mut() else {
                return Ok(finished);
            };
            match frame {
                PredBuildFrame::Not => {
                    stack.pop();
                    finished = Predicate::not(finished);
                }
                PredBuildFrame::And {
                    items,
                    next_idx,
                    built,
                } => {
                    built.push(finished);
                    if *next_idx < items.len() {
                        let next_pat = &items[*next_idx];
                        *next_idx += 1;
                        current = next_pat;
                        break;
                    }
                    let rebuilt = conjoin_predicates(std::mem::take(built));
                    stack.pop();
                    finished = rebuilt;
                }
                PredBuildFrame::Or {
                    items,
                    next_idx,
                    built,
                } => {
                    built.push(finished);
                    if *next_idx < items.len() {
                        let next_pat = &items[*next_idx];
                        *next_idx += 1;
                        current = next_pat;
                        break;
                    }
                    let rebuilt = Predicate::or(std::mem::take(built));
                    stack.pop();
                    finished = rebuilt;
                }
                PredBuildFrame::Implies { right, left_result } => {
                    if let Some(left_pred) = left_result.take() {
                        stack.pop();
                        finished = Predicate::implies(left_pred, finished);
                    } else {
                        *left_result = Some(finished);
                        current = right;
                        break;
                    }
                }
                PredBuildFrame::Exists { var_id, sort } => {
                    let (v, s) = (*var_id, *sort);
                    stack.pop();
                    finished = Predicate::exists(v, s, finished);
                }
            }
        }
    }
}

fn is_identity_setvar_body(body: &Pattern, var_name: &str) -> bool {
    match body {
        Pattern::SetVariable { name, .. } => name.as_str() == var_name,
        Pattern::And { args, .. } => {
            let mut saw_var = false;
            for arg in args {
                match arg {
                    Pattern::Top { .. } => {}
                    Pattern::SetVariable { name, .. } if name.as_str() == var_name => {
                        saw_var = true;
                    }
                    _ => return false,
                }
            }
            saw_var
        }
        _ => false,
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "predicate descent across all matching-logic predicate connectives"
)]
fn descend_predicate_pattern<'a>(
    pat: &'a Pattern,
    table: &SymbolTable,
    vars: &mut VarAllocator,
) -> Result<PredDescend<'a>, SymbolicError> {
    match pat {
        Pattern::Top { .. } => Ok(PredDescend::Leaf(Predicate::truth())),
        Pattern::Bottom { .. } => Ok(PredDescend::Leaf(Predicate::falsity())),
        Pattern::Nu { variable, body } if is_identity_setvar_body(body, variable.name.as_str()) => {
            Ok(PredDescend::Leaf(Predicate::truth()))
        }
        Pattern::Mu { variable, body } if is_identity_setvar_body(body, variable.name.as_str()) => {
            Ok(PredDescend::Leaf(Predicate::falsity()))
        }
        Pattern::Equals { left, right, .. } => {
            let is_true_dv = |p: &Pattern| {
                matches!(p, Pattern::DomainValue { value, .. } if value == "true")
            };
            if (matches!(left.as_ref(), Pattern::Top { .. }) && is_true_dv(right))
                || (matches!(right.as_ref(), Pattern::Top { .. }) && is_true_dv(left))
            {
                return Ok(PredDescend::Leaf(Predicate::truth()));
            }
            if let (Pattern::Ceil { arg, .. }, r) | (r, Pattern::Ceil { arg, .. }) =
                (left.as_ref(), right.as_ref())
                && is_true_dv(r)
            {
                let inner = internalize_term_with_vars(arg, table, vars)?;
                return Ok(PredDescend::Leaf(Predicate::ceil(inner)));
            }
            let lhs = internalize_term_with_vars(left, table, vars)?;
            let rhs = internalize_term_with_vars(right, table, vars)?;
            Ok(PredDescend::Leaf(Predicate::equals(lhs, rhs)))
        }
        Pattern::Ceil { arg, .. } => {
            if let Pattern::And { .. } = arg.as_ref() {
                let mut flat = Vec::new();
                flatten_and_conjuncts(arg, &mut flat);
                let mut preds = Vec::new();
                let mut terms = Vec::new();
                for item in flat {
                    if is_predicate_pattern(item) {
                        preds.push(internalize_predicate_with_vars(item, table, vars)?);
                    } else {
                        terms.push(internalize_term_with_vars(item, table, vars)?);
                    }
                }
                if terms.len() == 1 {
                    preds.push(Predicate::ceil(terms.remove(0)));
                    return Ok(PredDescend::Leaf(conjoin_predicates(preds)));
                }
                if terms.len() == 2 {
                    let t1 = terms.remove(0);
                    let t2 = terms.remove(0);
                    preds.push(Predicate::meet(Vec::new(), t1, t2));
                    return Ok(PredDescend::Leaf(conjoin_predicates(preds)));
                }
            }
            let inner = internalize_term_with_vars(arg, table, vars)?;
            Ok(PredDescend::Leaf(Predicate::ceil(inner)))
        }
        Pattern::In { left, right, .. } => {
            let elem = internalize_term_with_vars(left, table, vars)?;
            let container = internalize_term_with_vars(right, table, vars)?;
            if elem == container {
                return Ok(PredDescend::Leaf(Predicate::ceil(elem)));
            }
            Ok(PredDescend::Leaf(Predicate::membership(elem, container)))
        }
        Pattern::Not { arg, .. } => Ok(PredDescend::Push(PredBuildFrame::Not, arg)),
        Pattern::And { args, .. } => {
            if args.is_empty() {
                return Ok(PredDescend::Leaf(Predicate::truth()));
            }
            Ok(PredDescend::Push(
                PredBuildFrame::And {
                    items: args,
                    next_idx: 1,
                    built: Vec::with_capacity(args.len()),
                },
                &args[0],
            ))
        }
        Pattern::Or { args, .. } => {
            if args.is_empty() {
                return Ok(PredDescend::Leaf(Predicate::falsity()));
            }
            Ok(PredDescend::Push(
                PredBuildFrame::Or {
                    items: args,
                    next_idx: 1,
                    built: Vec::with_capacity(args.len()),
                },
                &args[0],
            ))
        }
        Pattern::Implies { left, right, .. } => Ok(PredDescend::Push(
            PredBuildFrame::Implies {
                right,
                left_result: None,
            },
            left,
        )),
        Pattern::Iff { left, right, .. } => {
            if !is_predicate_pattern(left)
                && !is_predicate_pattern(right)
                && let (Ok(lt), Ok(rt)) = (
                    internalize_term_with_vars(left, table, vars),
                    internalize_term_with_vars(right, table, vars),
                )
            {
                return Ok(PredDescend::Leaf(Predicate::equals(lt, rt)));
            }
            let lp = internalize_predicate_with_vars(left, table, vars)?;
            let rp = internalize_predicate_with_vars(right, table, vars)?;
            let fwd = Predicate::implies(lp.clone(), rp.clone());
            let bwd = Predicate::implies(rp, lp);
            Ok(PredDescend::Leaf(conjoin_predicates(vec![fwd, bwd])))
        }
        Pattern::Floor { arg, .. } => {
            if is_predicate_pattern(arg) {
                return descend_predicate_pattern(arg, table, vars);
            }
            if let Pattern::Iff { left, right, .. } = arg.as_ref() {
                if let (Ok(lt), Ok(rt)) = (
                    internalize_term_with_vars(left, table, vars),
                    internalize_term_with_vars(right, table, vars),
                ) {
                    return Ok(PredDescend::Leaf(Predicate::equals(lt, rt)));
                }
                if is_predicate_pattern(left) && is_predicate_pattern(right) {
                    let lp = internalize_predicate_with_vars(left, table, vars)?;
                    let rp = internalize_predicate_with_vars(right, table, vars)?;
                    let fwd = Predicate::implies(lp.clone(), rp.clone());
                    let bwd = Predicate::implies(rp, lp);
                    return Ok(PredDescend::Leaf(conjoin_predicates(vec![fwd, bwd])));
                }
            }
            Err(SymbolicError::InvalidRequest(format!(
                "unsupported KORE pattern in predicate position: {pat:?}"
            )))
        }
        Pattern::Exists { variable, body, .. } => {
            let sort = resolve_kore_sort(&variable.sort, table)?;
            let var_id = vars.intern(variable.name.as_str(), sort, false)?;
            Ok(PredDescend::Push(
                PredBuildFrame::Exists { var_id, sort },
                body,
            ))
        }
        Pattern::Forall { variable, body, .. } => {
            let sort = resolve_kore_sort(&variable.sort, table)?;
            let var_id = vars.intern(variable.name.as_str(), sort, false)?;
            let inner = internalize_predicate_with_vars(body, table, vars)?;
            Ok(PredDescend::Leaf(Predicate::not(Predicate::exists(
                var_id,
                sort,
                Predicate::not(inner),
            ))))
        }
        other => Err(SymbolicError::InvalidRequest(format!(
            "unsupported KORE pattern in predicate position: {other:?}"
        ))),
    }
}

#[cfg(test)]
mod tests {
    use std::sync::{Mutex, PoisonError};

    use kayo_kore::{parse_definition, parse_pattern};
    use kayo_telemetry::{TelemetryEvent, TelemetrySink};

    use super::{NativeSymbolicEngine, internalize_kore_definition, internalize_kore_pattern};
    use crate::config::{RuntimeConfig, TelemetryVerbosity};
    use crate::engine::SymbolicEngine;
    use crate::request::{
        ConsultedBucket, CoverageConfig, ExecutionBudget, ReadingPolicy, RunRequest, StopReason,
        TheoryKind,
    };

    const SAMPLE_DEFINITION: &str = r#"
    []
    module BASE
      hooked-sort SortInt{} [hook{}("INT.Int")]
      hooked-sort SortBool{} [hook{}("BOOL.Bool")]
      hooked-symbol addInt{}(SortInt{}, SortInt{}) : SortInt{} [function{}(), total{}(), hook{}("INT.add")]
    endmodule []

    module MAIN
      import BASE []
      sort SortState{} []
      symbol inc{}(SortInt{}) : SortInt{} [function{}(), total{}()]
      symbol st{}(SortInt{}) : SortState{} [constructor{}()]
      symbol done{}(SortInt{}) : SortState{} [constructor{}()]

      axiom{}
        \implies{SortInt{}}(
          \top{SortInt{}}(),
          \equals{SortInt{}, SortInt{}}(
            inc{}(X:SortInt{}),
            \and{SortInt{}}(addInt{}(X:SortInt{}, \dv{SortInt{}}("1")), \top{SortInt{}}())
          )
        )
        [label{}("inc-eq")]

      axiom{}
        \rewrites{SortState{}}(
          \and{SortState{}}(st{}(\dv{SortInt{}}("0")), \top{SortState{}}()),
          \and{SortState{}}(st{}(inc{}(\dv{SortInt{}}("0"))), \top{SortState{}}())
        )
        [label{}("step-zero")]

      axiom{}
        \rewrites{SortState{}}(
          st{}(\dv{SortInt{}}("1")),
          done{}(addInt{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("1")))
        )
        [label{}("branch-two")]

      axiom{}
        \rewrites{SortState{}}(
          st{}(\dv{SortInt{}}("1")),
          done{}(addInt{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("2")))
        )
        [label{}("branch-three")]
    endmodule []
    "#;

    struct RecordingSink {
        events: Mutex<Vec<TelemetryEvent>>,
    }

    impl RecordingSink {
        fn new() -> Self {
            Self {
                events: Mutex::new(Vec::new()),
            }
        }

        fn events(&self) -> Vec<TelemetryEvent> {
            self.events
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .clone()
        }
    }

    impl TelemetrySink for RecordingSink {
        fn record(&self, event: TelemetryEvent) {
            self.events
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .push(event);
        }
    }

    #[test]
    fn native_symbolic_engine_executes_single_path_and_final_states_end_to_end() {
        let def = parse_definition(SAMPLE_DEFINITION).expect("sample definition parses");
        let theory = internalize_kore_definition(&def, "MAIN").expect("definition internalizes");
        assert_eq!(theory.rules.len(), 4);

        let initial_pat = parse_pattern(r#"st{}(\dv{SortInt{}}("0"))"#).expect("initial parses");
        let internalized_initial = internalize_kore_pattern(&initial_pat, &theory.symbol_table)
            .expect("initial pattern internalizes");
        assert!(internalized_initial.is_ground());

        let config = RuntimeConfig::new()
            .with_telemetry_verbosity(TelemetryVerbosity::Detailed)
            .into_arc();
        let engine = NativeSymbolicEngine::from_kore_definition(&def, "MAIN", config)
            .expect("native engine initializes");
        assert_eq!(engine.definition_digest(), theory.definition_digest);

        let sink = RecordingSink::new();

        // 1. SinglePath run with coverage enabled
        let single_req = RunRequest::single_path(initial_pat.clone())
            .with_coverage(CoverageConfig::pruning_summary());
        let single_out = engine
            .run(&single_req, &sink)
            .expect("single-path run succeeds");

        let expected_done_two =
            parse_pattern(r#"done{}(\dv{SortInt{}}("2"))"#).expect("done(2) parses");
        assert_eq!(single_out.stop_reason, StopReason::Finished);
        assert_eq!(single_out.steps, 2);
        assert_eq!(single_out.states, vec![expected_done_two]);
        let single_trace = single_out.trace.expect("coverage trace present");
        assert!(single_trace.hit_rules.contains(&0)); // inc-eq
        assert!(single_trace.hit_rules.contains(&1)); // step-zero
        assert!(single_trace.hit_rules.contains(&2)); // branch-two
        assert!(!single_trace.consulted_buckets.is_empty());
        assert!(single_trace.retained_states.is_empty());

        // 2. FinalStates run with multi-target state_matches and coverage
        let target_three =
            parse_pattern(r#"done{}(\dv{SortInt{}}("3"))"#).expect("done(3) parses");
        let final_req = RunRequest::final_states(initial_pat)
            .with_state_matches(vec![target_three.clone()])
            .with_coverage(CoverageConfig::pruning_summary());
        let final_out = engine
            .run(&final_req, &sink)
            .expect("final-states search succeeds");

        assert_eq!(final_out.stop_reason, StopReason::Finished);
        assert_eq!(final_out.states, vec![target_three]);
        let final_trace = final_out.trace.expect("final coverage trace present");
        assert!(final_trace.hit_rules.contains(&0)); // inc-eq
        assert!(final_trace.hit_rules.contains(&1)); // step-zero
        assert!(final_trace.hit_rules.contains(&3)); // branch-three

        // Telemetry recorded both symbolic.run and symbolic.polls per invocation
        let events = sink.events();
        assert_eq!(events.len(), 4);
        assert_eq!(events[0].stage, "symbolic.run");
        assert_eq!(events[1].stage, "symbolic.polls");
    }

    #[test]
    fn native_symbolic_engine_reuses_bucket_tagged_normal_form_cache_and_invalidates_selectively() {
        let def = parse_definition(SAMPLE_DEFINITION).expect("sample definition parses");
        let config = RuntimeConfig::new().into_arc();
        let engine = NativeSymbolicEngine::from_kore_definition(&def, "MAIN", config)
            .expect("native engine initializes");
        let sink = RecordingSink::new();

        let inc_five =
            parse_pattern(r#"inc{}(\dv{SortInt{}}("5"))"#).expect("inc(5) parses");
        let six = parse_pattern(r#"\dv{SortInt{}}("6")"#).expect("6 parses");

        // First simplification populates the bucket-tagged normal-form cache.
        let first = engine
            .simplify(
                &inc_five,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                &sink,
            )
            .expect("first simplify succeeds");
        assert_eq!(first.stop_reason, StopReason::Finished);
        assert_eq!(first.states, vec![six.clone()]);
        assert!(first.polls > 0);

        // Second simplification hits the cache directly while replaying exact poll counts.
        let second = engine
            .simplify(
                &inc_five,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                &sink,
            )
            .expect("cached simplify succeeds");
        assert_eq!(second.stop_reason, StopReason::Finished);
        assert_eq!(second.states, vec![six]);
        assert_eq!(second.polls, first.polls);

        // Invalidating an unrelated bucket keeps the cached normal form warm.
        let st_sym = engine
            .theory()
            .symbol_table
            .symbol_by_name("st")
            .expect("st symbol present");
        let untouched = engine.invalidate_normal_form_buckets(&[ConsultedBucket::new(
            TheoryKind::Function,
            st_sym.id().raw(),
            50,
        )]);
        assert_eq!(untouched, 0);

        // Invalidating the `inc` bucket evicts the cached normal form cleanly.
        let inc_sym = engine
            .theory()
            .symbol_table
            .symbol_by_name("inc")
            .expect("inc symbol present");
        let evicted = engine.invalidate_normal_form_buckets(&[ConsultedBucket::new(
            TheoryKind::Function,
            inc_sym.id().raw(),
            50,
        )]);
        assert_eq!(evicted, 1);
    }

    #[test]
    fn run_to_text_matches_run() {
        use crate::SearchMode;

        let def = parse_definition(SAMPLE_DEFINITION).expect("sample definition parses");
        let config = RuntimeConfig::new().into_arc();
        let base = NativeSymbolicEngine::from_kore_definition(&def, "MAIN", config)
            .expect("native engine initializes");
        let sink = RecordingSink::new();

        let inc_five =
            parse_pattern(r#"inc{}(\dv{SortInt{}}("5"))"#).expect("inc(5) parses");
        let first = base
            .simplify(
                &inc_five,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                &sink,
            )
            .expect("base simplify");
        assert_eq!(base.normal_form_cache().lock().expect("lock").len(), 1);

        let req = RunRequest {
            initial: inc_five,
            search_mode: SearchMode::SinglePath,
            state_matches: Vec::new(),
            reading_policy: ReadingPolicy::strict(),
            budget: ExecutionBudget {
                max_steps: Some(0),
                ..ExecutionBudget::unbounded()
            },
            coverage: None,
        };
        let streamed = base
            .run_to_text(&req, &sink)
            .expect("run_to_text succeeds");
        let mut expected_text = String::new();
        kayo_kore::print_pattern(&first.states[0], &mut expected_text)
            .expect("print expected pattern");
        assert_eq!(streamed.states, vec![expected_text]);
        assert_eq!(streamed.polls, first.polls);
    }

    #[test]
    fn overlay_kore_definition_rules_shares_symbol_table_and_tracks_touched_buckets() {
        use std::sync::Arc;

        use crate::native::native_engine::overlay_kore_definition_rules;

        let base_def = parse_definition(SAMPLE_DEFINITION).expect("base definition parses");
        let mutated_src = SAMPLE_DEFINITION.replace(
            r#"\dv{SortInt{}}("1")"#,
            r#"\dv{SortInt{}}("2")"#,
        );
        let mut_def = parse_definition(&mutated_src).expect("mutated definition parses");

        let base = Arc::new(
            internalize_kore_definition(&base_def, "MAIN").expect("base internalizes"),
        );
        let (overlaid, summary, used_overlay) =
            overlay_kore_definition_rules(&base, &base_def, &mut_def, "MAIN")
                .expect("overlay succeeds");

        assert!(used_overlay, "rule-only edit must use fast rule overlay");
        assert!(
            Arc::ptr_eq(&base.symbol_table, &overlaid.symbol_table),
            "rule overlay must share base SymbolTable via Arc::ptr_eq"
        );
        let inc_sym = base
            .symbol_table
            .symbol_by_name("inc")
            .expect("inc symbol present");
        assert!(
            summary
                .touched_buckets
                .iter()
                .any(|b| b.head_symbol_index == inc_sym.id().raw()),
            "touched_buckets must include `inc`: {:?}",
            summary.touched_buckets
        );

        // Execution on overlaid theory must match full re-internalization (`inc(5) => 7`).
        let config = RuntimeConfig::new().into_arc();
        let engine = NativeSymbolicEngine::new(overlaid, config);
        let sink = RecordingSink::new();
        let inc_five =
            parse_pattern(r#"inc{}(\dv{SortInt{}}("5"))"#).expect("inc(5) parses");
        let seven = parse_pattern(r#"\dv{SortInt{}}("7")"#).expect("7 parses");
        let out = engine
            .simplify(
                &inc_five,
                ReadingPolicy::strict(),
                ExecutionBudget::unbounded(),
                &sink,
            )
            .expect("simplify on overlaid theory");
        assert_eq!(out.states, vec![seven]);
    }
}
