//! Short-circuiting structural validator for KORE definitions and patterns.

use std::collections::{HashMap, HashSet};

use crate::ast::{
    Attributes, Definition, Identifier, KoreError, Module, Pattern, Sentence, Sort, VariableKind,
};
use crate::lexer::is_id_tail;

#[derive(Clone, Copy)]
struct SortSig<'a> {
    origin: &'a str,
    arity: usize,
}

#[derive(Clone, Copy)]
struct SymbolSig<'a> {
    origin: &'a str,
    sort_arity: usize,
    arg_arity: usize,
    is_alias: bool,
}

#[derive(Clone, Default)]
struct ModuleScope<'a> {
    sorts: HashMap<&'a str, SortSig<'a>>,
    symbols: HashMap<&'a str, SymbolSig<'a>>,
}

/// Validates a complete KORE [`Definition`], short-circuiting on the first violation.
///
/// Checks module presence and uniqueness, import ordering and existence, duplicate sort/symbol/alias
/// declarations, sort-variable scoping, undeclared sorts/symbols, and sort/argument arity mismatches.
///
/// # Errors
/// Returns [`KoreError::Validation`] describing the first structural error encountered.
pub fn validate_definition(definition: &Definition) -> Result<(), KoreError> {
    if definition.modules.is_empty() {
        return Err(KoreError::Validation(
            "definition must contain at least one module".to_owned(),
        ));
    }
    let mut pat_stack = Vec::new();
    let mut sort_stack = Vec::new();
    validate_attributes(&definition.attributes, &mut pat_stack, &mut sort_stack)?;

    let scopes = build_module_scopes(definition, &mut pat_stack, &mut sort_stack)?;
    for module in &definition.modules {
        let Some(scope) = scopes.get(module.name.as_str()) else {
            continue;
        };
        validate_module_sentences(module, scope, &mut pat_stack, &mut sort_stack)?;
    }
    Ok(())
}

/// Validates a standalone KORE [`Pattern`] without a module declaration scope, short-circuiting on
/// the first structural violation.
///
/// # Errors
/// Returns [`KoreError::Validation`] if any identifier, binder kind, sort name, or associative
/// application arity is structurally invalid.
pub fn validate_pattern(pattern: &Pattern) -> Result<(), KoreError> {
    let mut pat_stack = Vec::new();
    let mut sort_stack = Vec::new();
    validate_pattern_local(pattern, &mut pat_stack, &mut sort_stack)
}

/// Validates a [`Pattern`] against the declarations visible in `module_name` of `definition`.
///
/// # Errors
/// Returns [`KoreError::Validation`] if the definition is invalid, `module_name` does not exist, or
/// the pattern uses undeclared sorts/symbols or mismatched arities.
pub fn validate_pattern_in_module(
    definition: &Definition,
    module_name: &str,
    pattern: &Pattern,
) -> Result<(), KoreError> {
    let mut pat_stack = Vec::new();
    let mut sort_stack = Vec::new();
    let scopes = build_module_scopes(definition, &mut pat_stack, &mut sort_stack)?;
    let Some(scope) = scopes.get(module_name) else {
        return Err(KoreError::Validation(format!(
            "module `{module_name}` not found in definition"
        )));
    };
    let empty_vars = BoundSortVars::Slice(&[]);
    validate_pattern_in_scope(
        pattern,
        scope,
        &empty_vars,
        module_name,
        &mut pat_stack,
        &mut sort_stack,
    )
}

fn build_module_scopes<'a>(
    definition: &'a Definition,
    pat_stack: &mut Vec<&'a Pattern>,
    sort_stack: &mut Vec<&'a Sort>,
) -> Result<HashMap<&'a str, ModuleScope<'a>>, KoreError> {
    let mut scopes: HashMap<&str, ModuleScope<'_>> = HashMap::with_capacity(definition.modules.len());

    for module in &definition.modules {
        let mod_name = module.name.as_str();
        if !is_valid_plain_id(mod_name) {
            return Err(KoreError::Validation(format!(
                "invalid module name `{mod_name}`"
            )));
        }
        if scopes.contains_key(mod_name) {
            return Err(KoreError::Validation(format!(
                "duplicate module `{mod_name}`"
            )));
        }
        validate_attributes(&module.attributes, pat_stack, sort_stack)?;

        let scope = collect_module_scope(module, &scopes, pat_stack, sort_stack)?;
        scopes.insert(mod_name, scope);
    }

    Ok(scopes)
}

fn collect_module_scope<'a>(
    module: &'a Module,
    earlier: &HashMap<&'a str, ModuleScope<'a>>,
    pat_stack: &mut Vec<&'a Pattern>,
    sort_stack: &mut Vec<&'a Sort>,
) -> Result<ModuleScope<'a>, KoreError> {
    let mod_name = module.name.as_str();
    let mut scope = ModuleScope::default();
    let mut seen_non_import = false;

    for sentence in &module.sentences {
        validate_attributes(sentence.attributes(), pat_stack, sort_stack)?;
        match sentence {
            Sentence::Import {
                module: imported, ..
            } => {
                if seen_non_import {
                    return Err(KoreError::Validation(format!(
                        "module `{mod_name}`: import `{imported}` must precede non-import sentences"
                    )));
                }
                let Some(imported_scope) = earlier.get(imported.as_str()) else {
                    return Err(KoreError::Validation(format!(
                        "module `{mod_name}`: imported module `{imported}` is not declared earlier"
                    )));
                };
                merge_imported_scope(mod_name, &mut scope, imported_scope)?;
            }
            Sentence::SortDecl {
                name, sort_vars, ..
            }
            | Sentence::HookedSortDecl {
                name, sort_vars, ..
            } => {
                seen_non_import = true;
                check_unique_sort_vars(sort_vars, mod_name)?;
                insert_sort(mod_name, &mut scope, name.as_str(), sort_vars.len())?;
            }
            Sentence::SymbolDecl {
                symbol,
                sort_vars,
                arg_sorts,
                ..
            }
            | Sentence::HookedSymbolDecl {
                symbol,
                sort_vars,
                arg_sorts,
                ..
            } => {
                seen_non_import = true;
                check_unique_sort_vars(sort_vars, mod_name)?;
                insert_symbol(
                    mod_name,
                    &mut scope,
                    symbol.as_str(),
                    sort_vars.len(),
                    arg_sorts.len(),
                    false,
                )?;
            }
            Sentence::AliasDecl {
                alias,
                sort_vars,
                arg_sorts,
                ..
            } => {
                seen_non_import = true;
                check_unique_sort_vars(sort_vars, mod_name)?;
                insert_symbol(
                    mod_name,
                    &mut scope,
                    alias.as_str(),
                    sort_vars.len(),
                    arg_sorts.len(),
                    true,
                )?;
            }
            Sentence::Axiom { sort_vars, .. } | Sentence::Claim { sort_vars, .. } => {
                seen_non_import = true;
                check_unique_sort_vars(sort_vars, mod_name)?;
            }
        }
    }

    Ok(scope)
}

fn merge_imported_scope<'a>(
    mod_name: &str,
    target: &mut ModuleScope<'a>,
    imported: &ModuleScope<'a>,
) -> Result<(), KoreError> {
    for (&name, &sig) in &imported.sorts {
        if let Some(&existing) = target.sorts.get(name) {
            if existing.origin != sig.origin {
                return Err(KoreError::Validation(format!(
                    "module `{mod_name}`: conflicting imported sort `{name}` from `{}` and `{}`",
                    existing.origin, sig.origin
                )));
            }
        } else {
            target.sorts.insert(name, sig);
        }
    }
    for (&name, &sig) in &imported.symbols {
        if let Some(&existing) = target.symbols.get(name) {
            if existing.origin != sig.origin {
                return Err(KoreError::Validation(format!(
                    "module `{mod_name}`: conflicting imported symbol `{name}` from `{}` and `{}`",
                    existing.origin, sig.origin
                )));
            }
        } else {
            target.symbols.insert(name, sig);
        }
    }
    Ok(())
}

fn insert_sort<'a>(
    mod_name: &'a str,
    scope: &mut ModuleScope<'a>,
    name: &'a str,
    arity: usize,
) -> Result<(), KoreError> {
    if !is_valid_plain_id(name) {
        return Err(KoreError::Validation(format!(
            "module `{mod_name}`: invalid sort name `{name}`"
        )));
    }
    if let Some(&existing) = scope.sorts.get(name) {
        return Err(KoreError::Validation(format!(
            "module `{mod_name}`: duplicate sort `{name}` (already declared in `{}`)",
            existing.origin
        )));
    }
    scope.sorts.insert(
        name,
        SortSig {
            origin: mod_name,
            arity,
        },
    );
    Ok(())
}

fn insert_symbol<'a>(
    mod_name: &'a str,
    scope: &mut ModuleScope<'a>,
    name: &'a str,
    sort_arity: usize,
    arg_arity: usize,
    is_alias: bool,
) -> Result<(), KoreError> {
    if !is_valid_symbol_id(name) {
        return Err(KoreError::Validation(format!(
            "module `{mod_name}`: invalid symbol name `{name}`"
        )));
    }
    if let Some(&existing) = scope.symbols.get(name) {
        let kind = if is_alias || existing.is_alias {
            "symbol/alias"
        } else {
            "symbol"
        };
        return Err(KoreError::Validation(format!(
            "module `{mod_name}`: duplicate {kind} `{name}` (already declared in `{}`)",
            existing.origin
        )));
    }
    scope.symbols.insert(
        name,
        SymbolSig {
            origin: mod_name,
            sort_arity,
            arg_arity,
            is_alias,
        },
    );
    Ok(())
}

fn validate_module_sentences<'a>(
    module: &'a Module,
    scope: &ModuleScope<'_>,
    pat_stack: &mut Vec<&'a Pattern>,
    sort_stack: &mut Vec<&'a Sort>,
) -> Result<(), KoreError> {
    let mod_name = module.name.as_str();
    for sentence in &module.sentences {
        match sentence {
            Sentence::Import { .. }
            | Sentence::SortDecl { .. }
            | Sentence::HookedSortDecl { .. } => {}
            Sentence::SymbolDecl {
                sort_vars,
                arg_sorts,
                result_sort,
                ..
            }
            | Sentence::HookedSymbolDecl {
                sort_vars,
                arg_sorts,
                result_sort,
                ..
            } => {
                let bound = BoundSortVars::from_slice(sort_vars);
                for sort in arg_sorts {
                    validate_sort_in_scope(sort, scope, &bound, mod_name, sort_stack)?;
                }
                validate_sort_in_scope(result_sort, scope, &bound, mod_name, sort_stack)?;
            }
            Sentence::AliasDecl {
                sort_vars,
                arg_sorts,
                result_sort,
                left,
                right,
                ..
            } => {
                let bound = BoundSortVars::from_slice(sort_vars);
                for sort in arg_sorts {
                    validate_sort_in_scope(sort, scope, &bound, mod_name, sort_stack)?;
                }
                validate_sort_in_scope(result_sort, scope, &bound, mod_name, sort_stack)?;
                validate_pattern_in_scope(left, scope, &bound, mod_name, pat_stack, sort_stack)?;
                validate_pattern_in_scope(right, scope, &bound, mod_name, pat_stack, sort_stack)?;
            }
            Sentence::Axiom {
                sort_vars, pattern, ..
            }
            | Sentence::Claim {
                sort_vars, pattern, ..
            } => {
                let bound = BoundSortVars::from_slice(sort_vars);
                validate_pattern_in_scope(pattern, scope, &bound, mod_name, pat_stack, sort_stack)?;
            }
        }
    }
    Ok(())
}

fn validate_attributes<'a>(
    attributes: &'a Attributes,
    pat_stack: &mut Vec<&'a Pattern>,
    sort_stack: &mut Vec<&'a Sort>,
) -> Result<(), KoreError> {
    for attr in &attributes.0 {
        validate_pattern_local(attr, pat_stack, sort_stack)?;
    }
    Ok(())
}

fn validate_pattern_local<'a>(
    pattern: &'a Pattern,
    pat_stack: &mut Vec<&'a Pattern>,
    sort_stack: &mut Vec<&'a Sort>,
) -> Result<(), KoreError> {
    pat_stack.clear();
    pat_stack.push(pattern);
    while let Some(node) = pat_stack.pop() {
        validate_pattern_node_local(node, sort_stack)?;
        push_pattern_children_rev(node, pat_stack);
    }
    Ok(())
}

fn validate_pattern_in_scope<'a>(
    pattern: &'a Pattern,
    scope: &ModuleScope<'_>,
    bound_sort_vars: &BoundSortVars<'_>,
    mod_name: &str,
    pat_stack: &mut Vec<&'a Pattern>,
    sort_stack: &mut Vec<&'a Sort>,
) -> Result<(), KoreError> {
    pat_stack.clear();
    pat_stack.push(pattern);
    while let Some(node) = pat_stack.pop() {
        validate_pattern_node_combined(node, scope, bound_sort_vars, mod_name, sort_stack)?;
        push_pattern_children_rev(node, pat_stack);
    }
    Ok(())
}

#[inline]
fn push_pattern_children_rev<'a>(node: &'a Pattern, stack: &mut Vec<&'a Pattern>) {
    match node {
        Pattern::ElementVariable { .. }
        | Pattern::SetVariable { .. }
        | Pattern::StringLiteral(_)
        | Pattern::DomainValue { .. }
        | Pattern::Top { .. }
        | Pattern::Bottom { .. } => {}
        Pattern::Application { args, .. }
        | Pattern::And { args, .. }
        | Pattern::Or { args, .. }
        | Pattern::LeftAssoc { args, .. }
        | Pattern::RightAssoc { args, .. } => {
            for arg in args.iter().rev() {
                stack.push(arg);
            }
        }
        Pattern::Not { arg, .. }
        | Pattern::Ceil { arg, .. }
        | Pattern::Floor { arg, .. }
        | Pattern::Next { arg, .. } => stack.push(arg),
        Pattern::Exists { body, .. }
        | Pattern::Forall { body, .. }
        | Pattern::Mu { body, .. }
        | Pattern::Nu { body, .. } => stack.push(body),
        Pattern::Implies { left, right, .. }
        | Pattern::Iff { left, right, .. }
        | Pattern::Equals { left, right, .. }
        | Pattern::In { left, right, .. }
        | Pattern::Rewrites { left, right, .. } => {
            stack.push(right);
            stack.push(left);
        }
    }
}

fn validate_pattern_node_local<'a>(
    node: &'a Pattern,
    sort_stack: &mut Vec<&'a Sort>,
) -> Result<(), KoreError> {
    match node {
        Pattern::ElementVariable { name, sort } => {
            if !is_valid_plain_id(name.as_str()) {
                return Err(KoreError::Validation(format!(
                    "invalid element variable name `{name}`"
                )));
            }
            validate_sort_local(sort, sort_stack)
        }
        Pattern::SetVariable { name, sort } => {
            if !is_valid_set_var_id(name.as_str()) {
                return Err(KoreError::Validation(format!(
                    "invalid set variable name `{name}`"
                )));
            }
            validate_sort_local(sort, sort_stack)
        }
        Pattern::StringLiteral(_) => Ok(()),
        Pattern::Application { symbol, sort_args, .. } => {
            if !is_valid_symbol_id(symbol.as_str()) {
                return Err(KoreError::Validation(format!("invalid symbol name `{symbol}`")));
            }
            validate_sorts_local(sort_args, sort_stack)
        }
        Pattern::LeftAssoc { symbol, sort_args, args }
        | Pattern::RightAssoc { symbol, sort_args, args } => {
            if !is_valid_symbol_id(symbol.as_str()) {
                return Err(KoreError::Validation(format!(
                    "invalid associative symbol name `{symbol}`"
                )));
            }
            if args.is_empty() {
                return Err(KoreError::Validation(format!(
                    "associative application of `{symbol}` requires at least one operand"
                )));
            }
            validate_sorts_local(sort_args, sort_stack)
        }
        Pattern::Exists { sort, variable, .. } | Pattern::Forall { sort, variable, .. } => {
            if variable.kind != VariableKind::Element || !is_valid_plain_id(variable.name.as_str())
            {
                return Err(KoreError::Validation(format!(
                    "quantifier expects element variable, found `{}`",
                    variable.name
                )));
            }
            validate_sort_local(sort, sort_stack)?;
            validate_sort_local(&variable.sort, sort_stack)
        }
        Pattern::Mu { variable, .. } | Pattern::Nu { variable, .. } => {
            if variable.kind != VariableKind::Set || !is_valid_set_var_id(variable.name.as_str()) {
                return Err(KoreError::Validation(format!(
                    "fixpoint expects set variable, found `{}`",
                    variable.name
                )));
            }
            validate_sort_local(&variable.sort, sort_stack)
        }
        Pattern::DomainValue { sort, .. }
        | Pattern::Top { sort }
        | Pattern::Bottom { sort }
        | Pattern::Not { sort, .. }
        | Pattern::And { sort, .. }
        | Pattern::Or { sort, .. }
        | Pattern::Implies { sort, .. }
        | Pattern::Iff { sort, .. }
        | Pattern::Next { sort, .. }
        | Pattern::Rewrites { sort, .. } => validate_sort_local(sort, sort_stack),
        Pattern::Ceil { operand_sort, result_sort, .. }
        | Pattern::Floor { operand_sort, result_sort, .. }
        | Pattern::Equals { operand_sort, result_sort, .. }
        | Pattern::In { operand_sort, result_sort, .. } => {
            validate_sort_local(operand_sort, sort_stack)?;
            validate_sort_local(result_sort, sort_stack)
        }
    }
}

fn validate_sorts_local<'a>(sorts: &'a [Sort], sort_stack: &mut Vec<&'a Sort>) -> Result<(), KoreError> {
    for sort in sorts {
        validate_sort_local(sort, sort_stack)?;
    }
    Ok(())
}

fn validate_pattern_node_combined<'a>(
    node: &'a Pattern,
    scope: &ModuleScope<'_>,
    bound: &BoundSortVars<'_>,
    mod_name: &str,
    sort_stack: &mut Vec<&'a Sort>,
) -> Result<(), KoreError> {
    match node {
        Pattern::StringLiteral(_) => Ok(()),
        Pattern::ElementVariable { name, sort } => {
            if !is_valid_plain_id(name.as_str()) {
                return Err(KoreError::Validation(format!(
                    "invalid element variable name `{name}`"
                )));
            }
            validate_sort_in_scope(sort, scope, bound, mod_name, sort_stack)
        }
        Pattern::SetVariable { name, sort } => {
            if !is_valid_set_var_id(name.as_str()) {
                return Err(KoreError::Validation(format!(
                    "invalid set variable name `{name}`"
                )));
            }
            validate_sort_in_scope(sort, scope, bound, mod_name, sort_stack)
        }
        Pattern::DomainValue { sort, .. }
        | Pattern::Top { sort }
        | Pattern::Bottom { sort }
        | Pattern::Not { sort, .. }
        | Pattern::And { sort, .. }
        | Pattern::Or { sort, .. }
        | Pattern::Implies { sort, .. }
        | Pattern::Iff { sort, .. }
        | Pattern::Next { sort, .. }
        | Pattern::Rewrites { sort, .. } => {
            validate_sort_in_scope(sort, scope, bound, mod_name, sort_stack)
        }
        Pattern::Exists { sort, variable, .. } | Pattern::Forall { sort, variable, .. } => {
            if variable.kind != VariableKind::Element || !is_valid_plain_id(variable.name.as_str())
            {
                return Err(KoreError::Validation(format!(
                    "quantifier expects element variable, found `{}`",
                    variable.name
                )));
            }
            validate_sort_in_scope(sort, scope, bound, mod_name, sort_stack)?;
            validate_sort_in_scope(&variable.sort, scope, bound, mod_name, sort_stack)
        }
        Pattern::Mu { variable, .. } | Pattern::Nu { variable, .. } => {
            if variable.kind != VariableKind::Set || !is_valid_set_var_id(variable.name.as_str()) {
                return Err(KoreError::Validation(format!(
                    "fixpoint expects set variable, found `{}`",
                    variable.name
                )));
            }
            validate_sort_in_scope(&variable.sort, scope, bound, mod_name, sort_stack)
        }
        other => validate_pattern_node_combined_ext(other, scope, bound, mod_name, sort_stack),
    }
}

fn validate_pattern_node_combined_ext<'a>(
    node: &'a Pattern,
    scope: &ModuleScope<'_>,
    bound: &BoundSortVars<'_>,
    mod_name: &str,
    sort_stack: &mut Vec<&'a Sort>,
) -> Result<(), KoreError> {
    match node {
        Pattern::Ceil {
            operand_sort,
            result_sort,
            ..
        }
        | Pattern::Floor {
            operand_sort,
            result_sort,
            ..
        }
        | Pattern::Equals {
            operand_sort,
            result_sort,
            ..
        }
        | Pattern::In {
            operand_sort,
            result_sort,
            ..
        } => {
            validate_sort_in_scope(operand_sort, scope, bound, mod_name, sort_stack)?;
            validate_sort_in_scope(result_sort, scope, bound, mod_name, sort_stack)
        }
        Pattern::Application {
            symbol,
            sort_args,
            args,
        } => validate_symbol_use(
            symbol,
            sort_args,
            args.len(),
            false,
            scope,
            bound,
            mod_name,
            sort_stack,
        ),
        Pattern::LeftAssoc {
            symbol,
            sort_args,
            args,
        }
        | Pattern::RightAssoc {
            symbol,
            sort_args,
            args,
        } => {
            if args.is_empty() {
                if !is_valid_symbol_id(symbol.as_str()) {
                    return Err(KoreError::Validation(format!(
                        "invalid associative symbol name `{symbol}`"
                    )));
                }
                return Err(KoreError::Validation(format!(
                    "associative application of `{symbol}` requires at least one operand"
                )));
            }
            validate_symbol_use(
                symbol,
                sort_args,
                args.len(),
                true,
                scope,
                bound,
                mod_name,
                sort_stack,
            )
        }
        _ => Ok(()),
    }
}

#[expect(clippy::too_many_arguments, reason = "internal scope validation helper")]
fn validate_symbol_use<'a>(
    symbol: &Identifier,
    sort_args: &'a [Sort],
    arg_count: usize,
    is_assoc: bool,
    scope: &ModuleScope<'_>,
    bound: &BoundSortVars<'_>,
    mod_name: &str,
    sort_stack: &mut Vec<&'a Sort>,
) -> Result<(), KoreError> {
    let Some(&sig) = scope.symbols.get(symbol.as_str()) else {
        if !is_valid_symbol_id(symbol.as_str()) {
            let label = if is_assoc {
                "invalid associative symbol name"
            } else {
                "invalid symbol name"
            };
            return Err(KoreError::Validation(format!("{label} `{symbol}`")));
        }
        return Err(KoreError::Validation(format!(
            "module `{mod_name}`: undeclared symbol `{symbol}`"
        )));
    };
    if sort_args.len() != sig.sort_arity {
        return Err(KoreError::Validation(format!(
            "module `{mod_name}`: symbol `{symbol}` expects {} sort arguments, got {}",
            sig.sort_arity,
            sort_args.len()
        )));
    }
    for sort in sort_args {
        validate_sort_in_scope(sort, scope, bound, mod_name, sort_stack)?;
    }
    if is_assoc {
        if sig.arg_arity != 2 {
            return Err(KoreError::Validation(format!(
                "module `{mod_name}`: associative symbol `{symbol}` must have arity 2, declared with {}",
                sig.arg_arity
            )));
        }
    } else if arg_count != sig.arg_arity {
        return Err(KoreError::Validation(format!(
            "module `{mod_name}`: symbol `{symbol}` expects {} arguments, got {arg_count}",
            sig.arg_arity
        )));
    }
    Ok(())
}

#[inline]
fn validate_sort_local<'a>(sort: &'a Sort, sort_stack: &mut Vec<&'a Sort>) -> Result<(), KoreError> {
    match sort {
        Sort::Variable(id) => {
            if !is_valid_plain_id(id.as_str()) {
                return Err(KoreError::Validation(format!("invalid sort name `{id}`")));
            }
            return Ok(());
        }
        Sort::Actual { name, args } if args.is_empty() => {
            if !is_valid_plain_id(name.as_str()) {
                return Err(KoreError::Validation(format!("invalid sort name `{name}`")));
            }
            return Ok(());
        }
        Sort::Actual { .. } => {}
    }
    sort_stack.clear();
    sort_stack.push(sort);
    while let Some(node) = sort_stack.pop() {
        match node {
            Sort::Variable(id) => {
                if !is_valid_plain_id(id.as_str()) {
                    return Err(KoreError::Validation(format!("invalid sort name `{id}`")));
                }
            }
            Sort::Actual { name, args } => {
                if !is_valid_plain_id(name.as_str()) {
                    return Err(KoreError::Validation(format!("invalid sort name `{name}`")));
                }
                for arg in args.iter().rev() {
                    sort_stack.push(arg);
                }
            }
        }
    }
    Ok(())
}

#[inline]
fn validate_sort_in_scope<'a>(
    sort: &'a Sort,
    scope: &ModuleScope<'_>,
    bound: &BoundSortVars<'_>,
    mod_name: &str,
    sort_stack: &mut Vec<&'a Sort>,
) -> Result<(), KoreError> {
    match sort {
        Sort::Variable(id) => {
            if !bound.contains(id.as_str()) {
                if !is_valid_plain_id(id.as_str()) {
                    return Err(KoreError::Validation(format!("invalid sort name `{id}`")));
                }
                return Err(KoreError::Validation(format!(
                    "module `{mod_name}`: undeclared sort variable `{id}`"
                )));
            }
            return Ok(());
        }
        Sort::Actual { name, args } if args.is_empty() => {
            let Some(&sig) = scope.sorts.get(name.as_str()) else {
                if !is_valid_plain_id(name.as_str()) {
                    return Err(KoreError::Validation(format!("invalid sort name `{name}`")));
                }
                return Err(KoreError::Validation(format!(
                    "module `{mod_name}`: undeclared sort `{name}`"
                )));
            };
            if sig.arity != 0 {
                return Err(KoreError::Validation(format!(
                    "module `{mod_name}`: sort `{name}` expects {} sort arguments, got 0",
                    sig.arity
                )));
            }
            return Ok(());
        }
        Sort::Actual { .. } => {}
    }
    sort_stack.clear();
    sort_stack.push(sort);
    while let Some(node) = sort_stack.pop() {
        match node {
            Sort::Variable(id) => {
                if !bound.contains(id.as_str()) {
                    if !is_valid_plain_id(id.as_str()) {
                        return Err(KoreError::Validation(format!("invalid sort name `{id}`")));
                    }
                    return Err(KoreError::Validation(format!(
                        "module `{mod_name}`: undeclared sort variable `{id}`"
                    )));
                }
            }
            Sort::Actual { name, args } => {
                let Some(&sig) = scope.sorts.get(name.as_str()) else {
                    if !is_valid_plain_id(name.as_str()) {
                        return Err(KoreError::Validation(format!("invalid sort name `{name}`")));
                    }
                    return Err(KoreError::Validation(format!(
                        "module `{mod_name}`: undeclared sort `{name}`"
                    )));
                };
                if args.len() != sig.arity {
                    return Err(KoreError::Validation(format!(
                        "module `{mod_name}`: sort `{name}` expects {} sort arguments, got {}",
                        sig.arity,
                        args.len()
                    )));
                }
                for arg in args.iter().rev() {
                    sort_stack.push(arg);
                }
            }
        }
    }
    Ok(())
}

enum BoundSortVars<'a> {
    Slice(&'a [Identifier]),
    Set(HashSet<&'a str>),
}

impl<'a> BoundSortVars<'a> {
    #[inline]
    fn from_slice(vars: &'a [Identifier]) -> Self {
        if vars.len() <= 8 {
            Self::Slice(vars)
        } else {
            Self::Set(vars.iter().map(Identifier::as_str).collect())
        }
    }

    #[inline]
    fn contains(&self, name: &str) -> bool {
        match self {
            Self::Slice(vars) => vars.iter().any(|v| v.as_str() == name),
            Self::Set(set) => set.contains(name),
        }
    }
}

fn check_unique_sort_vars(vars: &[Identifier], mod_name: &str) -> Result<(), KoreError> {
    if vars.len() <= 8 {
        for (idx, var) in vars.iter().enumerate() {
            let name = var.as_str();
            if !is_valid_plain_id(name) {
                return Err(KoreError::Validation(format!(
                    "module `{mod_name}`: invalid sort variable `{name}`"
                )));
            }
            if vars[..idx].iter().any(|prev| prev.as_str() == name) {
                return Err(KoreError::Validation(format!(
                    "module `{mod_name}`: duplicate sort variable `{name}`"
                )));
            }
        }
        return Ok(());
    }
    let mut seen = HashSet::with_capacity(vars.len());
    for var in vars {
        let name = var.as_str();
        if !is_valid_plain_id(name) {
            return Err(KoreError::Validation(format!(
                "module `{mod_name}`: invalid sort variable `{name}`"
            )));
        }
        if !seen.insert(name) {
            return Err(KoreError::Validation(format!(
                "module `{mod_name}`: duplicate sort variable `{name}`"
            )));
        }
    }
    Ok(())
}

pub(crate) fn is_valid_plain_id(name: &str) -> bool {
    let bytes = name.as_bytes();
    let Some(&first) = bytes.first() else {
        return false;
    };
    first.is_ascii_alphabetic() && bytes[1..].iter().all(|&b| is_id_tail(b))
}

pub(crate) fn is_valid_symbol_id(name: &str) -> bool {
    name.strip_prefix('\\')
        .map_or_else(|| is_valid_plain_id(name), is_valid_plain_id)
}

pub(crate) fn is_valid_set_var_id(name: &str) -> bool {
    name.strip_prefix('@').is_some_and(is_valid_plain_id)
}
