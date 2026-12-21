//! Short-circuiting structural and sort validator for KORE definitions and patterns.

use std::borrow::Cow;
use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};

#[derive(Default)]
struct FastStrHasher(u64);

impl Hasher for FastStrHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }

    #[inline]
    fn write(&mut self, mut bytes: &[u8]) {
        const K: u64 = 0x517c_c1b7_2722_0a95;
        let mut h = self.0;
        while bytes.len() >= 8 {
            let word = u64::from_ne_bytes([
                bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
            ]);
            h = h.rotate_left(5).bitxor(word).wrapping_mul(K);
            bytes = &bytes[8..];
        }
        if bytes.len() >= 4 {
            let word = u64::from(u32::from_ne_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]));
            h = h.rotate_left(5).bitxor(word).wrapping_mul(K);
            bytes = &bytes[4..];
        }
        for &b in bytes {
            h = h.rotate_left(5).bitxor(u64::from(b)).wrapping_mul(K);
        }
        self.0 = h;
    }
}

use std::ops::BitXor as _;

type FastMap<K, V> = HashMap<K, V, BuildHasherDefault<FastStrHasher>>;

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
    sort_vars: &'a [Identifier],
    arg_sorts: &'a [Sort],
    result_sort: &'a Sort,
    is_alias: bool,
}

#[derive(Clone, Default)]
struct ModuleScope<'a> {
    sorts: FastMap<&'a str, SortSig<'a>>,
    symbols: FastMap<&'a str, SymbolSig<'a>>,
}

/// Validates a complete KORE [`Definition`], short-circuiting on the first violation.
///
/// Checks module presence and uniqueness, import ordering and existence, duplicate sort/symbol/alias
/// declarations, constructor/function coherence, attribute application structure, sort-variable
/// scoping, undeclared sorts/symbols, sort/argument arity mismatches, full pattern sort checking,
/// binder variable sort agreement, and alias left-hand/right-hand well-formedness.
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
        validate_module_sentences(module, scope, &mut sort_stack)?;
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
/// the pattern uses undeclared sorts/symbols, mismatched arities, or ill-sorted subpatterns.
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
    let _ = validate_pattern_in_scope(
        pattern,
        scope,
        &empty_vars,
        module_name,
        None,
        &mut sort_stack,
    )?;
    Ok(())
}

/// Validates a slice of [`Sentence`]s (for example, incrementally re-emitted rule axioms) against
/// the declarations visible in `module_name` of `definition`.
///
/// # Errors
/// Returns [`KoreError::Validation`] if the definition scopes cannot be built, `module_name` does
/// not exist, or any sentence fails attribute or sort validation.
pub fn validate_sentences_in_module(
    definition: &Definition,
    module_name: &str,
    sentences: &[&Sentence],
) -> Result<(), KoreError> {
    let mut pat_stack = Vec::new();
    let mut sort_stack = Vec::new();
    let scopes = build_module_scopes(definition, &mut pat_stack, &mut sort_stack)?;
    let Some(scope) = scopes.get(module_name) else {
        return Err(KoreError::Validation(format!(
            "module `{module_name}` not found in definition"
        )));
    };
    for &sentence in sentences {
        validate_attributes(sentence.attributes(), &mut pat_stack, &mut sort_stack)?;
        validate_single_sentence(sentence, scope, module_name, &mut sort_stack)?;
    }
    Ok(())
}

fn build_module_scopes<'a>(
    definition: &'a Definition,
    pat_stack: &mut Vec<&'a Pattern>,
    sort_stack: &mut Vec<&'a Sort>,
) -> Result<HashMap<&'a str, ModuleScope<'a>>, KoreError> {
    let mut scopes: HashMap<&str, ModuleScope<'_>> =
        HashMap::with_capacity(definition.modules.len());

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
                result_sort,
                attributes,
            }
            | Sentence::HookedSymbolDecl {
                symbol,
                sort_vars,
                arg_sorts,
                result_sort,
                attributes,
            } => {
                seen_non_import = true;
                check_unique_sort_vars(sort_vars, mod_name)?;
                check_symbol_attributes(mod_name, symbol.as_str(), attributes)?;
                insert_symbol(
                    mod_name,
                    &mut scope,
                    symbol.as_str(),
                    sort_vars,
                    arg_sorts,
                    result_sort,
                    false,
                )?;
            }
            Sentence::AliasDecl {
                alias,
                sort_vars,
                arg_sorts,
                result_sort,
                ..
            } => {
                seen_non_import = true;
                check_unique_sort_vars(sort_vars, mod_name)?;
                insert_symbol(
                    mod_name,
                    &mut scope,
                    alias.as_str(),
                    sort_vars,
                    arg_sorts,
                    result_sort,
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

fn check_symbol_attributes(
    mod_name: &str,
    symbol: &str,
    attributes: &Attributes,
) -> Result<(), KoreError> {
    let mut is_constructor = false;
    let mut is_function = false;
    for attr in &attributes.0 {
        if let Pattern::Application {
            symbol: attr_sym,
            sort_args,
            args,
        } = attr
            && sort_args.is_empty()
            && args.is_empty()
        {
            match attr_sym.as_str() {
                "constructor" => is_constructor = true,
                "function" => is_function = true,
                _ => {}
            }
        }
    }
    if is_constructor && is_function {
        return Err(KoreError::Validation(format!(
            "module `{mod_name}`: symbol `{symbol}` cannot declare both `constructor` and `function`"
        )));
    }
    Ok(())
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
    sort_vars: &'a [Identifier],
    arg_sorts: &'a [Sort],
    result_sort: &'a Sort,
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
            sort_vars,
            arg_sorts,
            result_sort,
            is_alias,
        },
    );
    Ok(())
}

fn validate_module_sentences<'a>(
    module: &'a Module,
    scope: &ModuleScope<'a>,
    sort_stack: &mut Vec<&'a Sort>,
) -> Result<(), KoreError> {
    let mod_name = module.name.as_str();
    #[cfg(not(target_arch = "wasm32"))]
    if module.sentences.len() >= 4096 {
        let chunks = 4usize;
        let chunk_len = module.sentences.len().div_ceil(chunks);
        let results: Vec<Result<(), KoreError>> = std::thread::scope(|s| {
            #[expect(
                clippy::needless_collect,
                reason = "must spawn all worker threads before joining"
            )]
            let handles: Vec<_> = module
                .sentences
                .chunks(chunk_len)
                .map(|chunk| {
                    s.spawn(move || {
                        let mut local_stack = Vec::new();
                        for sentence in chunk {
                            validate_single_sentence(sentence, scope, mod_name, &mut local_stack)?;
                        }
                        Ok(())
                    })
                })
                .collect();
            handles
                .into_iter()
                .map(|h| h.join().expect("validate worker panicked"))
                .collect()
        });
        for res in results {
            res?;
        }
        return Ok(());
    }
    for sentence in &module.sentences {
        validate_single_sentence(sentence, scope, mod_name, sort_stack)?;
    }
    Ok(())
}

fn validate_single_sentence<'a>(
    sentence: &'a Sentence,
    scope: &ModuleScope<'a>,
    mod_name: &str,
    sort_stack: &mut Vec<&'a Sort>,
) -> Result<(), KoreError> {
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
            alias,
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
            let alias_params = validate_alias_left(
                mod_name,
                alias,
                sort_vars,
                arg_sorts,
                left,
                scope,
                &bound,
                sort_stack,
            )?;
            let rhs_sort = validate_pattern_in_scope(
                right,
                scope,
                &bound,
                mod_name,
                Some(&alias_params),
                sort_stack,
            )?;
            if *rhs_sort != *result_sort {
                return Err(KoreError::Validation(format!(
                    "module `{mod_name}`: alias `{alias}` right-hand side has sort `{rhs_sort}`, expected `{result_sort}`"
                )));
            }
        }
        Sentence::Axiom {
            sort_vars, pattern, ..
        }
        | Sentence::Claim {
            sort_vars, pattern, ..
        } => {
            if matches!(pattern.as_ref(), Pattern::StringLiteral(_)) {
                return Ok(());
            }
            let bound = BoundSortVars::from_slice(sort_vars);
            let _ = validate_pattern_in_scope(pattern, scope, &bound, mod_name, None, sort_stack)?;
        }
    }
    Ok(())
}

type AliasParams<'a> = HashMap<(&'a str, VariableKind), &'a Sort>;

#[expect(
    clippy::too_many_arguments,
    reason = "validates alias left-hand application against declared signature and extracts parameter bindings"
)]
fn validate_alias_left<'a>(
    mod_name: &str,
    alias: &Identifier,
    sort_vars: &[Identifier],
    arg_sorts: &'a [Sort],
    left: &'a Pattern,
    scope: &ModuleScope<'_>,
    bound: &BoundSortVars<'_>,
    sort_stack: &mut Vec<&'a Sort>,
) -> Result<AliasParams<'a>, KoreError> {
    let Pattern::Application {
        symbol,
        sort_args,
        args,
    } = left
    else {
        return Err(KoreError::Validation(format!(
            "module `{mod_name}`: alias `{alias}` left-hand side must be an application of `{alias}`"
        )));
    };
    if symbol != alias {
        return Err(KoreError::Validation(format!(
            "module `{mod_name}`: alias `{alias}` left-hand side applies `{symbol}` instead of `{alias}`"
        )));
    }
    if sort_args.len() != sort_vars.len() {
        return Err(KoreError::Validation(format!(
            "module `{mod_name}`: alias `{alias}` left-hand side expects {} sort parameters, got {}",
            sort_vars.len(),
            sort_args.len()
        )));
    }
    for (actual, expected) in sort_args.iter().zip(sort_vars.iter()) {
        let Sort::Variable(var) = actual else {
            return Err(KoreError::Validation(format!(
                "module `{mod_name}`: alias `{alias}` left-hand side sort argument must be sort variable `{expected}`, got `{actual}`"
            )));
        };
        if var != expected {
            return Err(KoreError::Validation(format!(
                "module `{mod_name}`: alias `{alias}` left-hand side sort parameter `{var}` does not match `{expected}`"
            )));
        }
    }
    if args.len() != arg_sorts.len() {
        return Err(KoreError::Validation(format!(
            "module `{mod_name}`: alias `{alias}` left-hand side expects {} arguments, got {}",
            arg_sorts.len(),
            args.len()
        )));
    }
    let mut params: AliasParams<'a> = HashMap::with_capacity(args.len());
    for (idx, (arg, expected_sort)) in args.iter().zip(arg_sorts.iter()).enumerate() {
        let (name, kind, sort) = match arg {
            Pattern::ElementVariable { name, sort } => {
                if !is_valid_plain_id(name.as_str()) {
                    return Err(KoreError::Validation(format!(
                        "module `{mod_name}`: invalid element variable name `{name}`"
                    )));
                }
                (name.as_str(), VariableKind::Element, sort)
            }
            Pattern::SetVariable { name, sort } => {
                if !is_valid_set_var_id(name.as_str()) {
                    return Err(KoreError::Validation(format!(
                        "module `{mod_name}`: invalid set variable name `{name}`"
                    )));
                }
                (name.as_str(), VariableKind::Set, sort)
            }
            _ => {
                return Err(KoreError::Validation(format!(
                    "module `{mod_name}`: alias `{alias}` left-hand argument {idx} must be a variable"
                )));
            }
        };
        validate_sort_in_scope(sort, scope, bound, mod_name, sort_stack)?;
        if sort != expected_sort {
            return Err(KoreError::Validation(format!(
                "module `{mod_name}`: alias `{alias}` parameter `{name}` has sort `{sort}`, expected `{expected_sort}`"
            )));
        }
        if params.insert((name, kind), sort).is_some() {
            return Err(KoreError::Validation(format!(
                "module `{mod_name}`: alias `{alias}` binds duplicate parameter `{name}`"
            )));
        }
    }
    Ok(params)
}

fn validate_attributes<'a>(
    attributes: &'a Attributes,
    pat_stack: &mut Vec<&'a Pattern>,
    sort_stack: &mut Vec<&'a Sort>,
) -> Result<(), KoreError> {
    for attr in &attributes.0 {
        if !matches!(attr, Pattern::Application { .. }) {
            return Err(KoreError::Validation(
                "KORE attribute must be a symbol application pattern".to_owned(),
            ));
        }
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

enum CheckEvent<'a> {
    Enter(&'a Pattern),
    Exit(&'a Pattern),
    PopBinder,
}

#[expect(
    clippy::too_many_lines,
    reason = "iterative post-order sort-inference and binder-scoping validator across all KORE pattern variants"
)]
fn validate_pattern_in_scope<'a>(
    pattern: &'a Pattern,
    scope: &ModuleScope<'a>,
    bound_sort_vars: &BoundSortVars<'_>,
    mod_name: &str,
    alias_params: Option<&AliasParams<'a>>,
    sort_stack: &mut Vec<&'a Sort>,
) -> Result<Cow<'a, Sort>, KoreError> {
    let mut work: Vec<CheckEvent<'a>> = vec![CheckEvent::Enter(pattern)];
    let mut inferred: Vec<Cow<'a, Sort>> = Vec::new();
    let mut bound_vars: Vec<(&'a str, VariableKind, &'a Sort)> = Vec::new();

    while let Some(event) = work.pop() {
        match event {
            CheckEvent::PopBinder => {
                bound_vars.pop();
            }
            CheckEvent::Enter(node) => {
                match node {
                    Pattern::ElementVariable { name, sort } => {
                        if !is_valid_plain_id(name.as_str()) {
                            return Err(KoreError::Validation(format!(
                                "invalid element variable name `{name}`"
                            )));
                        }
                        validate_sort_in_scope(sort, scope, bound_sort_vars, mod_name, sort_stack)?;
                        check_variable_occurrence(
                            mod_name,
                            name.as_str(),
                            VariableKind::Element,
                            sort,
                            &bound_vars,
                            alias_params,
                        )?;
                        inferred.push(Cow::Borrowed(sort));
                    }
                    Pattern::SetVariable { name, sort } => {
                        if !is_valid_set_var_id(name.as_str()) {
                            return Err(KoreError::Validation(format!(
                                "invalid set variable name `{name}`"
                            )));
                        }
                        validate_sort_in_scope(sort, scope, bound_sort_vars, mod_name, sort_stack)?;
                        check_variable_occurrence(
                            mod_name,
                            name.as_str(),
                            VariableKind::Set,
                            sort,
                            &bound_vars,
                            alias_params,
                        )?;
                        inferred.push(Cow::Borrowed(sort));
                    }
                    Pattern::StringLiteral(_) => {
                        return Err(KoreError::Validation(format!(
                            "module `{mod_name}`: string literal is only valid inside KORE attributes"
                        )));
                    }
                    Pattern::DomainValue { sort, .. }
                    | Pattern::Top { sort }
                    | Pattern::Bottom { sort } => {
                        validate_sort_in_scope(sort, scope, bound_sort_vars, mod_name, sort_stack)?;
                        inferred.push(Cow::Borrowed(sort));
                    }
                    Pattern::Not { sort, arg } | Pattern::Next { sort, arg } => {
                        validate_sort_in_scope(sort, scope, bound_sort_vars, mod_name, sort_stack)?;
                        work.push(CheckEvent::Exit(node));
                        work.push(CheckEvent::Enter(arg));
                    }
                    Pattern::And { sort, args } | Pattern::Or { sort, args } => {
                        validate_sort_in_scope(sort, scope, bound_sort_vars, mod_name, sort_stack)?;
                        work.push(CheckEvent::Exit(node));
                        for arg in args.iter().rev() {
                            work.push(CheckEvent::Enter(arg));
                        }
                    }
                    Pattern::Implies { sort, left, right }
                    | Pattern::Iff { sort, left, right }
                    | Pattern::Rewrites { sort, left, right } => {
                        validate_sort_in_scope(sort, scope, bound_sort_vars, mod_name, sort_stack)?;
                        work.push(CheckEvent::Exit(node));
                        work.push(CheckEvent::Enter(right));
                        work.push(CheckEvent::Enter(left));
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
                        if variable.kind != VariableKind::Element
                            || !is_valid_plain_id(variable.name.as_str())
                        {
                            return Err(KoreError::Validation(format!(
                                "quantifier expects element variable, found `{}`",
                                variable.name
                            )));
                        }
                        validate_sort_in_scope(sort, scope, bound_sort_vars, mod_name, sort_stack)?;
                        validate_sort_in_scope(
                            &variable.sort,
                            scope,
                            bound_sort_vars,
                            mod_name,
                            sort_stack,
                        )?;
                        bound_vars.push((
                            variable.name.as_str(),
                            VariableKind::Element,
                            &variable.sort,
                        ));
                        work.push(CheckEvent::Exit(node));
                        work.push(CheckEvent::PopBinder);
                        work.push(CheckEvent::Enter(body));
                    }
                    Pattern::Mu { variable, body } | Pattern::Nu { variable, body } => {
                        if variable.kind != VariableKind::Set
                            || !is_valid_set_var_id(variable.name.as_str())
                        {
                            return Err(KoreError::Validation(format!(
                                "fixpoint expects set variable, found `{}`",
                                variable.name
                            )));
                        }
                        validate_sort_in_scope(
                            &variable.sort,
                            scope,
                            bound_sort_vars,
                            mod_name,
                            sort_stack,
                        )?;
                        bound_vars.push((
                            variable.name.as_str(),
                            VariableKind::Set,
                            &variable.sort,
                        ));
                        work.push(CheckEvent::Exit(node));
                        work.push(CheckEvent::PopBinder);
                        work.push(CheckEvent::Enter(body));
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
                        validate_sort_in_scope(
                            operand_sort,
                            scope,
                            bound_sort_vars,
                            mod_name,
                            sort_stack,
                        )?;
                        validate_sort_in_scope(
                            result_sort,
                            scope,
                            bound_sort_vars,
                            mod_name,
                            sort_stack,
                        )?;
                        work.push(CheckEvent::Exit(node));
                        work.push(CheckEvent::Enter(arg));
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
                        validate_sort_in_scope(
                            operand_sort,
                            scope,
                            bound_sort_vars,
                            mod_name,
                            sort_stack,
                        )?;
                        validate_sort_in_scope(
                            result_sort,
                            scope,
                            bound_sort_vars,
                            mod_name,
                            sort_stack,
                        )?;
                        work.push(CheckEvent::Exit(node));
                        work.push(CheckEvent::Enter(right));
                        work.push(CheckEvent::Enter(left));
                    }
                    Pattern::Application {
                        symbol,
                        sort_args,
                        args,
                    } => {
                        validate_symbol_use(
                            symbol,
                            sort_args,
                            args.len(),
                            false,
                            scope,
                            bound_sort_vars,
                            mod_name,
                            sort_stack,
                        )?;
                        work.push(CheckEvent::Exit(node));
                        for arg in args.iter().rev() {
                            work.push(CheckEvent::Enter(arg));
                        }
                    }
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
                            bound_sort_vars,
                            mod_name,
                            sort_stack,
                        )?;
                        work.push(CheckEvent::Exit(node));
                        for arg in args.iter().rev() {
                            work.push(CheckEvent::Enter(arg));
                        }
                    }
                }
            }
            CheckEvent::Exit(node) => {
                let result = finish_pattern_sort(node, scope, mod_name, &mut inferred)?;
                inferred.push(result);
            }
        }
    }

    inferred.pop().ok_or_else(|| {
        KoreError::Validation(format!(
            "module `{mod_name}`: internal validator sort stack underflow"
        ))
    })
}

fn check_variable_occurrence(
    mod_name: &str,
    name: &str,
    kind: VariableKind,
    sort: &Sort,
    bound_vars: &[(&str, VariableKind, &Sort)],
    alias_params: Option<&AliasParams<'_>>,
) -> Result<(), KoreError> {
    if let Some(&(_, _, bound_sort)) = bound_vars
        .iter()
        .rev()
        .find(|&&(bname, bkind, _)| bname == name && bkind == kind)
    {
        if sort != bound_sort {
            return Err(KoreError::Validation(format!(
                "module `{mod_name}`: bound variable `{name}` used at sort `{sort}`, bound at `{bound_sort}`"
            )));
        }
        return Ok(());
    }
    if let Some(params) = alias_params {
        let Some(&param_sort) = params.get(&(name, kind)) else {
            return Err(KoreError::Validation(format!(
                "module `{mod_name}`: unbound variable `{name}` in alias right-hand side"
            )));
        };
        if sort != param_sort {
            return Err(KoreError::Validation(format!(
                "module `{mod_name}`: alias variable `{name}` used at sort `{sort}`, declared at `{param_sort}`"
            )));
        }
    }
    Ok(())
}

#[expect(
    clippy::too_many_lines,
    reason = "checks inferred child sorts against parent connective or instantiated symbol signature"
)]
fn finish_pattern_sort<'a>(
    node: &'a Pattern,
    scope: &ModuleScope<'a>,
    mod_name: &str,
    inferred: &mut Vec<Cow<'a, Sort>>,
) -> Result<Cow<'a, Sort>, KoreError> {
    match node {
        Pattern::Not { sort, .. }
        | Pattern::Next { sort, .. }
        | Pattern::Exists { sort, .. }
        | Pattern::Forall { sort, .. } => {
            let child = pop_sort(inferred, mod_name)?;
            if *child != *sort {
                return Err(KoreError::Validation(format!(
                    "module `{mod_name}`: subpattern has sort `{child}`, expected `{sort}`"
                )));
            }
            Ok(Cow::Borrowed(sort))
        }
        Pattern::Mu { variable, .. } | Pattern::Nu { variable, .. } => {
            let child = pop_sort(inferred, mod_name)?;
            if *child != variable.sort {
                return Err(KoreError::Validation(format!(
                    "module `{mod_name}`: fixpoint body has sort `{child}`, expected `{}`",
                    variable.sort
                )));
            }
            Ok(Cow::Borrowed(&variable.sort))
        }
        Pattern::And { sort, args } | Pattern::Or { sort, args } => {
            let split = inferred.len().saturating_sub(args.len());
            for child in inferred.drain(split..) {
                if *child != *sort {
                    return Err(KoreError::Validation(format!(
                        "module `{mod_name}`: junction operand has sort `{child}`, expected `{sort}`"
                    )));
                }
            }
            Ok(Cow::Borrowed(sort))
        }
        Pattern::Implies { sort, .. }
        | Pattern::Iff { sort, .. }
        | Pattern::Rewrites { sort, .. } => {
            let right = pop_sort(inferred, mod_name)?;
            let left = pop_sort(inferred, mod_name)?;
            if *left != *sort {
                return Err(KoreError::Validation(format!(
                    "module `{mod_name}`: left operand has sort `{left}`, expected `{sort}`"
                )));
            }
            if *right != *sort {
                return Err(KoreError::Validation(format!(
                    "module `{mod_name}`: right operand has sort `{right}`, expected `{sort}`"
                )));
            }
            Ok(Cow::Borrowed(sort))
        }
        Pattern::Ceil {
            operand_sort,
            result_sort,
            ..
        }
        | Pattern::Floor {
            operand_sort,
            result_sort,
            ..
        } => {
            let child = pop_sort(inferred, mod_name)?;
            if *child != **operand_sort {
                return Err(KoreError::Validation(format!(
                    "module `{mod_name}`: predicate operand has sort `{child}`, expected `{operand_sort}`"
                )));
            }
            Ok(Cow::Borrowed(result_sort))
        }
        Pattern::Equals {
            operand_sort,
            result_sort,
            ..
        }
        | Pattern::In {
            operand_sort,
            result_sort,
            ..
        } => {
            let right = pop_sort(inferred, mod_name)?;
            let left = pop_sort(inferred, mod_name)?;
            if *left != **operand_sort {
                return Err(KoreError::Validation(format!(
                    "module `{mod_name}`: predicate left operand has sort `{left}`, expected `{operand_sort}`"
                )));
            }
            if *right != **operand_sort {
                return Err(KoreError::Validation(format!(
                    "module `{mod_name}`: predicate right operand has sort `{right}`, expected `{operand_sort}`"
                )));
            }
            Ok(Cow::Borrowed(result_sort))
        }
        Pattern::Application {
            symbol,
            sort_args,
            args,
        } => {
            let sig = *scope.symbols.get(symbol.as_str()).ok_or_else(|| {
                KoreError::Validation(format!("module `{mod_name}`: undeclared symbol `{symbol}`"))
            })?;
            let split = inferred.len().saturating_sub(args.len());
            for (idx, (actual, expected_template)) in
                inferred.drain(split..).zip(sig.arg_sorts.iter()).enumerate()
            {
                let expected = instantiate_sort(expected_template, sig.sort_vars, sort_args);
                if *actual != *expected {
                    return Err(KoreError::Validation(format!(
                        "module `{mod_name}`: argument {idx} of `{symbol}` has sort `{actual}`, expected `{expected}`"
                    )));
                }
            }
            Ok(instantiate_sort(sig.result_sort, sig.sort_vars, sort_args))
        }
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
            let is_left = matches!(node, Pattern::LeftAssoc { .. });
            let sig = *scope.symbols.get(symbol.as_str()).ok_or_else(|| {
                KoreError::Validation(format!("module `{mod_name}`: undeclared symbol `{symbol}`"))
            })?;
            let split = inferred.len().saturating_sub(args.len());
            let mut arg_sorts_inferred: Vec<Cow<'a, Sort>> = inferred.drain(split..).collect();
            let s0 = instantiate_sort(&sig.arg_sorts[0], sig.sort_vars, sort_args);
            let s1 = instantiate_sort(&sig.arg_sorts[1], sig.sort_vars, sort_args);
            let sr = instantiate_sort(sig.result_sort, sig.sort_vars, sort_args);
            if arg_sorts_inferred.len() == 1 {
                // KORE associative-chain rule: a 1-operand assoc chain stands for its
                // sole operand at that operand's own sort without applying `symbol`.
                return Ok(arg_sorts_inferred.swap_remove(0));
            }
            if is_left {
                if *arg_sorts_inferred[0] != *s0 {
                    return Err(KoreError::Validation(format!(
                        "module `{mod_name}`: left-assoc argument 0 of `{symbol}` has sort `{}`, expected `{s0}`",
                        arg_sorts_inferred[0]
                    )));
                }
                if arg_sorts_inferred.len() > 2 && *sr != *s0 {
                    return Err(KoreError::Validation(format!(
                        "module `{mod_name}`: left-assoc `{symbol}` result sort `{sr}` does not match left operand sort `{s0}`"
                    )));
                }
                for (idx, actual) in arg_sorts_inferred.iter().enumerate().skip(1) {
                    if **actual != *s1 {
                        return Err(KoreError::Validation(format!(
                            "module `{mod_name}`: left-assoc argument {idx} of `{symbol}` has sort `{actual}`, expected `{s1}`"
                        )));
                    }
                }
            } else {
                let last = arg_sorts_inferred.len() - 1;
                if *arg_sorts_inferred[last] != *s1 {
                    return Err(KoreError::Validation(format!(
                        "module `{mod_name}`: right-assoc argument {last} of `{symbol}` has sort `{}`, expected `{s1}`",
                        arg_sorts_inferred[last]
                    )));
                }
                if arg_sorts_inferred.len() > 2 && *sr != *s1 {
                    return Err(KoreError::Validation(format!(
                        "module `{mod_name}`: right-assoc `{symbol}` result sort `{sr}` does not match right operand sort `{s1}`"
                    )));
                }
                for (idx, actual) in arg_sorts_inferred.iter().take(last).enumerate() {
                    if **actual != *s0 {
                        return Err(KoreError::Validation(format!(
                            "module `{mod_name}`: right-assoc argument {idx} of `{symbol}` has sort `{actual}`, expected `{s0}`"
                        )));
                    }
                }
            }
            Ok(sr)
        }
        _ => Err(KoreError::Validation(format!(
            "module `{mod_name}`: unexpected leaf on validator exit stack"
        ))),
    }
}

fn pop_sort<'a>(
    inferred: &mut Vec<Cow<'a, Sort>>,
    mod_name: &str,
) -> Result<Cow<'a, Sort>, KoreError> {
    inferred.pop().ok_or_else(|| {
        KoreError::Validation(format!(
            "module `{mod_name}`: internal validator sort stack underflow"
        ))
    })
}

fn instantiate_sort<'a>(
    template: &'a Sort,
    sort_vars: &[Identifier],
    sort_args: &'a [Sort],
) -> Cow<'a, Sort> {
    enum Work<'t> {
        Enter(&'t Sort),
        Build { name: &'t Identifier, arity: usize },
    }
    if sort_vars.is_empty() {
        return Cow::Borrowed(template);
    }
    match template {
        Sort::Variable(id) => {
            return Cow::Borrowed(
                sort_vars
                    .iter()
                    .position(|sv| sv == id)
                    .and_then(|pos| sort_args.get(pos))
                    .unwrap_or(template),
            );
        }
        Sort::Actual { args, .. } if args.is_empty() => return Cow::Borrowed(template),
        Sort::Actual { .. } => {}
    }
    let mut work = vec![Work::Enter(template)];
    let mut built: Vec<Sort> = Vec::new();
    while let Some(item) = work.pop() {
        match item {
            Work::Enter(Sort::Variable(id)) => {
                if let Some(pos) = sort_vars.iter().position(|sv| sv == id) {
                    built.push(sort_args[pos].clone());
                } else {
                    built.push(Sort::Variable(id.clone()));
                }
            }
            Work::Enter(Sort::Actual { name, args }) => {
                if args.is_empty() {
                    built.push(Sort::Actual {
                        name: name.clone(),
                        args: Box::new([]),
                    });
                } else {
                    work.push(Work::Build {
                        name,
                        arity: args.len(),
                    });
                    for arg in args.iter().rev() {
                        work.push(Work::Enter(arg));
                    }
                }
            }
            Work::Build { name, arity } => {
                let split = built.len().saturating_sub(arity);
                let args: Box<[Sort]> = built.drain(split..).collect();
                built.push(Sort::Actual {
                    name: name.clone(),
                    args,
                });
            }
        }
    }
    Cow::Owned(built.pop().unwrap_or_else(|| template.clone()))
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

#[expect(
    clippy::too_many_lines,
    reason = "single-pass structural check across all KORE pattern variants"
)]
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
        Pattern::Application {
            symbol, sort_args, ..
        } => {
            if !is_valid_symbol_id(symbol.as_str()) {
                return Err(KoreError::Validation(format!(
                    "invalid symbol name `{symbol}`"
                )));
            }
            validate_sorts_local(sort_args, sort_stack)
        }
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
            validate_sort_local(operand_sort, sort_stack)?;
            validate_sort_local(result_sort, sort_stack)
        }
    }
}

fn validate_sorts_local<'a>(
    sorts: &'a [Sort],
    sort_stack: &mut Vec<&'a Sort>,
) -> Result<(), KoreError> {
    for sort in sorts {
        validate_sort_local(sort, sort_stack)?;
    }
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal scope validation helper"
)]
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
    if sort_args.len() != sig.sort_vars.len() {
        return Err(KoreError::Validation(format!(
            "module `{mod_name}`: symbol `{symbol}` expects {} sort arguments, got {}",
            sig.sort_vars.len(),
            sort_args.len()
        )));
    }
    for sort in sort_args {
        validate_sort_in_scope(sort, scope, bound, mod_name, sort_stack)?;
    }
    if is_assoc {
        if sig.arg_sorts.len() != 2 {
            return Err(KoreError::Validation(format!(
                "module `{mod_name}`: associative symbol `{symbol}` must have arity 2, declared with {}",
                sig.arg_sorts.len()
            )));
        }
    } else if arg_count != sig.arg_sorts.len() {
        return Err(KoreError::Validation(format!(
            "module `{mod_name}`: symbol `{symbol}` expects {} arguments, got {arg_count}",
            sig.arg_sorts.len()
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
