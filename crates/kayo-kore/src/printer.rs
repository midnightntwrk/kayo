//! Iterative compact KORE 7.1.337 printer writing directly to [`fmt::Write`].

use std::fmt;

use crate::ast::{
    Attributes, Definition, Identifier, Module, Pattern, Sentence, Sort, Variable,
};
use crate::string::write_quoted_str;

/// Writes a complete KORE [`Definition`] directly to `out`.
///
/// # Errors
/// Returns [`fmt::Error`] if writing to `out` fails.
pub fn print_definition(
    definition: &Definition,
    out: &mut (impl fmt::Write + ?Sized),
) -> fmt::Result {
    let mut stack = Vec::new();
    print_attributes_with_stack(&definition.attributes, out, &mut stack)?;
    for module in &definition.modules {
        out.write_char('\n')?;
        print_module_with_stack(module, out, &mut stack)?;
    }
    Ok(())
}

/// Writes a single KORE [`Module`] directly to `out`.
///
/// # Errors
/// Returns [`fmt::Error`] if writing to `out` fails.
pub fn print_module(module: &Module, out: &mut (impl fmt::Write + ?Sized)) -> fmt::Result {
    let mut stack = Vec::new();
    print_module_with_stack(module, out, &mut stack)
}

fn print_module_with_stack<'a>(
    module: &'a Module,
    out: &mut (impl fmt::Write + ?Sized),
    stack: &mut Vec<PrintOp<'a>>,
) -> fmt::Result {
    out.write_str("module ")?;
    out.write_str(module.name.as_str())?;
    for sentence in &module.sentences {
        out.write_str("\n  ")?;
        print_sentence_with_stack(sentence, out, stack)?;
    }
    out.write_str("\nendmodule ")?;
    print_attributes_with_stack(&module.attributes, out, stack)
}

/// Writes a single KORE [`Sentence`] directly to `out`.
///
/// # Errors
/// Returns [`fmt::Error`] if writing to `out` fails.
pub fn print_sentence(sentence: &Sentence, out: &mut (impl fmt::Write + ?Sized)) -> fmt::Result {
    let mut stack = Vec::new();
    print_sentence_with_stack(sentence, out, &mut stack)
}

fn print_sentence_with_stack<'a>(
    sentence: &'a Sentence,
    out: &mut (impl fmt::Write + ?Sized),
    stack: &mut Vec<PrintOp<'a>>,
) -> fmt::Result {
    match sentence {
        Sentence::Import { module, attributes } => {
            out.write_str("import ")?;
            out.write_str(module.as_str())?;
            out.write_char(' ')?;
            print_attributes_with_stack(attributes, out, stack)
        }
        Sentence::SortDecl {
            name,
            sort_vars,
            attributes,
        } => {
            out.write_str("sort ")?;
            out.write_str(name.as_str())?;
            write_sort_vars(sort_vars, out)?;
            out.write_char(' ')?;
            print_attributes_with_stack(attributes, out, stack)
        }
        Sentence::HookedSortDecl {
            name,
            sort_vars,
            attributes,
        } => {
            out.write_str("hooked-sort ")?;
            out.write_str(name.as_str())?;
            write_sort_vars(sort_vars, out)?;
            out.write_char(' ')?;
            print_attributes_with_stack(attributes, out, stack)
        }
        Sentence::SymbolDecl {
            symbol,
            sort_vars,
            arg_sorts,
            result_sort,
            attributes,
        } => write_symbol_decl(
            "symbol ",
            symbol,
            sort_vars,
            arg_sorts,
            result_sort,
            attributes,
            out,
            stack,
        ),
        Sentence::HookedSymbolDecl {
            symbol,
            sort_vars,
            arg_sorts,
            result_sort,
            attributes,
        } => write_symbol_decl(
            "hooked-symbol ",
            symbol,
            sort_vars,
            arg_sorts,
            result_sort,
            attributes,
            out,
            stack,
        ),
        Sentence::AliasDecl {
            alias,
            sort_vars,
            arg_sorts,
            result_sort,
            left,
            right,
            attributes,
        } => {
            out.write_str("alias ")?;
            out.write_str(alias.as_str())?;
            write_sort_vars(sort_vars, out)?;
            write_sort_list('(', ')', arg_sorts, out)?;
            out.write_str(" : ")?;
            print_sort(result_sort, out)?;
            out.write_str(" where ")?;
            print_pattern_with_stack(left, out, stack)?;
            out.write_str(" := ")?;
            print_pattern_with_stack(right, out, stack)?;
            out.write_char(' ')?;
            print_attributes_with_stack(attributes, out, stack)
        }
        Sentence::Axiom {
            sort_vars,
            pattern,
            attributes,
        } => write_formula_sentence("axiom", sort_vars, pattern, attributes, out, stack),
        Sentence::Claim {
            sort_vars,
            pattern,
            attributes,
        } => write_formula_sentence("claim", sort_vars, pattern, attributes, out, stack),
    }
}

fn write_formula_sentence<'a>(
    keyword: &str,
    sort_vars: &[Identifier],
    pattern: &'a Pattern,
    attributes: &'a Attributes,
    out: &mut (impl fmt::Write + ?Sized),
    stack: &mut Vec<PrintOp<'a>>,
) -> fmt::Result {
    out.write_str(keyword)?;
    write_sort_vars(sort_vars, out)?;
    out.write_char(' ')?;
    print_pattern_with_stack(pattern, out, stack)?;
    out.write_char(' ')?;
    print_attributes_with_stack(attributes, out, stack)
}

/// Writes a bracketed [`Attributes`] list directly to `out`.
///
/// # Errors
/// Returns [`fmt::Error`] if writing to `out` fails.
pub fn print_attributes(
    attributes: &Attributes,
    out: &mut (impl fmt::Write + ?Sized),
) -> fmt::Result {
    let mut stack = Vec::new();
    print_attributes_with_stack(attributes, out, &mut stack)
}

fn print_attributes_with_stack<'a>(
    attributes: &'a Attributes,
    out: &mut (impl fmt::Write + ?Sized),
    stack: &mut Vec<PrintOp<'a>>,
) -> fmt::Result {
    out.write_char('[')?;
    for (idx, attr) in attributes.0.iter().enumerate() {
        if idx > 0 {
            out.write_str(", ")?;
        }
        print_pattern_with_stack(attr, out, stack)?;
    }
    out.write_char(']')
}

/// Writes a KORE [`Sort`] iteratively directly to `out`.
///
/// # Errors
/// Returns [`fmt::Error`] if writing to `out` fails.
pub fn print_sort(sort: &Sort, out: &mut (impl fmt::Write + ?Sized)) -> fmt::Result {
    enum SortOp<'a> {
        Sort(&'a Sort),
        Text(&'static str),
    }

    match sort {
        Sort::Variable(name) => return out.write_str(name.as_str()),
        Sort::Actual { name, args } if args.is_empty() => {
            out.write_str(name.as_str())?;
            return out.write_str("{}");
        }
        Sort::Actual { .. } => {}
    }

    let mut stack = vec![SortOp::Sort(sort)];
    while let Some(op) = stack.pop() {
        match op {
            SortOp::Text(text) => out.write_str(text)?,
            SortOp::Sort(Sort::Variable(name)) => out.write_str(name.as_str())?,
            SortOp::Sort(Sort::Actual { name, args }) => {
                out.write_str(name.as_str())?;
                if args.is_empty() {
                    out.write_str("{}")?;
                } else {
                    stack.push(SortOp::Text("}"));
                    for (idx, arg) in args.iter().enumerate().rev() {
                        stack.push(SortOp::Sort(arg));
                        if idx > 0 {
                            stack.push(SortOp::Text(", "));
                        }
                    }
                    stack.push(SortOp::Text("{"));
                }
            }
        }
    }
    Ok(())
}

/// Writes a KORE [`Pattern`] iteratively directly to `out`.
///
/// # Errors
/// Returns [`fmt::Error`] if writing to `out` fails.
pub fn print_pattern(pattern: &Pattern, out: &mut (impl fmt::Write + ?Sized)) -> fmt::Result {
    let mut stack = Vec::new();
    print_pattern_with_stack(pattern, out, &mut stack)
}

fn print_pattern_with_stack<'a>(
    pattern: &'a Pattern,
    out: &mut (impl fmt::Write + ?Sized),
    stack: &mut Vec<PrintOp<'a>>,
) -> fmt::Result {
    stack.clear();
    stack.push(PrintOp::Pattern(pattern));
    while let Some(op) = stack.pop() {
        match op {
            PrintOp::Text(text) => out.write_str(text)?,
            PrintOp::Ident(ident) => out.write_str(ident.as_str())?,
            PrintOp::Quoted(text) => write_quoted_str(text, out)?,
            PrintOp::Sort(sort) => print_sort(sort, out)?,
            PrintOp::SortList(sorts) => write_sort_list('{', '}', sorts, out)?,
            PrintOp::Variable(var) => {
                out.write_str(var.name.as_str())?;
                out.write_char(':')?;
                print_sort(&var.sort, out)?;
            }
            PrintOp::Pattern(pat) => expand_pattern_ops(pat, stack),
        }
    }
    Ok(())
}

enum PrintOp<'a> {
    Text(&'static str),
    Ident(&'a Identifier),
    Quoted(&'a str),
    Sort(&'a Sort),
    SortList(&'a [Sort]),
    Variable(&'a Variable),
    Pattern(&'a Pattern),
}

fn expand_pattern_ops<'a>(pat: &'a Pattern, stack: &mut Vec<PrintOp<'a>>) {
    match pat {
        Pattern::ElementVariable { name, sort } | Pattern::SetVariable { name, sort } => {
            stack.push(PrintOp::Sort(sort));
            stack.push(PrintOp::Text(":"));
            stack.push(PrintOp::Ident(name));
        }
        Pattern::StringLiteral(value) => stack.push(PrintOp::Quoted(value)),
        Pattern::Application {
            symbol,
            sort_args,
            args,
        } => {
            push_pattern_list(stack, "(", ")", args);
            stack.push(PrintOp::SortList(sort_args));
            stack.push(PrintOp::Ident(symbol));
        }
        Pattern::DomainValue { sort, value } => {
            stack.push(PrintOp::Text(")"));
            stack.push(PrintOp::Quoted(value));
            stack.push(PrintOp::Text("}("));
            stack.push(PrintOp::Sort(sort));
            stack.push(PrintOp::Text("\\dv{"));
        }
        Pattern::Top { sort } => push_nullary(stack, "\\top{", sort),
        Pattern::Bottom { sort } => push_nullary(stack, "\\bottom{", sort),
        Pattern::Not { sort, arg } => push_unary(stack, "\\not{", sort, arg),
        Pattern::Next { sort, arg } => push_unary(stack, "\\next{", sort, arg),
        Pattern::And { sort, args } => push_variadic(stack, "\\and{", sort, args),
        Pattern::Or { sort, args } => push_variadic(stack, "\\or{", sort, args),
        Pattern::Implies { sort, left, right } => {
            push_binary(stack, "\\implies{", sort, left, right);
        }
        Pattern::Iff { sort, left, right } => push_binary(stack, "\\iff{", sort, left, right),
        Pattern::Rewrites { sort, left, right } => {
            push_binary(stack, "\\rewrites{", sort, left, right);
        }
        Pattern::Exists {
            sort,
            variable,
            body,
        } => push_quantifier(stack, "\\exists{", sort, variable, body),
        Pattern::Forall {
            sort,
            variable,
            body,
        } => push_quantifier(stack, "\\forall{", sort, variable, body),
        Pattern::Mu { variable, body } => push_fixpoint(stack, "\\mu{}(", variable, body),
        Pattern::Nu { variable, body } => push_fixpoint(stack, "\\nu{}(", variable, body),
        Pattern::Ceil {
            operand_sort,
            result_sort,
            arg,
        } => push_unary_predicate(stack, "\\ceil{", operand_sort, result_sort, arg),
        Pattern::Floor {
            operand_sort,
            result_sort,
            arg,
        } => push_unary_predicate(stack, "\\floor{", operand_sort, result_sort, arg),
        Pattern::Equals {
            operand_sort,
            result_sort,
            left,
            right,
        } => push_binary_predicate(stack, "\\equals{", operand_sort, result_sort, left, right),
        Pattern::In {
            operand_sort,
            result_sort,
            left,
            right,
        } => push_binary_predicate(stack, "\\in{", operand_sort, result_sort, left, right),
        Pattern::LeftAssoc {
            symbol,
            sort_args,
            args,
        } => push_assoc(stack, "\\left-assoc{}(", symbol, sort_args, args),
        Pattern::RightAssoc {
            symbol,
            sort_args,
            args,
        } => push_assoc(stack, "\\right-assoc{}(", symbol, sort_args, args),
    }
}

fn push_nullary<'a>(stack: &mut Vec<PrintOp<'a>>, head: &'static str, sort: &'a Sort) {
    stack.push(PrintOp::Text("}()"));
    stack.push(PrintOp::Sort(sort));
    stack.push(PrintOp::Text(head));
}

fn push_unary<'a>(
    stack: &mut Vec<PrintOp<'a>>,
    head: &'static str,
    sort: &'a Sort,
    arg: &'a Pattern,
) {
    stack.push(PrintOp::Text(")"));
    stack.push(PrintOp::Pattern(arg));
    stack.push(PrintOp::Text("}("));
    stack.push(PrintOp::Sort(sort));
    stack.push(PrintOp::Text(head));
}

fn push_variadic<'a>(
    stack: &mut Vec<PrintOp<'a>>,
    head: &'static str,
    sort: &'a Sort,
    args: &'a [Pattern],
) {
    push_pattern_list(stack, "}(", ")", args);
    stack.push(PrintOp::Sort(sort));
    stack.push(PrintOp::Text(head));
}

fn push_binary<'a>(
    stack: &mut Vec<PrintOp<'a>>,
    head: &'static str,
    sort: &'a Sort,
    left: &'a Pattern,
    right: &'a Pattern,
) {
    stack.push(PrintOp::Text(")"));
    stack.push(PrintOp::Pattern(right));
    stack.push(PrintOp::Text(", "));
    stack.push(PrintOp::Pattern(left));
    stack.push(PrintOp::Text("}("));
    stack.push(PrintOp::Sort(sort));
    stack.push(PrintOp::Text(head));
}

fn push_quantifier<'a>(
    stack: &mut Vec<PrintOp<'a>>,
    head: &'static str,
    sort: &'a Sort,
    var: &'a Variable,
    body: &'a Pattern,
) {
    stack.push(PrintOp::Text(")"));
    stack.push(PrintOp::Pattern(body));
    stack.push(PrintOp::Text(", "));
    stack.push(PrintOp::Variable(var));
    stack.push(PrintOp::Text("}("));
    stack.push(PrintOp::Sort(sort));
    stack.push(PrintOp::Text(head));
}

fn push_fixpoint<'a>(
    stack: &mut Vec<PrintOp<'a>>,
    head: &'static str,
    var: &'a Variable,
    body: &'a Pattern,
) {
    stack.push(PrintOp::Text(")"));
    stack.push(PrintOp::Pattern(body));
    stack.push(PrintOp::Text(", "));
    stack.push(PrintOp::Variable(var));
    stack.push(PrintOp::Text(head));
}

fn push_unary_predicate<'a>(
    stack: &mut Vec<PrintOp<'a>>,
    head: &'static str,
    operand_sort: &'a Sort,
    result_sort: &'a Sort,
    arg: &'a Pattern,
) {
    stack.push(PrintOp::Text(")"));
    stack.push(PrintOp::Pattern(arg));
    stack.push(PrintOp::Text("}("));
    stack.push(PrintOp::Sort(result_sort));
    stack.push(PrintOp::Text(", "));
    stack.push(PrintOp::Sort(operand_sort));
    stack.push(PrintOp::Text(head));
}

fn push_binary_predicate<'a>(
    stack: &mut Vec<PrintOp<'a>>,
    head: &'static str,
    operand_sort: &'a Sort,
    result_sort: &'a Sort,
    left: &'a Pattern,
    right: &'a Pattern,
) {
    stack.push(PrintOp::Text(")"));
    stack.push(PrintOp::Pattern(right));
    stack.push(PrintOp::Text(", "));
    stack.push(PrintOp::Pattern(left));
    stack.push(PrintOp::Text("}("));
    stack.push(PrintOp::Sort(result_sort));
    stack.push(PrintOp::Text(", "));
    stack.push(PrintOp::Sort(operand_sort));
    stack.push(PrintOp::Text(head));
}

fn push_assoc<'a>(
    stack: &mut Vec<PrintOp<'a>>,
    head: &'static str,
    symbol: &'a Identifier,
    sort_args: &'a [Sort],
    args: &'a [Pattern],
) {
    stack.push(PrintOp::Text(")"));
    push_pattern_list(stack, "(", ")", args);
    stack.push(PrintOp::SortList(sort_args));
    stack.push(PrintOp::Ident(symbol));
    stack.push(PrintOp::Text(head));
}

fn push_pattern_list<'a>(
    stack: &mut Vec<PrintOp<'a>>,
    open: &'static str,
    close: &'static str,
    args: &'a [Pattern],
) {
    stack.push(PrintOp::Text(close));
    for (idx, arg) in args.iter().enumerate().rev() {
        stack.push(PrintOp::Pattern(arg));
        if idx > 0 {
            stack.push(PrintOp::Text(", "));
        }
    }
    stack.push(PrintOp::Text(open));
}

#[expect(clippy::too_many_arguments, reason = "mirrors KORE symbol declaration fields")]
fn write_symbol_decl<'a>(
    keyword: &str,
    symbol: &Identifier,
    sort_vars: &[Identifier],
    arg_sorts: &[Sort],
    result_sort: &Sort,
    attributes: &'a Attributes,
    out: &mut (impl fmt::Write + ?Sized),
    stack: &mut Vec<PrintOp<'a>>,
) -> fmt::Result {
    out.write_str(keyword)?;
    out.write_str(symbol.as_str())?;
    write_sort_vars(sort_vars, out)?;
    write_sort_list('(', ')', arg_sorts, out)?;
    out.write_str(" : ")?;
    print_sort(result_sort, out)?;
    out.write_char(' ')?;
    print_attributes_with_stack(attributes, out, stack)
}

fn write_sort_vars(vars: &[Identifier], out: &mut (impl fmt::Write + ?Sized)) -> fmt::Result {
    out.write_char('{')?;
    for (idx, var) in vars.iter().enumerate() {
        if idx > 0 {
            out.write_str(", ")?;
        }
        out.write_str(var.as_str())?;
    }
    out.write_char('}')
}

fn write_sort_list(
    open: char,
    close: char,
    sorts: &[Sort],
    out: &mut (impl fmt::Write + ?Sized),
) -> fmt::Result {
    out.write_char(open)?;
    for (idx, sort) in sorts.iter().enumerate() {
        if idx > 0 {
            out.write_str(", ")?;
        }
        print_sort(sort, out)?;
    }
    out.write_char(close)
}

impl Definition {
    /// Renders this definition into compact textual KORE.
    #[must_use]
    pub fn to_kore_string(&self) -> String {
        let mut out = String::new();
        let _ = print_definition(self, &mut out);
        out
    }
}

impl Module {
    /// Renders this module into compact textual KORE.
    #[must_use]
    pub fn to_kore_string(&self) -> String {
        let mut out = String::new();
        let _ = print_module(self, &mut out);
        out
    }
}

impl Sentence {
    /// Renders this sentence into compact textual KORE.
    #[must_use]
    pub fn to_kore_string(&self) -> String {
        let mut out = String::new();
        let _ = print_sentence(self, &mut out);
        out
    }
}

impl Pattern {
    /// Renders this pattern into compact textual KORE.
    #[must_use]
    pub fn to_kore_string(&self) -> String {
        let mut out = String::new();
        let _ = print_pattern(self, &mut out);
        out
    }
}

impl Sort {
    /// Renders this sort into compact textual KORE.
    #[must_use]
    pub fn to_kore_string(&self) -> String {
        let mut out = String::new();
        let _ = print_sort(self, &mut out);
        out
    }
}

impl Attributes {
    /// Renders this attribute list into compact textual KORE.
    #[must_use]
    pub fn to_kore_string(&self) -> String {
        let mut out = String::new();
        let _ = print_attributes(self, &mut out);
        out
    }
}

impl fmt::Display for Definition {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        print_definition(self, f)
    }
}

impl fmt::Display for Module {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        print_module(self, f)
    }
}

impl fmt::Display for Sentence {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        print_sentence(self, f)
    }
}

impl fmt::Display for Pattern {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        print_pattern(self, f)
    }
}

impl fmt::Display for Sort {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        print_sort(self, f)
    }
}

impl fmt::Display for Attributes {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        print_attributes(self, f)
    }
}

#[cfg(test)]
mod tests {
    use crate::{
        Attributes, Definition, Identifier, Module, Pattern, Sentence, Sort, parse_definition,
        parse_pattern, print_definition, print_pattern,
    };

    #[test]
    fn printer_emits_strictly_printable_ascii_for_control_and_non_ascii_strings() {
        let mut payload = String::new();
        for code in 0x00_u32..=0xFF {
            if let Some(ch) = char::from_u32(code) {
                payload.push(ch);
            }
        }
        for code in [
            0x0100_u32,
            0x03B1,
            0x2603,
            0xD7FF,
            0xE000,
            0xFFFD,
            0xFFFF,
            0x0001_0000,
            0x0001_F600,
            0x0010_FFFF,
        ] {
            if let Some(ch) = char::from_u32(code) {
                payload.push(ch);
            }
        }

        let pat = Pattern::DomainValue {
            sort: Sort::concrete("SortString"),
            value: payload.clone(),
        };
        let mut printed_pat = String::new();
        print_pattern(&pat, &mut printed_pat).expect("pattern prints");
        assert!(
            printed_pat
                .bytes()
                .all(|b| (0x20..=0x7E).contains(&b)),
            "printed pattern must be strictly printable ASCII: {printed_pat}"
        );
        let reparsed_pat = parse_pattern(&printed_pat).expect("printed pattern reparses");
        assert_eq!(pat, reparsed_pat);

        let def = Definition {
            attributes: Attributes(vec![Pattern::Application {
                symbol: Identifier::new("label"),
                sort_args: Box::new([]),
                args: Box::new([Pattern::StringLiteral(payload.clone())]),
            }]),
            modules: vec![Module {
                name: Identifier::new("STRTEST"),
                sentences: vec![
                    Sentence::SortDecl {
                        name: Identifier::new("SortString"),
                        sort_vars: Box::new([]),
                        attributes: Attributes::new(),
                    },
                    Sentence::Axiom {
                        sort_vars: Box::new([]),
                        pattern: Box::new(pat),
                        attributes: Attributes::new(),
                    },
                ],
                attributes: Attributes::new(),
            }],
        };

        let mut printed_def = String::new();
        print_definition(&def, &mut printed_def).expect("definition prints");
        assert!(
            printed_def
                .bytes()
                .all(|b| b == b'\n' || (0x20..=0x7E).contains(&b)),
            "printed definition must contain only printable ASCII and layout newlines"
        );
        let reparsed_def = parse_definition(&printed_def).expect("printed definition reparses");
        assert_eq!(def, reparsed_def);
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn round_trip_kore_file(path: &std::path::Path) -> Result<bool, String> {
        let source = std::fs::read_to_string(path).expect("kore file readable");
        let is_start = path.file_name().is_some_and(|name| name == "start.kore");
        if is_start {
            match parse_pattern(&source) {
                Ok(pat) => {
                    let printed = pat.to_kore_string();
                    assert!(
                        printed.bytes().all(|b| (0x20..=0x7E).contains(&b)),
                        "non-ASCII/control output on {}",
                        path.display()
                    );
                    let reparsed = parse_pattern(&printed).unwrap_or_else(|err| {
                        panic!("reparse failed on printed {}: {err}", path.display())
                    });
                    assert_eq!(pat, reparsed, "pattern round-trip mismatch on {}", path.display());
                    Ok(true)
                }
                Err(err) => Err(err.to_string()),
            }
        } else {
            match parse_definition(&source) {
                Ok(def) => {
                    let printed = def.to_kore_string();
                    assert!(
                        printed
                            .bytes()
                            .all(|b| b == b'\n' || (0x20..=0x7E).contains(&b)),
                        "non-ASCII/control output on {}",
                        path.display()
                    );
                    let reparsed = parse_definition(&printed).unwrap_or_else(|err| {
                        panic!("reparse failed on printed {}: {err}", path.display())
                    });
                    assert_eq!(
                        def,
                        reparsed,
                        "definition round-trip mismatch on {}",
                        path.display()
                    );
                    Ok(false)
                }
                Err(err) => Err(err.to_string()),
            }
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn corpus_parseable_kore_files_round_trip_cleanly() {
        let base = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../semantics/kore");
        if !base.exists() {
            return;
        }

        let mut defs_roundtripped = 0_usize;
        let mut pats_roundtripped = 0_usize;
        let mut unparseable = 0_usize;

        for sub in ["controls", "texts", "malformed"] {
            let root = base.join(sub);
            if !root.exists() {
                continue;
            }
            let mut entries: Vec<_> = std::fs::read_dir(&root)
                .expect("corpus subdir readable")
                .filter_map(Result::ok)
                .map(|e| e.path())
                .filter(|p| p.is_dir())
                .collect();
            entries.sort();

            for case_dir in entries {
                let mut files: Vec<_> = std::fs::read_dir(&case_dir)
                    .expect("case dir readable")
                    .filter_map(Result::ok)
                    .map(|e| e.path())
                    .filter(|p| p.is_file() && p.extension().is_some_and(|ext| ext == "kore"))
                    .collect();
                files.sort();

                for path in files {
                    match round_trip_kore_file(&path) {
                        Ok(true) => pats_roundtripped += 1,
                        Ok(false) => defs_roundtripped += 1,
                        Err(_) => unparseable += 1,
                    }
                }
            }
        }

        assert!(
            defs_roundtripped > 2000,
            "expected >2000 parseable definitions, got {defs_roundtripped}"
        );
        assert!(
            pats_roundtripped > 2000,
            "expected >2000 parseable start patterns, got {pats_roundtripped}"
        );
        assert!(unparseable > 0);
    }
}
