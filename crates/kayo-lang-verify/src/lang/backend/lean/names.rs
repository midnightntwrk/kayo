//! Lean names of the declarations that a program imports from the Lean packages of its
//! dependencies.
//!
//! The canonical name of a declaration depends on the program that contains it: `helper` of the
//! module `util` is `helper_m4util` where its package is the root, and `helper_p7lib_pkg4util`
//! where the package is a dependency that shares the spelling with another module.
//! So an imported declaration is identified by its package, module, namespace and source name, and
//! each identifier derived from it here is mapped to the one that its library declares.
//! [`Emitted`] records from which declaration, and how, the backend derived an identifier: the
//! spelling alone does not tell, since `kayo_go_step` can belong to `go` and to `go_step`.

use super::audit::{self, DECLARATION_KEYWORDS};
use super::lean_ident;
use super::project::backend_error;
use crate::lang::ast::DeclKey;
use crate::lang::core_ir::{CoreProgram, DeclNamespace as Ns};
use crate::lang::span::LangError;
use serde_json::Value;
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

/// Identity of a declaration inside its package: module, namespace and source name.
pub(super) type LocalKey = (String, Ns, String);

/// Canonical names of the declarations of the package `package` in `core`.
pub(super) fn package_names(core: &CoreProgram, package: &str) -> BTreeMap<LocalKey, String> {
    core.digest_table()
        .qual_keys
        .iter()
        .filter(|(_, owner)| owner.pkg == package)
        .map(|((ns, name), owner)| {
            let source = core.decl_modules.source_name(name).into_owned();
            ((owner.module.clone(), *ns, source), name.clone())
        })
        .collect()
}

/// A lexical element of Lean source.
#[derive(Clone, Copy)]
enum Token<'t> {
    /// First component of an identifier, without `«»`.
    Head(&'t str),
    /// Later component of an identifier, or a component after a leading dot.
    Part(&'t str),
    /// Literal of the type `String`, with its quotes.
    Str(&'t str),
    Other,
}

/// Call `visit` on each token of `src` with its text. The texts concatenate to `src`.
fn tokens<'t>(src: &'t str, mut visit: impl FnMut(Token<'t>, &'t str)) {
    let mut at = 0;
    let mut after_dot = false;
    while let Some(first) = src[at..].chars().next() {
        let rest = &src[at..];
        let ident = |rest: &str| {
            rest.char_indices()
                .find(|&(_, c)| !audit::lean_ident_char(c))
                .map_or(rest.len(), |(end, _)| end)
        };
        let (token, len) = if rest.starts_with("--") {
            (Token::Other, rest.find('\n').unwrap_or(rest.len()))
        } else if first == '"' {
            let len = audit::string_len(rest);
            (Token::Str(&rest[..len]), len)
        } else if first == '«' {
            let end = rest.find('»').unwrap_or(rest.len());
            let len = rest.len().min(end + '»'.len_utf8());
            (Token::Head(&rest['«'.len_utf8()..end]), len)
        } else if audit::lean_ident_first(first) {
            let len = ident(rest);
            (Token::Head(&rest[..len]), len)
        } else if first.is_ascii_digit() {
            (Token::Other, ident(rest))
        } else if first == '\''
            && let Some(len) = audit::char_literal_len(rest)
        {
            (Token::Other, len)
        } else {
            (Token::Other, first.len_utf8())
        };
        let text = &rest[..len];
        match token {
            Token::Head(name) if after_dot => visit(Token::Part(name), text),
            _ => visit(token, text),
        }
        after_dot = first == '.';
        at += len;
    }
}

/// Names that a Lean source declares outside the namespaces that it opens.
#[derive(Debug, Default)]
pub(super) struct Declared {
    /// First components of the names of its declarations, and the namespaces.
    pub idents: BTreeSet<String>,
    /// Names after `|`, which include every constructor.
    alternatives: BTreeSet<String>,
}

/// Names that the Lean source `src` declares.
pub(super) fn declared(src: &str) -> Declared {
    #[derive(PartialEq)]
    enum After {
        Declaration,
        Namespace,
        End,
        Bar,
        Other,
    }
    let mut out = Declared::default();
    let mut after = After::Other;
    let mut namespaces: Vec<&str> = Vec::new();
    tokens(src, |token, text| {
        if let Token::Head(name) = token {
            let inside = !namespaces.is_empty();
            match after {
                After::Declaration if !inside => {
                    out.idents.insert(name.to_owned());
                }
                After::Bar if !inside => {
                    out.alternatives.insert(name.to_owned());
                }
                After::Namespace => {
                    if !inside {
                        out.idents.insert(name.to_owned());
                    }
                    namespaces.push(name);
                }
                After::End if namespaces.last() == Some(&name) => {
                    namespaces.pop();
                }
                _ => {}
            }
            let named = matches!(after, After::Declaration | After::Namespace);
            after = match name {
                _ if named => After::Other,
                "namespace" => After::Namespace,
                "end" => After::End,
                name if DECLARATION_KEYWORDS.contains(&name) => After::Declaration,
                _ => After::Other,
            };
        } else if !text.trim().is_empty() {
            after = if text == "|" { After::Bar } else { After::Other };
        }
    });
    out
}

/// How the backend derives an identifier from the canonical name of a declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Role {
    prefix: &'static str,
    suffix: Cow<'static, str>,
}

impl Role {
    fn ident(&self, name: &str) -> String {
        format!("{}{name}{}", self.prefix, self.suffix)
    }
}

/// Declaration from which the backend derived an identifier.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Origin {
    Declaration(DeclKey, Role),
    /// The identifier is a part of the backend, whatever the program declares.
    Fixed,
}

/// Prefix and suffix of the identifiers of one kind of declaration.
pub(super) type Roles = &'static [(&'static str, &'static str)];

pub(super) const TYPE: Roles =
    &[("", ""), ("__kayo_tag_", ""), ("__kayo_cmp_", ""), ("__kayo_canon_", "")];
pub(super) const CONSTANT: Roles = &[("", ""), ("__kayo_const_", "_eq")];
pub(super) const FUNCTION: Roles = &[
    ("__kayo_fn_", ""),
    ("__kayo_fn_", "_fuel"),
    ("__kayo_checked_", ""),
    ("__kayo_checked_", "_fuel"),
    ("__kayo_worker_", ""),
    ("__kayo_worker_", "_fuel"),
];
/// Function of a structurally recursive group.
pub(super) const STRUCTURAL: Roles =
    &[("__kayo_fn_", ""), ("__kayo_checked_", ""), ("kayo_", "_mutual_induct")];
/// Function of a group that a dispatcher with fuel runs.
pub(super) const DISPATCHED: Roles = &[
    ("__kayo_fn_", ""),
    ("__kayo_fn_", "_fuel"),
    ("__kayo_worker_", ""),
    ("__kayo_req_", ""),
    ("__kayo_body_", ""),
    ("kayo_", "In"),
    ("kayo_", "Out"),
    ("kayo_", "_body"),
    ("kayo_", "_step"),
    ("kayo_", "_step_eq"),
    ("kayo_", "_fuel_mono"),
];
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum Equation {
    Zero,
    RawSucc,
    Succ,
    Dispatch,
    ReturnTag,
    RequestEval,
    RequestRun,
}

impl Equation {
    pub(super) fn include(self, selected: &mut BTreeSet<Self>) {
        if !selected.insert(self) {
            return;
        }
        match self {
            Self::Zero | Self::RawSucc => (),
            Self::Succ => Self::RawSucc.include(selected),
            Self::Dispatch => Self::Succ.include(selected),
            Self::ReturnTag | Self::RequestEval => Self::Dispatch.include(selected),
            Self::RequestRun => Self::RequestEval.include(selected),
        }
    }
}

/// Equations of a function of a group that a dispatcher with fuel runs.
pub(super) const DISPATCH_EQUATIONS: Roles = &[
    ("", "_zero"),
    ("", "_raw_succ"),
    ("", "_succ"),
    ("", "_dispatch"),
    ("", "_return_tag"),
    ("", "_request_eval"),
    ("", "_request_run"),
];
pub(super) const LAW: Roles = &[("__kayo_law_", ""), ("__kayo_law_", "_fuel"), ("law_", "")];
pub(super) const GRAMMAR: Roles = &[
    ("", "LR"),
    ("__kayo_fn_", "_highlight"),
    ("__kayo_fn_", "_lex"),
    ("__kayo_fn_", "_parse"),
    ("__kayo_fn_", "_parse_str"),
    ("__kayo_fn_", "_parse_checked"),
    ("__kayo_fn_", "_parse_str_checked"),
];
pub(super) const MAPPING: Roles = &[
    ("", ""),
    ("", "_encode_decode_canonical"),
    ("", "_decode"),
    ("", "_encode"),
    ("", "_roundtrip"),
    ("", "_decode_encode_roundtrip"),
    ("", "_well_formed"),
];
/// Constructors of the calls and results of a dispatcher.
const DISPATCH_CONSTRUCTORS: [&str; 2] = ["call_", "ret_"];

/// The origins of the identifiers that a program declares in Lean.
#[derive(Debug, Default)]
pub(super) struct Emitted {
    idents: BTreeMap<String, Origin>,
    constructors: BTreeMap<String, Origin>,
    /// Identifiers with more than one origin.
    ambiguous: BTreeSet<String>,
}

impl Emitted {
    /// Record the identifiers of `text`, which the backend emitted for the declaration `key`
    /// alone or together with others, that `key` has in one of `roles`.
    ///
    /// A generated operation of the declaration has its suffix in `operation`.
    pub fn record(&mut self, text: &Declared, key: &DeclKey, operation: &str, roles: Roles) {
        let origin = |prefix, suffix: &str| {
            let suffix = Cow::Owned(format!("{operation}{suffix}"));
            let role = Role { prefix, suffix };
            (role.ident(&key.1), Origin::Declaration(key.clone(), role))
        };
        for (prefix, suffix) in roles {
            let (ident, origin) = origin(prefix, suffix);
            if text.idents.contains(&ident) {
                Self::add(&mut self.idents, &mut self.ambiguous, ident, origin);
            }
        }
        if roles == TYPE {
            for prefix in ["__kayo_cmp_", "__kayo_canon_"] {
                for at in 0.. {
                    let (ident, nested) = origin(prefix, &format!("_nested{at}"));
                    if !text.idents.contains(&ident) {
                        break;
                    }
                    Self::add(&mut self.idents, &mut self.ambiguous, ident, nested);
                    let (ident, entries) = origin(prefix, &format!("_nested{at}_entries"));
                    if text.idents.contains(&ident) {
                        Self::add(&mut self.idents, &mut self.ambiguous, ident, entries);
                    }
                }
            }
        }
        if roles == DISPATCHED {
            for prefix in DISPATCH_CONSTRUCTORS {
                let (ident, origin) = origin(prefix, "");
                if text.alternatives.contains(&ident) {
                    Self::add(&mut self.constructors, &mut self.ambiguous, ident, origin);
                }
            }
        }
    }

    /// Record the identifiers of `text`, which does not depend on the names of the program.
    pub fn record_fixed(&mut self, text: &str) {
        for ident in declared(text).idents {
            Self::add(&mut self.idents, &mut self.ambiguous, ident, Origin::Fixed);
        }
    }

    fn add(
        table: &mut BTreeMap<String, Origin>,
        ambiguous: &mut BTreeSet<String>,
        ident: String,
        origin: Origin,
    ) {
        if table.get(&ident).is_some_and(|other| *other != origin) {
            ambiguous.insert(ident);
        } else {
            table.insert(ident, origin);
        }
    }
}

/// Heads of canonical value strings that name a type.
const CANONICAL_HEADS: [&str; 3] = ["\"ctor(", "\"struct(", "\"ctor_struct("];

/// Identifier that an imported library declares.
#[derive(Debug, PartialEq, Eq)]
struct Target {
    /// Namespace of the library.
    namespace: String,
    name: String,
    /// The unqualified name can also denote a declaration of another imported library.
    ambiguous: bool,
}

/// What an imported library declares.
pub(super) struct Exports<'e> {
    pub namespace: String,
    pub names: &'e BTreeMap<LocalKey, String>,
    pub emitted: &'e Emitted,
}

/// Library identifiers by the identifiers that this program derives for the same declarations.
#[derive(Debug, Default)]
pub(super) struct ImportedNames {
    idents: BTreeMap<String, Target>,
    /// Constructors that have another name in the library.
    constructors: BTreeMap<String, String>,
}

impl Exports<'_> {
    /// Identifier that the library declares for the declaration and the role of `origin`, whose
    /// declaration has the identity `local`.
    fn counterpart(
        &self,
        ident: &str,
        origin: &Origin,
        local: Option<&LocalKey>,
        table: impl Fn(&Emitted) -> &BTreeMap<String, Origin>,
    ) -> Option<String> {
        let (name, expected) = match origin {
            Origin::Declaration((ns, here), role) => {
                let there = local.map_or(Some(here), |local| self.names.get(local))?;
                let key = (*ns, there.clone());
                (role.ident(there), Origin::Declaration(key, role.clone()))
            }
            Origin::Fixed => (ident.to_owned(), Origin::Fixed),
        };
        let found = table(self.emitted).get(&name) == Some(&expected);
        (found && !self.emitted.ambiguous.contains(&name)).then_some(name)
    }
}

impl ImportedNames {
    /// Map the identifiers that `text` declares for an imported module to those of its library.
    /// `emitted` has the origins of the identifiers of this program, where the declarations of the
    /// package have the canonical names `here`.
    ///
    /// # Errors
    /// Returns an identifier without a single origin, and one whose declaration has no identifier
    /// of the same role in the library.
    pub fn insert(
        &mut self,
        text: &str,
        emitted: &Emitted,
        here: &BTreeMap<LocalKey, String>,
        exports: &Exports<'_>,
        others: &[&Emitted],
    ) -> Result<(), String> {
        let locals: BTreeMap<(Ns, &str), &LocalKey> =
            here.iter().map(|(local, name)| ((local.1, name.as_str()), local)).collect();
        let local = |origin: &Origin| match origin {
            Origin::Declaration((ns, name), _) => locals.get(&(*ns, name.as_str())).copied(),
            Origin::Fixed => None,
        };
        let declared = declared(text);
        for name in declared.alternatives {
            // The other alternatives are source names, which are the same in the library.
            let Some(origin) = emitted.constructors.get(&name) else {
                continue;
            };
            let other = exports
                .counterpart(&name, origin, local(origin), |emitted| &emitted.constructors)
                .filter(|_| !emitted.ambiguous.contains(&name))
                .ok_or_else(|| name.clone())?;
            if other != name {
                self.constructors.insert(name, other);
            }
        }
        for ident in declared.idents {
            let name = emitted
                .idents
                .get(&ident)
                .filter(|_| !emitted.ambiguous.contains(&ident))
                .and_then(|origin| {
                    exports.counterpart(&ident, origin, local(origin), |emitted| &emitted.idents)
                })
                .ok_or_else(|| ident.clone())?;
            let target = Target {
                namespace: exports.namespace.clone(),
                ambiguous: others.iter().any(|other| other.idents.contains_key(&name)),
                name,
            };
            self.idents.insert(ident, target);
        }
        Ok(())
    }

    /// `text` of an imported module as its library spells it, without namespaces.
    pub fn respell(&self, text: &str) -> String {
        let mut out = String::with_capacity(text.len());
        tokens(text, |token, raw| match token {
            Token::Head(name) if let Some(target) = self.idents.get(name) => {
                out.push_str(&lean_ident(&target.name));
            }
            Token::Head(name) | Token::Part(name)
                if let Some(other) = self.constructors.get(name) =>
            {
                out.push_str(other);
            }
            Token::Str(literal) => {
                let head = CANONICAL_HEADS.iter().find_map(|head| {
                    let body = literal.strip_prefix(head)?;
                    let end = body.find(|c| !audit::lean_ident_char(c))?;
                    let target = self.idents.get(&body[..end])?;
                    Some(format!("{head}{}{}", target.name, &body[end..]))
                });
                out.push_str(head.as_deref().unwrap_or(raw));
            }
            _ => out.push_str(raw),
        });
        out
    }

    /// `text` of this program with each reference to an imported declaration that its unqualified
    /// name here does not denote replaced by the qualified name in the library.
    ///
    /// # Errors
    /// Returns an identifier that `binders` or this program also uses for something else.
    pub fn qualify(&self, text: &str, binders: &Binders<'_>) -> Result<String, String> {
        let mut out = String::with_capacity(text.len());
        let mut clash = None;
        tokens(text, |token, raw| {
            if let Token::Head(name) = token
                && let Some(target) = self.idents.get(name)
                && (target.name != name || target.ambiguous)
            {
                if binders.contains(name) {
                    clash = Some(name.to_owned());
                }
                out.push_str(&target.namespace);
                out.push('.');
                out.push_str(&lean_ident(&target.name));
            } else if let Token::Part(name) = token
                && let Some(other) = self.constructors.get(name)
            {
                out.push_str(other);
            } else {
                out.push_str(raw);
            }
        });
        clash.map_or(Ok(out), Err)
    }

    /// Qualified name of the imported declaration that has the identifier `name` here.
    pub fn target(&self, name: &str) -> Option<String> {
        let target = self.idents.get(name)?;
        Some(format!("{}.{}", target.namespace, target.name))
    }

    /// First imported identifier that `declared` also contains.
    pub fn redeclared<'d>(&self, declared: &'d BTreeSet<String>) -> Option<&'d String> {
        declared.iter().find(|name| self.idents.contains_key(*name))
    }
}

/// Local names of a program: variables, fields and generic parameters.
///
/// The emitted text gives them their source spelling, so a reference to an imported declaration of
/// the same spelling cannot be told from them.
pub(super) struct Binders<'c> {
    core: &'c CoreProgram,
    names: std::cell::OnceCell<BTreeSet<String>>,
}

impl<'c> Binders<'c> {
    pub const fn new(core: &'c CoreProgram) -> Self {
        Self {
            core,
            names: std::cell::OnceCell::new(),
        }
    }

    fn contains(&self, name: &str) -> bool {
        self.names
            .get_or_init(|| {
                let mut names = BTreeSet::new();
                // A program that does not serialize would lack names, so every name is then local.
                let Ok(Value::Object(tables)) = serde_json::to_value(&**self.core) else {
                    return BTreeSet::from([String::new()]);
                };
                // The entries of a table are declarations, whose own names are not local.
                for entry in tables.values().filter_map(Value::as_array).flatten() {
                    let parts = entry.as_object().into_iter().flat_map(|fields| fields.values());
                    parts.for_each(|part| binders(part, &mut names));
                }
                names
            })
            .iter()
            .any(|local| local.is_empty() || local == name)
    }
}

fn binders(value: &Value, out: &mut BTreeSet<String>) {
    match value {
        Value::Array(items) => items.iter().for_each(|item| binders(item, out)),
        Value::Object(fields) => {
            let binds = ["ty", "abi_bound", "min"].iter().any(|key| fields.contains_key(*key));
            for (key, field) in fields {
                if let Value::String(name) = field
                    && (key == "name_hint" || (key == "name" && binds))
                {
                    out.insert(name.clone());
                }
                binders(field, out);
            }
        }
        _ => {}
    }
}

/// Lines of `text` without the namespaces of the imported libraries.
pub(super) fn unqualified_lines(text: &str, namespaces: &BTreeSet<String>) -> BTreeSet<String> {
    // `KayoSpec` is a prefix of every other namespace, so the longer ones come first.
    let text = namespaces.iter().rev().fold(text.to_owned(), |text, ns| {
        let mut out = String::with_capacity(text.len());
        let mut rest = text.as_str();
        let prefix = format!("{ns}.");
        while let Some(at) = rest.find(&prefix) {
            out.push_str(&rest[..at]);
            rest = &rest[at + prefix.len()..];
        }
        out.push_str(rest);
        out
    });
    text.lines().map(str::to_owned).collect()
}

pub(super) fn clash(name: &str) -> LangError {
    backend_error(&format!(
        "`{name}` denotes a declaration of an imported Lean package and also a declaration, \
         variable, field or type parameter here; rename one of them"
    ))
}

#[cfg(test)]
#[expect(clippy::unwrap_used, reason = "test fixtures assert expected success directly")]
mod tests {
    use super::*;

    #[test]
    fn tokens_partition_the_source_and_find_declared_names() {
        let src = "@[expose] def __kayo_fn_a (x : Int) : Int := (x).a -- def b\n\
                   structure «to» where\n  c : Char := '\"'\n\
                   instance : Repr «to» := ⟨\"def d\"⟩\ntheorem T.e : 0x1f = 31 := rfl\n";
        let mut joined = String::new();
        tokens(src, |_, text| joined.push_str(text));
        assert_eq!(joined, src);
        let expected = ["T", "__kayo_fn_a", "to"].map(str::to_owned);
        assert_eq!(declared(src).idents, BTreeSet::from(expected));
    }

    #[test]
    fn references_take_the_name_that_the_library_declares() {
        let key = |ns, name: &str| ("util".to_owned(), ns, name.to_owned());
        let here = BTreeMap::from([
            (key(Ns::Value, "helper"), "helper_p3lib4util".to_owned()),
            (key(Ns::Constant, "LIMIT"), "LIMIT".to_owned()),
            (key(Ns::Type, "Mode"), "Mode".to_owned()),
        ]);
        let names = BTreeMap::from([
            (key(Ns::Value, "helper"), "helper_m4util".to_owned()),
            (key(Ns::Constant, "LIMIT"), "LIMIT_m4util".to_owned()),
            (key(Ns::Type, "Mode"), "Mode".to_owned()),
        ]);
        let emitted = |text: &str, names: &BTreeMap<LocalKey, String>| {
            let mut emitted = Emitted::default();
            for ((_, ns, _), name) in names {
                let roles: &[Roles] = match ns {
                    Ns::Value => &[DISPATCHED, DISPATCH_EQUATIONS],
                    Ns::Constant => &[CONSTANT],
                    _ => &[TYPE],
                };
                for roles in roles {
                    emitted.record(&declared(text), &(*ns, name.clone()), "", roles);
                }
            }
            emitted
        };
        let library = "inductive kayo_helper_m4utilOut where\n  | ret_helper_m4util : Int\n\
                       def __kayo_fn_helper_m4util := 1\ntheorem helper_m4util_zero := 1\n\
                       def LIMIT := 9\ndef LIMIT_m4util := 1\ninductive Mode where\n";
        let exports = Exports {
            namespace: "KayoSpec.Lib".to_owned(),
            names: &names,
            emitted: &emitted(library, &names),
        };
        let text = "inductive kayo_helper_p3lib4utilOut where\n  | ret_helper_p3lib4util : Int\n\
                    def __kayo_fn_helper_p3lib4util := 1\ntheorem helper_p3lib4util_zero := 1\n\
                    def LIMIT := 1\ninductive Mode where\n  | On => \"ctor(Mode::On\"\n";
        let mut imported = ImportedNames::default();
        imported.insert(text, &emitted(text, &here), &here, &exports, &[]).unwrap();
        assert_eq!(
            imported.respell("def LIMIT := helper_p3lib4util_zero (x).LIMIT \"LIMIT\""),
            "def LIMIT_m4util := helper_m4util_zero (x).LIMIT \"LIMIT\""
        );
        assert_eq!(
            imported.respell("  | ret_helper_p3lib4util : kayo_helper_p3lib4utilOut"),
            "  | ret_helper_m4util : kayo_helper_m4utilOut"
        );
        let core = crate::lang::elaborate_spec("fn f(n: Int) -> Int { n }").unwrap();
        assert_eq!(
            imported
                .qualify("kayo_helper_p3lib4utilOut.ret_helper_p3lib4util", &Binders::new(&core))
                .unwrap(),
            "KayoSpec.Lib.kayo_helper_m4utilOut.ret_helper_m4util"
        );
        assert_eq!(
            imported
                .qualify("__kayo_fn_helper_p3lib4util LIMIT Mode.On", &Binders::new(&core))
                .unwrap(),
            "KayoSpec.Lib.__kayo_fn_helper_m4util KayoSpec.Lib.LIMIT_m4util Mode.On"
        );
        for shadow in [
            "fn f(LIMIT: Int) -> Int { LIMIT }",
            "fn f(n: Int) -> Int { let LIMIT = n; LIMIT }",
            "struct S { LIMIT: Int }",
        ] {
            let core = crate::lang::elaborate_spec(shadow).unwrap();
            let clash = imported.qualify("LIMIT", &Binders::new(&core)).unwrap_err();
            assert_eq!(clash, "LIMIT", "{shadow}");
        }

        let mut other = ImportedNames::default();
        let elsewhere = emitted("inductive Mode where\n", &here);
        other.insert(text, &emitted(text, &here), &here, &exports, &[&elsewhere]).unwrap();
        let core = crate::lang::elaborate_spec("fn f(n: Int) -> Int { n }").unwrap();
        assert_eq!(
            other.qualify("Mode.On", &Binders::new(&core)).unwrap(),
            "KayoSpec.Lib.Mode.On"
        );

        // The library has another declaration under the identifier used here.
        let text = "def LIMIT := 1\n";
        let hidden = Exports {
            emitted: &emitted("def LIMIT := 9\n", &names),
            ..exports
        };
        let missing = ImportedNames::default()
            .insert(text, &emitted(text, &here), &here, &hidden, &[])
            .unwrap_err();
        assert_eq!(missing, "LIMIT");
    }

    #[test]
    fn an_identifier_belongs_to_the_declaration_that_emitted_it() {
        let key = |name: &str| ("util".to_owned(), Ns::Value, name.to_owned());
        let names = |go: &str| {
            BTreeMap::from([
                (key("go"), go.to_owned()),
                (key("step"), "step".to_owned()),
            ])
        };
        let source = |go: &str| {
            format!("def kayo_{go}_step := 1\ndef __kayo_fn_{go} := 1\ndef __kayo_fn_step := 1\n")
        };
        let emitted = |go: &str| {
            let mut emitted = Emitted::default();
            let text = declared(&source(go));
            emitted.record(&text, &(Ns::Value, go.to_owned()), "", DISPATCHED);
            emitted.record(&text, &(Ns::Value, "step".to_owned()), "", FUNCTION);
            emitted
        };
        let exports = Exports {
            namespace: "KayoSpec.Lib".to_owned(),
            names: &names("go_m4util"),
            emitted: &emitted("go_m4util"),
        };
        let mut imported = ImportedNames::default();
        imported.insert(&source("go"), &emitted("go"), &names("go"), &exports, &[]).unwrap();
        assert_eq!(imported.respell(&source("go")), source("go_m4util"));

        // An identifier that nothing recorded, or that two declarations claim, is refused.
        let mut twice = emitted("go");
        let unknown = ImportedNames::default()
            .insert("def stray := 1\n", &twice, &names("go"), &exports, &[])
            .unwrap_err();
        assert_eq!(unknown, "stray");
        let text = declared("def go_raw_succ := 1\n");
        for name in ["go", "go_raw"] {
            twice.record(&text, &(Ns::Value, name.to_owned()), "", DISPATCH_EQUATIONS);
        }
        let shared = ImportedNames::default()
            .insert("def go_raw_succ := 1\n", &twice, &names("go"), &exports, &[])
            .unwrap_err();
        assert_eq!(shared, "go_raw_succ");
    }

    #[test]
    fn names_inside_a_namespace_are_not_declared_outside_it() {
        let src = "namespace GLR\ndef choose := 1\nmutual\ninductive V where\n  | a\nend\nend GLR\ndef f := 1\n";
        let found = declared(src);
        assert_eq!(found.idents, BTreeSet::from(["GLR", "f"].map(str::to_owned)));
        assert!(found.alternatives.is_empty());
    }

    #[test]
    fn library_lines_lose_every_imported_namespace() {
        let namespaces = BTreeSet::from(["KayoSpec".to_owned(), "KayoSpec.Lib".to_owned()]);
        assert_eq!(
            unqualified_lines("KayoSpec.Lib.f (KayoSpec.g x)", &namespaces),
            BTreeSet::from(["f (g x)".to_owned()])
        );
    }
}
