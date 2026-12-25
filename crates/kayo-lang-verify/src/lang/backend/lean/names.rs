//! Lean names of the declarations that a program imports from the Lean packages of its
//! dependencies.
//!
//! The canonical name of a declaration depends on the program that contains it: `helper` of the
//! module `util` is `helper_m4util` where its package is the root, and `helper_p7lib_pkg4util`
//! where the package is a dependency that shares the spelling with another module.
//! So an imported declaration is identified by its package, module, namespace and source name, and
//! each identifier derived from it here is mapped to the one that its library declares.

use super::audit::{self, DECLARATION_KEYWORDS};
use super::lean_ident;
use super::project::backend_error;
use crate::lang::core_ir::CoreProgram;
use crate::lang::span::LangError;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

/// Identity of a declaration inside its package: module, namespace and source name.
pub(super) type LocalKey = (String, crate::lang::core_ir::DeclNamespace, String);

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

/// Names that a Lean source declares.
#[derive(Debug, Default)]
pub(super) struct Declared {
    /// First components of the names of its declarations.
    pub idents: BTreeSet<String>,
    /// Names after `|`, which include every constructor.
    pub alternatives: BTreeSet<String>,
}

/// Names that the Lean source `src` declares.
pub(super) fn declared(src: &str) -> Declared {
    let mut out = Declared::default();
    let (mut keyword, mut bar) = (false, false);
    tokens(src, |token, text| {
        if let Token::Head(name) = token {
            if keyword {
                out.idents.insert(name.to_owned());
            } else if bar {
                out.alternatives.insert(name.to_owned());
            }
            keyword = !keyword && DECLARATION_KEYWORDS.contains(&name);
            bar = false;
        } else if !text.trim().is_empty() {
            keyword = false;
            bar = text == "|";
        }
    });
    out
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
    /// The identifier here is the source spelling, which a local name can share.
    plain: bool,
}

/// What an imported library declares.
pub(super) struct Exports<'e> {
    pub namespace: String,
    pub names: &'e BTreeMap<LocalKey, String>,
    pub declared: &'e Declared,
}

/// Library identifiers by the identifiers that this program derives for the same declarations.
#[derive(Debug, Default)]
pub(super) struct ImportedNames {
    idents: BTreeMap<String, Target>,
    /// Constructors that have another name in the library.
    constructors: BTreeMap<String, String>,
}

/// The occurrences of `name` in `ident` that are whole words, each replaced by `other`: the
/// emitter derives `kayo_f_step` and `kayo_fOut` from `f`.
fn renamings<'a>(
    ident: &'a str,
    name: &'a str,
    other: &'a str,
) -> impl Iterator<Item = String> + 'a {
    ident.match_indices(name).filter_map(move |(at, _)| {
        let (before, after) = (&ident[..at], &ident[at + name.len()..]);
        let whole = (before.is_empty() || before.ends_with('_'))
            && (after.is_empty() || after.starts_with(|c: char| c == '_' || c.is_ascii_uppercase()));
        whole.then(|| format!("{before}{other}{after}"))
    })
}

impl ImportedNames {
    /// Map the identifiers that `text` declares for the imported module `module`, whose
    /// declarations have the canonical names `here` in this program.
    ///
    /// # Errors
    /// Returns an identifier whose declaration has another name in the library, when the library
    /// declares nothing under the corresponding identifier.
    pub fn insert(
        &mut self,
        module: &str,
        text: &str,
        here: &BTreeMap<LocalKey, String>,
        exports: &Exports<'_>,
        others: &[&Declared],
    ) -> Result<(), String> {
        let mut pairs: Vec<(&str, &str, bool)> = here
            .iter()
            .filter(|((owner, ..), _)| owner == module)
            .filter_map(|(key, name)| {
                let there = exports.names.get(key)?;
                Some((name.as_str(), there.as_str(), *name == key.2))
            })
            .collect();
        // The longest name that fits is the one that the identifier derives from.
        pairs.sort_by_key(|(name, ..)| std::cmp::Reverse(name.len()));
        let declared = declared(text);
        for name in declared.alternatives {
            let found = pairs.iter().find_map(|(here, there, _)| {
                renamings(&name, here, there)
                    .find(|candidate| exports.declared.alternatives.contains(candidate))
            });
            if let Some(other) = found.filter(|other| *other != name) {
                self.constructors.insert(name, other);
            }
        }
        for ident in declared.idents {
            let mut renamed = false;
            let found = pairs.iter().find_map(|(name, there, plain)| {
                renamings(&ident, name, there).find_map(|candidate| {
                    renamed |= name != there;
                    exports
                        .declared
                        .idents
                        .contains(&candidate)
                        .then_some((candidate, *plain))
                })
            });
            let (name, plain) = match found {
                Some(found) => found,
                None if renamed => return Err(ident),
                None if exports.declared.idents.contains(&ident) => (ident.clone(), true),
                // The comparison of the emitted lines reports a declaration that is missing.
                None => continue,
            };
            let target = Target {
                namespace: exports.namespace.clone(),
                ambiguous: others.iter().any(|declared| declared.idents.contains(&name)),
                name,
                plain,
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
                if target.plain && binders.contains(name) {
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
        use crate::lang::core_ir::DeclNamespace as Ns;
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
        let library = "inductive kayo_helper_m4utilOut where\n  | ret_helper_m4util : Int\n\
                       def __kayo_fn_helper_m4util := 1\ntheorem helper_m4util_zero := 1\n\
                       def LIMIT := 9\ndef LIMIT_m4util := 1\ninductive Mode where\n";
        let exports = Exports {
            namespace: "KayoSpec.Lib".to_owned(),
            names: &names,
            declared: &declared(library),
        };
        let text = "inductive kayo_helper_p3lib4utilOut where\n  | ret_helper_p3lib4util : Int\n\
                    def __kayo_fn_helper_p3lib4util := 1\ntheorem helper_p3lib4util_zero := 1\n\
                    def LIMIT := 1\ninductive Mode where\n  | On => \"ctor(Mode::On\"\n";
        let mut imported = ImportedNames::default();
        imported.insert("util", text, &here, &exports, &[]).unwrap();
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
        let elsewhere = declared("inductive Mode where\n");
        other.insert("util", text, &here, &exports, &[&elsewhere]).unwrap();
        let core = crate::lang::elaborate_spec("fn f(n: Int) -> Int { n }").unwrap();
        assert_eq!(
            other.qualify("Mode.On", &Binders::new(&core)).unwrap(),
            "KayoSpec.Lib.Mode.On"
        );

        // The library has another declaration under the identifier used here.
        let hidden = Exports {
            declared: &declared("def LIMIT := 9\n"),
            ..exports
        };
        let missing = ImportedNames::default()
            .insert("util", "def LIMIT := 1\n", &here, &hidden, &[])
            .unwrap_err();
        assert_eq!(missing, "LIMIT");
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
