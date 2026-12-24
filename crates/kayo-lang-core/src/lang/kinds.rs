#![forbid(unsafe_code)]
//! Kinds of the untagged generic parameters of `struct` and `enum` declarations.
//!
//! A parameter used as a type by some field takes only types.
//! A parameter that only indexes other declarations (`struct Batch<N> { w: Word<N> }`) or that no
//! field mentions is an index: it takes a type or a const `Nat`, and never affects layout.
use super::ast::{TypeExpr, VariantDecl, VariantKind};
use std::collections::BTreeMap;

/// Declaration name to one flag per parameter; `true` when the parameter takes only types.
pub(super) type TypeKinds<'a> = BTreeMap<&'a str, Vec<bool>>;

/// Name, parameters and field types of one `struct` or `enum`.
pub(super) type DataDecl<'a> = (&'a str, Vec<&'a str>, Vec<&'a TypeExpr>);

/// Extends `kinds`, which already holds the declared kinds of every machine, with the least
/// solution for `decls`.
pub(super) fn infer<'a>(decls: &[DataDecl<'a>], mut kinds: TypeKinds<'a>) -> TypeKinds<'a> {
    for (name, params, _) in decls {
        kinds.insert(name, vec![false; params.len()]);
    }
    loop {
        let mut changed = false;
        for (name, params, fields) in decls {
            let mut used = kinds.get(name).cloned().unwrap_or_default();
            for t in fields {
                mark(t, params, &kinds, &mut used);
            }
            if kinds.get(name) != Some(&used) {
                kinds.insert(name, used);
                changed = true;
            }
        }
        if !changed {
            return kinds;
        }
    }
}

fn mark(t: &TypeExpr, params: &[&str], kinds: &TypeKinds<'_>, used: &mut [bool]) {
    use TypeExpr as T;
    match t {
        T::Named(n, args) => {
            if args.is_empty()
                && let Some(i) = params.iter().position(|p| p == n)
            {
                used[i] = true;
                return;
            }
            let declared = kinds.get(n.as_str());
            for (i, a) in args.iter().enumerate() {
                let lone_param =
                    matches!(a, T::Named(p, rest) if rest.is_empty() && params.contains(&p.as_str()));
                let takes_type = declared.is_none_or(|k| k.get(i).copied().unwrap_or(true));
                if takes_type || !lone_param {
                    mark(a, params, kinds, used);
                }
            }
        }
        T::Option(x) | T::List(x) | T::Set(x) | T::Pool(x) | T::Trace(x) => {
            mark(x, params, kinds, used);
        }
        T::Result(a, b) | T::Map(a, b) | T::Tuple(a, b, _) => {
            mark(a, params, kinds, used);
            mark(b, params, kinds, used);
        }
        T::ConstNat(_)
        | T::Unit
        | T::Bool
        | T::Str
        | T::Bytes
        | T::U8
        | T::U16
        | T::U32
        | T::U64
        | T::I64
        | T::Int
        | T::U256
        | T::F32
        | T::F64 => {}
    }
}

/// Every type a variant list stores.
pub(super) fn variant_types(variants: &[VariantDecl]) -> Vec<&TypeExpr> {
    variants
        .iter()
        .flat_map(|v| match &v.kind {
            VariantKind::Unit => Vec::new(),
            VariantKind::Tuple(ts) => ts.iter().collect(),
            VariantKind::Struct(fs) => fs.iter().map(|f| &f.ty).collect(),
        })
        .collect()
}
