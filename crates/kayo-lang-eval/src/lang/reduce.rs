#![forbid(unsafe_code)]
//! Type-preserving delta reduction of one failing [`Val`], action sequence or [`CoreProgram`].
//!
//! Every predicate returns `true` when a candidate still fails.
//! A reducer returns its input unchanged when the predicate rejects that input.

use std::sync::Arc;

use kayo_native_rt::{KayoF32, KayoF64, KayoInt};

use crate::lang::core_ir::{CoreProgram, VariantKind};
use crate::lang::u256::KayoU256;
use crate::lang::val::{CtorStructVal, CtorVal, StructVal, Val, mask_width};

/// Shrinks `val` while `predicate` holds, keeping its type.
///
/// Integers and bytes move toward 0; strings, lists, maps and sets lose elements first and then
/// shrink the remaining ones; every other constructor shrinks its members.
/// A [`Val::Step`] stays unchanged, because only a machine run produces a valid one.
#[must_use]
pub fn reduce_val(val: &Val, predicate: impl FnMut(&Val) -> bool) -> Val {
    reduce_val_with(None, val, predicate)
}

/// Like [`reduce_val`], using the enum declarations of `core`.
///
/// A value of a non-generic enum can also become a unit variant of that enum,
/// or a value of the same enum that it contains.
#[must_use]
pub fn reduce_val_in(core: &CoreProgram, val: &Val, predicate: impl FnMut(&Val) -> bool) -> Val {
    reduce_val_with(Some(core), val, predicate)
}

fn reduce_val_with(
    core: Option<&CoreProgram>,
    val: &Val,
    mut predicate: impl FnMut(&Val) -> bool,
) -> Val {
    let mut cur = val.clone();
    if !predicate(&cur) {
        return cur;
    }
    loop {
        let next = shrink(core, &cur, &mut |v| predicate(&v));
        if next == cur {
            return cur;
        }
        cur = next;
    }
}

/// Removes steps from `steps` while `predicate` holds.
///
/// The result is 1-minimal: removing any one of its steps makes `predicate` false.
#[must_use]
pub fn reduce_trace<A: Clone>(steps: &[A], mut predicate: impl FnMut(&[A]) -> bool) -> Vec<A> {
    if !predicate(steps) {
        return steps.to_vec();
    }
    ddmin(steps.to_vec(), &mut predicate)
}

/// Removes chunks of `items`, from half of them down to one, until no single removal still fails.
fn ddmin<T: Clone>(items: Vec<T>, fails: &mut dyn FnMut(&[T]) -> bool) -> Vec<T> {
    if items.is_empty() || fails(&[]) {
        return Vec::new();
    }
    let mut cur = items;
    let mut chunk = cur.len().div_ceil(2);
    loop {
        let mut removed = false;
        let mut start = 0;
        while start < cur.len() {
            let end = (start + chunk).min(cur.len());
            let candidate = [&cur[..start], &cur[end..]].concat();
            if !candidate.is_empty() && fails(&candidate) {
                cur = candidate;
                removed = true;
            } else {
                start = end;
            }
        }
        if chunk > 1 {
            chunk = chunk.div_ceil(2);
        } else if !removed {
            return cur;
        }
    }
}

type Test<'a> = &'a mut dyn FnMut(Val) -> bool;

#[expect(
    clippy::too_many_lines,
    reason = "exhaustive structural shrink over every Val"
)]
fn shrink(core: Option<&CoreProgram>, val: &Val, test: Test<'_>) -> Val {
    match val {
        Val::Unit | Val::None | Val::Bool(false) | Val::Step(_) => val.clone(),
        Val::Bool(true) => first(val, [Val::Bool(false)], test),
        Val::Z(n) => shrink_big_int(n, test),
        Val::Int(w, n) => {
            let build = |negative, magnitude: KayoU256| {
                let n = signed(negative, magnitude)?;
                (mask_width(*w, n) == n).then_some(Val::Int(*w, n))
            };
            let magnitude = KayoU256::from_u128(n.unsigned_abs());
            shrink_magnitude(val, *n < 0, magnitude, &build, test)
        }
        Val::U256(n) => shrink_magnitude(val, false, *n, &|_, m| Some(Val::U256(m)), test),
        Val::F32(x) => {
            let f = f32::from_bits(x.to_bits());
            let simpler = simpler_floats(f.into(), f.to_bits() == 0, f.to_bits() == 1.0_f32.to_bits());
            #[expect(clippy::cast_possible_truncation, reason = "the values are F32 integers")]
            let floats = simpler.map(|f| Val::F32(KayoF32::from_bits((f as f32).to_bits())));
            first(val, floats, test)
        }
        Val::F64(x) => {
            let f = f64::from_bits(x.to_bits());
            let simpler = simpler_floats(f, f.to_bits() == 0, f.to_bits() == 1.0_f64.to_bits());
            first(val, simpler.map(|f| Val::F64(KayoF64::from_bits(f.to_bits()))), test)
        }
        Val::Bytes(bytes) => {
            let build = |bytes: &[u8]| Val::Bytes(Arc::new(bytes.to_vec()));
            let one = |byte: &u8, keep: &mut dyn FnMut(u8) -> bool| {
                let mut cur = *byte;
                for bit in (0..8).rev() {
                    let delta = 1_u8 << bit;
                    if cur >= delta && keep(cur - delta) {
                        cur -= delta;
                    }
                }
                cur
            };
            build(&shrink_items(bytes.to_vec(), &build, &one, test))
        }
        Val::Str(s) => {
            let build = |chars: &[char]| Val::str(chars.iter().collect::<String>());
            let one = |c: &char, keep: &mut dyn FnMut(char) -> bool| {
                if *c != 'a' && keep('a') { 'a' } else { *c }
            };
            build(&shrink_items(s.chars().collect(), &build, &one, test))
        }
        Val::Some(x) => {
            if test(Val::None) {
                return Val::None;
            }
            shrink_box(core, x, Val::Some, test)
        }
        Val::Ok(x) => shrink_box(core, x, Val::Ok, test),
        Val::Err(x) => shrink_box(core, x, Val::Err, test),
        Val::Tuple(a, b) => {
            let build = |pair: &[Val]| Val::Tuple(Box::new(pair[0].clone()), Box::new(pair[1].clone()));
            build(&shrink_members(core, vec![(**a).clone(), (**b).clone()], &build, test))
        }
        Val::List(xs) => {
            let build = |xs: &[Val]| Val::List(xs.into());
            let one = |x: &Val, keep: Test<'_>| shrink(core, x, keep);
            build(&shrink_items(xs.to_vec(), &build, &one, test))
        }
        Val::Set(xs) => {
            let build = |xs: &[Val]| Val::set(xs.iter().cloned().collect());
            let one = |x: &Val, keep: Test<'_>| shrink(core, x, keep);
            build(&shrink_items(xs.iter().cloned().collect(), &build, &one, test))
        }
        Val::Map(m) => {
            let build = |xs: &[(Val, Val)]| Val::Map(Arc::new(xs.iter().cloned().collect()));
            let one = |(k, v): &(Val, Val), keep: &mut dyn FnMut((Val, Val)) -> bool| {
                let k = shrink(core, k, &mut |k| keep((k, v.clone())));
                let v = shrink(core, v, &mut |v| keep((k.clone(), v)));
                (k, v)
            };
            let entries = m.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
            build(&shrink_items(entries, &build, &one, test))
        }
        Val::Struct(sv) => {
            let StructVal { name, fields } = &**sv;
            let build = |vals: &[Val]| {
                Val::structure(name.clone(), fields.keys().cloned().zip(vals.iter().cloned()).collect())
            };
            build(&shrink_members(core, fields.values().cloned().collect(), &build, test))
        }
        Val::Ctor(cv) => {
            let CtorVal { enum_name: name, variant, args } = &**cv;
            if let Some(smaller) = simpler_enum_value(core, name, val, test) {
                return smaller;
            }
            let build = |vals: &[Val]| Val::ctor(name.clone(), variant.clone(), vals.to_vec());
            build(&shrink_members(core, args.clone(), &build, test))
        }
        Val::CtorStruct(csv) => {
            let CtorStructVal { enum_name: name, variant, fields } = &**csv;
            if let Some(smaller) = simpler_enum_value(core, name, val, test) {
                return smaller;
            }
            let build = |vals: &[Val]| {
                let fields = fields.keys().cloned().zip(vals.iter().cloned()).collect();
                Val::ctor_struct(name.clone(), variant.clone(), fields)
            };
            build(&shrink_members(core, fields.values().cloned().collect(), &build, test))
        }
    }
}

fn first(val: &Val, candidates: impl IntoIterator<Item = Val>, test: Test<'_>) -> Val {
    candidates
        .into_iter()
        .find(|c| test(c.clone()))
        .unwrap_or_else(|| val.clone())
}

fn signed(negative: bool, magnitude: KayoU256) -> Option<i128> {
    let n = i128::try_from(magnitude.to_u128()?).ok();
    if negative {
        n.map_or_else(|| (magnitude.to_u128()? == 1 << 127).then_some(i128::MIN), |n| Some(-n))
    } else {
        n
    }
}

/// Tries 0, then the opposite sign for a negative number, then subtracts each power of two.
fn shrink_magnitude(
    val: &Val,
    mut negative: bool,
    mut magnitude: KayoU256,
    build: &dyn Fn(bool, KayoU256) -> Option<Val>,
    test: Test<'_>,
) -> Val {
    let mut cur = val.clone();
    if magnitude.is_zero() {
        return cur;
    }
    let mut attempt = |negative, magnitude| {
        build(negative, magnitude).filter(|candidate| test(candidate.clone()))
    };
    if let Some(zero) = attempt(false, KayoU256::ZERO) {
        return zero;
    }
    if negative && let Some(positive) = attempt(false, magnitude) {
        negative = false;
        cur = positive;
    }
    for bit in (0..256 - magnitude.leading_zeros()).rev() {
        let Some(smaller) = magnitude.checked_sub(KayoU256::ZERO.with_bit(bit)) else {
            continue;
        };
        if !smaller.is_zero()
            && let Some(candidate) = attempt(negative, smaller)
        {
            magnitude = smaller;
            cur = candidate;
        }
    }
    cur
}

fn shrink_big_int(n: &KayoInt, test: Test<'_>) -> Val {
    let build = |negative, magnitude: KayoU256| {
        let n = KayoInt::from_words(magnitude.0);
        Some(Val::Z(if negative { -n } else { n }))
    };
    let negative = n.negative();
    let abs = if negative { -n.clone() } else { n.clone() };
    let val = Val::Z(n.clone());
    match abs.checked_words() {
        Some(words) => shrink_magnitude(&val, negative, KayoU256(words), &build, test),
        None => first(
            &val,
            [KayoU256::ZERO, KayoU256::MAX].into_iter().filter_map(|m| build(negative, m)),
            test,
        ),
    }
}

/// 0, 1 and the integral part of `f`, limited to values simpler than `f`.
fn simpler_floats(f: f64, is_zero: bool, is_one: bool) -> impl Iterator<Item = f64> {
    let truncated = Some(f.trunc()).filter(|t| t.is_finite() && t.to_bits() != f.to_bits());
    let ones = [Some(0.0), (!is_one).then_some(1.0)];
    ones.into_iter()
        .chain([truncated])
        .flatten()
        .take(if is_zero { 0 } else { usize::MAX })
}

fn shrink_box(
    core: Option<&CoreProgram>,
    inner: &Val,
    wrap: fn(Box<Val>) -> Val,
    test: Test<'_>,
) -> Val {
    wrap(Box::new(shrink(core, inner, &mut |v| test(wrap(Box::new(v))))))
}

type ShrinkOne<'a, T> = &'a dyn Fn(&T, &mut dyn FnMut(T) -> bool) -> T;

/// Removes items, then shrinks each remaining item in place.
fn shrink_items<T: Clone>(
    items: Vec<T>,
    build: &dyn Fn(&[T]) -> Val,
    one: ShrinkOne<'_, T>,
    test: Test<'_>,
) -> Vec<T> {
    let items = ddmin(items, &mut |items| test(build(items)));
    shrink_each(items, build, one, test)
}

fn shrink_each<T: Clone>(
    mut items: Vec<T>,
    build: &dyn Fn(&[T]) -> Val,
    one: ShrinkOne<'_, T>,
    test: Test<'_>,
) -> Vec<T> {
    for i in 0..items.len() {
        let mut candidate = items.clone();
        items[i] = one(&items[i], &mut |item| {
            candidate[i] = item;
            test(build(&candidate))
        });
    }
    items
}

fn shrink_members(
    core: Option<&CoreProgram>,
    members: Vec<Val>,
    build: &dyn Fn(&[Val]) -> Val,
    test: Test<'_>,
) -> Vec<Val> {
    shrink_each(members, build, &|v, keep| shrink(core, v, keep), test)
}

/// A failing unit variant of the enum, or a failing value of the same enum inside `val`.
///
/// Generic enums are skipped: equal enum names do not imply equal type arguments.
fn simpler_enum_value(
    core: Option<&CoreProgram>,
    name: &str,
    val: &Val,
    test: Test<'_>,
) -> Option<Val> {
    let decl = core?
        .enums
        .iter()
        .find(|e| e.name == name && e.generic_params.is_empty())?;
    let is_unit = |variant: &str| {
        decl.variants
            .iter()
            .position(|v| v.name == variant && matches!(v.kind, VariantKind::Unit))
    };
    let current = match val {
        Val::Ctor(cv) => {
            let variant = &cv.variant;
            is_unit(variant)
        }
        _ => None,
    };
    let units = decl
        .variants
        .iter()
        .take(current.unwrap_or(decl.variants.len()))
        .filter(|v| matches!(v.kind, VariantKind::Unit))
        .map(|v| Val::ctor(name, v.name.clone(), Vec::new()));
    let mut nested = Vec::new();
    for child in children(val) {
        same_enum(name, child, &mut nested);
    }
    units.chain(nested.into_iter().cloned()).find(|c| test(c.clone()))
}

fn same_enum<'v>(name: &str, val: &'v Val, out: &mut Vec<&'v Val>) {
    match val {
        _ if val.variant_path().is_some_and(|(n, _)| n == name) => out.push(val),
        _ => {
            for child in children(val) {
                same_enum(name, child, out);
            }
        }
    }
}

fn children(val: &Val) -> Vec<&Val> {
    match val {
        Val::Some(x) | Val::Ok(x) | Val::Err(x) => vec![x],
        Val::Tuple(a, b) => vec![a, b],
        Val::List(xs) => xs.iter().collect(),
        Val::Set(xs) => xs.iter().collect(),
        Val::Map(m) => m.iter().flat_map(|(k, v)| [k, v]).collect(),
        Val::Struct(sv) => sv.fields.values().collect(),
        Val::CtorStruct(csv) => csv.fields.values().collect(),
        Val::Ctor(cv) => cv.args.iter().collect(),
        Val::Unit
        | Val::Bool(_)
        | Val::Z(_)
        | Val::Int(..)
        | Val::U256(_)
        | Val::F32(_)
        | Val::F64(_)
        | Val::Bytes(_)
        | Val::Str(_)
        | Val::None
        | Val::Step(_) => vec![],
    }
}

#[cfg(test)]
mod tests {
    use std::collections::{BTreeMap, BTreeSet};

    use super::*;
    use crate::lang::core_ir::IntWidth;
    use crate::lang::elaborate_spec;

    fn z(n: i64) -> Val {
        Val::Z(KayoInt::from(n))
    }

    fn list(xs: impl IntoIterator<Item = Val>) -> Val {
        Val::List(xs.into_iter().collect())
    }

    #[test]
    fn forty_step_failure_shrinks_to_the_steps_that_cause_it() {
        #[derive(Clone, Copy, Debug, PartialEq)]
        enum Op {
            Noop(u8),
            Open,
            Write,
            Close,
        }
        let mut steps: Vec<Op> = (0..40).map(Op::Noop).collect();
        steps[7] = Op::Open;
        steps[19] = Op::Write;
        steps[31] = Op::Close;
        steps[36] = Op::Write;
        let write_after_close = |ops: &[Op]| {
            let (mut opened, mut closed) = (false, false);
            ops.iter().any(|op| {
                match op {
                    Op::Open => opened = true,
                    Op::Close => closed = opened,
                    Op::Write => return closed,
                    Op::Noop(_) => {}
                }
                false
            })
        };
        let mut calls = 0;
        let reduced = reduce_trace(&steps, |ops| {
            calls += 1;
            write_after_close(ops)
        });
        assert_eq!(reduced, [Op::Open, Op::Close, Op::Write]);
        assert!(calls < 200, "{calls} predicate calls");
    }

    #[test]
    fn inputs_that_do_not_fail_stay_unchanged() {
        assert_eq!(reduce_trace(&[1, 2, 3], |_| false), [1, 2, 3]);
        assert_eq!(reduce_trace(&[1, 2, 3], |_| true), [0_i32; 0]);
        let val = list([z(4), z(5)]);
        assert_eq!(reduce_val(&val, |_| false), val);
    }

    #[test]
    fn nested_values_shrink_and_keep_their_types() {
        let point = |x: i64, ys: Vec<Val>| {
            Val::structure(
                "Point",
                BTreeMap::from([("x".to_owned(), z(x)), ("ys".to_owned(), list(ys))]),
            )
        };
        let val = list([
            point(900, vec![z(3)]),
            point(-77, vec![z(12), z(1000), z(-8)]),
            point(0, vec![]),
        ]);
        let has_large = |v: &Val| match v {
            Val::List(points) => points.iter().any(|p| match p {
                Val::Struct(sv) => {
                    let f = &sv.fields;
                    matches!(&f["ys"], Val::List(ys) if ys.iter().any(|y| *y > z(100)))
                }
                _ => panic!("{p:?} is not a struct"),
            }),
            _ => panic!("{v:?} is not a list"),
        };
        assert_eq!(reduce_val(&val, has_large), list([point(0, vec![z(101)])]));
    }

    #[test]
    fn scalars_shrink_to_the_smallest_failing_value() {
        let int = |w, n| Val::Int(w, n);
        let at_least = |min: i128| move |v: &Val| matches!(v, Val::Int(_, n) if *n >= min);
        assert_eq!(reduce_val(&int(IntWidth::U64, 1 << 63), at_least(4097)), int(IntWidth::U64, 4097));
        let min = int(IntWidth::I64, i64::MIN.into());
        assert_eq!(reduce_val(&min, |v| *v < int(IntWidth::I64, -5)), int(IntWidth::I64, -6));
        assert_eq!(reduce_val(&min, |_| true), int(IntWidth::I64, 0));
        assert_eq!(reduce_val(&Val::Z(KayoInt::from(i128::MIN)), |v| *v < z(-2)), z(-3));
        let max = Val::U256(KayoU256::MAX);
        let limit = Val::U256(KayoU256([0, 0, 1, 0]));
        assert_eq!(reduce_val(&max, |v| *v >= limit), limit);
        let half = Val::F64(KayoF64::from_bits(2.5_f64.to_bits()));
        let two = Val::F64(KayoF64::from_bits(2.0_f64.to_bits()));
        assert_eq!(reduce_val(&half, |v| *v >= two), two);
    }

    #[test]
    fn collections_shrink_items_and_elements() {
        let text = Val::str("hello xworld");
        let has_x = |v: &Val| matches!(v, Val::Str(s) if s.len() > 1 && s.contains('x'));
        assert_eq!(reduce_val(&text, has_x), Val::str("xa"));
        let bytes = Val::Bytes(Arc::new(vec![1, 200, 3]));
        let high = |v: &Val| matches!(v, Val::Bytes(b) if b.iter().any(|b| *b >= 0x80));
        assert_eq!(reduce_val(&bytes, high), Val::Bytes(Arc::new(vec![0x80])));
        let map = Val::Map(Arc::new((1..9).map(|n| (z(n), z(n * 10))).collect()));
        let two = |v: &Val| matches!(v, Val::Map(m) if m.len() >= 2);
        let small = Val::Map(Arc::new(BTreeMap::from([(z(0), z(0)), (z(1), z(0))])));
        assert_eq!(reduce_val(&map, two), small);
        let set = Val::set((1..9).map(z).collect());
        let kept = |v: &Val| matches!(v, Val::Set(s) if s.contains(&z(5)));
        assert_eq!(reduce_val(&set, kept), Val::set(BTreeSet::from([z(5)])));
        let some = Val::Some(Box::new(z(8)));
        assert_eq!(reduce_val(&some, |_| true), Val::None);
        assert_eq!(reduce_val(&some, |v| *v != Val::None), Val::Some(Box::new(z(0))));
    }

    #[test]
    fn enum_values_are_replaced_only_when_the_type_is_known() {
        let core = elaborate_spec(
            "enum Tree { Leaf(Int), Node(Tree, Tree) }
             enum Wrap<T> { Wrap(T) }
             fn unwrap(w: Wrap<Int>) -> Int { match w { Wrap::Wrap(x) => x } }",
        )
        .expect("spec");
        let leaf = |n| Val::ctor("Tree", "Leaf", vec![z(n)]);
        let node = |a, b| Val::ctor("Tree", "Node", vec![a, b]);
        let tree = node(node(leaf(1), leaf(9)), leaf(4));
        assert_eq!(reduce_val_in(&core, &tree, |_| true), leaf(0));
        assert_eq!(reduce_val(&tree, |_| true), node(node(leaf(0), leaf(0)), leaf(0)));
        let wrap = |v| Val::ctor("Wrap", "Wrap", vec![v]);
        assert_eq!(reduce_val_in(&core, &wrap(wrap(z(3))), |_| true), wrap(wrap(z(0))));
    }
}
