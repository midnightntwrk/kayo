use super::*;
use std::hash::{Hash, Hasher};

fn sample_vals() -> Vec<Val> {
    vec![
        Val::Unit,
        Val::Bool(true),
        Val::Int(IntWidth::U8, 7),
        Val::Z(kayo_native_rt::KayoInt::from(-3_i64)),
        Val::str("a"),
        Val::List(vec![Val::Int(IntWidth::U8, 1), Val::Int(IntWidth::U8, 2)].into()),
        Val::Tuple(Box::new(Val::None), Box::new(Val::Bool(false))),
    ]
}

fn fixed_hash<H: Hash + ?Sized>(h: &H) -> u64 {
    let mut st = std::collections::hash_map::DefaultHasher::new();
    h.hash(&mut st);
    st.finish()
}

fn windows(v: &[Val]) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    for a in 0..=v.len() {
        for b in a..=v.len() {
            out.push((a, b));
        }
    }
    out
}

#[test]
fn list_val_agrees_with_vec_on_every_window() {
    let full = sample_vals();
    let lv: ListVal = full.clone().into();
    for (a, b) in windows(&full) {
        let reference: Vec<Val> = full[a..b].to_vec();
        let window = lv.slice(a, b);
        assert_eq!(&*window, reference.as_slice());
        assert_eq!(format!("{window:?}"), format!("{reference:?}"));
        assert_eq!(fixed_hash(&window), fixed_hash(&reference));
        let rebuilt: ListVal = reference.clone().into();
        assert_eq!(window, rebuilt);
        assert_eq!(fixed_hash(&window), fixed_hash(&rebuilt));
        for (c, d) in windows(&full) {
            let other_ref: Vec<Val> = full[c..d].to_vec();
            let other = lv.slice(c, d);
            assert_eq!(window.cmp(&other), reference.cmp(&other_ref), "{a}..{b} vs {c}..{d}");
            assert_eq!(window == other, reference == other_ref);
            assert_eq!(
                Val::List(window.clone()).cmp(&Val::List(other.clone())),
                reference.cmp(&other_ref),
            );
        }
    }
}

#[test]
fn list_val_decl_order_matches_vec_backed_lists() {
    let program = crate::lang::elaborate_spec("fn f(x: Int) -> Int { x }").expect("spec");
    let full = sample_vals();
    let lv: ListVal = full.clone().into();
    for (a, b) in windows(&full) {
        for (c, d) in windows(&full) {
            let x = Val::List(lv.slice(a, b));
            let y = Val::List(lv.slice(c, d));
            let x2 = Val::List(full[a..b].to_vec().into());
            let y2 = Val::List(full[c..d].to_vec().into());
            assert_eq!(
                cmp_val_decl_order(&x, &y, &program),
                cmp_val_decl_order(&x2, &y2, &program)
            );
        }
    }
}

#[test]
fn shared_slice_serde_matches_vec_bit_for_bit() {
    let full: Vec<u32> = (0..9).collect();
    let s: SharedSlice<u32> = full.clone().into();
    for a in 0..=full.len() {
        for b in a..=full.len() {
            let w = s.slice(a, b);
            let json = serde_json::to_vec(&w).expect("ser");
            assert_eq!(json, serde_json::to_vec(&full[a..b]).expect("ser"));
            let back: SharedSlice<u32> = serde_json::from_slice(&json).expect("de");
            assert_eq!(back, w);
        }
    }
    let strings: SharedSlice<String> = vec!["x".to_owned(), "y".to_owned()].into();
    assert_eq!(
        serde_json::to_string(&strings.tail_from(1)).expect("ser"),
        serde_json::to_string(&vec!["y".to_owned()]).expect("ser")
    );
}

#[test]
fn unique_push_is_in_place_and_amortized() {
    let mut s: SharedSlice<u64> = SharedSlice::new();
    let mut reallocs = 0_usize;
    let mut cap = s.buffer_capacity();
    for i in 0..100_000_u64 {
        s.push(i);
        if s.buffer_capacity() != cap {
            reallocs += 1;
            cap = s.buffer_capacity();
        }
        assert!(s.is_unique());
    }
    assert_eq!(s.len(), 100_000);
    assert!(reallocs <= 20, "{reallocs} reallocations");
    assert!(s.iter().copied().eq(0..100_000));
}

#[test]
fn push_on_a_shared_buffer_copies_only_the_window() {
    let base: SharedSlice<u32> = (0..10).collect();
    let mut tail = base.tail_from(7);
    assert!(!tail.is_unique());
    tail.push(99);
    assert!(tail.is_unique());
    assert_eq!(&*tail, &[7, 8, 9, 99]);
    assert_eq!(&*base, &(0..10_u32).collect::<Vec<_>>()[..]);
    assert!(base.is_unique());
}

#[test]
fn push_on_a_unique_prefix_window_drops_the_hidden_suffix() {
    let mut head = SharedSlice::<u32>::from((0..10).collect::<Vec<_>>()).slice(0, 3);
    assert!(head.is_unique());
    head.push(42);
    assert_eq!(&*head, &[0, 1, 2, 42]);
    assert_eq!(head.into_vec(), vec![0, 1, 2, 42]);
}

#[test]
fn push_on_a_unique_suffix_window_compacts_the_dead_prefix() {
    let mut tail = SharedSlice::<u32>::from((0..10).collect::<Vec<_>>()).tail_from(8);
    tail.push(10);
    assert_eq!(&*tail, &[8, 9, 10]);
    assert_eq!(tail.slice(1, 2).as_slice(), &[9]);
}

#[test]
fn slices_share_and_clamp() {
    let s: SharedSlice<u32> = (0..5).collect();
    let mid = s.slice(1, 4);
    assert_eq!(&*mid, &[1, 2, 3]);
    assert_eq!(&*mid.tail_from(1), &[2, 3]);
    assert_eq!(&*mid.slice(2, 100), &[3]);
    assert!(mid.slice(5, 2).is_empty());
    assert!(mid.tail_from(9).is_empty());
    assert!(!s.is_unique());
    drop(mid);
    assert!(s.is_unique());
}

#[test]
fn mutation_through_deref_mut_never_leaks_into_other_views() {
    let base: SharedSlice<u32> = (0..4).collect();
    let mut view = base.slice(1, 3);
    view[0] = 77;
    assert_eq!(&*view, &[77, 2]);
    assert_eq!(&*base, &[0, 1, 2, 3]);
    let mut ext = base.tail_from(2);
    ext.extend([8, 9]);
    assert_eq!(&*ext, &[2, 3, 8, 9]);
    assert_eq!(base.len(), 4);
    assert_eq!(base.clone().into_iter().collect::<Vec<_>>(), vec![0, 1, 2, 3]);
}

#[test]
fn env_undo_restores_values_and_nodes() {
    let mut env = Env::with_frame(4);
    assert_eq!(env.frame_len(), 4);
    env.insert_with_node(0, Val::Bool(true), Some(10));
    let m = env.mark();
    env.insert_with_node(0, Val::Bool(false), Some(11));
    env.insert(1, Val::Unit);
    env.insert(6, Val::None);
    assert_eq!(env.get(0), Some(&Val::Bool(false)));
    assert_eq!(env.get_node_id(0), Some(11));
    assert_eq!(env.get(6), Some(&Val::None));
    env.undo_to(m);
    assert_eq!(env.get(0), Some(&Val::Bool(true)));
    assert_eq!(env.get_node_id(0), Some(10));
    assert_eq!(env.get(1), None);
    assert_eq!(env.get(6), None);
    assert_eq!(env.mark(), m);
}

#[test]
fn env_scoped_undoes_nested_rebinding() {
    let mut env = Env::new();
    env.insert(2, Val::Int(IntWidth::U8, 1));
    let seen = env.scoped(|e| {
        e.insert(2, Val::Int(IntWidth::U8, 2));
        e.scoped(|inner| {
            inner.insert(2, Val::Int(IntWidth::U8, 3));
            inner.get(2).cloned()
        })
        .zip(e.get(2).cloned())
    });
    assert_eq!(
        seen,
        Some((Val::Int(IntWidth::U8, 3), Val::Int(IntWidth::U8, 2)))
    );
    assert_eq!(env.get(2), Some(&Val::Int(IntWidth::U8, 1)));
}

#[test]
fn env_get_since_sees_only_bindings_after_the_mark() {
    let mut env = Env::new();
    env.insert(0, Val::Bool(true));
    let m = env.mark();
    assert_eq!(env.get_since(m, 0), None);
    env.insert(1, Val::Unit);
    assert_eq!(env.get_since(m, 1), Some(&Val::Unit));
    assert_eq!(env.get_since(m, 0), None);
    env.insert(0, Val::Bool(false));
    assert_eq!(env.get_since(m, 0), Some(&Val::Bool(false)));
    env.undo_to(m);
    assert_eq!(env.get_since(m, 1), None);
}

#[test]
fn env_bind_keep_node_and_absorb_merge_nodes_independently() {
    let mut env = Env::new();
    env.insert_with_node(0, Val::Unit, Some(5));
    env.bind_keep_node(0, Val::Bool(true), None);
    assert_eq!(env.get_node_id(0), Some(5));
    env.bind_keep_node(0, Val::Bool(false), Some(6));
    assert_eq!(env.get_node_id(0), Some(6));

    let mut other = Env::new();
    other.insert(0, Val::None);
    other.insert_with_node(3, Val::Unit, Some(9));
    let m = env.mark();
    env.absorb(&other);
    assert_eq!(env.get(0), Some(&Val::None));
    assert_eq!(env.get_node_id(0), Some(6));
    assert_eq!(env.get_node_id(3), Some(9));
    env.undo_to(m);
    assert_eq!(env.get(0), Some(&Val::Bool(false)));
    assert_eq!(env.get(3), None);
}

#[test]
fn frame_len_covers_every_local_and_stays_dense() {
    let program = crate::lang::elaborate_spec(
        "fn a(x: Int) -> Int { x }
         fn b(x: Int, y: Int) -> Int { let z = x + y; match z { 0 => y, w => w + x } }",
    )
    .expect("spec");
    for f in &program.fns {
        let exprs = [Some(&f.body), f.requires.as_ref(), f.decreases.as_ref()];
        let n = frame_len_of(f.params.iter().map(|p| p.id), exprs.into_iter().flatten());
        let mut ids = std::collections::BTreeSet::new();
        for p in &f.params {
            ids.insert(p.id);
        }
        frame_expr(&f.body, &mut |id| {
            ids.insert(id);
        });
        let max = ids.iter().copied().max().map_or(0, |m| m + 1);
        assert_eq!(n, max, "{}", f.name);
        assert_eq!(ids.first().copied(), Some(0), "{}: ids restart per declaration", f.name);
        assert!(n < 16, "{}: frame {n} for {} locals", f.name, ids.len());
    }
    assert_eq!(frame_len_of(std::iter::empty(), std::iter::empty()), 0);
}

fn heap_payload_samples() -> Vec<Val> {
    let fields = || {
        BTreeMap::from([
            ("a".to_owned(), Val::Int(IntWidth::U8, 7)),
            ("b".to_owned(), Val::str("x\"y\n")),
        ])
    };
    let set = || Val::set(BTreeSet::from([Val::Bool(true), Val::None, Val::str("k")]));
    vec![
        Val::str(String::new()),
        Val::str("a\tb"),
        Val::str("b"),
        Val::set(BTreeSet::new()),
        set(),
        Val::structure("S", BTreeMap::new()),
        Val::structure("S", fields()),
        Val::structure("T", BTreeMap::new()),
        Val::ctor("E", "A", Vec::new()),
        Val::ctor("E", "A", vec![Val::Unit, set()]),
        Val::ctor("E", "B", Vec::new()),
        Val::ctor_struct("E", "A", fields()),
        Val::ctor_struct("E", "C", BTreeMap::new()),
        Val::step(StepVal {
            machine: "M".into(),
            tapes: fields(),
            state: Val::Unit,
            event: Val::None,
        }),
        Val::step(StepVal {
            machine: "M".into(),
            tapes: fields(),
            state: Val::ctor("M", "Go", Vec::new()),
            event: Val::Some(Box::new(Val::str("e"))),
        }),
    ]
}

#[test]
fn heap_payload_observations_are_stable() {
    use std::fmt::Write as _;
    let vals = heap_payload_samples();
    let mut got = String::new();
    for v in &vals {
        let _ = writeln!(got, "{v:?}");
        let _ = writeln!(got, "{v:#?}");
        let _ = writeln!(got, "{}", crate::lang::canonical::canonicalize_val(v));
        let _ = writeln!(got, "{}", crate::lang::canonical::canonicalize_val_typed(v));
        let _ = writeln!(got, "{:016x}", fixed_hash(v));
    }
    for x in &vals {
        for y in &vals {
            let c = match x.cmp(y) {
                std::cmp::Ordering::Less => '<',
                std::cmp::Ordering::Equal => '=',
                std::cmp::Ordering::Greater => '>',
            };
            assert_eq!(x == y, c == '=');
            got.push(c);
        }
        got.push('\n');
    }
    assert_eq!(got, include_str!("heap_payload_golden.txt"));
}

#[test]
fn val_stays_small_and_payload_clones_share() {
    assert_eq!(size_of::<Val>(), 48);
    for v in heap_payload_samples() {
        let c = v.clone();
        assert!(match (&v, &c) {
            (Val::Str(a), Val::Str(b)) => Arc::ptr_eq(a, b),
            (Val::Set(a), Val::Set(b)) => Arc::ptr_eq(a, b),
            (Val::Struct(a), Val::Struct(b)) => Arc::ptr_eq(a, b),
            (Val::Ctor(a), Val::Ctor(b)) => Arc::ptr_eq(a, b),
            (Val::CtorStruct(a), Val::CtorStruct(b)) => Arc::ptr_eq(a, b),
            (Val::Step(a), Val::Step(b)) => Arc::ptr_eq(a, b),
            _ => false,
        });
    }
}

const DEEP_LIST: usize = 50_000;

fn deep_list() -> Val {
    (0..DEEP_LIST).fold(Val::Unit, |v, _| Val::List(vec![v].into()))
}

fn spawn_on_small_stack(f: impl FnOnce() + Send + 'static) -> std::thread::JoinHandle<()> {
    std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(f)
        .expect("spawn")
}

#[test]
fn concurrent_releases_of_a_deep_list_do_not_recurse() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    const ROUNDS: usize = 200;
    // Spinning releases both threads within nanoseconds, so their reference checks overlap.
    let arrived = Arc::new(AtomicUsize::new(0));
    let chains: Vec<Val> = (0..ROUNDS).map(|_| deep_list()).collect();
    let handles = [chains.clone(), chains].map(|chains| {
        let arrived = Arc::clone(&arrived);
        spawn_on_small_stack(move || {
            for (round, chain) in chains.into_iter().enumerate() {
                arrived.fetch_add(1, Ordering::AcqRel);
                while arrived.load(Ordering::Acquire) < 2 * (round + 1) {
                    std::hint::spin_loop();
                }
                chain.drop_iteratively();
            }
        })
    });
    for handle in handles {
        handle.join().expect("no overflow");
    }
}

#[test]
fn a_deep_list_hidden_outside_the_window_is_dropped_iteratively() {
    spawn_on_small_stack(|| {
        let hidden = ListVal::from(vec![deep_list(), Val::Unit]).tail_from(1);
        assert_eq!(hidden.as_slice(), [Val::Unit]);
        assert!(hidden.is_unique());
        Val::List(hidden).drop_iteratively();
    })
    .join()
    .expect("no overflow");
}

#[test]
fn set_val_updates_a_unique_window_in_place() {
    let byte = |n| Val::Int(IntWidth::U8, n);
    let full = ListVal::from_coerced((0..5).map(byte).collect(), Some(FixedIntTag::U8));
    let mut window = full.slice(1, 4);
    drop(full);
    let first = window.as_slice().as_ptr();
    window.set_val(1, byte(9));
    assert_eq!(window.as_slice().as_ptr(), first);
    assert_eq!(window.as_slice(), [byte(1), byte(9), byte(3)]);
    assert_eq!(window.fixed_tag(), Some(FixedIntTag::U8));

    let shared = window.clone();
    window.set_val(0, Val::Unit);
    assert_eq!(window.as_slice(), [Val::Unit, byte(9), byte(3)]);
    assert_eq!(window.fixed_tag(), None);
    assert_eq!(shared.as_slice(), [byte(1), byte(9), byte(3)]);
    assert_eq!(shared.fixed_tag(), Some(FixedIntTag::U8));
}

#[test]
#[should_panic(expected = "out of bounds")]
fn set_val_rejects_an_index_past_the_window() {
    let mut window = ListVal::from(vec![Val::Unit, Val::None]).slice(0, 1);
    window.set_val(1, Val::Unit);
}
