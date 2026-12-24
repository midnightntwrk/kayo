extern crate std;
use std::{cell::RefCell, collections::BTreeSet, vec, vec::Vec};

#[derive(Default)]
struct Counters {
    hits: Vec<u32>,
    edges: BTreeSet<usize>,
    mcdc: BTreeSet<(usize, u64)>,
    calls: Vec<usize>,
    runs: Vec<(&'static str, Option<usize>)>,
    rules: Vec<Vec<usize>>,
    cst: Option<Vec<usize>>,
    unparse: Vec<usize>,
}

std::thread_local! {
    static LOCAL: RefCell<Counters> = RefCell::new(Counters { hits: vec![0; N], ..Counters::default() });
}

impl Counters {
    fn edge(&mut self, a: usize, b: usize) {
        self.edges.insert(N + a * N + b);
    }

    fn hit(&mut self, id: usize) {
        self.hits[id] = self.hits[id].saturating_add(1);
    }
}

pub fn take() -> Vec<(usize, u32)> {
    LOCAL.with_borrow_mut(|c| {
        let mut out = Vec::new();
        for (i, v) in c.hits.iter_mut().enumerate() {
            if *v != 0 {
                out.push((i, core::mem::take(v)));
            }
        }
        out.extend(c.edges.iter().map(|&i| (i, 1)));
        c.edges.clear();
        out
    })
}

pub fn take_mcdc() -> Vec<(usize, u64)> {
    LOCAL.with_borrow_mut(|c| {
        let out: Vec<(usize, u64)> = c.mcdc.iter().copied().collect();
        c.mcdc.clear();
        out
    })
}

pub fn guard_mcdc(id: usize, vec_bits: u64) {
    LOCAL.with_borrow_mut(|c| {
        c.mcdc.insert((id, vec_bits));
    });
}

pub fn hit(id: usize) {
    LOCAL.with_borrow_mut(|c| c.hit(id));
}

pub fn mark(id: usize) {
    LOCAL.with_borrow_mut(|c| c.hits[id] = 1);
}

pub fn mark_parse(id: usize) {
    LOCAL.with_borrow_mut(|c| {
        if c.cst.is_none() {
            c.hits[id] = 1;
        }
    });
}

pub struct Call;
pub fn enter(id: usize) -> Call {
    LOCAL.with_borrow_mut(|c| {
        c.hit(id);
        if let Some(&caller) = c.calls.last() {
            c.edge(caller, id);
        }
        c.calls.push(id);
    });
    Call
}
pub fn tail_self(id: usize) {
    LOCAL.with_borrow_mut(|c| {
        c.hit(id);
        c.edge(id, id);
    });
}
impl Drop for Call {
    fn drop(&mut self) {
        LOCAL.with_borrow_mut(|c| {
            c.calls.pop();
        });
    }
}

pub struct Run;
pub fn run(machine: &'static str) -> Run {
    LOCAL.with_borrow_mut(|c| c.runs.push((machine, None)));
    Run
}
impl Drop for Run {
    fn drop(&mut self) {
        LOCAL.with_borrow_mut(|c| {
            c.runs.pop();
        });
    }
}

pub struct Rule {
    machine: &'static str,
}
pub fn matched(machine: &'static str, id: usize) -> Rule {
    LOCAL.with_borrow_mut(|c| {
        c.hit(id);
        c.rules.push(Vec::new());
    });
    Rule { machine }
}
impl Rule {
    pub fn commit(self, id: usize) {
        LOCAL.with_borrow_mut(|c| {
            c.hit(id);
            if let Some((top_m, prev_slot)) = c.runs.last_mut() {
                if *top_m == self.machine {
                    if let Some(prev) = prev_slot.replace(id) {
                        c.edge(prev, id);
                    }
                }
            }
            for op in core::mem::take(c.rules.last_mut().unwrap()) {
                c.edge(id, op);
            }
        });
    }
}
impl Drop for Rule {
    fn drop(&mut self) {
        LOCAL.with_borrow_mut(|c| {
            c.rules.pop();
        });
    }
}
pub fn effect(id: usize) {
    LOCAL.with_borrow_mut(|c| {
        c.hit(id);
        if let Some(frame) = c.rules.last_mut() {
            frame.push(id);
        }
    });
}

pub fn cst<T, E>(parse: impl FnOnce() -> Result<Option<T>, E>) -> Result<Option<T>, E> {
    LOCAL.with_borrow_mut(|c| c.cst = Some(Vec::new()));
    let result = parse();
    LOCAL.with_borrow_mut(|c| {
        let labels = c.cst.take().unwrap();
        if matches!(result, Ok(Some(_))) {
            for id in labels {
                c.hit(id);
            }
        }
    });
    result
}

pub fn reduce(label: usize, parent: Option<usize>) -> bool {
    LOCAL.with_borrow_mut(|c| {
        if let Some(labels) = &mut c.cst {
            labels.push(label);
            return false;
        }
        c.hit(label);
        if let Some(id) = parent {
            c.hit(id);
        }
        true
    })
}

pub fn path(parent: usize, child: usize) {
    LOCAL.with_borrow_mut(|c| c.edge(parent, child));
}

pub fn unparsed(id: usize) {
    LOCAL.with_borrow_mut(|c| c.unparse.push(id));
}
pub fn unparse_mark() -> usize {
    LOCAL.with_borrow(|c| c.unparse.len())
}
pub fn unparse_truncate(len: usize) {
    LOCAL.with_borrow_mut(|c| c.unparse.truncate(len));
}
pub fn unparse(parse: impl FnOnce() -> bool) -> bool {
    let ok = parse();
    LOCAL.with_borrow_mut(|c| {
        let nodes = core::mem::take(&mut c.unparse);
        if ok {
            for id in nodes {
                c.hit(id);
            }
        }
    });
    ok
}

pub fn pool<K: Ord, V: PartialEq>(
    pre: &std::collections::BTreeMap<K, V>,
    post: &std::collections::BTreeMap<K, V>,
    ids: [usize; 4],
) {
    for len in [pre.len(), post.len()] {
        mark(ids[len.min(2)]);
    }
    if pre.len() >= 2
        && !post.is_empty()
        && post.len() < pre.len()
        && pre.iter().any(|(k, v)| post.get(k).is_some_and(|p| p != v))
    {
        mark(ids[3]);
    }
}

fn prim<R>(ids: [usize; 2], trap: bool, out: R) -> R {
    hit(ids[usize::from(trap)]);
    out
}

pub fn fallible<T, E>(ids: [usize; 2], out: Result<T, E>) -> Result<T, E> {
    prim(ids, out.is_err(), out)
}

pub fn optional<T>(ids: [usize; 2], out: Option<T>) -> Option<T> {
    prim(ids, out.is_none(), out)
}

pub fn shift<T, S: super::KayoShiftCount>(ids: [usize; 2], a: T, b: S, op: fn(T, S) -> T) -> T {
    let trap = b.k_shift_u32() as usize >= core::mem::size_of::<T>() * 8;
    prim(ids, trap, op(a, b))
}

pub fn saturating<T: Copy>(
    ids: [usize; 2],
    a: T,
    b: T,
    exact: fn(T, T) -> Result<T, &'static str>,
    op: fn(T, T) -> T,
) -> T {
    prim(ids, exact(a, b).is_err(), op(a, b))
}
