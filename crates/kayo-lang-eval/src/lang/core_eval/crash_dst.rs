#![forbid(unsafe_code)]
//! Crash-image tests of recovery code over an append-only disk log.
//!
//! The disk has no state of its own: every crash image is computed from a prefix of the log.
//! A `Sync` makes all writes up to its target durable.
//! Of the `n` writes after that, a crash keeps a prefix, all but one, or only one, which gives at
//! most `3n - 1` images instead of `2^n`.

use super::machine::{MachineTraceRecorder, TraceAction, TraceEnd};
use super::{EvalOutcome, NormativeLimits, Val, eval_fn_with_coverage};
use crate::lang::val::CtorStructVal;
use crate::lang::core_ir::{CoreProgram, IntWidth};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::sync::Arc;

/// Enum name of the events that [`disk_ops_from_trace`] reads.
const DISK_OP: &str = "DiskOp";
/// Tape of a recovery machine that receives [`CrashImage::contents`].
const DISK_TAPE: &str = "disk";
/// Tape of a recovery machine that receives [`CrashImage::acked`].
const ACKED_TAPE: &str = "acked";

/// One operation in a disk log.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DiskOp {
    /// Replaces the bytes at `key`; pending until a `Sync` covers it.
    Write {
        /// Identifier, unique in the log.
        id: u64,
        /// Written location.
        key: String,
        /// New contents of the location.
        bytes: Vec<u8>,
    },
    /// Makes the write `up_to_write` and every write logged before it durable.
    Sync {
        /// Identifier of an earlier write.
        up_to_write: u64,
    },
    /// Reports the write `write_id` to a client as durable.
    Ack {
        /// Identifier of an earlier write.
        write_id: u64,
    },
}

/// Why a crash test could not run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CrashDstError {
    /// Two writes have this identifier.
    DuplicateWrite(u64),
    /// A `Sync` or `Ack` names a write that is not logged before it.
    UnknownWrite {
        /// Position of the operation in the log.
        op_index: usize,
        /// Identifier it names.
        write_id: u64,
    },
    /// A trace event is not a [`DiskOp`].
    InvalidEvent(String),
    /// The program does not declare the recovery function or machine as the target describes it.
    InvalidTarget(String),
}

impl fmt::Display for CrashDstError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::DuplicateWrite(id) => write!(f, "duplicate write {id}"),
            Self::UnknownWrite { op_index, write_id } => {
                write!(f, "operation {op_index} names write {write_id}, which is not logged before it")
            }
            Self::InvalidEvent(event) => write!(f, "event is not a {DISK_OP}: {event}"),
            Self::InvalidTarget(reason) => write!(f, "invalid recovery target: {reason}"),
        }
    }
}

impl std::error::Error for CrashDstError {}

/// Disk contents that a crash can leave behind.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CrashImage {
    /// Number of log operations issued before the crash.
    pub crash_point: usize,
    /// Writes on disk, in log order.
    pub persisted: Vec<u64>,
    /// Issued writes that the crash lost, in log order.
    pub omitted: Vec<u64>,
    /// Bytes at each written location.
    pub contents: BTreeMap<String, Vec<u8>>,
    /// Writes acknowledged before the crash.
    pub acked: BTreeSet<u64>,
}

/// A write that needs a `Sync` before a later operation.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct MissingSync {
    /// Identifier of the unsynced write.
    pub write_id: u64,
    /// Location of the unsynced write.
    pub key: String,
    /// Position in the log of the write or `Ack` that the `Sync` must precede.
    pub sync_before: usize,
}

impl fmt::Display for MissingSync {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "missing Sync: write {} (key {:?}) is not durable before operation {}",
            self.write_id, self.key, self.sync_before
        )
    }
}

/// A crash image that recovery does not accept.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CrashFailure {
    /// The failing image.
    pub image: CrashImage,
    /// Reason given by the recovery check.
    pub reason: String,
    /// Writes to sync; empty when no `Sync` can prevent the failure.
    pub missing_syncs: Vec<MissingSync>,
}

/// What a [`CrashReport`] shows about the recovery code.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CrashStatus {
    /// Recovery accepted every image of a log with writes.
    Passed,
    /// Recovery did not accept some image.
    Failed,
    /// The log has no write, so no crash can lose data.
    Inconclusive,
}

/// Result of checking every image of [`crash_schedule`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CrashReport {
    /// Number of images checked.
    pub images: usize,
    /// Whether the log has no write; the only image is then the empty disk.
    pub no_crashable_writes: bool,
    /// Images that failed, in schedule order.
    pub failures: Vec<CrashFailure>,
}

impl CrashReport {
    /// Verdict of the report; it is [`CrashStatus::Passed`] only when the log has writes.
    #[must_use]
    pub const fn status(&self) -> CrashStatus {
        if !self.failures.is_empty() {
            CrashStatus::Failed
        } else if self.no_crashable_writes {
            CrashStatus::Inconclusive
        } else {
            CrashStatus::Passed
        }
    }
}

struct LoggedWrite<'a> {
    op_index: usize,
    id: u64,
    key: &'a str,
    bytes: &'a [u8],
}

/// Writes and acknowledgements of a log prefix; writes are named by their rank in the log.
struct LogPrefix<'a> {
    len: usize,
    writes: Vec<LoggedWrite<'a>>,
    /// The first `durable` writes are covered by a `Sync`.
    durable: usize,
    /// `(op_index, rank)` of each acknowledged write.
    acks: Vec<(usize, usize)>,
}

impl<'a> LogPrefix<'a> {
    fn new(log: &'a [DiskOp]) -> Self {
        let mut prefix = Self {
            len: log.len(),
            writes: Vec::new(),
            durable: 0,
            acks: Vec::new(),
        };
        for (op_index, op) in log.iter().enumerate() {
            match op {
                DiskOp::Write { id, key, bytes } => prefix.writes.push(LoggedWrite {
                    op_index,
                    id: *id,
                    key,
                    bytes,
                }),
                DiskOp::Sync { up_to_write } => {
                    if let Some(rank) = prefix.rank(*up_to_write) {
                        prefix.durable = prefix.durable.max(rank + 1);
                    }
                }
                DiskOp::Ack { write_id } => {
                    if let Some(rank) = prefix.rank(*write_id) {
                        prefix.acks.push((op_index, rank));
                    }
                }
            }
        }
        prefix
    }

    fn rank(&self, id: u64) -> Option<usize> {
        self.writes.iter().position(|w| w.id == id)
    }

    /// The image that keeps every durable write and the writes ranked in `kept`.
    fn image(&self, kept: &BTreeSet<usize>) -> CrashImage {
        let mut image = CrashImage {
            crash_point: self.len,
            persisted: Vec::new(),
            omitted: Vec::new(),
            contents: BTreeMap::new(),
            acked: self.acks.iter().map(|&(_, rank)| self.writes[rank].id).collect(),
        };
        for (rank, write) in self.writes.iter().enumerate() {
            if rank < self.durable || kept.contains(&rank) {
                image.persisted.push(write.id);
                image.contents.insert(write.key.to_owned(), write.bytes.to_vec());
            } else {
                image.omitted.push(write.id);
            }
        }
        image
    }

    fn images(&self) -> Vec<CrashImage> {
        let pending = self.durable..self.writes.len();
        let prefixes = (self.durable..=self.writes.len()).map(|end| (self.durable..end).collect());
        let only_one = pending.clone().map(|rank| BTreeSet::from([rank]));
        let all_but_one = pending
            .clone()
            .map(|lost| pending.clone().filter(|&rank| rank != lost).collect());
        let mut seen = BTreeSet::new();
        prefixes
            .chain(only_one)
            .chain(all_but_one)
            .filter(|kept: &BTreeSet<usize>| seen.insert(kept.clone()))
            .map(|kept| self.image(&kept))
            .collect()
    }
}

/// Checks that write identifiers are unique and that every `Sync` and `Ack` names an earlier write.
///
/// # Errors
///
/// Returns [`CrashDstError::DuplicateWrite`] or [`CrashDstError::UnknownWrite`].
pub fn validate_log(log: &[DiskOp]) -> Result<(), CrashDstError> {
    let mut written = BTreeSet::new();
    for (op_index, op) in log.iter().enumerate() {
        match op {
            DiskOp::Write { id, .. } if !written.insert(*id) => {
                return Err(CrashDstError::DuplicateWrite(*id));
            }
            DiskOp::Sync { up_to_write: write_id } | DiskOp::Ack { write_id }
                if !written.contains(write_id) =>
            {
                return Err(CrashDstError::UnknownWrite {
                    op_index,
                    write_id: *write_id,
                });
            }
            _ => {}
        }
    }
    Ok(())
}

/// Distinct images of a crash after the last operation of `log`, which must satisfy
/// [`validate_log`].
#[must_use]
pub fn pathfinder_crash_images(log: &[DiskOp]) -> Vec<CrashImage> {
    LogPrefix::new(log).images()
}

/// Distinct images of a crash after each prefix of `log`, which must satisfy [`validate_log`].
///
/// Images with the same persisted and acknowledged writes are listed once, at the first crash
/// point that has them.
#[must_use]
pub fn crash_schedule(log: &[DiskOp]) -> Vec<CrashImage> {
    let mut seen = BTreeSet::new();
    (0..=log.len())
        .flat_map(|crash_point| pathfinder_crash_images(&log[..crash_point]))
        .filter(|image| seen.insert((image.persisted.clone(), image.acked.clone())))
        .collect()
}

/// Names the unsynced writes whose loss makes `check` fail on `image`, an image of `log`.
///
/// Only a write that is lost although a later write is on disk, or although it or a later write is
/// acknowledged, can be fixed by a `Sync`.
/// The result is a minimal set of such writes that makes `check` pass when they are on disk;
/// the earliest write is preferred.
/// It is empty when `image` passes or when no `Sync` can prevent the failure.
pub fn diagnose_missing_sync(
    log: &[DiskOp],
    image: &CrashImage,
    mut check: impl FnMut(&CrashImage) -> Result<(), String>,
) -> Vec<MissingSync> {
    let prefix = LogPrefix::new(&log[..image.crash_point]);
    let persisted: BTreeSet<usize> = image
        .persisted
        .iter()
        .filter_map(|&id| prefix.rank(id))
        .collect();
    let observed_end = persisted
        .last()
        .copied()
        .into_iter()
        .chain(prefix.acks.iter().map(|&(_, rank)| rank + 1))
        .max()
        .unwrap_or(0);
    let mut repair: BTreeSet<usize> = (0..observed_end)
        .filter(|rank| !persisted.contains(rank))
        .collect();
    let mut passes = |repair: &BTreeSet<usize>| check(&prefix.image(&(&persisted | repair))).is_ok();
    if !passes(&repair) {
        return Vec::new();
    }
    for rank in repair.clone().into_iter().rev() {
        repair.remove(&rank);
        if !passes(&repair) {
            repair.insert(rank);
        }
    }
    repair
        .into_iter()
        .filter_map(|rank| {
            let write = &prefix.writes[rank];
            let later_write = persisted
                .range(rank + 1..)
                .next()
                .map(|&later| prefix.writes[later].op_index);
            let ack = prefix
                .acks
                .iter()
                .find(|&&(_, acked)| acked >= rank)
                .map(|&(op_index, _)| op_index);
            Some(MissingSync {
                write_id: write.id,
                key: write.key.to_owned(),
                sync_before: later_write.into_iter().chain(ack).min()?,
            })
        })
        .collect()
}

/// Runs `check` on every image of [`crash_schedule`] and diagnoses each failure.
///
/// `check` can call any implementation; [`core_eval_check`] calls `CoreEval`.
/// It must give the same answer each time it gets the same image.
///
/// # Errors
///
/// Returns the error of [`validate_log`].
pub fn run_crash_images(
    log: &[DiskOp],
    mut check: impl FnMut(&CrashImage) -> Result<(), String>,
) -> Result<CrashReport, CrashDstError> {
    validate_log(log)?;
    let schedule = crash_schedule(log);
    let images = schedule.len();
    let mut failures = Vec::new();
    for image in schedule {
        if let Err(reason) = check(&image) {
            let missing_syncs = diagnose_missing_sync(log, &image, &mut check);
            failures.push(CrashFailure {
                image,
                reason,
                missing_syncs,
            });
        }
    }
    Ok(CrashReport {
        images,
        no_crashable_writes: !log.iter().any(|op| matches!(op, DiskOp::Write { .. })),
        failures,
    })
}

/// Recovery code in a `.kayo` program.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RecoveryTarget {
    /// `fn name(disk: Map<Str, Bytes>, acked: List<U64>) -> Bool`, which returns whether the
    /// recovered contents are correct.
    Function {
        /// Function name.
        name: String,
    },
    /// A machine with the tapes `disk: Map<Str, Bytes>` and `acked: List<U64>`, which accepts an
    /// image by becoming quiescent in `accept_state`.
    Machine {
        /// Machine name.
        name: String,
        /// Initial values of the other tapes.
        tapes: BTreeMap<String, Val>,
        /// State that accepts the image.
        accept_state: String,
    },
}

/// `disk` and `acked` arguments of a recovery function for `image`; `acked` is ascending.
#[must_use]
pub fn crash_image_args(image: &CrashImage) -> [Val; 2] {
    let disk = image
        .contents
        .iter()
        .map(|(key, bytes)| (Val::str(key.clone()), Val::Bytes(Arc::new(bytes.clone()))))
        .collect();
    let acked: Vec<Val> = image
        .acked
        .iter()
        .map(|&id| Val::Int(IntWidth::U64, id.into()))
        .collect();
    [Val::Map(Arc::new(disk)), Val::List(acked.into())]
}

/// A check for [`run_crash_images`] that evaluates `target` with `CoreEval`.
///
/// A refusal or a reached limit fails the check.
///
/// # Errors
///
/// Returns [`CrashDstError::InvalidTarget`] when `program` does not declare `target`.
pub fn core_eval_check<'a>(
    program: &'a CoreProgram,
    target: &'a RecoveryTarget,
) -> Result<impl FnMut(&CrashImage) -> Result<(), String> + 'a, CrashDstError> {
    validate_target(program, target)?;
    Ok(move |image: &CrashImage| {
        let [disk, acked] = crash_image_args(image);
        match target {
            RecoveryTarget::Function { name } => {
                match eval_fn_with_coverage(program, name, vec![disk, acked], &BTreeMap::new()).0 {
                    EvalOutcome::Finished(Val::Bool(true)) => Ok(()),
                    outcome => Err(format!("{name}: {outcome:?}")),
                }
            }
            RecoveryTarget::Machine {
                name,
                tapes,
                accept_state,
            } => {
                let mut tapes = tapes.clone();
                tapes.insert(DISK_TAPE.to_owned(), disk);
                tapes.insert(ACKED_TAPE.to_owned(), acked);
                let run = MachineTraceRecorder::record(
                    program,
                    name,
                    tapes,
                    &[TraceAction::Resume { handle_arms: &[] }],
                    &BTreeMap::new(),
                    NormativeLimits::DEFAULT,
                );
                let last = run.steps().last().map(|step| &step.state_after);
                match (run.end(), last) {
                    (TraceEnd::Ok, Some(Val::Step(step))) => {
                        match step.state.variant_path() {
                            Some((_, state)) if state == accept_state => Ok(()),
                            _ => Err(format!("{name}: quiescent in {:?}", step.state)),
                        }
                    }
                    (end, _) => Err(format!("{name}: {end:?}")),
                }
            }
        }
    })
}

fn validate_target(program: &CoreProgram, target: &RecoveryTarget) -> Result<(), CrashDstError> {
    let invalid = |reason: String| Err(CrashDstError::InvalidTarget(reason));
    match target {
        RecoveryTarget::Function { name } => match program.fns.iter().find(|f| f.name == *name) {
            None => invalid(format!("no function {name}")),
            Some(f) if f.params.len() != 2 => {
                invalid(format!("{name} has {} parameters instead of 2", f.params.len()))
            }
            Some(_) => Ok(()),
        },
        RecoveryTarget::Machine {
            name,
            tapes,
            accept_state,
        } => {
            let Some(machine) = program.machines.iter().find(|m| m.name == *name) else {
                return invalid(format!("no machine {name}"));
            };
            if !machine.states.iter().any(|s| s.name == *accept_state) {
                return invalid(format!("{name} has no state {accept_state}"));
            }
            let declared: BTreeSet<&str> = machine.tapes.iter().map(|t| t.name.as_str()).collect();
            let given: BTreeSet<&str> = tapes
                .keys()
                .map(String::as_str)
                .chain([DISK_TAPE, ACKED_TAPE])
                .collect();
            if declared != given {
                return invalid(format!("{name} has tapes {declared:?}, not {given:?}"));
            }
            Ok(())
        }
    }
}

/// Reads the disk log that a machine emitted as `DiskOp` events, with the variants
/// `Write { id: U64, key: Str, bytes: Bytes }`, `Sync { up_to_write: U64 }` and
/// `Ack { write_id: U64 }`.
///
/// # Errors
///
/// Returns [`CrashDstError::InvalidEvent`] for any other event or trace entry.
pub fn disk_ops_from_trace(trace: &[Val]) -> Result<Vec<DiskOp>, CrashDstError> {
    let mut log = Vec::new();
    for step in trace {
        let Val::Step(step) = step else {
            return Err(CrashDstError::InvalidEvent(format!("{step:?}")));
        };
        let event = &step.event;
        if let Val::Some(event) = event {
            log.push(
                decode_disk_op(event)
                    .ok_or_else(|| CrashDstError::InvalidEvent(format!("{event:?}")))?,
            );
        }
    }
    Ok(log)
}

fn decode_disk_op(event: &Val) -> Option<DiskOp> {
    let Val::CtorStruct(csv) = event else {
        return None;
    };
    let CtorStructVal { enum_name, variant, fields } = &**csv;
    if enum_name != DISK_OP {
        return None;
    }
    let id = |field: &str| match fields.get(field)? {
        Val::Int(IntWidth::U64, n) => u64::try_from(*n).ok(),
        _ => None,
    };
    match variant.as_str() {
        "Write" => match (fields.get("key")?, fields.get("bytes")?) {
            (Val::Str(key), Val::Bytes(bytes)) => Some(DiskOp::Write {
                id: id("id")?,
                key: String::clone(key),
                bytes: bytes.to_vec(),
            }),
            _ => None,
        },
        "Sync" => Some(DiskOp::Sync {
            up_to_write: id("up_to_write")?,
        }),
        "Ack" => Some(DiskOp::Ack {
            write_id: id("write_id")?,
        }),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::super::eval_program;
    use super::*;

    fn write(id: u64) -> DiskOp {
        DiskOp::Write {
            id,
            key: format!("k{id}"),
            bytes: vec![u8::try_from(id).expect("small id")],
        }
    }

    const fn sync(up_to_write: u64) -> DiskOp {
        DiskOp::Sync { up_to_write }
    }

    const fn ack(write_id: u64) -> DiskOp {
        DiskOp::Ack { write_id }
    }

    fn persisted(log: &[DiskOp]) -> Vec<Vec<u64>> {
        pathfinder_crash_images(log)
            .into_iter()
            .map(|image| image.persisted)
            .collect()
    }

    #[test]
    fn eight_unsynced_writes_have_23_images() {
        let log: Vec<DiskOp> = (0..8).map(write).collect();
        let images = persisted(&log);
        assert_eq!(images.len(), 23);
        let mut expected: BTreeSet<Vec<u64>> = (0..=8).map(|n| (0..n).collect()).collect();
        assert_eq!(expected.len(), 9);
        expected.extend((1..8).map(|id| vec![id]));
        assert_eq!(expected.len(), 16);
        expected.extend((0..7).map(|lost| (0..8).filter(|&id| id != lost).collect()));
        assert_eq!(expected.len(), 23);
        assert_eq!(images.into_iter().collect::<BTreeSet<_>>(), expected);
        assert_eq!(pathfinder_crash_images(&log), pathfinder_crash_images(&log));
    }

    #[test]
    fn short_tails_have_no_duplicate_images() {
        for (n, count) in [(0, 1), (1, 2), (2, 4), (3, 8), (4, 11)] {
            let log: Vec<DiskOp> = (0..n).map(write).collect();
            assert_eq!(persisted(&log).len(), count, "{n} writes");
        }
    }

    #[test]
    fn writes_before_a_sync_are_in_every_image() {
        let log = [write(0), write(1), write(2), sync(1), write(3)];
        assert_eq!(
            persisted(&log),
            [vec![0, 1], vec![0, 1, 2], vec![0, 1, 2, 3], vec![0, 1, 3]]
        );
        let all = [write(0), write(1), sync(1), sync(0)];
        assert_eq!(persisted(&all), [[0, 1]]);
    }

    #[test]
    fn image_keeps_the_last_persisted_write_of_a_key() {
        let at = |id: u64, byte: u8| DiskOp::Write {
            id,
            key: "k".to_owned(),
            bytes: vec![byte],
        };
        let contents: Vec<Option<Vec<u8>>> = pathfinder_crash_images(&[at(5, 1), at(3, 2)])
            .into_iter()
            .map(|image| image.contents.get("k").cloned())
            .collect();
        assert_eq!(contents, [None, Some(vec![1]), Some(vec![2]), Some(vec![2])]);
    }

    #[test]
    fn schedule_covers_crashes_before_a_later_sync() {
        let log = [write(0), write(1), sync(1)];
        assert_eq!(persisted(&log), [[0, 1]]);
        let schedule = crash_schedule(&log);
        assert!(schedule.iter().any(|image| image.persisted == [1]));
        let keys: BTreeSet<_> = schedule
            .iter()
            .map(|image| (image.persisted.clone(), image.acked.clone()))
            .collect();
        assert_eq!(keys.len(), schedule.len());
    }

    #[test]
    fn log_without_writes_is_inconclusive() {
        let run = |log: &[DiskOp], ok: bool| {
            run_crash_images(log, |_| if ok { Ok(()) } else { Err("no".to_owned()) })
                .expect("valid log")
        };
        let empty = run(&[], true);
        assert!(empty.no_crashable_writes);
        assert_eq!(empty.status(), CrashStatus::Inconclusive);
        assert_eq!(run(&[], false).status(), CrashStatus::Failed);
        let synced = run(&[write(0), sync(0)], true);
        assert!(!synced.no_crashable_writes);
        assert_eq!(synced.status(), CrashStatus::Passed);
        assert_eq!(run(&[write(0)], false).status(), CrashStatus::Failed);
    }

    #[test]
    fn malformed_logs_are_rejected() {
        let run = |log: &[DiskOp]| run_crash_images(log, |_| Ok(()));
        assert_eq!(
            run(&[write(0), write(0)]),
            Err(CrashDstError::DuplicateWrite(0))
        );
        for op in [sync(1), ack(1)] {
            assert_eq!(
                run(&[write(0), op, write(1)]),
                Err(CrashDstError::UnknownWrite {
                    op_index: 1,
                    write_id: 1
                })
            );
        }
    }

    #[test]
    fn acknowledged_write_without_a_sync_is_named() {
        let durable_acks = |image: &CrashImage| {
            if image.acked.iter().all(|id| image.persisted.contains(id)) {
                Ok(())
            } else {
                Err("acknowledged write lost".to_owned())
            }
        };
        let report = run_crash_images(&[write(0), write(1), ack(1)], durable_acks).expect("valid log");
        assert!(!report.failures.is_empty());
        for failure in &report.failures {
            assert_eq!(
                failure.missing_syncs,
                [MissingSync {
                    write_id: 1,
                    key: "k1".to_owned(),
                    sync_before: 2
                }]
            );
        }
        let fixed = run_crash_images(&[write(0), write(1), sync(1), ack(1)], durable_acks);
        assert_eq!(fixed.expect("valid log").failures, []);
    }

    #[test]
    fn every_write_that_must_be_synced_is_named() {
        let needs_both = |image: &CrashImage| {
            let has = |id| image.persisted.contains(&id);
            if !has(2) || (has(0) && has(1)) {
                Ok(())
            } else {
                Err("write 2 without its dependencies".to_owned())
            }
        };
        let log = [write(0), write(1), write(2)];
        let image = pathfinder_crash_images(&log)
            .into_iter()
            .find(|image| image.persisted == [2])
            .expect("only write 2");
        let named: Vec<(u64, usize)> = diagnose_missing_sync(&log, &image, needs_both)
            .iter()
            .map(|missing| (missing.write_id, missing.sync_before))
            .collect();
        assert_eq!(named, [(0, 2), (1, 2)]);
    }

    #[test]
    fn failure_that_no_sync_prevents_has_no_diagnosis() {
        let never_partial = |image: &CrashImage| {
            if image.persisted.len() == 1 {
                Err("torn".to_owned())
            } else {
                Ok(())
            }
        };
        let report =
            run_crash_images(&[write(0), sync(0), write(1), sync(1)], never_partial).expect("valid log");
        assert_eq!(report.failures.len(), 1);
        assert_eq!(report.failures[0].missing_syncs, []);
    }

    const WAL_SYNC: &str =
        "rule sync_wal: Logged -> Synced { n: v => v, } where { emit DiskOp::Sync { up_to_write: 0 }; }";

    /// A transaction that sets `a = 1` and `b = 2` through a write-ahead log.
    fn wal_spec(sync_wal: bool) -> CoreProgram {
        let (rule, ready) = if sync_wal { (WAL_SYNC, "Synced") } else { ("", "Logged") };
        let source = format!(
            "enum DiskOp {{
                 Write {{ id: U64, key: Str, bytes: Bytes }},
                 Sync {{ up_to_write: U64 }},
                 Ack {{ write_id: U64 }},
             }}
             machine Writer emits DiskOp {{
                 tapes {{ n: U64, }}
                 states {{ Start, Logged, Synced, WroteA, WroteB, DataSynced, terminal Done, }}
                 rule log: Start -> Logged {{ n: v => v, }}
                     where {{ emit DiskOp::Write {{ id: 0, key: \"wal\", bytes: Bytes::from_list([1, 2]) }}; }}
                 {rule}
                 rule write_a: {ready} -> WroteA {{ n: v => v, }}
                     where {{ emit DiskOp::Write {{ id: 1, key: \"a\", bytes: Bytes::from_list([1]) }}; }}
                 rule write_b: WroteA -> WroteB {{ n: v => v, }}
                     where {{ emit DiskOp::Write {{ id: 2, key: \"b\", bytes: Bytes::from_list([2]) }}; }}
                 rule sync_data: WroteB -> DataSynced {{ n: v => v, }}
                     where {{ emit DiskOp::Sync {{ up_to_write: 2 }}; }}
                 rule ack: DataSynced -> Done {{ n: v => v, }}
                     where {{ emit DiskOp::Ack {{ write_id: 0 }}; }}
             }}
             fn replay(disk: Map<Str, Bytes>) -> Map<Str, Bytes> {{
                 match (Map::get(disk, \"wal\")) {{
                     Option::Some(wal) => Map::insert(
                         Map::insert(disk, \"a\", Bytes::slice(wal, 0, 1)),
                         \"b\",
                         Bytes::slice(wal, 1, 1),
                     ),
                     Option::None => disk,
                 }}
             }}
             fn consistent(disk: Map<Str, Bytes>, acked: List<U64>) -> Bool {{
                 match ((Map::get(disk, \"a\"), Map::get(disk, \"b\"))) {{
                     (Option::Some(a), Option::Some(b)) =>
                         a == Bytes::from_list([1]) && b == Bytes::from_list([2]),
                     (Option::None, Option::None) => List::len(acked) == 0,
                     _ => false,
                 }}
             }}
             fn recovers(disk: Map<Str, Bytes>, acked: List<U64>) -> Bool {{
                 consistent(replay(disk), acked)
             }}
             machine Recovery {{
                 tapes {{ disk: Map<Str, Bytes>, acked: List<U64>, }}
                 states {{ Replay, Check, terminal Consistent, terminal Torn, }}
                 rule run_log: Replay -> Check {{ disk: d => replay(d), }}
                 rule accept: Check -> Consistent {{ disk: d => d, acked: a => a, }}
                     where {{ requires consistent(d, a); }}
                 rule reject: Check -> Torn {{ disk: d => d, acked: a => a, }}
                     where {{ requires !consistent(d, a); }}
             }}
             test writer {{ Writer::run({{ n: 0 }}) }}"
        );
        crate::lang::elaborate_spec(&source).expect("valid spec")
    }

    fn wal_log(program: &CoreProgram) -> Vec<DiskOp> {
        match eval_program(program) {
            EvalOutcome::Finished(Val::List(trace)) => {
                disk_ops_from_trace(&trace).expect("disk events")
            }
            outcome => panic!("expected a trace: {outcome:?}"),
        }
    }

    fn targets() -> [RecoveryTarget; 2] {
        [
            RecoveryTarget::Function {
                name: "recovers".to_owned(),
            },
            RecoveryTarget::Machine {
                name: "Recovery".to_owned(),
                tapes: BTreeMap::new(),
                accept_state: "Consistent".to_owned(),
            },
        ]
    }

    fn rust_recovery(image: &CrashImage) -> Result<(), String> {
        let mut disk = image.contents.clone();
        if let Some(wal) = disk.get("wal").cloned() {
            disk.insert("a".to_owned(), wal[..1].to_vec());
            disk.insert("b".to_owned(), wal[1..].to_vec());
        }
        match (disk.get("a"), disk.get("b")) {
            (Some(a), Some(b)) if a == &[1] && b == &[2] => Ok(()),
            (None, None) if image.acked.is_empty() => Ok(()),
            state => Err(format!("{state:?}")),
        }
    }

    #[test]
    fn wal_without_its_sync_fails_and_names_the_wal_write() {
        let program = wal_spec(false);
        let log = wal_log(&program);
        for target in &targets() {
            let check = core_eval_check(&program, target).expect("declared target");
            let report = run_crash_images(&log, check).expect("valid log");
            assert!(!report.failures.is_empty());
            for failure in &report.failures {
                let [missing] = failure.missing_syncs.as_slice() else {
                    panic!("expected one missing Sync: {failure:?}");
                };
                assert_eq!((missing.write_id, missing.key.as_str()), (0, "wal"));
                assert!(failure.image.omitted.contains(&0));
            }
            assert_eq!(
                report.failures[0].missing_syncs[0].to_string(),
                "missing Sync: write 0 (key \"wal\") is not durable before operation 1"
            );
        }
    }

    #[test]
    fn wal_with_its_sync_recovers_from_every_image() {
        let program = wal_spec(true);
        let log = wal_log(&program);
        assert_eq!(log[1], sync(0));
        for target in &targets() {
            let check = core_eval_check(&program, target).expect("declared target");
            let report = run_crash_images(&log, check).expect("valid log");
            assert_eq!(report.images, crash_schedule(&log).len());
            assert_eq!(report.failures, []);
        }
    }

    #[test]
    fn callback_runs_the_same_images_as_core_eval() {
        for sync_wal in [false, true] {
            let program = wal_spec(sync_wal);
            let log = wal_log(&program);
            let mut seen_rust = Vec::new();
            let rust = run_crash_images(&log, |image| {
                seen_rust.push(image.clone());
                rust_recovery(image)
            })
            .expect("valid log");
            for target in &targets() {
                let mut check = core_eval_check(&program, target).expect("declared target");
                let mut seen_core = Vec::new();
                let core = run_crash_images(&log, |image| {
                    seen_core.push(image.clone());
                    check(image)
                })
                .expect("valid log");
                assert_eq!(seen_core, seen_rust);
                assert_eq!(core.images, rust.images);
                let found = |report: &CrashReport| -> Vec<_> {
                    report
                        .failures
                        .iter()
                        .map(|f| (f.image.clone(), f.missing_syncs.clone()))
                        .collect()
                };
                assert_eq!(found(&core), found(&rust));
            }
        }
    }

    #[test]
    fn undeclared_targets_are_rejected() {
        let program = wal_spec(true);
        let machine = |name: &str, extra: &[&str], accept_state: &str| RecoveryTarget::Machine {
            name: name.to_owned(),
            tapes: extra.iter().map(|t| ((*t).to_owned(), Val::Unit)).collect(),
            accept_state: accept_state.to_owned(),
        };
        let function = |name: &str| RecoveryTarget::Function {
            name: name.to_owned(),
        };
        for target in [
            function("absent"),
            function("replay"),
            machine("Absent", &[], "Consistent"),
            machine("Recovery", &[], "Absent"),
            machine("Recovery", &["extra"], "Consistent"),
            machine("Writer", &[], "Done"),
        ] {
            assert!(matches!(
                core_eval_check(&program, &target).err(),
                Some(CrashDstError::InvalidTarget(_))
            ));
        }
    }

    #[test]
    fn other_events_are_not_a_disk_log() {
        let program = crate::lang::elaborate_spec(
            "machine M emits U8 {
                 tapes { x: U8, }
                 rule tick { x: v => v + 1, } where { requires v < 1; emit v; }
             }
             test t { M::run({ x: 0 }) }",
        )
        .expect("valid spec");
        let EvalOutcome::Finished(Val::List(trace)) = eval_program(&program) else {
            panic!("expected a trace");
        };
        assert!(matches!(
            disk_ops_from_trace(&trace),
            Err(CrashDstError::InvalidEvent(_))
        ));
        assert_eq!(disk_ops_from_trace(&trace[..1]), Ok(Vec::new()));
    }
}
