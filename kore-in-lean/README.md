# KORE-in-Lean (`kore-in-lean`)

`kore-in-lean/` is the Stage-2 Lean 4.37.0 KORE semantics library (`KoreLean`), certified evaluator, and P3 model checker inside the `kayo` monorepo.
It is anchored directly to `kayo`'s frozen Stage-1 specification (`stage1-kore-in-k-freeze`, commit `0375d0a0` in `semantics/kore/`).

## Build and Verify

```sh
cd kore-in-lean
lake build
```

Targets:
- `KoreLean` (`KoreLean.Logic` for interpreter-independent model theory and `KoreLean.Bridge`; `KoreLean` for full library and soundness proofs)
- `kore-lean`: CLI evaluator (`kore-lean DEFINITION MODULE START [--budget=N|ground] [--eval-mode=auto|cbv|step] [--verify] [--fixed-defaults] [parameter=reading ...]`)
- `kore-lean model DEFINITION MODULE START` checks P3 under the source-preserving standard, including restored source assertions.
- `kore-lean model DEFINITION MODULE START --deployed` checks P3 under `Structural.deployed` on the interpreted request from `Parser.RuleAliases.read`.
  Positive decisions cover the Boolean, Integer and guarded Mixed profiles.
  Static, unopposed definitions also admit finite constructor terms, singleton carriers under the one-step reading, and hookless tokens when no constructor coverage is required.
  The finite term check accepts uniform nullary seeds for parametric sorts.
  Packet models allow monomorphic, unhooked constructor heads over INT, BOOL and STRING leaves.
  Stationary definitions with plain symbols, no domains or axioms, and aliases built from applications and literals admit a singleton model.
  A disconnected conditional can yield a proved negative, and unsupported cases return unknown (exit 3).
  `ModelCheck.DeployedReport.finals` combines a positive decision and replayed finals for the same interpreted request.
- `kore-lean corpus` streams replayed answers and both comparison results.

`Main` uses the executable decisions in `KoreLean.ModelCheck.Runtime`.
`KoreLean.ModelCheck` proves soundness for those same decisions and packages them as reports.
`tools/check.py` checks that the report proofs stay outside the CLI import graph and limits import depth to 42 for `Main` and 48 overall.

## Stage-1 Freeze Differential Scorecard

```sh
python3 tools/scorecard.py --suite flow --mode default --contract normalized --workers 5 --budget 200 --timeout 10 --json-out .lake/default-flow.json
python3 tools/scorecard.py --suite legacy --budget 200 --timeout 2.0
```

Lean parses KORE, evaluates and replays the request, and computes both structural agreement (`Agreement.agrees`) and request-relative agreement (`Comparison.agrees`).
The scorecard reports both contracts and gates unwaived failures on `--contract` (default `raw`).
The JSON records both statuses, the expected and actual kinds and open-point sets, the input and executable hashes, and the readings supplied for each case.
Normalization rejection is a separate failure.

## Execution and replay

Use `KoreLean.CLI.evaluate` for deployed execution from Lean.
It takes the definition text, module, start text, expanded readings, budget, replay flag and evaluation mode.
Pass `true` for replay to obtain the premise of `CLI.evaluate_sound`.
The interactive evaluator, corpus runner and direct half of self-host comparison use this same API.

| Lower-level interface | Scope |
| --- | --- |
| `Exec.runSourceWith` and `Exec.verifySourceWith` | Surface checks with an explicit host compiler, before rule-alias elaboration |
| `Backend.evaluate` | Host-specific evaluator on a parsed request for the backend obligations |
| `Exec.concludeValid` | Single search and detector settlement on a validated request within the deployed pipeline |
| `App.Compare.lifted` | Outer KORE-NATIVE graph replay and decoding for self-host comparison |

For ground proofs, use `Exec.Ground.source_sound` and `Exec.Ground.source_complete` with a surface acceptance proof.
Supply `Backend.runtimeCompiler` for the deployed host or `b.host` for a particular backend.

`--fixed-defaults` fills unassigned fixed readings and activates the ten
per-use policies in the frozen registry. Explicit readings take precedence.
Without the flag, only the supplied readings apply. In Lean,
`Registry.fixedDefaults` returns just the fixed hypotheses, while
`Registry.executionDefaults` includes the policies.

- Priority resolution uses the lesser of the written priority and 200 for
  an owise conflict. An unreadable or negative priority remains unstated.
  P1 recognizes an order-sensitive fork between two provably separate ground
  targets. More complex priority comparisons can still return a ticket.
- The overload resolver checks pairwise meets of ground argument profiles.
  It uses the uncovered constructor law only at a unique least member of
  a monomorphic family. Covered reductions still require a written equation.
- Negative integer powers, float literal forms, signed zeros, division by
  zero and machine-integer list operations consult their policies at the call.
  The host leaves unnamed NaN data and unresolved word widths symbolic.

The CLI and corpus runner prepare the equality cache once per request.
Equation candidates are indexed by head, with the original order retained.
The default `--eval-mode=auto` selects call-by-value evaluation above 256 indexed equation heads and bounded rewriting otherwise.
`--eval-mode=cbv` selects the recursive evaluator for closed terms regardless of the index size.
`--eval-mode=step` selects the bounded rewriter with up to 32 passes and four premise passes at depth one.
Search and certificate replay use the same mode.
The choice does not change the signature, readings or reachability budget.
For terms over 256 nodes it skips optional cast expansion during matching.
It also preserves large existential sources verbatim to avoid repeatedly
normalizing the accumulated history. These bounds can leave symbolic
residuals. They do not change the outer search budget or establish that a
rule is inapplicable.

Both front ends use `CLI.evaluate`.
After surface validation, `Parser.RuleAliases.read` elaborates rewrite aliases of a single module.
An alias application at the head of a rewrite axiom is supported when its arguments resolve to closed constants, its sort arguments are ground, and the alias forwards its formals, in either order, into a rewrite, another alias or itself.
Arguments may contain identity aliases, and the applied axiom may have attributes and unused sort parameters.
A rewrite alias in an argument, another subterm, a claim or the start stops elaboration.
The reader checks every alias declaration in the definition, including unused declarations.
Under the t419 reading, substitution eliminates syntactic macros before a frame is built.
Only surviving pointwise aliases impose `Model.Defines`. For example,
`broken(@U,Y) := Y` can be a macro even though interpreting it as a relation
would force an empty result on an empty first argument.
A rewrite alias must take element variables as formals.
`Parser.RuleAliases.set_source_no_model` covers a set source in any argument position.
With an element source and any set argument, `set_formal_no_model_of_pair`
requires two distinct values of the rewrite sort. That condition matters.
`set_target_counterexample` proves that a one-element carrier with empty
steps and an empty relation satisfies the alias law for
`h(X,@U) := \rewrites(X,@U)`.
Every axiom or start that reaches a rewrite through an alias outside this fragment stops the request with `unsupported = "unsupported:alias"`.
No rule is omitted silently.
The elaborated request passes P1 a second time, and its refusal is returned as the answer.
Execution and replay use the elaborated request.
The raw parser and `Exec.runSourceWith` retain the written applications.

The parser supplies the written syntax and singleton associative uses to
`Alias.Written` in the isolated logic. `Parser.RuleAliases.transfer` proves
that an accepted reading preserves transitions, P2 finals and P3 model existence
under this macro interpretation. `Elaborates.complete` tracks the position of each expanded rule.
For pointwise interpretations `Expands.denote` and `ValueSteps.denote` compose
the local instantiated call laws (`CallLaws`) through chains and under binders.
`identity_denote` handles sorted arguments, including empty and multivalued ones.
`forwarding_denote`, `element_formals_denote` and `reversed_formals_denote`
require singleton arguments for binary forwarding and rewrites.
Closed syntax alone gives no such guarantee.
`CLI.evaluate_sound` covers replayed answers, from surface refusals through
structural detection, refinement, retry and certificate confirmation. It records
which standard validates an undetermined result.
`RuleAliasModel.realizes` supplies a two-value model with an actual step.

### Verification layers

An answer is replayed by the route that produced it.
The corpus runner requests replay automatically.
The CLI requests it with `--verify`.

- Graph answers go through `Exec.concludeValid` and replay through `Exec.confirm`.
  Replay checks the underlying graph certificate with `Exec.verify` and repeats end settlement.
  `Parser.RuleAliases.graph` relates the checked source to graph replay and P2 on the elaborated request.
  `Parser.RuleAliases.settled` does the same for a settled inconsistency.
- Early structural ends come from `Rulings.Structural.beforeSearch` and replay through `Rulings.Structural.replay`.
  They carry no graph certificate, and `Exec.verify` rejects them.
  `Rulings.Structural.replay_sound` proves the catalogue obligation of a replayed end.
  `Parser.RuleAliases.structural` traces it to the checked source.
- Ends issued by the reader replay through `Parser.RuleAliases.replay`, which reads the text again.
  `Parser.RuleAliases.halted` classifies them as a ticket or as the P1 refusal of the elaborated request.
- Surface and validity refusals are checked against the original text by `Exec.verifySource`.

### Rule conventions

A requires is identified on the conjuncts of the left side, in any order and nesting, with `\top` dropped.
t307 applies where a truth test `\equals(E, true)` at the Bool sort, with `E` a predicate, is a conjunct beside a conjunct that is no predicate.
Matching, competing rule applicability and transition closure all read the same left side, `Rule.lhs`.
`Signature.predicateRequires` keeps an unselected reading distinct from `evaluates-to-true`.
Where the reading is unselected and a rule's left side holds such a truth test, the end is open on `kk:t307-req-predicate-at-bool`.
Where the reading is `can-evaluate-to-true` and the truth test is no such conjunct, the end is `unsupported = "unsupported:connective"`.

An ensures is identified on the two operands of the right side's top conjunction.
Requires and ensures classification normalizes propositional connectives recursively, including inside equality operands.
It flattens conjunctions and disjunctions and removes duplicate operands, including binders that differ only in bound names.
It simplifies units, absorbing elements and negations and preserves implication keys for rules and function equations.
`Model.Sorted.plain_eq` proves denotation preservation for typed patterns.
The reader expands value aliases on both sides of a rule by capture-avoiding substitution.
Arguments may be variables or applications built from variables and symbols.
Any unresolved alias in a rule stops the request with the alias ticket.
One operand must have the ensures form and the other must be no predicate.
The parser folds a conjunction of three or more operands into a right nested chain.
Where a right side could be such a chain and holds an ensures form, the written arity is not recoverable.
Under `undefined-rhs-does-not-block` such a right side ends in `unsupported = "unsupported:connective"`.
`Exec.gate` issues these ends before the symbolic search and before every early structural end.
An inconsistency found by `inconsistent?`, `refute?` or `Structural.priorClash` is answered before the gate.
These checks read the written assertions and hooked values and do not read `Rule.lhs` or `Rule.post`.
The flip of t307 is accepted on more left sides than the frozen `lhsReq` reads: several truth tests, or one beside other predicate conjuncts.

Under `dv-outside-domain=not-valid`, P1 refuses a request naming `kk:t815-dv-outside-domain` in two cases.
The first is a `FLOAT.Float` domain value whose string is a literal under no reading of t90.
The second is a domain value at a sort with neither a hook nor `hasDomainValues{}()`.
The attribute requires empty sort and term argument lists.
The check covers the start, the axioms, the claims and the alias right sides.
`Builtin.BinaryFloat.literal_eq` proves that the check and the float reader share one syntax.
A domain value at another hook with a literal language, or at a sort that is not a ground nullary sort, stops the request with `unsupported = "unsupported:hook-lit"`.
`INT.Int`, `BOOL.Bool` and `BYTES.Bytes` are settled by t405 and unchanged.

An empty list produced by `LIST.make` can be written by any nullary
`LIST.unit` instance at its sort, including a polymorphic instance or a
declaration with additional hooks. Without a writer, the detector needs
a final whose output determines the missing value in every realizing
model. It checks injectivity along a path to the value. A one-valued
wrapper may be constant, so totality alone is insufficient. For example,
the frozen argument for `c6296` exhibits a model that separates two
values but also admits models in which they coincide.

`BufferModel.realizes` and `RangeMapModel.realizes` prove P3 for concrete
runtime requests. Their `declared` theorems check the operation profiles.
The range map example selects merged adjacency and includes the integer
and range injections into KItem.

The MInt census is keyed by the width argument of a sort, across every declaration hooked `MINT.MInt`.
The census reads the written literals of the start, axioms, claims and alias right sides.
It also reads alias instances reached from the start and active axioms with their sort arguments installed.
Claims, simplification axioms and unused alias declarations contribute only their written literals.
Where an instance cannot be enumerated, the census is marked as conflicting and no width is resolved.
A compound width argument never reads a width from the name or number of its head.
Its width comes from the literal census of the full argument alone.
The host evaluation, token evidence, model width laws, refutation and replay share this census.
The runtime host withholds every call that mentions a sort whose width the start's suffixes and the text's suffixes read differently.
A disputed index can retain its text-only bound in a rule image, without authorizing a lookup or token simplification.

## Standing Invariants

- Every milestone must pass `lake build` with 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`, and 0 standalone `axiom`.
- Every passing `.finals` answer must pass the replay of its route: `Exec.verify` for a graph certificate, `Rulings.Structural.replay` for an early structural end.
- `KoreLean.Logic` must remain free of parser, interpreter, host, and search dependencies.
- `kore-in-lean/` has zero Cargo coupling; `Cargo.toml` does not build Lean and `lakefile.toml` does not build Rust.

## Command line and regression checks

Use `--help` or `--version` on each executable.
Both interactive commands check keys, duplicates and allowed values before reading inputs.
The streaming corpus path keeps the execution reading so it can replay inadmissibility as a classified end.
`kore-lean --list-readings` lists the admissible values, including policy names.
Both interactive commands accept `--json`.
The default search budget is 10000.
A zero budget checks the source, elaborates aliases and prepares the index, then returns exit 3 without attempting structural deductions or refutation.
Early reader refusals and tickets remain classified.
Run `python3 tools/check.py` after building, then `lake build tools && lake env lean --run tools/Run.lean` for the regression probes.
The Lean runner includes `tools/CLIFixtures.lean`, which exercises the built CLI with KORE inputs and checks exact results. Run `python3 tools/cli_test.py` for option handling and report validation.

## Written self-host comparison

Build from the repository root with the release `kayo` binary on PATH.

```sh
kayo compile semantics/kore/kore.k --main-module KORE-NATIVE \
  --syntax-module KORE-NATIVE-SYNTAX --emit-standard-kore -o /tmp/kore-t5-bench
cd kore-in-lean
lake build
python3 tools/semantics_suite.py /tmp/kore-t5-bench/definition.kore
```

`kore-lean-compare DEFINITION_FILE` reads one TSV case per line from stdin
and flushes one JSON result per case. The seven fields are the case name,
definition file, module, start file, written READINGS pattern, comma-separated
explicit assignments and numeric budget. The sixth field may be empty.
The direct evaluator applies fixed defaults after checking the explicit
hypotheses against the written input. The outer evaluator uses fixed defaults.
The optional `--batch-ms N` mode runs up to 24 cases concurrently, waits
for EOF and emits results in input order. A deadline returns exit 3.
The Python suite exits nonzero on a missing, undecodable, mismatched or
unverified result. It defaults to six isolated workers and a 30-second
deadline per process including program load. Use `--jobs 0` for one shared
timed batch, where the deadline starts after loading. Successful comparisons
report the graph length in `outerRows` and the two replay flags in `replay`
and `outerReplay`. Isolated timeouts carry no replay claim.

The definition, declaration indexes, equation tables and rule schedule are
shared across the batch. Start-specific host choices and word widths are
recomputed. Search proposes an outer graph. Only a successful `Exec.verify`
with the full deployed host permits decoding. The direct observation must
also replay. The comparator uses `Agreement.agrees` without any expected
answer from the corpus.

The written codec preserves all four input trees, including raw spelling
and associative wrappers. See `SelfHost.Written.Fidelity.recover_read` and
`SelfHost.decode_encode`. The latter requires representable binders and sort
names and covers all seven end forms. `SelfHost.WrittenFixed` is conditional
on a verified lifted graph, successful decoding, direct replay and agreement.
`WrittenFixed.ofConfigurations` instead derives decoding and agreement from
the configuration image. Neither establishes that search produces an answer.
See [the hardening report](HARDENING.md) for the measured limitation.
