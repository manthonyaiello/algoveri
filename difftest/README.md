# Differential testing

This harness asks an interpreted Lean judge and a compiled SPARK contract judge
to assess the same input and candidate output. It compares preconditions as well
as postconditions. A finite sample can expose a difference; agreement on that
sample does not establish equivalence between the languages.

The first pilot is `binary_search`. Its original specifications in
`algoveri_data/` remain unchanged. There are no witness solutions here.

## Run and resume

Use Python 3.9 or later, `grid`, `git`, and `cost-row` on the client. No Python
packages are required. Every build, elaboration, unit test and judge execution
runs through grid. Commit the harness before submission: the runner rejects a
dirty worktree. Checkpoints belong outside the checkout.

Set `pilot_state` to a scratch checkpoint filename and `sparklib_release` to an
Alire SPARKlib **16.1.0** release directory. Then run:

```sh
python3 -m difftest.harness.run smoke --state "$pilot_state" --sparklib "$sparklib_release"
python3 -m difftest.harness.run batch --state "$pilot_state" --sparklib "$sparklib_release"
python3 -m difftest.harness.run report --state "$pilot_state" --output difftest/results/binary_search
```

The two smokes independently exercise an accepted candidate, a rejected
postcondition, a rejected precondition, malformed input, recovery after that
error, and an ambient-variable probe. Separate executed fixture programs raise
a real IO exception through the Lean per-case catch and a real Program_Error
through Ada Judge_IO.Failure, between two successful decisions. The fixture
entry points are absent from the production judge programs. Neither production
judge contains a runtime fault hook. The SPARK smoke also compiles the
unchanged original body. A successful smoke is required before a batch.
If SPARKlib containers cannot build, stop and report that failure.

The batch queues five disjoint shards of sixteen inputs for each of Lean,
original SPARK and weakened SPARK, plus a unit-test action: sixteen actions
with one vCPU each and a 300-second deadline each. All arms are submitted
before collection. Actions are unpinned on free nodes, with no IOD. Lean uses
`lean@1` (Lean/Mathlib 4.36.0); SPARK uses `fsf@5` (FSF 16.1.0), with SPARKlib
carried in the snapshot and `SPARKLIB_INSTALLED=False`. Only environment
smokes order execution; a report depends on the records it compares.

Re-running the command with the same checkpoint collects pending items and
reuses finished results. A failed item is retried explicitly, for example
`--retry lean-2` on the batch command. Multiple `--retry` arguments are allowed.
A passed item can be retried only when its recorded source inputs have changed.
`batch --rerun-batch` explicitly submits all fifteen judge shards at the current
clean head and retains previous complete runs as prior evidence. The gate requires
the full batch, both smokes and unit tests to record that same clean execution
head. After executable changes, run the smokes and unit tests at the final code
commit before submitting this full batch. Later results-only commits are recorded
separately from the execution head.
An item with case errors retains its successful records. Retrying it submits
only the failed case IDs; report generation merges the repaired decisions with
the earlier successes and rejects an attempt to replace a successful verdict.
If the Lean process dies or exceeds its internal timeout, the worker preserves
every complete, flushed decision and records the remaining IDs as unfinished.
`--retry lean-2` then submits only those unfinished IDs, keeping both successful
decisions and finished case-error records. A finished malformed case is not
re-executed merely because its process later dies.
Successful records are retained even when a different item fails. Collection
transport failures stay pending. Report-only changes do not invalidate judge
results. An additional `tests` phase runs only the unit-test action after smokes.
The runner and report reject records whose executable source inputs changed.
Full-line Ada documentation edits preserve results when the recorded source
and current source have identical remaining code.

Each result records the actual snapshot SHA, cleanliness, resolved environment
revision, source hashes and wall seconds. Steps over ten seconds are logged via
`cost-row -r algoveri tick-157:gate`, with the item identified in the size field.
Raw machine-specific manifests stay in grid state. The report command regenerates
both committed [results](results/binary_search/results.md) and complete JSON
evidence; never edit either results file by hand.

The committed JSON is sufficient to regenerate both result files, including
the measured comparison counts and Markdown, without scratch state, grid,
SPARKlib, Lean, Ada, or Git history:

```sh
python3 -m difftest.harness.run report --results difftest/results/binary_search/results.json --output difftest/results/binary_search
```

Scratch state is needed to collect or resume grid jobs, rather than to reproduce
the published report. It contains job submission history; public, portable
evidence from that history is exported into the committed JSON. Host-specific
grid manifests and the dependency archive are excluded. The first report from
scratch state measures SPARK source equality against `--base` (the pilot BASE
by default); replay renders those recorded hashes and the comparison result.
The earlier Lean baseline is linked as a separate run, without asserting a
baseline count that this pilot measured.

After a reviewed change confined to failure handling, `report --state` can
retain successful historical batch verdicts with `--reuse-reason <file>`.
The JSON records the rationale, current source hashes and reviewed head beside
the original action SHAs. New environment smokes and unit tests must pass at
their current source inputs. This does not relabel old evidence as a new run
or satisfy the requirement for a full batch at the current execution head.
The report compares complete runs case by case, listing identical and differing
verdict counts per arm and every difference. Each current shard's measured wall
time is shown against the action deadline recorded in its grid manifest.

## Deadlines and retries

The designed action deadline is **300 seconds**. The gate checks **every
attempt**, including earlier attempts at the same executable head. A later
successful retry cannot erase a deadline miss. Current and historical misses
are counted in the report headline; the report lists every attempt's wall
time and actual limit. Historical failures stay visible when a new code
revision passes at the designed deadline.

Use this committed driver for all submissions, including diagnostic retries.
Legacy attempts remain in the evidence with their original provenance. For an
explicitly justified nonstandard limit, write the explanation
to a file and use:

```sh
python3 -m difftest.harness.run batch --state "$pilot_state" --sparklib "$sparklib_release" --retry lean-2 --action-deadline 600 --deadline-reason "$retry_reason"
```

`--action-deadline` defaults to 300 and must be at least 30 seconds. Any value
other than 300 requires a nonempty `--deadline-reason` file. The driver records
the requested limit and explanation, and the collector records the actual
manifest limit. The Lean process timeout leaves twenty seconds for collecting
its completed decisions before the action deadline. A larger diagnostic limit
does not change the designed 300-second requirement or make a missed current
attempt pass. Do not submit retries outside the driver.

## Case protocol

The generator produces JSON-lines records containing `schema`, `problem`, a
unique `id`, `input_index`, `seed`, an `input` object, `candidate`, `correct`,
and coverage `tags`. Integer values are decimal strings, preserving unbounded
Lean values without floating-point conversion. Structured inputs and outputs
can use JSON objects and arrays.

The shared Lean protocol decodes JSON and returns an ID, Boolean `pre`, and
Boolean or null `post`. A rejected precondition has an unevaluated null
postcondition. The Ada adapter uses a simple line protocol and emits the same
decisions. Lean runs **one process per shard**, imports Mathlib once, and
decides every case inside its own try/catch. It flushes each completed record.
A decoding error or exception produces that case's `error` record and the
shard continues. A process death preserves its captured output and marks only
unfinished cases for retry. The Ada driver
accepts one case per invocation, so malformed fields cannot consume another
case's input; its native processes remain separate while compilation is shared
by the shard. A population case's ID or fields cannot select the separate
exception-check programs. An additional
smoke sets the old fault variable for a valid case to check that it has no effect.
Missing and duplicate IDs become case errors at the worker
boundary; an unresolvable population mismatch is a protocol error.
Case errors and an uncaught seeded control each fail the gate independently.
Errors are listed separately from disagreements.

For inputs or outputs outside the Ada scalar types, the worker returns an
explicit `bounds` record and null contract decisions. These are representation
exclusions, not observed precondition failures. Every such record lists the
field, value, type and compiler-observed limits. The full Lean verdict is still
recorded. Representable inputs rejected by the SPARK precondition are genuine
disagreements, even if the postcondition cannot then be evaluated.

## Binary-search pilot

Seed 157 selects 64 random sorted arrays, of lengths zero through 32, in addition
to sixteen fixed inputs. Fixtures include empty arrays, duplicates, signed
extrema, and elements and targets just outside Int32. Every generated input
satisfies the original Lean precondition. For each input, the oracle counts
elements strictly less than the target. Distinct candidate boundaries include
that count, its nonnegative neighbors, zero, size, size plus one and a value
above Natural's range. The generated results record the exact deduplicated count.

Lean position `i` maps to SPARKlib vector index `i + 1`. The result remains a
zero-based boundary. Lean `Int` maps to Ada `Int32` (-2147483648 through
2147483647), and result `Nat` maps to `Natural` (0 through 2147483647 in the
observed environment). Both originals limit sequence length to 2147483647.
These machine-type bounds follow Verus and are listed separately, as required
by [the parent issue](https://github.com/manthonyaiello/algoveri/issues/5).
The SPARK Pre and Lean precondition agree on representable binary-search
inputs, so this pilot requires no extra representable Pre-rejection class.
The report counts distinct inputs for which SPARK Pre was actually evaluated
and states how many it rejected, separately from machine-bound exclusions.

The Lean worker appends shared protocol code and the problem's restatement to
an exact byte copy of the original, then uses `lean --run`. It supplies no new
prelude. The finite precondition quantifies over `Fin seq.size`; the finite
postcondition quantifies over `Fin result` and `Fin seq.size`, with the original
leading size bound retained. The two equivalence proofs are elaborated on every
Lean action. Their axiom audit rejects `sorryAx`; the original implementation
and original correctness theorem retain their existing `sorry` declarations
and are never called by the judge.

The SPARK worker extracts the original package declaration unchanged and
supplies a body that returns the case's candidate. It compiles with
`-gnat2022 -gnata -gnato`; the runtime assertion policy ignores loop invariants
and loop variants. Assertion attribution and whether the body was entered
distinguish precondition failures from postcondition failures. Other exceptions
become case-local errors. A separate harness-only `Weak` procedure retains the original
precondition and result bound but omits both partition clauses. The gate requires
an incorrect representable boundary accepted by `Weak` and rejected by Lean.

The gate requires both equivalence proofs, complete verdict coverage, all
original disagreements listed, machine bounds listed separately, the weakened
control caught, unit tests, and the unchanged original spec building. A genuine
original-spec disagreement is reported after completing the run; neither spec
is changed. This gate runs runtime contract checks and Lean elaboration; private
witness proofs are outside its scope. The earlier [Lean baseline](lean_baseline/results.md) and
[classification](classification.md) remain separate evidence.

## Add a problem

Add three files under `difftest/problems/<problem>/` and select it with
`--problem <problem>`:

1. `restatement.lean`: executable finite predicates, two equivalence theorems
   with `#print axioms` audits, JSON decoding, and `main` calling
   `DiffTest.runJudge`. An original predicate that takes a precondition proof
   is related under that proof. The judge must avoid original sorry-bearing code.
2. `generator.py`: `generate(seed)` yielding cases with consecutive input
   indices, `smoke_cases()` yielding IDs `smoke-accept`, `smoke-post`, and
   `smoke-pre`, error and recovery controls, `machine_bounds(case, bounds)` returning exclusion details, and
   `encode_spark(cases)` producing the Ada driver's wire format. Smoke verdicts
   must respectively be `(true,true)`, `(true,false)`, and `(false,null)`;
   `smoke-malformed` is an error followed by accepted `smoke-after-malformed`.
   `smoke-ambient` is an additional accepted case for the ambient-variable probe.
3. `spark_judge.ada`: the original package's candidate-returning body plus a
   `Judge` procedure, including a weakened control selected by argument
   `control`. Emit `BOUNDS <Int32 first> <Int32 last> <Natural first> <Natural last>`
   on startup, then `VERDICT <id> <pre> <post>` or
   `VERDICT <id> error <exception-name>` for its single case. Use `Judge_IO.Failure`
   to attribute exceptions to the tested declaration.

The shared runner discovers those names, derives shards from generated input
indices, and performs comparison and report generation. The pilot's scalar
bounds protocol supports Int32 and Natural scalars; a problem requiring
different representation types must extend that protocol explicitly.
