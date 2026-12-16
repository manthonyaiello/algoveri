# Differential testing

This harness asks an interpreted Lean judge and a compiled SPARK contract judge
to assess the same input and candidate output. It compares preconditions as well
as postconditions. A finite sample can expose a difference; agreement on that
sample does not establish equivalence between the languages.

The pilots are `binary_search` and `bst_insert`. Their original specifications
in `algoveri_data/` remain unchanged. There are no witness solutions here.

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

A problem's `generator.py` may declare a set `TOTAL_PRECONDITION_ARMS` containing
any of `"lean"`, `"spark"` and `"control"`. For example,
`TOTAL_PRECONDITION_ARMS = {"lean"}` declares only Lean's input predicate total;
the SPARK and control arms still require a genuine precondition rejection.
Use this only when the arm's contract precondition is true for every input in
its domain. Machine bounds and malformed inputs remain separate checks.
The worker validates the declaration and omits `smoke-pre` only for a declared
arm. An adapter may omit that fixture when all its arms declare total
preconditions. Acceptance, postcondition rejection, malformed-input recovery,
ambient isolation and both environments' separate exception checks stay mandatory.
The two environment smokes exercise Lean and original SPARK; a control-arm smoke
uses the same rules when invoked explicitly through the worker.
The driver enforces declarations for all three arms against their batch verdicts:
any `pre: false` from an arm declared total fails the gate, including a control
verdict. Control declarations therefore assert batch totality; they do not add
a control smoke to the driver's two environment smokes.
Action results record `total_precondition_arms` when the set is nonempty;
a skipped smoke also records `precondition_rejection_skipped: true`.
The JSON and Markdown smoke summaries retain this evidence. An absent or empty
declaration preserves the existing smoke requirements and result fields.

The batch queues five disjoint shards of sixteen inputs for each of Lean,
original SPARK and weakened SPARK, plus a unit-test action: sixteen actions
with one vCPU each and a 300-second deadline each. All arms are submitted
before collection. Actions are unpinned on free nodes, with no IOD. Lean uses
`lean@1` (Lean/Mathlib 4.36.0); SPARK uses `fsf@1` (FSF 16.1.0), with SPARKlib
carried in the snapshot and `SPARKLIB_INSTALLED=False`. Only environment
smokes order execution; a report depends on the records it compares.

Re-running the command with the same checkpoint collects pending items and
reuses finished results. A failed item is retried explicitly with
`--retry "$failed_item"` on the batch command. Set `failed_item` to an item whose
latest checkpoint attempt failed or has unfinished cases; the example is
conditional on such a failure. Multiple `--retry` arguments are allowed.
A passed batch or unit-test item can be retried only when its recorded source
inputs have changed. Passed smokes can be rerun at the current clean head with
`smoke --retry smoke-lean --retry smoke-spark`, including after a rebase or a
judge-only fix. Both successful clean smokes are required by the gate. An earlier
head's smoke can be retained when its full arm-source fingerprint and resolved
environment revision match every current batch shard. Every attempt stays in the checkpoint
and exported evidence.
Explicit smoke retries bypass the action cache to request a fresh execution.
Every lost-operation retry also bypasses it, including batch judge and unit-test
items, so an unavailable cached operation cannot be selected again.
A grid collection error reporting a permanently lost operation is recorded as
`operation_lost` and can be resubmitted with `--retry`; ordinary collection
transport failures stay pending for collection. Earlier attempts and their
available measurements remain in the report, including unknown historical
deadline measurements for operations whose results could not be collected.
A lost operation with unknown timing does not block the gate after its item
has a passing retry at the same clean head. The failed attempt and unknown
measurement remain visible. An unresolved loss, other missing current-head
measurements, and every measured deadline miss still fail the gate.
`batch --rerun-batch` explicitly submits all fifteen judge shards at the current
clean head and retains previous complete runs as prior evidence. The gate requires
the full batch and unit tests to record that same clean execution head. Each
smoke must execute at that head or record the identical-source and environment
evidence described above. After executable changes, run the smokes and unit tests at the final code
commit before submitting this full batch. Later results-only commits are recorded
separately from the execution head.
An item with case errors retains its successful records. Retrying it submits
only the failed case IDs; report generation merges the repaired decisions with
the earlier successes and rejects an attempt to replace a successful verdict.
If the Lean process dies or exceeds its internal timeout, the worker preserves
every complete, flushed decision and records the remaining IDs as unfinished.
`--retry "$failed_item"` then submits only those unfinished IDs, keeping both successful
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
`cost-row -r algoveri tick-157:gate` by default, with the item identified in the
size field. Pass `--tick 158` for this tick, including its binary-search rerun.
Raw machine-specific manifests stay in grid state. The report command regenerates
both committed [results](results/binary_search/results.md) and complete JSON
evidence; never edit either results file by hand.

The committed JSON is sufficient to regenerate both result files, including
the measured comparison counts and Markdown, without scratch state, grid,
SPARKlib, Lean, Ada, or Git history:

```sh
python3 -m difftest.harness.run report --results difftest/results/binary_search/results.json --output difftest/results/binary_search
```

Replay recomputes comparisons and gate checks from supplied records, ignoring
the cached gate result. It trusts those records: it cannot authenticate their
provenance, independently check recorded source hashes, or execute the judges.
Versions and compiler flags in the report come from action evidence; missing
historical fields are labeled unrecorded. Every attempt table includes whether
the committed driver submitted it.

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
python3 -m difftest.harness.run batch --state "$pilot_state" --sparklib "$sparklib_release" --retry "$failed_item" --action-deadline 600 --deadline-reason "$retry_reason"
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

A case may add Boolean `expected_pre`, defaulting to `true`. Use `false` for
inputs expected to fail Lean's precondition. The worker still obtains each arm's
decisions; comparison validates Lean against this oracle, skips the postcondition
oracle when Lean rejects, and compares only preconditions for that case. A SPARK
arm accepting such an input is reported as a disagreement with `predicate: "pre"`,
regardless of its postcondition decision. Rejections by both arms agree.
Precondition disagreements in either direction carry this predicate label;
postconditions are compared only when both arms accept the input. Precondition
differences alone cannot satisfy the seeded wrong-output control.
The SPARK Pre rejection count and its tested-input denominator include only
representable inputs accepted by Lean. Matching rejection of a Lean-invalid
near-miss contributes solely to the separate Lean-rejected counts.
When Lean rejects cases, results add `lean_pre_rejected_inputs` (distinct
`input_index` values) and `lean_pre_rejected_cases` (candidate cases), with the
same counts in Markdown. These fields are omitted when both counts are zero,
preserving the existing pilot report format. Bounds and case errors remain
separate from predicate disagreements.

Problems with several valid outputs add Boolean `expected_post`, rather than
requiring equality with the single illustrative `correct` candidate. The Lean
decision checks that oracle. Cases without the field retain the original
equality check; binary_search's cases are unchanged.

Problems may add a separate supplied-certificate mode that instantiates the
matching part of the original Lean predicate. Existing scalar cases retain their
original comparison. For each independent certificate conjunct, an isolated
negative case carries a nonempty string `control_target` naming the weakening
selected by that case in the control arm. The report lists detections by target.
The gate requires every target to have a case accepted on Pre by all three arms,
rejected on Post by Lean and original SPARK, and accepted by weakened SPARK.
A detection for another target cannot satisfy this requirement. Case metadata
such as `certificate_checks` can record each original conjunct's truth value.
Each problem's README records dependencies between conjuncts and clauses without
an original Lean counterpart.

Adapters opt into bounded certificate smokes with `CERTIFICATE_SMOKE = True`.
Their generated named-control probes and records carrying `smoke_probe: true`
join the ordinary environment fixtures. `CERTIFICATE_SMOKE_START` may identify
the first appended input index, including accepted certificates and boundary
cases, so rejecting every supplied certificate cannot satisfy the smoke.
These checks execute the selected fixtures alongside the mandatory acceptance,
rejection, recovery and exception-path checks. They do not execute retained
scalar batch populations.

`python3 -m difftest.harness.certificate_units run --problem <problem> --state
<checkpoint> --sparklib <release>` runs a separate FSF integration unit containing
only the named control probes. It checks that every weakening accepts its
isolated counterexample. The checkpoint retains failed and successful attempts.
Use `--retry` to resubmit an unchanged failed check. No batch shards run in this
command.

`CERTIFICATE_THEOREMS` lists additional `DiffTest` bridge declarations for the
same admission audit as `pre_equiv` and `post_equiv`. Keep the two existing
`#print axioms` commands; the extra roots are checked through the structured
audit records. Adapters importing shared source helpers list their repo-relative
paths in `EXTRA_SOURCES`, which adds those files to source fingerprints.

`python3 -m difftest.harness.manifest <problems...> --output <file>` counts the
exact planned population, shards, arm actions and checks without running any
judges. It verifies that every case in each committed report retains identical
fields and reports all appended identifiers and named controls.

`--baseline-results` also accepts an earlier population contained in the current
population. Every retained case must have identical fields and an identical
verdict in each arm. New cases are assessed separately; removing or changing an
earlier case fails the baseline comparison.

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
an exact byte copy of the original, then uses `lean --run`. A separately
elaborated audit module captures the boundary and checks proof dependencies;
it adds no specification assumptions. The finite precondition quantifies over `Fin seq.size`; the finite
postcondition quantifies over `Fin result` and `Fin seq.size`, with the original
leading size bound retained. The two equivalence proofs are elaborated on every
Lean action. Their axiom audit rejects new `sorryAx` dependencies; the original implementation
and original correctness theorem retain their existing `sorry` declarations
and are never called by the judge.

The SPARK worker extracts the original package declaration unchanged and
supplies a body that returns the case's candidate. It compiles with
`-gnat2022 -gnata -gnato`; the runtime assertion policy ignores loop invariants
and loop variants. Source splitting also uses `-gnat2022`. Both judge and
unchanged-original compilation use the same runtime configuration, which checks
`SPARKlib_Full` and `SPARKlib_Logic` so that model ghosts used in
checked contracts execute. SPARKlib's normal `spark.ads` makes `SPARKlib_Full`
depend on the permanently ignored `Static` level. A temporary source
project selects SPARKlib's supplied `src/spark__exec.ads` testing
variant, whose `SPARKlib_Full` depends only on `SPARKlib_Logic`. The original
problem and carried library sources remain unchanged. Results record the
assertion policy and both normal and executable `spark.ads` hashes.
Each source project uses its own `Local_Configuration_Pragmas`: the original,
candidate body and judge retain checked contracts; only the library project
adds `Post => Ignore, Contract_Cases => Ignore`. Library preconditions stay
checked, and `SPARKlib_Full` and `SPARKlib_Logic` ghost functions execute under
both policies. Since named assertion levels
take precedence over assertion kinds, temporary library compiler inputs relabel
SPARKlib-tagged Post, Contract_Cases and Refined_Post assertions with the ignored
`Difftest_Library_Post` level. Ghost declarations, original problem sources and
carried dependency sources retain their bytes. The overlay recognizes output
aspect labels outside comments and strings; it changes only their level labels.
Library packages containing untagged output aspects also carry the output Ignore
pragma inside the package in their temporary compiler copies. This retains their
policy when a generic is instantiated in the original or judge source project.
This avoids repeatedly checking proved library output contracts
while constructing large containers. Each SPARK action's `runtime_library_policy`
records the exact library policy, its project scope, hashes of the carried
library source files, hashes of their runtime copies, the output-level overlay
and the executable SPARK source selection. Portable JSON
retains these fields and the smoke report renders the policy and source count.
Historical results without these fields retain their recorded policy.
Assertion attribution and whether the body was entered
distinguish precondition failures from postcondition failures. Other exceptions
become case-local errors. A separate harness-only `Weak` procedure retains the original
precondition and result bound but omits both partition clauses. The gate requires
an incorrect representable boundary accepted by `Weak` and rejected by Lean.

The native regression fixtures execute a formal-vector append/lookup and a
functional-sequence construction/lookup from checked ghost preconditions.
They also execute original Pre/Post rejection through a library ghost function
whose tagged Post and Contract_Cases raise if evaluated, and instantiate a
library generic with untagged Post and Contract_Cases traps in the original
source project. An original ghost's own postcondition rejects an input that
otherwise accepts. Overlay tests cover Refined_Post, nested Contract_Cases,
lowercase aspect names and preservation of strings, comments and ghost levels.
The runtime copy of `spark__exec.ads` retains its exact source hash.
The fixtures also time a
1,000,001-element formal-vector construction in a checked ghost predicate.
The large-container regression requires every native case to finish within
ten seconds, inside the thirty-second process limit, and emits its timings.
They also split the unchanged unionfind original with and without Ada 2022
enabled, demonstrating why the source splitter needs the language switch.
Portable JSON and smoke summaries retain inherited admissions, the runtime
policy and library variant hashes; the generated Markdown renders this evidence.

The gate requires both equivalence proofs, complete verdict coverage, all
original disagreements listed, machine bounds listed separately, the weakened
control caught, unit tests, and the unchanged original spec building. A genuine
original-spec disagreement is reported after completing the run; neither spec
is changed. This gate runs runtime contract checks and Lean elaboration; private
witness proofs are outside its scope. The earlier [Lean baseline](lean_baseline/results.md) and
[classification](classification.md) remain separate evidence.

## Tree-insertion pilot

Use a separate checkpoint, `--problem bst_insert --seed 158 --tick 158` on
smoke and batch commands, and `--base 3916c65` on the report command. Results go
to `difftest/results/bst_insert`. The generator draws 80 valid BST inputs:
sixteen fixtures and 64 random trees with up to sixteen nodes. Fixtures cover
empty and degenerate trees, present insertion values, zero, U64'Last, negative
insertion and stored values, and values above U64'Last. Each input gets up to
three valid output shapes and six wrong-output categories where constructible:
missing v, a lost element, an extra element, changed ordering with unchanged
membership, empty output, and duplicate v. Identical candidates are combined,
preserving their coverage tags. The generated report gives the measured count.

Trees are `null` or `[decimal_string, left, right]`. A recursive finite-set view
and executable strict-ordering check are proved equivalent to the original
Set-based contracts. The two contract theorems are audited in every Lean shard;
standard logical axioms are reported and new `sorryAx` dependencies are rejected. No original
implementation or correctness theorem is invoked. The decoder terminates using
fuel derived from the JSON encoding length, without imposing a separate tree
depth limit. The shared Lean JSON-lines protocol already supports trees.

The native wire adapter uses preorder `E` and `N` markers, preserving empty
children, shape and duplicates. Judge-side code builds two independent owned
trees. A problem-local state package supplies the candidate to the original
Insert body, which transfers it into the `in out` parameter T. The original
package declaration is extracted unchanged. The weakened control retains the
input predicate, nonemptiness and exact value-set equality, dropping output
ordering. Ordering violations and duplicate values expose that weakening.

The bounds decoder accepts named ranges such as `BOUNDS U64 0 18446744073709551615`
alongside the existing binary-search format. Every input node, insertion value
and candidate node is checked against compiler-observed bounds. Dafny's extra
`v >= 0` clause is reported: negative v satisfies Lean's input predicate but is
outside SPARK's U64 representation. SPARK's only explicit Pre is Is_Bst(T).
The insertion view equality implies nonemptiness; the report counts each
judge's acceptance of empty candidates and all observed predicate differences.

To check compatibility, preserve the committed binary-search results outside
the checkout before rerunning that pilot. Pass that file to the report command
with `--baseline-results "$binary_baseline"`. The report retains its hash, cases
and verdicts, compares every record in all three arms, and fails the gate on a
difference. This comparison can also be replayed from the exported JSON.

The tree extension changes the unique-output oracle, native scalar-bounds
decoder, candidate-state adapter, report descriptions, toolchain evidence,
tick cost attribution and committed-baseline comparison. Sharding, submission,
collection, per-case exception handling and retry retention keep their existing
interfaces. The four report/retry review items carried from the first pilot are
covered by the evidence-derived text, driver column, conditional retry examples
and explicit replay trust boundary above.

## Add a problem

Add three files under `difftest/problems/<problem>/` and select it with
`--problem <problem>`:

1. `restatement.lean`: executable finite predicates, two equivalence theorems
   with `#print axioms` audits, JSON decoding, and `main` calling
   `DiffTest.runJudge`. An original predicate that takes a precondition proof
   is related under that proof. The restatement must contain no `sorry`.
   The harness captures the original Lean environment before elaborating the
   protocol and restatement. Its final dependency walk stops at original
   declarations and rejects any remaining path to `sorryAx`, including admissions
   produced by tactics. An inherited `sorryAx` is accepted only through this
   boundary; each theorem's `original_axiom_audit` records its axioms and the
   original declarations carrying the admission. The exact original bytes and
   their hash remain in the source provenance. Original implementation and
   correctness placeholders remain outside the judge's evaluation path.
   For `bubble_sort`, `insertion_sort`, `k_smallest`, `merge_sort` and
   `quick_sort`, the worker inserts the Lean baseline's
   `lean_baseline/compatibility.lean` immediately after `import Mathlib`.
   Its `def List.Sorted := @List.Pairwise` restores the definition used by
   these originals on Mathlib 4.36.0. The baseline supplies the selection list
   and byte-preserving insertion helper. The prelude is inside the captured
   original environment; the protocol and restatement retain the same audit
   boundary. Its SHA-256 enters the Lean source fingerprint and each action's
   `compatibility_prelude` metadata, alongside the unchanged original hash and
   the combined program hash. Portable results and smoke reports retain this
   provenance. Other problems receive their original bytes directly.
2. `generator.py`: `generate(seed)` yielding cases with consecutive input
   indices, `smoke_cases()` yielding the controls below,
   `machine_bounds(case, bounds)` returning exclusion details, and
   `encode_spark(cases)` producing the Ada driver's wire format.
   `smoke-accept` must return `(true,true)` and `smoke-post` `(true,false)`.
   Each arm requires `smoke-pre` returning `(false,null)` unless it appears in
   the optional set `TOTAL_PRECONDITION_ARMS`. The worker omits that case for
   declared arms; it may be absent from the adapter when both environment-smoke
   arms declare totality. The gate checks totality against every arm's batch
   verdicts, including control, and rejects any contrary Pre decision.
   `smoke-malformed` is an error followed by accepted `smoke-after-malformed`;
   `smoke-ambient` is an additional accepted case for the ambient-variable probe.
   Both environments' separate exception checks remain required. Rerun passed
   smokes at the current clean head with
   `smoke --retry smoke-lean --retry smoke-spark`; all attempts are retained.
   Cases may specify Boolean `expected_pre` (default `true`). Set it to `false`
   for near-miss inputs: Lean must reject, its Post oracle is skipped, and a
   SPARK acceptance is reported as a Pre disagreement. For accepted inputs,
   `expected_post` or the candidate's equality to `correct` supplies the Post
   oracle. Lean-rejected inputs and candidate cases are counted separately.
3. `spark_judge.ada`: the original package's candidate-returning body plus a
   `Judge` procedure, including a weakened control selected by argument
   `control`. Emit `BOUNDS <Int32 first> <Int32 last> <Natural first> <Natural last>`
   on startup for legacy binary-search scalars, or named triples
   `BOUNDS <type> <first> <last> ...`, then `VERDICT <id> <pre> <post>` or
   `VERDICT <id> error <exception-name>` for its single case. Use `Judge_IO.Failure`
   to attribute exceptions to the tested declaration.

The shared runner discovers those names, derives shards from generated input
indices, and performs comparison and report generation. An optional `DESCRIPTION`
dictionary in the generator records representation and control descriptions for
portable reports. Scalar ranges are supplied by the native judge, and adapters
identify every field that uses them.
