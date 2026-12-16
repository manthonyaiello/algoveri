# Bellman–Ford certificate coverage

Existing scalar and supplied-certificate cases retain their candidates and
comparison meaning. Supplied cases compare the complete original result
predicate and its concrete path or cycle witness. New cases repeat the isolated
certificate failures with individually named controls. Each control preserves
the other witness conjuncts, result length, all other attaining paths and every
enumerated original lower-bound check.

| Witness | Independent failure | Control |
|---|---|---|
| Attaining path | Consecutive vertices are not an edge | Drop path validity |
| Attaining path | First vertex differs from the source | Drop source equality |
| Attaining path | Last vertex differs from the certified vertex | Drop destination equality |
| Attaining path | Weight differs from the reported distance | Drop weight equality |
| Negative cycle | Consecutive vertices are not an edge | Drop path validity |
| Negative cycle | First and last vertices differ | Drop closure |
| Negative cycle | Weight is zero | Drop negative weight |

Endpoint clauses imply a nonempty attaining path. Negative weight requires an
edge and therefore implies cycle length greater than one. These dependent
clauses cannot fail alone while the remaining conjuncts hold. The original
lower-bound lemma's endpoint bound follows from a bounded source and valid
steps in a well-formed graph.

`Check_Paths` calls the original `Lemma_No_Shorter` on enumerated valid walks
from the source. Existing scalar cases can falsify its distance-presence or
weight-bound conclusion. The broad scalar control omits all witness and lemma
checks, and every named path/cycle control retains the original lemma calls.
There is no named control that isolates either lemma conclusion, so these
cases do not establish individual mutation sensitivity. A separate lemma
control could test such a conclusion while retaining the witness contracts;
the current adapter does not implement one.

The witness controls also do not mutate the lemma's path/source precondition.
Its caller enumerates only valid walks from the source, leaving mutations
that admit additional certificates untested. An invalid path or wrong source
makes the original lemma's implication guard false. Guard sensitivity would
require a separate implication mode with vacuous cases and its own control;
an attaining-path rejection does not exercise it.

`certificate_equiv` relates the executable supplied-certificate predicate to
the original Lean path and weight predicates. The gate requires a detection
for each of the seven named controls. Existing broad controls keep their
original behavior.

The isolation table describes SPARK's executable witness clauses. Lean states
weight relationally, requiring an edge at every consecutive pair. Its step
clause cannot fail alone while a relational weight witness holds. The invalid
path controls retain SPARK's total default-zero weight sum; Lean rejects the
complete original path or cycle body. No independent failure of Lean's
dependent step and weight clauses is claimed.
