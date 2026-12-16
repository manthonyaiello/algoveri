# Positional permutation scope

The generator supplies isolated `certificate-distinctness-only` and
`certificate-element-match-only` cases. Both use non-permutation outputs that
Lean rejects through its original `List.Perm` predicate. Their positional
length, bounds and the other positional conjunct remain true, as checked in
`certificate_checks`. Every existing case retains the control that drops
distinctness and element correspondence together.

Two appended copies select independent named controls:

| New case | Existing source | Input index | Omitted conjunct | Retained positional conjunct |
|---|---|---:|---|---|
| merge-certificate-distinctness | i002-c10 | 2 | distinctness | element correspondence |
| merge-certificate-element-match | i001-c04 | 1 | element correspondence | distinctness |

The first uses input `[1,0]`, output `[0,0]` and positions `[2,2]`. The second
uses input `[0]`, output `[1]` and positions `[1]`. Each is sorted and has the
original input length. The controls retain positional length, index bounds and
the other positional conjunct. Both environment smokes require rejection of
these copies, and a native integration unit requires each named control to
accept its matching copy. The complete population also passes its gate, with
both named controls caught on their respective copies.

At seed 192, all 844 existing case records remain unchanged. The two copies
reuse their source input indices, yielding 846 cases over 80 inputs and five
shards. Existing cases keep their original native control contract and Lean
value-level predicate.

The complete report contains 2538 arm verdicts. All 2532 retained verdicts match
the earlier 844-case report. Original disagreements and case errors are zero;
the two added cases raise caught control differences from 135 to 137. The public
report records cases, verdicts, baseline comparisons and source audits.

Short index sequences cannot retain defined correspondence for every output
position. A longer sequence can fail length alone, but its first input-length
positions still bijectively match the output, so Lean accepts the value
permutation. Neither length-only form yields a rejecting Lean counterpart.
Bounds are also required by source-vector element access preconditions.
An out-of-range source position cannot preserve defined element correspondence.

A malformed positional certificate for an output that already is a permutation
has no rejecting original Lean counterpart. That limitation does not apply to
the isolated non-permutation cases and their named-control copies. The original
Lean and SPARK specifications remain unchanged.
