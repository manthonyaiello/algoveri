# Jump-game certificate and boundary coverage

Scalar cases retain the original increasing-subset enumeration and Boolean
comparison. Supplied-path cases instantiate the original existential's path
predicate and execute `Witness_Path` on that list. Start, final endpoint,
strict increase and jump upper limits each receive an isolated false case and
a control dropping only that conjunct.

Nonemptiness follows from either optional endpoint equality. The explicit
index bounds cannot fail alone under the retained endpoints and strict
increase: every position lies between the first value zero and final value
`nums.length - 1`. Negative positions also have no natural-valued Lean
counterpart. These dependencies explain why no isolated bounds control is
claimed.

The scalar judge calls `Lemma_Reachable` only for enumerated valid jump paths;
false scalar candidates exercise its reachability conclusion. The broad scalar
control omits that obligation together with the witness. Supplied-path controls
weaken only `Witness_Path`; they do not change `Lemma_Reachable`'s precondition.
Mutations admitting additional paths to that lemma remain untested because
the scalar caller still filters them through `Is_Valid_Jump_Path`.

An invalid path makes the original lemma's implication guard false. A separate
implication mode with vacuous cases and a guard control would be needed to
test those mutations. The existential supplied-path rejection does not test
that universal implication.

The accepting boundary has exactly 10000 elements, with first value 9999 and
remaining values zero. Its original scalar postcondition is decided using the
checked direct path `[0,9999]`. `direct_post_equiv` proves that a checked direct
witness reduces the original existential to the candidate Boolean; this mode
does not enumerate 10000-element subsets. The SPARK judge executes the original
witness contract on the same path. Existing scalar cases use their original
enumeration. Another added input contains value 10001 at an interior position
of a six-element vector and checks both Boolean candidates for Pre rejection.
