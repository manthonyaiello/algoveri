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
claimed. The shared path predicate also supplies `Lemma_Reachable`'s domain;
existing false scalar candidates retain its reachability conclusion checks.

The accepting boundary has exactly 10000 elements, with first value 9999 and
remaining values zero. Its original scalar postcondition is decided using the
checked direct path `[0,9999]`. `direct_post_equiv` proves that a checked direct
witness reduces the original existential to the candidate Boolean; this mode
does not enumerate 10000-element subsets. The SPARK judge executes the original
witness contract on the same path. Existing scalar cases use their original
enumeration. Another added input contains value 10001 at an interior position
of a six-element vector and checks both Boolean candidates for Pre rejection.
