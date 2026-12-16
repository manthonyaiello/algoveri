# Supplied path certificates

Scalar cases keep their original comparisons. Supplied-path cases instantiate
the path existential in the original Lean reachability predicate and execute
`Witness_Path` against that same list in SPARK. Each source, destination and
edge-step clause has an isolated failure and a control dropping only that
clause. The shortest-path witness length also has an isolated failure and control.

Nonemptiness cannot fail alone while either optional endpoint equality holds.
The original `Lemma_No_Shorter` is called on the independently generated
shortest path for reachable scalar inputs. It checks result presence and the
distance lower bound. The scalar `Weak_Lemma` drops the distance inequality,
while `Weak_Witness` also drops witness length; presence remains checked.
There is no named lemma control that isolates either conclusion. The canonical
shortest witness couples reported distance to witness length, so the broad
control's detection does not establish sensitivity to the lemma inequality
alone. A separate supplied-competitor mode could isolate these conclusions;
the current adapter does not implement it.

Supplied-path controls change only `Witness_Path`'s postcondition. They do not
change the lemma's path or endpoint preconditions. The scalar caller supplies
only valid connecting paths, so mutations admitting additional paths to the
lemma remain untested. An invalid path makes the original implication guard
false; testing that guard requires an implication comparison with vacuous
cases and its own control. The existential supplied-path rejection does not
provide that universal coverage.
