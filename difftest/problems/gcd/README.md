# Divisor certificate scope

The original Lean output predicate states equality with `Nat.gcd`. The native
adapter tests equivalent divisibility and greatest-divisor obligations. Its
quotient factors are nonnegative by construction, and wrong common divisors
fail the product equality or the greatest-divisor comparison.

A negative factor cannot certify a positive input using a nonnegative reported
divisor. When both inputs and the reported divisor are zero, a negative factor
still has product zero, but the scalar already satisfies Lean's `Nat.gcd`
predicate. Rejecting only that auxiliary factor would therefore lack a rejecting
original Lean counterpart. The natural divisor and quotient domains in the
greatest-divisor implication likewise have no explicit supplied-factor interface
in the original output. The existing proper-divisor control exercises the
greatest-divisor conclusion while retaining divisibility.
