# Original Lean elaboration baseline

All 77 originals were collected: 72 elaborated successfully and five failed.
The five failures (`bubble_sort`, `insertion_sort`, `k_smallest`, `merge_sort`,
`quick_sort`) reference `List.Sorted`, which Lean reports as an unknown
constant after `import Mathlib` in this environment. Full diagnostics follow.
No original spec was edited.

Fallback availability was checked through grid's live worker configuration:
its only advertised Lean environment revision is `lean` `1.0.0`, whose definition pins
Lean `4.36.0` and Mathlib `v4.36.0`. Lean/Mathlib `v4.25.0` is not offered,
so no fallback elaboration was run. The version decision remains on issue
[#155](https://github.com/manthonyaiello/algoveri/issues/155).

Grid environment selector: `lean@1`.
Recorded resolution: environment `lean` revision `1.0.0`, Lean `4.36.0`,
Mathlib `v4.36.0`. The existing results below are retained from that run.
One unpinned action per unchanged original, 1 vCPU, 120 s action limit; Lean limit 90 s.
Wall seconds measure Lean elaboration, or the action when the worker cannot return a measurement.
Action seconds include worker startup and version checks.
`sorry_only` means only sorry warnings; `warnings` means successful elaboration with other diagnostics.
Heads and cleanliness below come from each action's grid manifest, not the report revision.

| Problem | Result | Wall seconds | Action seconds | Head | Clean |
|---|---|---:|---:|---|---|
| ac_automata | sorry_only | 22.836 | 22.991 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| bellman_ford | sorry_only | 1.539 | 1.622 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| bfs | sorry_only | 1.564 | 1.646 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| binary_search | warnings | 1.508 | 1.587 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| bipartite_check | sorry_only | 1.505 | 1.582 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| bracket_matching | sorry_only | 21.06 | 21.207 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| bst_delete | warnings | 1.526 | 1.603 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| bst_insert | warnings | 19.255 | 19.393 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| bst_search | warnings | 18.26 | 18.399 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| bst_zig | sorry_only | 1.344 | 1.43 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| bst_zigzag | sorry_only | 1.458 | 1.53 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| bst_zigzig | sorry_only | 1.483 | 1.557 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| bubble_sort | elaboration_error | 1.43 | 1.506 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| coin_change | warnings | 1.447 | 1.521 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| cycle_detection | sorry_only | 1.467 | 1.547 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| dfs | sorry_only | 1.405 | 1.478 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| dijkstra | warnings | 1.368 | 1.439 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| discrete_logarithm | warnings | 1.341 | 1.421 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| edmond_karp | sorry_only | 1.384 | 1.456 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| fast_exponential | warnings | 1.376 | 1.446 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| gcd | warnings | 1.347 | 1.419 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| house_robber | warnings | 1.379 | 1.448 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| insertion_sort | elaboration_error | 1.334 | 1.415 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| integer_exponential | warnings | 1.337 | 1.422 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| jump_game | warnings | 1.376 | 1.448 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| k_smallest | elaboration_error | 1.368 | 1.439 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| kmp | sorry_only | 1.378 | 1.449 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| knapsack_01 | warnings | 1.338 | 1.415 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| knapsack_unbounded | warnings | 2.234 | 2.364 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| kruskal | sorry_only | 2.215 | 2.338 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| lca | sorry_only | 1.408 | 1.492 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| linear_search | warnings | 1.292 | 1.364 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| linearsys_gf2 | warnings | 2.092 | 2.209 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| llrbt_delete | sorry_only | 2.202 | 2.326 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| llrbt_flipcolor | sorry_only | 1.478 | 1.578 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| llrbt_insert | warnings | 1.348 | 1.5 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| llrbt_rotateleft | warnings | 2.28 | 2.415 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| llrbt_rotateright | sorry_only | 2.216 | 2.333 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| longest_common_subsequence | sorry_only | 1.443 | 1.536 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| longest_increasing_subsequence | warnings | 1.29 | 1.362 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| longest_palindrome_substring | sorry_only | 2.231 | 2.351 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| matrix_multiplication | warnings | 2.058 | 2.184 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| max_matching | sorry_only | 1.302 | 1.38 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| maxheap_popmax | sorry_only | 1.289 | 1.358 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| maxheap_push | warnings | 2.232 | 2.36 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| maximum_subarray_sum | warnings | 2.056 | 2.179 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| merge_sort | elaboration_error | 1.273 | 1.355 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| polymul_karatsuba | warnings | 1.274 | 1.343 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| polymul_naive | warnings | 2.224 | 2.35 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| prim | sorry_only | 2.241 | 2.365 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| push_relabel | sorry_only | 1.294 | 1.378 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| queue_dequeue | warnings | 1.307 | 1.378 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| queue_enqueue | warnings | 1.282 | 1.351 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| quick_sort | elaboration_error | 2.088 | 2.212 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| ringbuffer_dequeue | sorry_only | 2.129 | 2.254 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| ringbuffer_enqueue | warnings | 1.292 | 1.376 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| rod_cutting | sorry_only | 1.436 | 1.505 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| scc_tarjan | sorry_only | 2.229 | 2.349 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| segmenttree_build | sorry_only | 2.304 | 2.52 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| segmenttree_modify | sorry_only | 1.569 | 1.645 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| segmenttree_query | sorry_only | 1.48 | 1.563 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| sieve_method | warnings | 2.203 | 2.337 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| splaytree_splay | warnings | 2.48 | 2.604 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| stack_pop | warnings | 1.327 | 1.414 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| stack_push | warnings | 2.109 | 2.271 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| string_search_naive | sorry_only | 1.34 | 1.425 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| ternarysearchtree_delete | sorry_only | 1.577 | 1.649 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| ternarysearchtree_insert | sorry_only | 1.549 | 1.623 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| ternarysearchtree_search | sorry_only | 2.319 | 2.437 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| topological_sort | sorry_only | 2.184 | 2.306 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| trial_division_naive | warnings | 1.334 | 1.417 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| trial_division_optimized | warnings | 1.291 | 1.361 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| trie_delete | sorry_only | 2.296 | 2.452 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| trie_insert | sorry_only | 2.215 | 2.341 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| trie_search | sorry_only | 1.458 | 1.545 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| unionfind_find | warnings | 1.32 | 1.494 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| unionfind_linkroots | warnings | 2.617 | 2.749 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |

Counts: elaboration_error=5, sorry_only=37, warnings=35

## Run wall times

- smoke: 0.185 s; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; submitted 0; collected 1; cost logged: under ten seconds.
- smoke-action: 18.215 s; head `ce933d55b893a67208fc6438861366c104a88e4d`; clean `True`; submitted 1; collected 1; cost logged: True.
- batch: 79.684 s; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; submitted 77; collected 77; cost logged: True.

## binary_search

```text
algoveri_data/binary_search/lean_spec.lean:5:57: warning: Variable name `target` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _target

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/binary_search/lean_spec.lean:15:4: warning: declaration uses `sorry`
algoveri_data/binary_search/lean_spec.lean:22:88: warning: Variable name `h_precond` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h_precond

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/binary_search/lean_spec.lean:33:8: warning: declaration uses `sorry`
```

## bst_delete

```text
algoveri_data/bst_delete/lean_spec.lean:23:43: warning: Variable name `v` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _v

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/bst_delete/lean_spec.lean:32:4: warning: declaration uses `sorry`
algoveri_data/bst_delete/lean_spec.lean:51:8: warning: declaration uses `sorry`
```

## bst_insert

```text
algoveri_data/bst_insert/lean_spec.lean:23:43: warning: Variable name `v` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _v

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/bst_insert/lean_spec.lean:32:4: warning: declaration uses `sorry`
algoveri_data/bst_insert/lean_spec.lean:51:8: warning: declaration uses `sorry`
```

## bst_search

```text
algoveri_data/bst_search/lean_spec.lean:23:43: warning: Variable name `v` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _v

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/bst_search/lean_spec.lean:32:4: warning: declaration uses `sorry`
algoveri_data/bst_search/lean_spec.lean:50:8: warning: declaration uses `sorry`
```

## bubble_sort

```text
algoveri_data/bubble_sort/lean_spec.lean:5:25: warning: Variable name `v` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _v

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/bubble_sort/lean_spec.lean:14:4: warning: declaration uses `sorry`
algoveri_data/bubble_sort/lean_spec.lean:23:2: error(lean.unknownIdentifier): Unknown constant `List.Sorted`
algoveri_data/bubble_sort/lean_spec.lean:30:8: warning: declaration uses `sorry`
```

## coin_change

```text
algoveri_data/coin_change/lean_spec.lean:15:4: warning: declaration uses `sorry`
algoveri_data/coin_change/lean_spec.lean:41:5: warning: Variable name `h_precond` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h_precond

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/coin_change/lean_spec.lean:61:8: warning: declaration uses `sorry`
```

## dijkstra

```text
algoveri_data/dijkstra/lean_spec.lean:20:35: warning: Variable name `g` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _g

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/dijkstra/lean_spec.lean:78:4: warning: declaration uses `sorry`
algoveri_data/dijkstra/lean_spec.lean:101:8: warning: declaration uses `sorry`
```

## discrete_logarithm

```text
algoveri_data/discrete_logarithm/lean_spec.lean:5:32: warning: Variable name `g` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _g

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/discrete_logarithm/lean_spec.lean:5:34: warning: Variable name `h` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/discrete_logarithm/lean_spec.lean:17:4: warning: declaration uses `sorry`
algoveri_data/discrete_logarithm/lean_spec.lean:24:75: warning: Variable name `h_precond` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h_precond

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/discrete_logarithm/lean_spec.lean:36:8: warning: declaration uses `sorry`
```

## fast_exponential

```text
algoveri_data/fast_exponential/lean_spec.lean:14:4: warning: declaration uses `sorry`
algoveri_data/fast_exponential/lean_spec.lean:21:62: warning: Variable name `h_precond` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h_precond

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/fast_exponential/lean_spec.lean:30:8: warning: declaration uses `sorry`
```

## gcd

```text
algoveri_data/gcd/lean_spec.lean:5:25: warning: Variable name `a` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _a

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/gcd/lean_spec.lean:5:38: warning: Variable name `b` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _b

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/gcd/lean_spec.lean:14:4: warning: declaration uses `sorry`
algoveri_data/gcd/lean_spec.lean:21:70: warning: Variable name `h_precond` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h_precond

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/gcd/lean_spec.lean:30:8: warning: declaration uses `sorry`
```

## house_robber

```text
algoveri_data/house_robber/lean_spec.lean:24:4: warning: declaration uses `sorry`
algoveri_data/house_robber/lean_spec.lean:31:51: warning: Variable name `h_precond` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h_precond

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/house_robber/lean_spec.lean:45:8: warning: declaration uses `sorry`
```

## insertion_sort

```text
algoveri_data/insertion_sort/lean_spec.lean:5:27: warning: Variable name `v` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _v

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/insertion_sort/lean_spec.lean:14:4: warning: declaration uses `sorry`
algoveri_data/insertion_sort/lean_spec.lean:23:3: error(lean.unknownIdentifier): Unknown constant `List.Sorted`
algoveri_data/insertion_sort/lean_spec.lean:30:8: warning: declaration uses `sorry`
```

## integer_exponential

```text
algoveri_data/integer_exponential/lean_spec.lean:5:28: warning: Variable name `b` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _b

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/integer_exponential/lean_spec.lean:5:30: warning: Variable name `e` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _e

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/integer_exponential/lean_spec.lean:14:4: warning: declaration uses `sorry`
algoveri_data/integer_exponential/lean_spec.lean:21:48: warning: Variable name `h_precond` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h_precond

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/integer_exponential/lean_spec.lean:30:8: warning: declaration uses `sorry`
```

## jump_game

```text
algoveri_data/jump_game/lean_spec.lean:26:4: warning: declaration uses `sorry`
algoveri_data/jump_game/lean_spec.lean:33:57: warning: Variable name `h_precond` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h_precond

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/jump_game/lean_spec.lean:42:8: warning: declaration uses `sorry`
```

## k_smallest

```text
algoveri_data/k_smallest/lean_spec.lean:14:4: warning: declaration uses `sorry`
algoveri_data/k_smallest/lean_spec.lean:25:4: error(lean.unknownIdentifier): Unknown constant `List.Sorted`
algoveri_data/k_smallest/lean_spec.lean:34:8: warning: declaration uses `sorry`
```

## knapsack_01

```text
algoveri_data/knapsack_01/lean_spec.lean:21:53: warning: Variable name `capacity` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _capacity

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/knapsack_01/lean_spec.lean:30:4: warning: declaration uses `sorry`
algoveri_data/knapsack_01/lean_spec.lean:49:8: warning: declaration uses `sorry`
```

## knapsack_unbounded

```text
algoveri_data/knapsack_unbounded/lean_spec.lean:33:4: warning: declaration uses `sorry`
algoveri_data/knapsack_unbounded/lean_spec.lean:44:5: warning: Variable name `h_precond` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h_precond

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/knapsack_unbounded/lean_spec.lean:58:8: warning: declaration uses `sorry`
```

## linear_search

```text
algoveri_data/linear_search/lean_spec.lean:5:57: warning: Variable name `target` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _target

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/linear_search/lean_spec.lean:15:4: warning: declaration uses `sorry`
algoveri_data/linear_search/lean_spec.lean:22:88: warning: Variable name `h_precond` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h_precond

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/linear_search/lean_spec.lean:33:8: warning: declaration uses `sorry`
```

## linearsys_gf2

```text
algoveri_data/linearsys_gf2/lean_spec.lean:25:4: warning: declaration uses `sorry`
algoveri_data/linearsys_gf2/lean_spec.lean:32:109: warning: Variable name `h_precond` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h_precond

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/linearsys_gf2/lean_spec.lean:43:8: warning: declaration uses `sorry`
```

## llrbt_insert

```text
algoveri_data/llrbt_insert/lean_spec.lean:47:14: warning: Variable name `c` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _c

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/llrbt_insert/lean_spec.lean:93:4: warning: declaration uses `sorry`
algoveri_data/llrbt_insert/lean_spec.lean:112:8: warning: declaration uses `sorry`
```

## llrbt_rotateleft

```text
algoveri_data/llrbt_rotateleft/lean_spec.lean:74:4: warning: declaration uses `sorry`
algoveri_data/llrbt_rotateleft/lean_spec.lean:88:41: warning: Variable name `r` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _r

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/llrbt_rotateleft/lean_spec.lean:104:8: warning: declaration uses `sorry`
```

## longest_increasing_subsequence

```text
algoveri_data/longest_increasing_subsequence/lean_spec.lean:5:44: warning: Variable name `seq` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _seq

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/longest_increasing_subsequence/lean_spec.lean:15:4: warning: declaration uses `sorry`
algoveri_data/longest_increasing_subsequence/lean_spec.lean:46:5: warning: Variable name `h_precond` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h_precond

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/longest_increasing_subsequence/lean_spec.lean:56:8: warning: declaration uses `sorry`
```

## matrix_multiplication

```text
algoveri_data/matrix_multiplication/lean_spec.lean:29:4: warning: declaration uses `sorry`
algoveri_data/matrix_multiplication/lean_spec.lean:39:81: warning: Variable name `h_precond` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h_precond

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/matrix_multiplication/lean_spec.lean:51:8: warning: declaration uses `sorry`
```

## maxheap_push

```text
algoveri_data/maxheap_push/lean_spec.lean:25:38: warning: Variable name `v` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _v

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/maxheap_push/lean_spec.lean:34:4: warning: declaration uses `sorry`
algoveri_data/maxheap_push/lean_spec.lean:54:8: warning: declaration uses `sorry`
```

## maximum_subarray_sum

```text
algoveri_data/maximum_subarray_sum/lean_spec.lean:17:4: warning: declaration uses `sorry`
algoveri_data/maximum_subarray_sum/lean_spec.lean:24:60: warning: Variable name `h_precond` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h_precond

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/maximum_subarray_sum/lean_spec.lean:35:8: warning: declaration uses `sorry`
```

## merge_sort

```text
algoveri_data/merge_sort/lean_spec.lean:5:23: warning: Variable name `v` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _v

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/merge_sort/lean_spec.lean:14:4: warning: declaration uses `sorry`
algoveri_data/merge_sort/lean_spec.lean:23:3: error(lean.unknownIdentifier): Unknown constant `List.Sorted`
algoveri_data/merge_sort/lean_spec.lean:30:8: warning: declaration uses `sorry`
```

## polymul_karatsuba

```text
algoveri_data/polymul_karatsuba/lean_spec.lean:17:25: warning: Variable name `a` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _a

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/polymul_karatsuba/lean_spec.lean:17:27: warning: Variable name `b` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _b

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/polymul_karatsuba/lean_spec.lean:17:42: warning: Variable name `k` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _k

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/polymul_karatsuba/lean_spec.lean:25:4: warning: declaration uses `sorry`
algoveri_data/polymul_karatsuba/lean_spec.lean:32:65: warning: Variable name `h_precond` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h_precond

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/polymul_karatsuba/lean_spec.lean:46:8: warning: declaration uses `sorry`
```

## polymul_naive

```text
algoveri_data/polymul_naive/lean_spec.lean:14:25: warning: Variable name `a` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _a

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/polymul_naive/lean_spec.lean:14:27: warning: Variable name `b` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _b

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/polymul_naive/lean_spec.lean:14:42: warning: Variable name `k` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _k

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/polymul_naive/lean_spec.lean:22:4: warning: declaration uses `sorry`
algoveri_data/polymul_naive/lean_spec.lean:29:65: warning: Variable name `h_precond` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h_precond

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/polymul_naive/lean_spec.lean:43:8: warning: declaration uses `sorry`
```

## queue_dequeue

```text
algoveri_data/queue_dequeue/lean_spec.lean:9:34: warning: Variable name `q` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _q

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/queue_dequeue/lean_spec.lean:24:4: warning: declaration uses `sorry`
algoveri_data/queue_dequeue/lean_spec.lean:45:8: warning: declaration uses `sorry`
```

## queue_enqueue

```text
algoveri_data/queue_enqueue/lean_spec.lean:9:34: warning: Variable name `q` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _q

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/queue_enqueue/lean_spec.lean:14:49: warning: Variable name `v` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _v

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/queue_enqueue/lean_spec.lean:23:4: warning: declaration uses `sorry`
algoveri_data/queue_enqueue/lean_spec.lean:42:8: warning: declaration uses `sorry`
```

## quick_sort

```text
algoveri_data/quick_sort/lean_spec.lean:5:23: warning: Variable name `v` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _v

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/quick_sort/lean_spec.lean:14:4: warning: declaration uses `sorry`
algoveri_data/quick_sort/lean_spec.lean:23:3: error(lean.unknownIdentifier): Unknown constant `List.Sorted`
algoveri_data/quick_sort/lean_spec.lean:30:8: warning: declaration uses `sorry`
```

## ringbuffer_enqueue

```text
algoveri_data/ringbuffer_enqueue/lean_spec.lean:12:45: warning: Variable name `v` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _v

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/ringbuffer_enqueue/lean_spec.lean:21:4: warning: declaration uses `sorry`
algoveri_data/ringbuffer_enqueue/lean_spec.lean:42:8: warning: declaration uses `sorry`
```

## sieve_method

```text
algoveri_data/sieve_method/lean_spec.lean:14:4: warning: declaration uses `sorry`
algoveri_data/sieve_method/lean_spec.lean:21:68: warning: Variable name `h_precond` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h_precond

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/sieve_method/lean_spec.lean:33:8: warning: declaration uses `sorry`
```

## splaytree_splay

```text
algoveri_data/splaytree_splay/lean_spec.lean:16:4: warning: declaration uses `sorry`
algoveri_data/splaytree_splay/lean_spec.lean:16:0: warning: declaration uses `sorry`
algoveri_data/splaytree_splay/lean_spec.lean:35:35: warning: Variable name `v` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _v

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/splaytree_splay/lean_spec.lean:44:4: warning: declaration uses `sorry`
algoveri_data/splaytree_splay/lean_spec.lean:65:8: warning: declaration uses `sorry`
```

## stack_pop

```text
algoveri_data/stack_pop/lean_spec.lean:9:34: warning: Variable name `s` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _s

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/stack_pop/lean_spec.lean:24:4: warning: declaration uses `sorry`
algoveri_data/stack_pop/lean_spec.lean:45:8: warning: declaration uses `sorry`
```

## stack_push

```text
algoveri_data/stack_push/lean_spec.lean:9:34: warning: Variable name `s` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _s

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/stack_push/lean_spec.lean:14:46: warning: Variable name `v` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _v

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/stack_push/lean_spec.lean:23:4: warning: declaration uses `sorry`
algoveri_data/stack_push/lean_spec.lean:42:8: warning: declaration uses `sorry`
```

## trial_division_naive

```text
algoveri_data/trial_division_naive/lean_spec.lean:5:25: warning: Variable name `n` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _n

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/trial_division_naive/lean_spec.lean:14:4: warning: declaration uses `sorry`
algoveri_data/trial_division_naive/lean_spec.lean:21:52: warning: Variable name `h_precond` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h_precond

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/trial_division_naive/lean_spec.lean:30:8: warning: declaration uses `sorry`
```

## trial_division_optimized

```text
algoveri_data/trial_division_optimized/lean_spec.lean:5:25: warning: Variable name `n` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _n

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/trial_division_optimized/lean_spec.lean:14:4: warning: declaration uses `sorry`
algoveri_data/trial_division_optimized/lean_spec.lean:21:52: warning: Variable name `h_precond` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h_precond

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/trial_division_optimized/lean_spec.lean:30:8: warning: declaration uses `sorry`
```

## unionfind_find

```text
algoveri_data/unionfind_find/lean_spec.lean:23:5: warning: Variable name `h` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/unionfind_find/lean_spec.lean:28:4: warning: declaration uses `sorry`
algoveri_data/unionfind_find/lean_spec.lean:28:0: warning: declaration uses `sorry`
algoveri_data/unionfind_find/lean_spec.lean:52:4: warning: declaration uses `sorry`
algoveri_data/unionfind_find/lean_spec.lean:61:5: warning: Variable name `pre` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _pre

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/unionfind_find/lean_spec.lean:79:8: warning: declaration uses `sorry`
```

## unionfind_linkroots

```text
algoveri_data/unionfind_linkroots/lean_spec.lean:25:5: warning: Variable name `h` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/unionfind_linkroots/lean_spec.lean:31:4: warning: declaration uses `sorry`
algoveri_data/unionfind_linkroots/lean_spec.lean:31:0: warning: declaration uses `sorry`
algoveri_data/unionfind_linkroots/lean_spec.lean:59:4: warning: declaration uses `sorry`
algoveri_data/unionfind_linkroots/lean_spec.lean:84:8: warning: declaration uses `sorry`
```

## Regression checks

Grid action `job-2bb0feba-32c2-430d-807a-37387d8fa084` at `8178084d700097cfe5f8f295dd590010e5e373ba`, clean `True`: four tests passed; 0.99 s from submission to worker completion.
Below the ten-second cost logging threshold.

## Individual action cost rows

The four elaborations over ten seconds also have `cost-row -r algoveri`
entries under `lean-baseline-action:<problem>`: `ac_automata` (22.836 s),
`bracket_matching` (21.060 s), `bst_insert` (19.255 s), and `bst_search`
(18.260 s). Other individual elaborations were below that threshold.
