# Original Lean elaboration baseline

Latest results: 77/77 elaborate successfully. sorry_only=37, warnings=40.
Grid environment selector: `lean@1`; Lean/Mathlib: `v4.36.0`.
Recorded environment resolutions: `lean` revision `1.0.0`.
One action per original, 1 vCPU. Recorded action limits are 120 or 300 s; Lean limit 90 s.
Wall seconds measure Lean elaboration, or the action when the worker cannot return a measurement.
Action seconds include worker startup and version checks.
`sorry_only` means only sorry warnings; `warnings` means successful elaboration with other diagnostics.
Heads and cleanliness below come from each action's grid manifest, not the report revision.

## Comment-only source carry-over

The five pruning-comment restorations retain the recorded elaboration results. Removing exactly the restored BASE comment suffixes recovers the checked source bytes. The `sources` map records current SHA-256 hashes; each job retains its measured source hash and execution head. `comment_carryover_history` records the comparison and review head. No elaboration was repeated.

## Recorded compatibility deviation

`difftest/lean_baseline/compatibility.lean` supplies `def List.Sorted := @List.Pairwise` after `import Mathlib` in a temporary copy, before the original declarations. Original files stay byte for byte unchanged. This restores the relational sortedness definition authorized on [#155](https://github.com/manthonyaiello/algoveri/issues/155). Applied only to: `bubble_sort`, `insertion_sort`, `k_smallest`, `merge_sort`, `quick_sort`.
Temporary-copy diagnostic line numbers include the inserted prelude.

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
| bubble_sort | warnings | 4.067 | 4.244 | 4d9dfe3478c734cbc02a82a09ecf6fd87b8b8e4a | True |
| coin_change | warnings | 1.447 | 1.521 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| cycle_detection | sorry_only | 1.467 | 1.547 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| dfs | sorry_only | 1.405 | 1.478 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| dijkstra | warnings | 1.368 | 1.439 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| discrete_logarithm | warnings | 1.341 | 1.421 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| edmond_karp | sorry_only | 1.384 | 1.456 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| fast_exponential | warnings | 1.376 | 1.446 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| gcd | warnings | 1.347 | 1.419 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| house_robber | warnings | 1.379 | 1.448 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| insertion_sort | warnings | 1.691 | 1.767 | 4d9dfe3478c734cbc02a82a09ecf6fd87b8b8e4a | True |
| integer_exponential | warnings | 1.337 | 1.422 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| jump_game | warnings | 1.376 | 1.448 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| k_smallest | warnings | 3.098 | 3.239 | 4d9dfe3478c734cbc02a82a09ecf6fd87b8b8e4a | True |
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
| merge_sort | warnings | 1.28 | 1.353 | 4d9dfe3478c734cbc02a82a09ecf6fd87b8b8e4a | True |
| polymul_karatsuba | warnings | 1.274 | 1.343 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| polymul_naive | warnings | 2.224 | 2.35 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| prim | sorry_only | 2.241 | 2.365 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| push_relabel | sorry_only | 1.294 | 1.378 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| queue_dequeue | warnings | 1.307 | 1.378 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| queue_enqueue | warnings | 1.282 | 1.351 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| quick_sort | warnings | 2.328 | 2.505 | 4d9dfe3478c734cbc02a82a09ecf6fd87b8b8e4a | True |
| ringbuffer_dequeue | sorry_only | 2.129 | 2.254 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| ringbuffer_enqueue | warnings | 1.292 | 1.376 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| rod_cutting | sorry_only | 1.436 | 1.505 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| scc_tarjan | sorry_only | 2.229 | 2.349 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| segmenttree_build | sorry_only | 8.635 | 9.123 | 0dcefe33527fe190c4f5327564435220ad84f3c7 | True |
| segmenttree_modify | sorry_only | 5.569 | 5.793 | 0dcefe33527fe190c4f5327564435220ad84f3c7 | True |
| segmenttree_query | sorry_only | 4.861 | 5.167 | 0dcefe33527fe190c4f5327564435220ad84f3c7 | True |
| sieve_method | warnings | 2.203 | 2.337 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| splaytree_splay | warnings | 1.32 | 1.442 | 831d19d92dbd68e6b790947b331126c2dab7eb1d | True |
| stack_pop | warnings | 1.327 | 1.414 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| stack_push | warnings | 2.109 | 2.271 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| string_search_naive | sorry_only | 1.34 | 1.425 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| ternarysearchtree_delete | sorry_only | 5.656 | 5.858 | 0dcefe33527fe190c4f5327564435220ad84f3c7 | True |
| ternarysearchtree_insert | sorry_only | 5.514 | 5.713 | 0dcefe33527fe190c4f5327564435220ad84f3c7 | True |
| ternarysearchtree_search | sorry_only | 19.17 | 19.502 | f5aba2005b3fe738e70e747f16e48a501e4d049e | True |
| topological_sort | sorry_only | 2.184 | 2.306 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| trial_division_naive | warnings | 1.334 | 1.417 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| trial_division_optimized | warnings | 1.291 | 1.361 | 8178084d700097cfe5f8f295dd590010e5e373ba | True |
| trie_delete | sorry_only | 2.895 | 3.03 | 4605ff8a675d1256da32814e8a0de356d4028ae5 | True |
| trie_insert | sorry_only | 2.787 | 2.894 | 4605ff8a675d1256da32814e8a0de356d4028ae5 | True |
| trie_search | sorry_only | 3.996 | 4.129 | 4605ff8a675d1256da32814e8a0de356d4028ae5 | True |
| unionfind_find | warnings | 2.177 | 2.377 | 4605ff8a675d1256da32814e8a0de356d4028ae5 | True |
| unionfind_linkroots | warnings | 3.246 | 3.451 | 4605ff8a675d1256da32814e8a0de356d4028ae5 | True |

## Run wall times

- smoke: 0.185 s; head `ce933d55b893a67208fc6438861366c104a88e4d`; clean `True`; submitted 0; collected 1; cost logged: under ten seconds.
  Collected at `8178084d700097cfe5f8f295dd590010e5e373ba`; submission head is the head above.
- smoke-action: 18.215 s; head `ce933d55b893a67208fc6438861366c104a88e4d`; clean `True`; submitted 1; collected 1; cost logged: True.
  Timing: grid manifest created to worker_completed.
- batch: 79.684 s; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; submitted 77; collected 77; cost logged: True.
- batch: 7.283 s; head `4d9dfe3478c734cbc02a82a09ecf6fd87b8b8e4a`; clean `True`; submitted 5; collected 5; cost logged: under ten seconds.
- tests: 1.109 s; head `4d9dfe3478c734cbc02a82a09ecf6fd87b8b8e4a`; clean `True`; submitted 1; collected 1; cost logged: under ten seconds.
- source-refresh-submit: 3.896 s; head `f0e8162317f1d233ab4db73b108f16024c7197a1`; clean `True`; submitted 3; collected 0; cost logged: under ten seconds.
- batch: 0.405 s; head `f0e8162317f1d233ab4db73b108f16024c7197a1`; clean `True`; submitted 0; collected 3; cost logged: under ten seconds.
- source-refresh-submit: 1.385 s; head `2200ca6893f6ab44afa98967a015aa740aa09511`; clean `True`; submitted 1; collected 0; cost logged: under ten seconds.
- source-refresh-submit: 1.89 s; head `831d19d92dbd68e6b790947b331126c2dab7eb1d`; clean `True`; submitted 1; collected 0; cost logged: under ten seconds.
- batch: 0.628 s; head `831d19d92dbd68e6b790947b331126c2dab7eb1d`; clean `True`; submitted 0; collected 1; cost logged: under ten seconds.
- source-refresh-submit: 13.855 s; head `0dcefe33527fe190c4f5327564435220ad84f3c7`; clean `True`; submitted 9; collected 0; cost logged: True.
- batch: 0.997 s; head `0dcefe33527fe190c4f5327564435220ad84f3c7`; clean `True`; submitted 0; collected 9; cost logged: under ten seconds.
- source-refresh-submit: 1.017 s; head `f5aba2005b3fe738e70e747f16e48a501e4d049e`; clean `True`; submitted 1; collected 0; cost logged: under ten seconds.
- batch: 48.856 s; head `f5aba2005b3fe738e70e747f16e48a501e4d049e`; clean `True`; submitted 0; collected 1; cost logged: True.
- source-refresh: 10.576 s; head `4605ff8a675d1256da32814e8a0de356d4028ae5`; clean `True`; submitted 5; collected 5; cost logged: True.

## Regression checks

Job `job-2bb0feba-32c2-430d-807a-37387d8fa084`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; exit `0`; wall 0.99 s.

```text
test_git_failure_is_not_clean (test_check.BaselineTests.test_git_failure_is_not_clean)
Reject unavailable git evidence rather than claiming a clean worktree. ... ok
test_retry_and_collection_only (test_check.BaselineTests.test_retry_and_collection_only)
Resubmit one failed item, preserve successes, and re-collect unfinished jobs. ... ok
test_terminal_vs_collection_failure (test_check.BaselineTests.test_terminal_vs_collection_failure)
Keep timeout, crash, malformed output and unfinished collection distinct. ... ok
test_warning_quotes_and_errors (test_check.BaselineTests.test_warning_quotes_and_errors)
Accept observed sorry quoting while retaining other warnings and errors. ... ok

----------------------------------------------------------------------
Ran 4 tests in 0.003s

OK
```

Job `job-37d19b5e-4b5c-4cfa-bf8e-b4b2744fcd36`; head `4d9dfe3478c734cbc02a82a09ecf6fd87b8b8e4a`; clean `True`; exit `0`; wall 0.148 s.

```text
test_compatibility_copy_preserves_original (test_check.BaselineTests.test_compatibility_copy_preserves_original)
Apply the single prelude to a temporary copy of a failing original only. ... ok
test_cost_failure_preserves_primary_error (test_check.BaselineTests.test_cost_failure_preserves_primary_error)
Keep the original run exception when final cost logging also fails. ... ok
test_git_failure_is_not_clean (test_check.BaselineTests.test_git_failure_is_not_clean)
Reject unavailable git evidence rather than claiming a clean worktree. ... ok
test_major_environment_pin (test_check.BaselineTests.test_major_environment_pin)
Accept resolved minor revisions while enforcing major-only requests. ... ok
test_missing_item_does_not_abort_collection_pool (test_check.BaselineTests.test_missing_item_does_not_abort_collection_pool)
Collect an independent successful result when another item raises. ... ok
test_report_exports_are_reproducible (test_check.BaselineTests.test_report_exports_are_reproducible)
Regenerate both committed artifact formats without changing evidence. ... ok
test_retry_and_collection_only (test_check.BaselineTests.test_retry_and_collection_only)
Resubmit one failed item, preserve successes, and re-collect unfinished jobs. ... ok
test_smoke_uses_submission_provenance_and_logs_own_cost (test_check.BaselineTests.test_smoke_uses_submission_provenance_and_logs_own_cost)
Generate smoke timing metadata at the submitting head and log it once. ... ok
test_terminal_vs_collection_failure (test_check.BaselineTests.test_terminal_vs_collection_failure)
Keep timeout, crash, malformed output and unfinished collection distinct. ... ok
test_warning_quotes_and_errors (test_check.BaselineTests.test_warning_quotes_and_errors)
Accept observed sorry quoting while retaining other warnings and errors. ... ok

----------------------------------------------------------------------
Ran 10 tests in 0.011s

OK
```


## Cost ledger rows

- `lean-baseline-smoke-action`: 18.215 s.
- `lean-baseline-batch`: 79.684 s.
- `lean-baseline-source-refresh-submit`: 13.855 s.
- `lean-baseline-batch`: 48.856 s.
- `issue-331:baseline-refresh`: 10.576 s.
- `lean-baseline-action:ac_automata`, attempt 1: 22.836 s.
- `lean-baseline-action:bracket_matching`, attempt 1: 21.06 s.
- `lean-baseline-action:bst_insert`, attempt 1: 19.255 s.
- `lean-baseline-action:bst_search`, attempt 1: 18.26 s.
- `lean-baseline-action:ternarysearchtree_search`, attempt 3: 19.17 s.

## ac_automata: attempt 1

Job `job-08c1091a-72d8-431f-8edd-99ae1da3c855`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 22.836 s; action 22.991 s.
Prelude: none.

## bellman_ford: attempt 1

Job `job-8014ea9a-030f-46d2-8b14-d4e02cc5a238`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.539 s; action 1.622 s.
Prelude: none.

## bfs: attempt 1

Job `job-6bd948f7-90c2-451b-ab8c-672c77d72663`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.564 s; action 1.646 s.
Prelude: none.

## binary_search: attempt 1

Job `job-ef78844c-c32a-4725-8e05-a43dbe1f80d5`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.508 s; action 1.587 s.
Prelude: none.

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

## bipartite_check: attempt 1

Job `job-8e0cb663-b01f-4f2c-be14-e73cfef43fd4`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.505 s; action 1.582 s.
Prelude: none.

## bracket_matching: attempt 1

Job `job-5e44e23b-a63d-4cab-8709-f2f1beebcfb5`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 21.06 s; action 21.207 s.
Prelude: none.

## bst_delete: attempt 1

Job `job-1bf56fd7-07da-4b61-83bb-74d82839d02c`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.526 s; action 1.603 s.
Prelude: none.

```text
algoveri_data/bst_delete/lean_spec.lean:23:43: warning: Variable name `v` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _v

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/bst_delete/lean_spec.lean:32:4: warning: declaration uses `sorry`
algoveri_data/bst_delete/lean_spec.lean:51:8: warning: declaration uses `sorry`
```

## bst_insert: attempt 1

Job `job-8b86a750-f50c-43b3-af76-725d26167818`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 19.255 s; action 19.393 s.
Prelude: none.

```text
algoveri_data/bst_insert/lean_spec.lean:23:43: warning: Variable name `v` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _v

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/bst_insert/lean_spec.lean:32:4: warning: declaration uses `sorry`
algoveri_data/bst_insert/lean_spec.lean:51:8: warning: declaration uses `sorry`
```

## bst_search: attempt 1

Job `job-9f3c5f86-7436-4bf4-bf74-cd321772dd2d`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 18.26 s; action 18.399 s.
Prelude: none.

```text
algoveri_data/bst_search/lean_spec.lean:23:43: warning: Variable name `v` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _v

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/bst_search/lean_spec.lean:32:4: warning: declaration uses `sorry`
algoveri_data/bst_search/lean_spec.lean:50:8: warning: declaration uses `sorry`
```

## bst_zig: attempt 1

Job `job-a71e37ba-e668-4c2d-b201-24305b94d5c7`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.344 s; action 1.43 s.
Prelude: none.

## bst_zigzag: attempt 1

Job `job-2c62d6fa-7b5d-4b24-ad84-ef6685cb1a4f`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.458 s; action 1.53 s.
Prelude: none.

## bst_zigzig: attempt 1

Job `job-623dca80-3a9f-46b0-bec3-76f07c880c1a`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.483 s; action 1.557 s.
Prelude: none.

## bubble_sort: attempt 1

Job `job-7ceef92c-c810-4f66-b2b2-02a066922057`; status `elaboration_error`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.43 s; action 1.506 s.
Prelude: none.

```text
algoveri_data/bubble_sort/lean_spec.lean:5:25: warning: Variable name `v` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _v

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/bubble_sort/lean_spec.lean:14:4: warning: declaration uses `sorry`
algoveri_data/bubble_sort/lean_spec.lean:23:2: error(lean.unknownIdentifier): Unknown constant `List.Sorted`
algoveri_data/bubble_sort/lean_spec.lean:30:8: warning: declaration uses `sorry`
```

## bubble_sort: attempt 2

Job `job-c89c080b-fe97-421b-9dc7-ebe1d58339d4`; status `warnings`; head `4d9dfe3478c734cbc02a82a09ecf6fd87b8b8e4a`; clean `True`; wall 4.067 s; action 4.244 s.
Prelude `difftest/lean_baseline/compatibility.lean`; SHA-256 `641fb53980e390460a531b1a6c9ea872fa3189fc8e39a4ee66b4ed92bd0f39c8`; `def List.Sorted := @List.Pairwise`.

```text
.lean-baseline-9nh1wm47/lean_spec.lean:8:25: warning: Variable name `v` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _v

Note: This linter can be disabled with `set_option linter.unusedVariables false`
.lean-baseline-9nh1wm47/lean_spec.lean:17:4: warning: declaration uses `sorry`
.lean-baseline-9nh1wm47/lean_spec.lean:24:61: warning: Variable name `h_precond` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h_precond

Note: This linter can be disabled with `set_option linter.unusedVariables false`
.lean-baseline-9nh1wm47/lean_spec.lean:33:8: warning: declaration uses `sorry`
```

## coin_change: attempt 1

Job `job-da30837d-8a97-416b-ab42-41b01a4dd0ca`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.447 s; action 1.521 s.
Prelude: none.

```text
algoveri_data/coin_change/lean_spec.lean:15:4: warning: declaration uses `sorry`
algoveri_data/coin_change/lean_spec.lean:41:5: warning: Variable name `h_precond` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h_precond

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/coin_change/lean_spec.lean:61:8: warning: declaration uses `sorry`
```

## cycle_detection: attempt 1

Job `job-2904c1ff-bdb9-479d-9a31-5d94a86a790c`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.467 s; action 1.547 s.
Prelude: none.

## dfs: attempt 1

Job `job-791fabbd-a935-42ca-99cd-6d2ef5f8bbb0`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.405 s; action 1.478 s.
Prelude: none.

## dijkstra: attempt 1

Job `job-0ba83f0c-7cf7-460a-93b0-4183c4cc4af5`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.368 s; action 1.439 s.
Prelude: none.

```text
algoveri_data/dijkstra/lean_spec.lean:20:35: warning: Variable name `g` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _g

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/dijkstra/lean_spec.lean:78:4: warning: declaration uses `sorry`
algoveri_data/dijkstra/lean_spec.lean:101:8: warning: declaration uses `sorry`
```

## discrete_logarithm: attempt 1

Job `job-dc93cca4-a03c-4012-8108-f0c5c340034d`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.341 s; action 1.421 s.
Prelude: none.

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

## edmond_karp: attempt 1

Job `job-aa1ec438-a744-402d-b0d0-cb26b4e38119`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.384 s; action 1.456 s.
Prelude: none.

## fast_exponential: attempt 1

Job `job-3b87c073-4255-4e8c-8b3a-32bfb965b6ff`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.376 s; action 1.446 s.
Prelude: none.

```text
algoveri_data/fast_exponential/lean_spec.lean:14:4: warning: declaration uses `sorry`
algoveri_data/fast_exponential/lean_spec.lean:21:62: warning: Variable name `h_precond` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h_precond

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/fast_exponential/lean_spec.lean:30:8: warning: declaration uses `sorry`
```

## gcd: attempt 1

Job `job-fd1e568a-e8dc-420b-a5bf-7dd11b5a2307`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.347 s; action 1.419 s.
Prelude: none.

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

## house_robber: attempt 1

Job `job-322edb99-2611-4957-931b-79bc171d7f58`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.379 s; action 1.448 s.
Prelude: none.

```text
algoveri_data/house_robber/lean_spec.lean:24:4: warning: declaration uses `sorry`
algoveri_data/house_robber/lean_spec.lean:31:51: warning: Variable name `h_precond` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h_precond

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/house_robber/lean_spec.lean:45:8: warning: declaration uses `sorry`
```

## insertion_sort: attempt 1

Job `job-a3de4637-596b-4947-a770-4a78f0723b20`; status `elaboration_error`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.334 s; action 1.415 s.
Prelude: none.

```text
algoveri_data/insertion_sort/lean_spec.lean:5:27: warning: Variable name `v` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _v

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/insertion_sort/lean_spec.lean:14:4: warning: declaration uses `sorry`
algoveri_data/insertion_sort/lean_spec.lean:23:3: error(lean.unknownIdentifier): Unknown constant `List.Sorted`
algoveri_data/insertion_sort/lean_spec.lean:30:8: warning: declaration uses `sorry`
```

## insertion_sort: attempt 2

Job `job-8a757e53-7e26-4431-b91f-47df6391cd8c`; status `warnings`; head `4d9dfe3478c734cbc02a82a09ecf6fd87b8b8e4a`; clean `True`; wall 1.691 s; action 1.767 s.
Prelude `difftest/lean_baseline/compatibility.lean`; SHA-256 `641fb53980e390460a531b1a6c9ea872fa3189fc8e39a4ee66b4ed92bd0f39c8`; `def List.Sorted := @List.Pairwise`.

```text
.lean-baseline-j0n3wq8t/lean_spec.lean:8:27: warning: Variable name `v` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _v

Note: This linter can be disabled with `set_option linter.unusedVariables false`
.lean-baseline-j0n3wq8t/lean_spec.lean:17:4: warning: declaration uses `sorry`
.lean-baseline-j0n3wq8t/lean_spec.lean:24:63: warning: Variable name `h_precond` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h_precond

Note: This linter can be disabled with `set_option linter.unusedVariables false`
.lean-baseline-j0n3wq8t/lean_spec.lean:33:8: warning: declaration uses `sorry`
```

## integer_exponential: attempt 1

Job `job-45e9bba8-61bd-449e-9356-a0a6816642a6`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.337 s; action 1.422 s.
Prelude: none.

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

## jump_game: attempt 1

Job `job-8a39c7c6-39b7-48c4-8871-09638b916ee9`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.376 s; action 1.448 s.
Prelude: none.

```text
algoveri_data/jump_game/lean_spec.lean:26:4: warning: declaration uses `sorry`
algoveri_data/jump_game/lean_spec.lean:33:57: warning: Variable name `h_precond` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h_precond

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/jump_game/lean_spec.lean:42:8: warning: declaration uses `sorry`
```

## k_smallest: attempt 1

Job `job-04dced9b-c25a-40ef-8319-4b8fa3ea9acc`; status `elaboration_error`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.368 s; action 1.439 s.
Prelude: none.

```text
algoveri_data/k_smallest/lean_spec.lean:14:4: warning: declaration uses `sorry`
algoveri_data/k_smallest/lean_spec.lean:25:4: error(lean.unknownIdentifier): Unknown constant `List.Sorted`
algoveri_data/k_smallest/lean_spec.lean:34:8: warning: declaration uses `sorry`
```

## k_smallest: attempt 2

Job `job-36b1e671-9f1e-41c6-a093-46b8670178b2`; status `warnings`; head `4d9dfe3478c734cbc02a82a09ecf6fd87b8b8e4a`; clean `True`; wall 3.098 s; action 3.239 s.
Prelude `difftest/lean_baseline/compatibility.lean`; SHA-256 `641fb53980e390460a531b1a6c9ea872fa3189fc8e39a4ee66b4ed92bd0f39c8`; `def List.Sorted := @List.Pairwise`.

```text
.lean-baseline-7yd0m_ku/lean_spec.lean:17:4: warning: declaration uses `sorry`
.lean-baseline-7yd0m_ku/lean_spec.lean:24:68: warning: Variable name `h_precond` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h_precond

Note: This linter can be disabled with `set_option linter.unusedVariables false`
.lean-baseline-7yd0m_ku/lean_spec.lean:37:8: warning: declaration uses `sorry`
```

## kmp: attempt 1

Job `job-6bff351f-ac5e-48f5-b7a7-46dc8377c27b`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.378 s; action 1.449 s.
Prelude: none.

## knapsack_01: attempt 1

Job `job-f689e298-3b31-4bd8-9feb-b4ac05bd2db9`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.338 s; action 1.415 s.
Prelude: none.

```text
algoveri_data/knapsack_01/lean_spec.lean:21:53: warning: Variable name `capacity` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _capacity

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/knapsack_01/lean_spec.lean:30:4: warning: declaration uses `sorry`
algoveri_data/knapsack_01/lean_spec.lean:49:8: warning: declaration uses `sorry`
```

## knapsack_unbounded: attempt 1

Job `job-a96dea5e-3f55-4ff3-8980-cef06969b4b6`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 2.234 s; action 2.364 s.
Prelude: none.

```text
algoveri_data/knapsack_unbounded/lean_spec.lean:33:4: warning: declaration uses `sorry`
algoveri_data/knapsack_unbounded/lean_spec.lean:44:5: warning: Variable name `h_precond` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h_precond

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/knapsack_unbounded/lean_spec.lean:58:8: warning: declaration uses `sorry`
```

## kruskal: attempt 1

Job `job-29031143-5b0a-48d1-a05e-8d69803d9bca`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 2.215 s; action 2.338 s.
Prelude: none.

## lca: attempt 1

Job `job-11b76ae2-df6b-4e18-b1ba-8daa19c05fdc`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.408 s; action 1.492 s.
Prelude: none.

## linear_search: attempt 1

Job `job-3d969977-beea-41eb-a33d-3d226931920d`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.292 s; action 1.364 s.
Prelude: none.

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

## linearsys_gf2: attempt 1

Job `job-7c75ab1b-1921-411c-9b4b-92b312523af1`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 2.092 s; action 2.209 s.
Prelude: none.

```text
algoveri_data/linearsys_gf2/lean_spec.lean:25:4: warning: declaration uses `sorry`
algoveri_data/linearsys_gf2/lean_spec.lean:32:109: warning: Variable name `h_precond` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h_precond

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/linearsys_gf2/lean_spec.lean:43:8: warning: declaration uses `sorry`
```

## llrbt_delete: attempt 1

Job `job-b84e07f1-bd81-470c-b311-b5647e4c5b4d`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 2.202 s; action 2.326 s.
Prelude: none.

## llrbt_flipcolor: attempt 1

Job `job-f84e121f-54ba-4837-8971-22f7e0bc1f19`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.478 s; action 1.578 s.
Prelude: none.

## llrbt_insert: attempt 1

Job `job-0ca4e050-f64a-4e9f-b815-2bc48cb1fc64`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.348 s; action 1.5 s.
Prelude: none.

```text
algoveri_data/llrbt_insert/lean_spec.lean:47:14: warning: Variable name `c` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _c

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/llrbt_insert/lean_spec.lean:93:4: warning: declaration uses `sorry`
algoveri_data/llrbt_insert/lean_spec.lean:112:8: warning: declaration uses `sorry`
```

## llrbt_rotateleft: attempt 1

Job `job-d3ab67ce-06ae-4d8c-973a-ccfc205bfb3f`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 2.28 s; action 2.415 s.
Prelude: none.

```text
algoveri_data/llrbt_rotateleft/lean_spec.lean:74:4: warning: declaration uses `sorry`
algoveri_data/llrbt_rotateleft/lean_spec.lean:88:41: warning: Variable name `r` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _r

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/llrbt_rotateleft/lean_spec.lean:104:8: warning: declaration uses `sorry`
```

## llrbt_rotateright: attempt 1

Job `job-eb3631f7-810f-44d6-8ac4-821821812445`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 2.216 s; action 2.333 s.
Prelude: none.

## longest_common_subsequence: attempt 1

Job `job-5ea2b94e-95c2-4590-aac1-f84cc10fef4e`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.443 s; action 1.536 s.
Prelude: none.

## longest_increasing_subsequence: attempt 1

Job `job-73a597ed-380c-4c8e-9a40-0e9a67308f30`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.29 s; action 1.362 s.
Prelude: none.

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

## longest_palindrome_substring: attempt 1

Job `job-1b316b2a-aeab-43c1-83d1-7de9bb46bc81`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 2.231 s; action 2.351 s.
Prelude: none.

## matrix_multiplication: attempt 1

Job `job-e0fde1f3-db4e-4758-a2e7-4d42ec02be71`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 2.058 s; action 2.184 s.
Prelude: none.

```text
algoveri_data/matrix_multiplication/lean_spec.lean:29:4: warning: declaration uses `sorry`
algoveri_data/matrix_multiplication/lean_spec.lean:39:81: warning: Variable name `h_precond` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h_precond

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/matrix_multiplication/lean_spec.lean:51:8: warning: declaration uses `sorry`
```

## max_matching: attempt 1

Job `job-bda6e7c6-2785-46c3-8800-d9100002bbcb`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.302 s; action 1.38 s.
Prelude: none.

## maxheap_popmax: attempt 1

Job `job-24af57dc-b1c4-43ed-b48c-aae8a959b265`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.289 s; action 1.358 s.
Prelude: none.

## maxheap_push: attempt 1

Job `job-bf7ab261-b2d8-403b-a561-dbc79fb211e6`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 2.232 s; action 2.36 s.
Prelude: none.

```text
algoveri_data/maxheap_push/lean_spec.lean:25:38: warning: Variable name `v` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _v

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/maxheap_push/lean_spec.lean:34:4: warning: declaration uses `sorry`
algoveri_data/maxheap_push/lean_spec.lean:54:8: warning: declaration uses `sorry`
```

## maximum_subarray_sum: attempt 1

Job `job-1705ee71-424d-4e62-9b32-813c985ae7c2`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 2.056 s; action 2.179 s.
Prelude: none.

```text
algoveri_data/maximum_subarray_sum/lean_spec.lean:17:4: warning: declaration uses `sorry`
algoveri_data/maximum_subarray_sum/lean_spec.lean:24:60: warning: Variable name `h_precond` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h_precond

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/maximum_subarray_sum/lean_spec.lean:35:8: warning: declaration uses `sorry`
```

## merge_sort: attempt 1

Job `job-bffeed3c-c407-4d5a-801f-d8061e407bdd`; status `elaboration_error`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.273 s; action 1.355 s.
Prelude: none.

```text
algoveri_data/merge_sort/lean_spec.lean:5:23: warning: Variable name `v` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _v

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/merge_sort/lean_spec.lean:14:4: warning: declaration uses `sorry`
algoveri_data/merge_sort/lean_spec.lean:23:3: error(lean.unknownIdentifier): Unknown constant `List.Sorted`
algoveri_data/merge_sort/lean_spec.lean:30:8: warning: declaration uses `sorry`
```

## merge_sort: attempt 2

Job `job-2396c03d-3d23-4692-95bc-96c0c4dc5aab`; status `warnings`; head `4d9dfe3478c734cbc02a82a09ecf6fd87b8b8e4a`; clean `True`; wall 1.28 s; action 1.353 s.
Prelude `difftest/lean_baseline/compatibility.lean`; SHA-256 `641fb53980e390460a531b1a6c9ea872fa3189fc8e39a4ee66b4ed92bd0f39c8`; `def List.Sorted := @List.Pairwise`.

```text
.lean-baseline-5phxngl5/lean_spec.lean:8:23: warning: Variable name `v` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _v

Note: This linter can be disabled with `set_option linter.unusedVariables false`
.lean-baseline-5phxngl5/lean_spec.lean:17:4: warning: declaration uses `sorry`
.lean-baseline-5phxngl5/lean_spec.lean:24:59: warning: Variable name `h_precond` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h_precond

Note: This linter can be disabled with `set_option linter.unusedVariables false`
.lean-baseline-5phxngl5/lean_spec.lean:33:8: warning: declaration uses `sorry`
```

## polymul_karatsuba: attempt 1

Job `job-a438694f-73d8-4ba0-b578-931be88d46eb`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.274 s; action 1.343 s.
Prelude: none.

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

## polymul_naive: attempt 1

Job `job-008598e8-9434-4a13-ac3b-7f9b0ef23da3`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 2.224 s; action 2.35 s.
Prelude: none.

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

## prim: attempt 1

Job `job-efd7845f-6360-4b49-b373-d237a4c77e77`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 2.241 s; action 2.365 s.
Prelude: none.

## push_relabel: attempt 1

Job `job-aa8f3cfd-b55a-4dd6-bf04-6a48d290bd3a`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.294 s; action 1.378 s.
Prelude: none.

## queue_dequeue: attempt 1

Job `job-5b85c300-e0f2-4ee9-abcf-d85e44eded66`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.307 s; action 1.378 s.
Prelude: none.

```text
algoveri_data/queue_dequeue/lean_spec.lean:9:34: warning: Variable name `q` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _q

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/queue_dequeue/lean_spec.lean:24:4: warning: declaration uses `sorry`
algoveri_data/queue_dequeue/lean_spec.lean:45:8: warning: declaration uses `sorry`
```

## queue_enqueue: attempt 1

Job `job-b4f171da-0acf-4e93-856f-82ea9974dbc3`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.282 s; action 1.351 s.
Prelude: none.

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

## quick_sort: attempt 1

Job `job-7cbf0763-8dc1-4778-923f-3f94b7ffcc17`; status `elaboration_error`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 2.088 s; action 2.212 s.
Prelude: none.

```text
algoveri_data/quick_sort/lean_spec.lean:5:23: warning: Variable name `v` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _v

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/quick_sort/lean_spec.lean:14:4: warning: declaration uses `sorry`
algoveri_data/quick_sort/lean_spec.lean:23:3: error(lean.unknownIdentifier): Unknown constant `List.Sorted`
algoveri_data/quick_sort/lean_spec.lean:30:8: warning: declaration uses `sorry`
```

## quick_sort: attempt 2

Job `job-d39175a8-72dc-4112-8ba8-f52c657ee744`; status `warnings`; head `4d9dfe3478c734cbc02a82a09ecf6fd87b8b8e4a`; clean `True`; wall 2.328 s; action 2.505 s.
Prelude `difftest/lean_baseline/compatibility.lean`; SHA-256 `641fb53980e390460a531b1a6c9ea872fa3189fc8e39a4ee66b4ed92bd0f39c8`; `def List.Sorted := @List.Pairwise`.

```text
.lean-baseline-s63ziy54/lean_spec.lean:8:23: warning: Variable name `v` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _v

Note: This linter can be disabled with `set_option linter.unusedVariables false`
.lean-baseline-s63ziy54/lean_spec.lean:17:4: warning: declaration uses `sorry`
.lean-baseline-s63ziy54/lean_spec.lean:24:59: warning: Variable name `h_precond` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h_precond

Note: This linter can be disabled with `set_option linter.unusedVariables false`
.lean-baseline-s63ziy54/lean_spec.lean:33:8: warning: declaration uses `sorry`
```

## ringbuffer_dequeue: attempt 1

Job `job-549601f7-c88b-4056-acee-beb80bae2024`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 2.129 s; action 2.254 s.
Prelude: none.

## ringbuffer_enqueue: attempt 1

Job `job-eed0072d-2259-41b8-9406-618cf702a96c`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.292 s; action 1.376 s.
Prelude: none.

```text
algoveri_data/ringbuffer_enqueue/lean_spec.lean:12:45: warning: Variable name `v` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _v

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/ringbuffer_enqueue/lean_spec.lean:21:4: warning: declaration uses `sorry`
algoveri_data/ringbuffer_enqueue/lean_spec.lean:42:8: warning: declaration uses `sorry`
```

## rod_cutting: attempt 1

Job `job-7ab428ed-44ed-4489-b47b-4793e765aa23`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.436 s; action 1.505 s.
Prelude: none.

## scc_tarjan: attempt 1

Job `job-18cbe7d2-ce9f-414b-954b-345057aa03e0`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 2.229 s; action 2.349 s.
Prelude: none.

## segmenttree_build: attempt 1

Job `job-6375a955-9ca0-4ab9-8347-23a391d4a1c1`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 2.304 s; action 2.52 s.
Prelude: none.

## segmenttree_build: attempt 2

Job `job-5400cdb6-c495-4a30-8897-449534b5b171`; status `sorry_only`; head `0dcefe33527fe190c4f5327564435220ad84f3c7`; clean `True`; wall 8.635 s; action 9.123 s.
Prelude: none.

## segmenttree_modify: attempt 1

Job `job-cfc94905-e7f2-4cf3-9b18-079656697ead`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.569 s; action 1.645 s.
Prelude: none.

## segmenttree_modify: attempt 2

Job `job-cd72ddf6-b80d-4696-be5a-f03f3beedcd6`; status `sorry_only`; head `0dcefe33527fe190c4f5327564435220ad84f3c7`; clean `True`; wall 5.569 s; action 5.793 s.
Prelude: none.

## segmenttree_query: attempt 1

Job `job-16f8426a-7134-4247-bea9-470ba22b9bba`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.48 s; action 1.563 s.
Prelude: none.

## segmenttree_query: attempt 2

Job `job-e8a19451-1839-4a59-b032-f315ed5e3240`; status `sorry_only`; head `0dcefe33527fe190c4f5327564435220ad84f3c7`; clean `True`; wall 4.861 s; action 5.167 s.
Prelude: none.

## sieve_method: attempt 1

Job `job-b503ee46-46bd-4f85-9656-4bb500db51ce`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 2.203 s; action 2.337 s.
Prelude: none.

```text
algoveri_data/sieve_method/lean_spec.lean:14:4: warning: declaration uses `sorry`
algoveri_data/sieve_method/lean_spec.lean:21:68: warning: Variable name `h_precond` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h_precond

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/sieve_method/lean_spec.lean:33:8: warning: declaration uses `sorry`
```

## splaytree_splay: attempt 1

Job `job-32b56a22-ecaa-40fe-9bef-79c4ec6c5d4f`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 2.48 s; action 2.604 s.
Prelude: none.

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

## splaytree_splay: attempt 2

Job `job-f9e128a4-0d05-43a9-b75b-73df9ba0a4eb`; status `elaboration_error`; head `f0e8162317f1d233ab4db73b108f16024c7197a1`; clean `True`; wall 1.405 s; action 1.478 s.
Prelude: none.

```text
algoveri_data/splaytree_splay/lean_spec.lean:28:4: error: No goals to be solved
algoveri_data/splaytree_splay/lean_spec.lean:38:35: warning: Variable name `v` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _v

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/splaytree_splay/lean_spec.lean:47:4: warning: declaration uses `sorry`
algoveri_data/splaytree_splay/lean_spec.lean:68:8: warning: declaration uses `sorry`
```

## splaytree_splay: attempt 3

Job `job-740a28ce-a09f-4c45-8a72-b5a320c967f8`; status `elaboration_error`; head `2200ca6893f6ab44afa98967a015aa740aa09511`; clean `True`; wall 1.308 s; action 1.382 s.
Prelude: none.

```text
algoveri_data/splaytree_splay/lean_spec.lean:25:0: error: unsolved goals
v : ℤ
l r : SplayTree
⊢ sizeOf l < 1 + sizeOf v + sizeOf l + sizeOf r
algoveri_data/splaytree_splay/lean_spec.lean:36:35: warning: Variable name `v` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _v

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/splaytree_splay/lean_spec.lean:45:4: warning: declaration uses `sorry`
algoveri_data/splaytree_splay/lean_spec.lean:66:8: warning: declaration uses `sorry`
```

## splaytree_splay: attempt 4

Job `job-08ab4f74-df5b-4a10-9b9e-9055faae7dfd`; status `warnings`; head `831d19d92dbd68e6b790947b331126c2dab7eb1d`; clean `True`; wall 1.32 s; action 1.442 s.
Prelude: none.

```text
algoveri_data/splaytree_splay/lean_spec.lean:26:21: warning: Unused tactic linter: `<;>` can be replaced with `;`.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
algoveri_data/splaytree_splay/lean_spec.lean:36:35: warning: Variable name `v` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _v

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/splaytree_splay/lean_spec.lean:45:4: warning: declaration uses `sorry`
algoveri_data/splaytree_splay/lean_spec.lean:66:8: warning: declaration uses `sorry`
```

## stack_pop: attempt 1

Job `job-f893cef5-fb25-4732-b17c-3f6c53391606`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.327 s; action 1.414 s.
Prelude: none.

```text
algoveri_data/stack_pop/lean_spec.lean:9:34: warning: Variable name `s` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _s

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/stack_pop/lean_spec.lean:24:4: warning: declaration uses `sorry`
algoveri_data/stack_pop/lean_spec.lean:45:8: warning: declaration uses `sorry`
```

## stack_push: attempt 1

Job `job-7aa76d48-b4e6-4cf1-b660-81fdaf684dee`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 2.109 s; action 2.271 s.
Prelude: none.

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

## string_search_naive: attempt 1

Job `job-8d1073df-3b0f-4b34-b745-86f34cfb296f`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.34 s; action 1.425 s.
Prelude: none.

## ternarysearchtree_delete: attempt 1

Job `job-ba2ee4da-8df8-4d1c-816b-6162e99a76cf`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.577 s; action 1.649 s.
Prelude: none.

## ternarysearchtree_delete: attempt 2

Job `job-813d51cd-8474-4b1a-a2f0-4225aabf30ba`; status `sorry_only`; head `0dcefe33527fe190c4f5327564435220ad84f3c7`; clean `True`; wall 5.656 s; action 5.858 s.
Prelude: none.

## ternarysearchtree_insert: attempt 1

Job `job-59bb6699-788f-4d7f-a10d-926caae0e3e5`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.549 s; action 1.623 s.
Prelude: none.

## ternarysearchtree_insert: attempt 2

Job `job-5cc65c22-d2af-4bce-b169-ac6b084e0c35`; status `sorry_only`; head `0dcefe33527fe190c4f5327564435220ad84f3c7`; clean `True`; wall 5.514 s; action 5.713 s.
Prelude: none.

## ternarysearchtree_search: attempt 1

Job `job-6f1a1fc8-7251-4fd9-9b15-a49c2c7b241d`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 2.319 s; action 2.437 s.
Prelude: none.

## ternarysearchtree_search: attempt 2

Job `job-2d4cb998-7dd6-49e9-aa07-112a83190a7a`; status `sorry_only`; head `0dcefe33527fe190c4f5327564435220ad84f3c7`; clean `True`; wall 4.83 s; action 5.014 s.
Prelude: none.

## ternarysearchtree_search: attempt 3

Job `job-25dbf4ba-d5d6-4f3c-8199-0a83b0dcad9e`; status `sorry_only`; head `f5aba2005b3fe738e70e747f16e48a501e4d049e`; clean `True`; wall 19.17 s; action 19.502 s.
Prelude: none.

## topological_sort: attempt 1

Job `job-14f016ca-52c9-4215-a0a0-7ad24862822c`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 2.184 s; action 2.306 s.
Prelude: none.

## trial_division_naive: attempt 1

Job `job-d4230cb4-2a02-42f5-b46e-11bb9f0fddee`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.334 s; action 1.417 s.
Prelude: none.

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

## trial_division_optimized: attempt 1

Job `job-dba1919c-feb1-4b41-9e05-f507ac003bb9`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.291 s; action 1.361 s.
Prelude: none.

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

## trie_delete: attempt 1

Job `job-b0b8ebb9-a7df-4072-894a-8eb0c3398de7`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 2.296 s; action 2.452 s.
Prelude: none.

## trie_delete: attempt 2

Job `job-ab794aa3-d898-441c-8082-702ba81900e2`; status `sorry_only`; head `0dcefe33527fe190c4f5327564435220ad84f3c7`; clean `True`; wall 4.494 s; action 4.691 s.
Prelude: none.

## trie_delete: attempt 3

Job `job-61c47efd-98f7-48ab-8eb6-895d4f01c83f`; status `sorry_only`; head `4605ff8a675d1256da32814e8a0de356d4028ae5`; clean `True`; wall 2.895 s; action 3.03 s.
Prelude: none.

## trie_insert: attempt 1

Job `job-ff3f6f4c-975f-4e0d-8045-a3e1c3aa6efa`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 2.215 s; action 2.341 s.
Prelude: none.

## trie_insert: attempt 2

Job `job-e945de4e-e4ba-45a7-bc7d-b1c75f48d689`; status `sorry_only`; head `0dcefe33527fe190c4f5327564435220ad84f3c7`; clean `True`; wall 4.54 s; action 4.937 s.
Prelude: none.

## trie_insert: attempt 3

Job `job-e640254a-dd78-4de9-867d-462c22912eec`; status `sorry_only`; head `4605ff8a675d1256da32814e8a0de356d4028ae5`; clean `True`; wall 2.787 s; action 2.894 s.
Prelude: none.

## trie_search: attempt 1

Job `job-fe0e0246-3000-435e-b2bb-49bfac6b11e0`; status `sorry_only`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.458 s; action 1.545 s.
Prelude: none.

## trie_search: attempt 2

Job `job-9a401246-ac9c-4f7d-b717-ec1742dbcf5b`; status `sorry_only`; head `0dcefe33527fe190c4f5327564435220ad84f3c7`; clean `True`; wall 4.14 s; action 4.57 s.
Prelude: none.

## trie_search: attempt 3

Job `job-9cc2d26a-d803-46ae-bcea-68d5967d2616`; status `sorry_only`; head `4605ff8a675d1256da32814e8a0de356d4028ae5`; clean `True`; wall 3.996 s; action 4.129 s.
Prelude: none.

## unionfind_find: attempt 1

Job `job-0d46857f-88eb-4732-8b11-a476b7085477`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 1.32 s; action 1.494 s.
Prelude: none.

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

## unionfind_find: attempt 2

Job `job-19b70387-a9da-4f53-a71c-ca2a7ec03890`; status `warnings`; head `f0e8162317f1d233ab4db73b108f16024c7197a1`; clean `True`; wall 1.343 s; action 1.517 s.
Prelude: none.

```text
algoveri_data/unionfind_find/lean_spec.lean:23:5: warning: Variable name `h` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/unionfind_find/lean_spec.lean:29:5: warning: Variable name `h` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/unionfind_find/lean_spec.lean:56:4: warning: declaration uses `sorry`
algoveri_data/unionfind_find/lean_spec.lean:65:5: warning: Variable name `pre` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _pre

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/unionfind_find/lean_spec.lean:83:8: warning: declaration uses `sorry`
```

## unionfind_find: attempt 3

Job `job-2e0e48cc-e18e-4196-baf6-4028302f44d4`; status `warnings`; head `4605ff8a675d1256da32814e8a0de356d4028ae5`; clean `True`; wall 2.177 s; action 2.377 s.
Prelude: none.

```text
algoveri_data/unionfind_find/lean_spec.lean:23:5: warning: Variable name `h` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/unionfind_find/lean_spec.lean:42:22: warning: `dif_pos` has been deprecated: Use `dite_eq_left` instead

Hint: Replace the deprecated name:
  d̵i̵f̵_̵p̵o̵s̵d̲i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
algoveri_data/unionfind_find/lean_spec.lean:42:35: warning: `dif_pos` has been deprecated: Use `dite_eq_left` instead

Hint: Replace the deprecated name:
  d̵i̵f̵_̵p̵o̵s̵d̲i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
algoveri_data/unionfind_find/lean_spec.lean:29:5: warning: Variable name `h` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/unionfind_find/lean_spec.lean:56:4: warning: declaration uses `sorry`
algoveri_data/unionfind_find/lean_spec.lean:65:5: warning: Variable name `pre` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _pre

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/unionfind_find/lean_spec.lean:83:8: warning: declaration uses `sorry`
```

## unionfind_linkroots: attempt 1

Job `job-85a88a95-39fb-406a-8641-430a6fa31f14`; status `warnings`; head `8178084d700097cfe5f8f295dd590010e5e373ba`; clean `True`; wall 2.617 s; action 2.749 s.
Prelude: none.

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

## unionfind_linkroots: attempt 2

Job `job-ce1afa51-67d8-4e23-bc15-b2b6da6619b2`; status `warnings`; head `f0e8162317f1d233ab4db73b108f16024c7197a1`; clean `True`; wall 1.432 s; action 1.506 s.
Prelude: none.

```text
algoveri_data/unionfind_linkroots/lean_spec.lean:25:5: warning: Variable name `h` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/unionfind_linkroots/lean_spec.lean:32:5: warning: Variable name `h` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/unionfind_linkroots/lean_spec.lean:63:4: warning: declaration uses `sorry`
algoveri_data/unionfind_linkroots/lean_spec.lean:88:8: warning: declaration uses `sorry`
```

## unionfind_linkroots: attempt 3

Job `job-90b5fede-3f25-4a56-a60e-e5a39346e601`; status `warnings`; head `4605ff8a675d1256da32814e8a0de356d4028ae5`; clean `True`; wall 3.246 s; action 3.451 s.
Prelude: none.

```text
algoveri_data/unionfind_linkroots/lean_spec.lean:25:5: warning: Variable name `h` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/unionfind_linkroots/lean_spec.lean:45:22: warning: `dif_pos` has been deprecated: Use `dite_eq_left` instead

Hint: Replace the deprecated name:
  d̵i̵f̵_̵p̵o̵s̵d̲i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
algoveri_data/unionfind_linkroots/lean_spec.lean:45:35: warning: `dif_pos` has been deprecated: Use `dite_eq_left` instead

Hint: Replace the deprecated name:
  d̵i̵f̵_̵p̵o̵s̵d̲i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
algoveri_data/unionfind_linkroots/lean_spec.lean:32:5: warning: Variable name `h` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h

Note: This linter can be disabled with `set_option linter.unusedVariables false`
algoveri_data/unionfind_linkroots/lean_spec.lean:63:4: warning: declaration uses `sorry`
algoveri_data/unionfind_linkroots/lean_spec.lean:88:8: warning: declaration uses `sorry`
```
