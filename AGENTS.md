# algoveri (SPARK fork)

This is a fork of AlgoVeri that adds SPARK as a fourth verification
language. Agents also follow `.agents/workflow.md`.

## Forge

- All forge work (issues, pull requests, comments, pushes) goes to the
  fork, `manthonyaiello/algoveri` (`origin`). Pull requests target the
  fork's `main`.
- Never open, comment on or push to the parent,
  `haoyuzhao123/algoveri` (`upstream`). Its push URL is disabled and a
  local hook refuses `gh` commands that name it. Upstreaming is a later,
  deliberate step that Tony starts.

## SPARK specs

- A SPARK spec follows the Verus spec of the same problem: machine
  integers, the same bounds and the same contract.
- Where Verus uses a library container (`Vec`, `Seq`, `Set`, `Map`), the
  SPARK spec uses the SPARKlib counterpart rather than a hand-built
  structure.
