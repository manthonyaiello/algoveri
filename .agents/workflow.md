# algoveri workflow

Overrides for `~/.env/agents/skills/issue/workflow.md`.

## Forge

GitHub, with `gh`. The project is `manthonyaiello/algoveri` (`origin`),
set as the `gh` default repository. Never target `haoyuzhao123/algoveri`
(`upstream`): no issues, pull requests, comments or pushes there.

## Toolchain

SPARK work uses FSF gnatprove 16.1.0 and SPARKlib 16.1.0 from Alire. Neither
is on PATH; prepend, on the same command:
`PATH=~/Local/Software/alr/bin:~/.local/share/alire/releases/gnatprove_16.1.0_24772f11/bin:~/.local/share/alire/toolchains/gnat_native_16.1.0_657cf254/bin:~/.local/share/alire/toolchains/gprbuild_26.0.1_6bf7d80c/bin:$PATH`.
Confirm `gnatprove --version` prints FSF 16.1.0; if the hashes moved,
`find ~/.local/share/alire -name gnatprove`.

## Grid

Every gnatprove run, the author's iteration included, goes to grid as
`grid job run --tools fsf --up-to 1 -- <command>` from the worktree, run
outside the agent sandbox, following `~/.env/agents/skills/issue/grid.md`.
One problem per action at 1 vCPU (`-j1`), so actions schedule around the
grid's other load; 2 vCPUs only where a problem's proof time justifies it.
Submit independent problems as separate actions (`--detach`, then
`grid job collect`), never one serial loop. If proof times are long enough
that more parallelism would help, ask Tony to bring an IOD node up. Local
builds and compile-only checks (`gprbuild -gnatc`) need no grid.

Grid's `fsf` environment is FSF gnatprove 16.1.0 but does not install
SPARKlib: a proof action must carry SPARKlib in its snapshot.

## Gate

For each SPARK problem the change touches: the spec builds, and its witness
solution proves with no unproved checks at the problem's pinned gnatprove
switches. The gate log names the head sha, the toolchain version, and each
problem's result and wall time. Changes to the Python harness also run the
tests of the code changed. Log each run over ten seconds with
`cost-row -r algoveri`.

## Author

`codex`, profile `algoveri`.
