# D-0304, BAGUETTE_PB_WAKE=slack on the 400 held-out instances (agent-pbwake, 2026-12-01)

On fataepyc-06. Arms: `off` and `offb` (`BAGUETTE_PB_WAKE=all`, the default), `slack` (`BAGUETTE_PB_WAKE=slack`,
D-0300), each `--no-proof` and with proof, 300 s, 2 400 runs interleaved (`tools/mkjobs.py`). The protocol, the
measures and the rule are compare5's (D-0301), copied, so that the records compare.

## The rule, written before the runs (compare5's, D-0294's thresholds for "worse")

For `slack` against `off`, in each mode: (1) net verified complete answers, floor |net(offb)|; (2) on instances both
complete, geometric-mean ratio slack/off of solve time and instructions, 95 % bootstrap interval (2 000 resamples,
seed 301); (3) on optimisation instances neither completes, slack's share of wins on the best objective, WORSE iff
below offb's share by more than 0.03; (4) exit 5 + rc 137, WORSE iff above off's by more than |offb - off|; (5) with
proof, VERIFIED / unverified / REJECTED, veripb time and proof size ratios, WORSE iff a rejection, a veripb time
interval entirely above 1, or more unverified than off beyond |unverified(offb) - unverified(off)|.
`slack` is a CANDIDATE DEFAULT iff in BOTH modes: (1) net >= -floor; (2) time ratio < 0.97 with the interval's upper
end below 1; not WORSE on (3), (4), (5). A candidate does not change the default here: the orchestrator makes that
change in its own commit, with the lanes re-recorded. Also reported: the families `slack` wins and loses most, and
its gain against `off`'s learned-PB-row runs per node (the `stats: learned_pb` line of every `--stats` run).

## Files

- `heldout.lst`, `widths.tsv`: compare5's (D-0252's 400 instances); flattened files D-0267's
  (`/scratch/arthur/compare2/fzn`), reused: no mznlib commit since d3874fc8 on origin/main `8c6eb08e`.
- Binary `main-8c6eb08e-release.exe`, md5 `8d7b9b865cdd73992897474f8bda74f1`: `make release`'s command on the plain
  `baguette` switch (no flambda) of `wave152-slack400` at `9f196389` = origin/main `8c6eb08e` plus a WORKLOG claim.
- `smoke.txt`: three instances at 2 000 nodes, three arms, both modes: `off` and `offb` identical counters and `.opb`,
  `slack` accepted (rc 0, other counters), every proof verified.
- `tools/`: compare5's, copied and adapted (paths; arms; at most 24 runs of mine, a start gate at 64 of arthur's
  main*+veripb processes, launches paused at 88; `job.sh` writes `<name>.pid`, the PID of the `timeout` running the
  solver, through `pidexec.sh`, and `<name>.vpid` for veripb's); `analyse.py` the same rule for one arm, plus the
  learned-row bins.
- `camp/all.jobs`, `tables.md` (the analysis), `out.tgz` (the run outputs, proofs deleted after their check).
