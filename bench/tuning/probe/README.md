# bench/tuning/probe: the probe budget inside a probe, and BAGUETTE_PROBE=degree (M19-config-T17, D-0286)

The record is D-0286 in `docs/DECISIONS.md`. Runs, binaries and tables:
`/cluster/arthur/baguette-results/probe/d0286/` (the folder above it is D-0250's).

| file | what |
|---|---|
| `instances.lst` | 81 held-out instances: D-0283's 60, then 21 of the families where probing failed most literals |
| `mkjobs.py`, `job.sh`, `sched.sh` | the campaign: arms `off`, `offb` (the branch, probing off), `rootm` (origin/main's binary, `BAGUETTE_PROBE=root`), `root` (the branch, `root`: the budget asked inside a probe), `deg` (the branch, `BAGUETTE_PROBE=degree`), both modes, 300 s, interleaved, at most 24 at once, `MemoryMax=16G`, veripb on every complete answer, proofs deleted after the check |
| `analyse.py`, `tables.md` | the tables: per arm the pass's CPU, its share of the run, failed literals, budget hits, abandoned probes; the ratios against `off` and against `rootm` on instances both complete; instructions per node where neither completes; per instance |

```sh
python3 -I analyse.py /scratch/arthur/diag2/out /scratch/arthur/diag2/fzn instances.lst > tables.md
```

It reads runs with `../diag/runs.py`, whose `probe:` parser also reads the fields D-0286 added
(`abandoned=N@where cap=S order=O`).
