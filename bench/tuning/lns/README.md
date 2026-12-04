# bench/tuning/lns — the guide's comparisons (M19-config-T20, D-0320)

The tools of D-0320, which looked for a guide (`lib/core/guide.ml`) that keeps the solution quality
of `BAGUETTE_OPT=lns2` (D-0307, the default since D-0312) and stops paying where the plain free
search does better. Tables and job lists are kept in `/cluster/arthur/baguette-results/lns/`.

## The harness

| file | what it does |
|---|---|
| `mkjobs.py IDS MODES ARM...` | the job list of one pass. `IDS` is `id<TAB>fzn` lines, `MODES` is `N`, `P` or `NP`, an arm is `name:VAR=VALUE[,VAR=VALUE]`. The arms of one instance are adjacent, their order rotated by one per instance, the modes alternated, the instances in md5 order of the id (D-0307's layout) |
| `launch.sh JOBS N DIR BINARY [LIMIT]` | starts one pass, detached. `DIR` must be under `/scratch/arthur/lns`. The scripts and the binary are copied into `DIR` first, so a rebuild or an edit cannot change a pass that runs. Records `uptime`, `ps` and `df` at launch |
| `pool.sh` | `N` workers, each pinned to one idle core (`bench/gap/pick_cores.py`, never cores 84 to 95 nor their siblings), taking the next job under a lock. Waits while `DIR/STOP` or `DIR/ALARM` exists, while `/scratch` has under 1 000 GB free, or while the pass's proofs hold more than `LNS_PROOF_GB` (250) GB. `DIR/pool.pid` is the pool's process group: `kill -- -"$(cat DIR/pool.pid)"` stops this pass and nothing else |
| `job.sh` | one run, the Challenge series' settings: `taskset` on its core, its own `systemd-run` scope with `MemoryMax=32G` (the checker 64G), 16 GiB of address space, `--max-heap-mb 8192`, `--stats`, `BAGUETTE_DIAG=1`. In mode `P` the proof is checked by veripb when the run gave a complete answer, then deleted; a rejected proof is kept and stops the pass (`ALARM`) |
| `stamp.py` | the time of each solution, read from the solver's stdout |
| `analyse.py DIR --pairs X:B,...` | `DIR/results.tsv` and, for each pair and mode, D-0307's readings of X against B: best-objective share on the instances neither completes, complete answers gained and lost, the time ratio where both complete with its 95 % bootstrap interval, stops and rejected proofs. `--diag` sums the `diag: lns` counters per arm, `--detail IDS` prints one line per instance |

A pass run on fataepyc-07 (shared `/cluster`, local `/scratch`) is launched over `ssh` from a copy of
these scripts and of the binary under `/cluster/arthur/baguette-results/lns/stage/`. Its FlatZinc files
are the same bytes as fataepyc-06's (md5 compared). To read it on fataepyc-06, copy `out/` and
`jobs.tsv` back and point the paths of `jobs.tsv` at fataepyc-06's copies, because `analyse.py` reads
the objective's name and sense from the FlatZinc file.
