# bench/tuning/classes: two propagation classes and the learned PB row's wake (M19-config-T16, D-0287)

The record is D-0287 in `docs/DECISIONS.md`. Runs, binaries and tables: `/cluster/arthur/baguette-results/classes-d0287/`.

| file | what |
|---|---|
| `instances.lst` | 72 held-out instances: D-0283's 60, then the 12 where learned PB rows ran most under D-0267's `off` |
| `mkjobs.py`, `job.sh`, `pidexec.sh`, `sched.sh` | the campaign: arms `off`, `offb`, `cls` (`BAGUETTE_PRIORITY=classes`), `two`, `new` (`BAGUETTE_PB_WAKE=new`), both modes, 300 s, interleaved; started only under 60 solver and checker processes of user arthur, at most 20 at once; each run's `.pid` is the PID of its `timeout` (the process to stop) |
| `analyse.py`, `tables.md` | the tables and the coordinator's rule (no verified answer lost beyond the `off`/`offb` floor; a solved-instance gm under 0.97 with an interval below 1, in both modes) |
| `pbwake.py`, `pbwake.md` | which wakes run a learned PB row: 10 instances at 3 000 nodes, modes `all`, `false`, `new`, counted under `BAGUETTE_PB_WAKE_DIAG=1` |

```sh
python3 -I analyse.py /scratch/arthur/diag3/out /scratch/arthur/diag3/fzn instances.lst > tables.md
python3 -I pbwake.py /scratch/arthur/diag2/pbwake > pbwake.md
```
