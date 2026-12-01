# bench/tuning/pbwake: the learned PB row's wake by variable, and the probing pass's yield stop (M19-config-T16, T17 continued, D-0300)

The record is D-0300 in `docs/DECISIONS.md`. Runs, binaries and tables: `/cluster/arthur/baguette-results/pbwake/`.

| file | what |
|---|---|
| `pre.py`, `pre.md` | the learned row's wake on D-0287's ten instances at 3 000 nodes: main's `all` and `new` (before D-0300), the branch's `all`, `new` (the indexed ask) and `slack`; instructions per node, learned-row runs per node, the `.pbp` identities (`all` with main's `all`, `new` with main's `new`) |
| `census.py`, `census.md` | where the failed literals of `BAGUETTE_PROBE=root` fall in its pass on D-0286's 81 instances (`BAGUETTE_PROBE_STATS=1`, the pass only), and what a yield stop of K would keep: the choice of K = 300 |
| `a.lst`, `b.lst` | D-0287's 72 instances (part A) and D-0286's 81 (part B) |
| `mkjobs.py`, `job.sh`, `pidexec.sh`, `sched.sh` | the campaign: part A arms `off`, `offb`, `pw` (`BAGUETTE_PB_WAKE=slack`), `pwt` (`pw` with `BAGUETTE_PRIORITY=two`); part B arms `off`, `offb`, `root`, `yld` (`BAGUETTE_PROBE=yield`); `off` and `offb` shared by the 60 instances of both sets; both modes, 300 s, interleaved; started under 60 solver and checker processes of user arthur, at most 24 at once, the total held under 88; each run's `.pid` is the PID of its `timeout` |
| `analyse.py`, `tables.md` | the tables and the coordinator's rule (no verified answer lost beyond the `off`/`offb` floor; a solved-instance gm under 0.97 with an interval below 1, in both modes) |
| `supp.py`, `supp.md` | the pass's own numbers the campaign did not record (it ran without `BAGUETTE_PROBE_STATS`): the instances `off` solves in under 20 s rerun under `root` and `yield` with the census, and the pass alone on the 81 under `yield` |
| `checks.sh` | the branch's checks, then the model suites under the new switch values with `BAGUETTE_DEBUG=1` |

```sh
python3 -I pre.py /scratch/arthur/pbwake/pre5/out > pre.md
python3 -I census.py /scratch/arthur/pbwake/pre/out EASY_LIST > census.md
python3 -I mkjobs.py a.lst b.lst /scratch/arthur/compare2/fzn BIN slack > all.jobs
python3 -I analyse.py /scratch/arthur/pbwake/camp/out /scratch/arthur/compare2/fzn a.lst b.lst > tables.md
```
