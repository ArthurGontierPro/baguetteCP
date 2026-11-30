# bench/tuning/diag: why rec, classes and probe gain nothing (M19-config-T12, D-0283)

The decision record is D-0283 in `docs/DECISIONS.md`. This folder holds its scripts and tables. The runs are in
`/cluster/arthur/baguette-results/diag/` (`out.tgz`, the release binary and its md5, the check logs).

| file | what |
|---|---|
| `runs.py` | reads one run (`.exit .stdout .stderr .time .perf .veripb`) into a dict: status, wall, instructions, the `--stats` counters, the `diag:` and `probe:` lines |
| `step1.py` | step 1, no new run: D-0252's and D-0267's runs (their `camp/out.tgz` unpacked), each switch against `off` and against the second `off` arm, ratios on instances both arms complete and per node on instances neither completes, families, learned-clause shares, runs per class by family |
| `step1.md` | its output |
| `select.py`, `instances.lst` | the 60 instances of the diag campaign, by a rule fixed before the runs |
| `mkjobs.py`, `job.sh`, `sched.sh` | the campaign: six arms (`off offb root rec cls prb`) x two modes, interleaved, 300 s, `BAGUETTE_DIAG=1 BAGUETTE_PROBE_STATS=1` in every arm, `MemoryMax=16G`, at most 24 at once, veripb on every complete answer, proofs deleted after the check |
| `step2.py`, `step2.md` | step 2: the same ratios on the campaign, then per instance what minimisation, probing and the cost classes did |

Re-running the analysis (stdlib Python only):

```sh
python3 -I step1.py <D-0252 out/> <D-0267 out/> <compare2 fzn/> ../heldout.lst > step1.md   # caches c1.pkl c2.pkl in $DIAG_CACHE
python3 -I step2.py /scratch/arthur/diag/out /scratch/arthur/diag/fzn instances.lst > step2.md
```

Reading the ratios: ARM / BASE, below 1 the switch is faster. The search is deterministic, so the two `off`
arms give exactly 1.000 in nodes and instructions on every instance both complete; a switch's instruction ratio
is therefore the switch's own effect, and its bootstrap interval is the spread over instances, not the load.
