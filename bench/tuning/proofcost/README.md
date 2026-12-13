# bench/tuning/proofcost (D-0384)

agent-proofcost's measurement scripts and instance lists. The scripts read the instances from
`/scratch/arthur/proofcost/inst/` on the node (hard links to D-0378's flattened files, series10's
`$DIR/flat/<year>/work/<id>.baguette.fzn`), and `rerun.sh`/`rerun1.sh`/`amocheck.sh` source
`scripts/checker.sh` and call `tools/compare/compare.py` from a copy beside them
(`/cluster/arthur/baguette-results/proofcost/scripts/`). Results: `/cluster/arthur/baguette-results/proofcost/`.

- `run1.sh` one solve with the series' flags (PERF=1 a flat profile, PERFSTAT=1 perf stat, KEEP=0 hashes and deletes the proof)
- `batch.sh`, `pairs.sh`, `envpairs.sh` budgets in parallel, two binaries paired, one binary with and without a variable
- `decomp.py`, `gcsplit.py`, `symdelta.py`, `symrank.py` the proof run's extra samples by category and symbol
- `cg1.sh`, `stackagg.py`, `callers.py`, `incmatrix.py` frame-pointer call graphs, contexts and callers
- `models_id.sh` the 318 test models under two binaries (stdout, exit, .opb, .pbp md5)
- `statsum.py`, `pairsum.sh` paired perf stat and user time; `rerun.sh`, `rerun1.sh`, `rerunsum.py` the 1 200 s reruns
- `heap1.sh` a run without the heap budget under OCAMLRUNPARAM=v=0x400; `amocheck.sh` BAGUETTE_ALLDIFF_ROWS=amo checked
- `budget.tsv` (id, set, family, node budget, D-0378's walls and nodes), `lost73*.txt`, `ratio30.txt`, `sample20.tsv`, `cg20.tsv`
