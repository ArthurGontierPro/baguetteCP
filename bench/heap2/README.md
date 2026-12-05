# bench/heap2: what fills the heap at the budget's stop (M21-memory-T6, D-0334)

The record is `docs/DECISIONS.md` D-0334. This directory holds its tools.

- `memprobe.patch`: the census. Applied to main, under `BAGUETTE_MEMPROBE=<file>` the binary walks the live heap
  once, when the heap budget refuses the run (`Encoding.refuse_heap`, `check_heap_at`), and writes each kind's
  exclusive words in two orders (`model`: the model's structures first; `search`: the learned database, the
  trail and the proof's tables first), the counters of each structure, and the phase. A root is held weakly, so
  the probe keeps nothing alive. Never merged. Its walk needs up to 4 GiB outside the heap: run it under
  `ADDR_KB=33554432` and `OCAMLRUNPARAM=s=2M`, which keeps the minor heap of the series' 16 GiB.
- `census.py OUTDIR [--kinds]`: the table of the census files.
- `job.sh`, `sched.sh`, `launch.sh`: bench/gc's (D-0326) with `PROBE`, `ADDR_KB`, `MEMMAX`, `MEMPER` and `HEAPMB`.
  Copy them to a directory of the campaign's own before launching: bash reads a script as it runs, and editing
  `job.sh` under a running campaign broke the end of the jobs then running (2026-12-05).
- `mkjobs.py`, `analyse.py`: the switch campaign of D-0334 section 4 and its rule. `after.sh OLD ARGS...` waits
  until campaign OLD has no job of mine running, then runs `launch.sh ARGS...` (how `sw2` followed `sw1`).
