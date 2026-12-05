# The OCaml runtime's parameters, chosen by measurement (M21-memory-T5, D-0326)

The question (the user, 2026-12-04): which values of the collector's parameters are good in general. D-0308
section 3 found that `OCAMLRUNPARAM=o=60` cut the peak resident memory by up to 46 % for up to 11 % more time on
ten instances, and about thirty runs of the last series still stop early on the heap budget. The collector does
not change the search (checked below), so what a setting moves is the time, the peak resident memory and the stops
on memory.

## What OCaml 5.1.1 reads

Checked on this switch with `gcprobe.ml` (build it with `ocamlfind ocamlopt -package unix gcprobe.ml`, run it
under several `OCAMLRUNPARAM` values). It prints `Gc.get ()` at start-up and after a `Gc.set` that changes every
field. The manual page `ocamlrun(1)` and `gc.mli` of the switch still describe OCaml 4's list, which is wrong here.

| letter | field | OCaml 5.1.1 |
|---|---|---|
| `o` | `space_overhead` | read and settable, default 120. The major collector's speed: the heap is let grow to about (1 + o/100) times the live data before the collector catches up, so a smaller value means more marking and sweeping per word allocated and less garbage held |
| `s` | `minor_heap_size` (words) | read and settable, default 256 k. Baguette sets it itself (D-0198): 4 M words, cut to keep the reservation of the 128 possible domains' minor heaps within an eighth of the address-space limit, so 2 M words under the series' 16 GiB |
| `M`, `m`, `n` | `custom_major_ratio`, `custom_minor_ratio`, `custom_minor_max_size` | read and settable. They pace the collector for out-of-heap memory held by custom blocks (`caml_alloc_custom_mem`, bigarrays). The solver allocates none (no `Bigarray` in `lib/` or `bin/`, its buffers are `Bytes`), so they do not apply |
| `l` | `stack_limit` | read and settable, irrelevant here |
| `v` | `verbose` | read. `v=0x400` prints the collector's totals at exit, which every arm below uses |
| `i` | `major_heap_increment` | **not read**: `Gc.get` gives 0 whatever `OCAMLRUNPARAM` or `Gc.set` say. OCaml 5's major heap grows by pools and large allocations, with no increment to set |
| `a`, `O`, `w`, `h` | `allocation_policy`, `max_overhead`, `window_size`, the initial heap | **not read**, `Gc.get` gives 0. OCaml 5.1 has one allocator and no compaction |

So two parameters can move this solver's memory or time, `o` and `s`.

## The context, amended before any run on the new search (agent-gc2, 2026-12-05)

The rule below was written on 2026-12-04 for the search of that day, `dfs`, which learns a clause and goes back one
level. Since main `df74db16` (D-0328, D-0330) the free search jumps back to the learned constraint's asserting level
(the CDCL loop, `--cdcl`), keeps more learned constraints and uses them, so the heap profile is not the one any number
below came from. What changes, before any run:

- The binary is the release build (`make release`'s recipe) of main `432647c9`, whose `lib/` and `bin/` are those of
  `df74db16`: md5 `584f8cc41f4af234961748bb7720d9ae`, copied to `/scratch/arthur/gc/bin/main-432647c9`. The free
  search is the CDCL loop, every other default as on main. The partial `sweep1` of 2026-12-04 (binary `da098c24`,
  `dfs`, stopped at the pause after 1 448 of 1 920 runs had started) is discarded, and so is the determinism result
  of that day: both are rerun on the new binary under `/scratch/arthur/gc/cdcl/`.
- D-0308's `o=60` figures (up to 46 % less peak resident memory for up to 11 % more time) were measured on `dfs`, on
  ten instances of the series D-0306, with the fix of D-0308. Here they are a hypothesis only. Nothing in the rule
  rests on them.
- The two lists were drawn from runs of `dfs` (D-0310's series and D-0308's rerun). The memory list is the set of
  instances whose encoding or search reached the heap budget, or came close, under that search. Which of them stop on
  memory under the loop is what the `def` arm measures, and (m) compares counts taken on the new binary only. The
  lists are kept as they are, because choosing them again from the new search's runs would mean running the arms
  first.
- The held-out floor of (H1) was D-0315's, measured on `dfs`. On the new default, D-0329's addendum (campaign
  `/scratch/arthur/cdcl/s1`, binary `60d9cc2c`, the dev build of the same sources, the same 400 instances, 300 s, the
  same memory settings without the address-space cap) ran the default twice: its `Lb` arm against `L` was net -1
  without proof and net 0 with proof (complete answers). The threshold -1 is that floor too and stays.
- The node is shared by four other campaigns on 2026-12-05: at most 12 runs of these campaigns at once (`MAXP=12`), and
  none launched while arthur's solver and checker processes number 84 or more (`NODECAP=84`).

## The instances

`select.py` over the series D-0310 (`/cluster/arthur/baguette-results/series5`) and D-0308's rerun of the arm
without proof of D-0306, then `fetch_fzn.sh` (the flattened files of D-0310, mznlib unchanged since).

- `memory.lst`, 60: the 47 runs of D-0310's proof arm that the heap budget stopped, the 5 more of D-0308's rerun
  without proof that still stopped early (heap figure or address space), and the 8 largest peak resident sets of
  D-0310's proof arm (10.3 to 12.9 GiB).
- `ordinary.lst`, 60: tuning-set instances (`bench/tuning/set.lst`, flattened files of D-0307), not in the memory
  list, the first 60 in md5 order of the id.

## The settings of every run

The series' memory settings (`bench/series/run_series.sh`): 16 GiB of address space (`ulimit -v`),
`--max-heap-mb 8192`, each run in its own `systemd-run --user --scope -p MemoryMax=32G`. 300 s (`--time-limit`),
`--stats`, with proof and `--no-proof`. No veripb (a setting must not change the proof's bytes, which the
campaigns check by md5 on every complete answer instead). Release build of main `432647c9`
(the CDCL loop, D-0330), md5 `584f8cc41f4af234961748bb7720d9ae` (it was `da098c24` and `dfs` before the amendment
above). `job.sh` runs one, `sched.sh` keeps at most 12 of them going (and the node's
count of baguette and veripb processes under 84, and the sum of their 16 GiB limits under a quarter of the node's
available memory), `launch.sh` starts a campaign pinned to cores 0 to 83 of fataepyc-06. `mkjobs.py` puts the arms
of one instance next to each other, rotates their order by one per instance and alternates the modes.

Every arm is an `OCAMLRUNPARAM` value on the same binary, and every one carries `v=0x400`.

## The search does not depend on the collector (`determinism.py`)

Eight instances (four of each list) at a node limit (`BAGUETTE_NODE_LIMIT`, 150 to 20 000 nodes), `BAGUETTE_DIAG=1`,
both modes, under `o=120` (today), `o=40`, `o=200`, `s=1M` and `s=4M`: stdout, every `stats:`, `diag:` and
`limit:` line of stderr without its cpu and wall readings, and with proof the md5 of the `.pbp` and the `.opb`.
The result is in D-0326 (the run on `da098c24` of 2026-12-04, `dfs`, found no difference in 16 instances x modes; it
is rerun on the new binary, at a time limit of 600 s so that every run ends on its node limit).

## The rule, written before the sweep ran

Arms of the first campaign (`sweep1`): `def` (`v=0x400`, today's parameters), `defb` (the same again, the noise
floor), `o40`, `o60`, `o80`, `o200` (`o=N`, the minor heap left to baguette), `s1M`, `s4M` (`s=N`, `o` left at
120). On the 120 instances, both modes.

Measures, per run (`analyse.py`):

- complete: an optimum, UNSAT, or a solution of a satisfaction problem, as the solver claims it;
- memory stop: stderr says the heap budget is exhausted, or the resident reading refused (D-0308), or the
  encoding will not fit the budget, or the runtime died for memory (`Fatal error` with an allocation failure,
  `Out_of_memory`), or the process was killed (137);
- time: the wall time of `/usr/bin/time`; peak resident memory: its maximum resident set;
- nodes at the limit: the search's node count on a run that reached the 300 s limit.

Each candidate X against `def`, in each mode (N without proof, P with):

- (m) memory stops: X's count is at most `def`'s in each mode, and over the two modes together it is strictly
  smaller;
- (t1) time where both complete (and `def` took at least 1 s): the geometric mean of the ratio X/`def` is at most
  1.03, reported with its 95 % bootstrap interval (2 000 resamples over the instances);
- (t2) speed where both reach the 300 s limit (and `def` visited at least 10 nodes): the geometric mean of
  `def`'s nodes over X's is at most 1.03, with its interval. The search is the same, so visiting fewer nodes in
  the same time is the same as taking longer per node. It weighs the many runs that do not finish;
- (c) no answer lost: no instance complete under `def` and not under X, except an instance on which `def` and
  `defb` disagree (that is the noise of the 300 s limit).

X PASSES iff (m) holds and (t1), (t2), (c) hold in both modes. Among the arms that pass, the choice is the one with
the fewest memory stops over both modes, then the lowest geometric mean of the peak resident memory on the memory
list (both modes), then the lowest time ratio. A proof whose bytes differ between two arms on the same complete
answer stops everything: it would mean the collector changes the search, and no setting is then chosen.

The combinations (`sweep2`), on the same 120 instances, both modes, arms `def`, `defb` and at most three more.
Let o* be the `o` arm the ordering above puts first among those that pass (or, when none passes, the one with the
lowest (t2) among those that satisfy (m) and (c)), and o** the next smaller value of the sweep. Let s* be the `s`
arm with the lowest (t2) pooled over the two modes, provided it satisfies (c) and its (t2) is below 1 in both
modes. When s* exists the arms are (o*, s*), (o**, s*) and o* alone again. When it does not, the only arm is o*
alone again, which then confirms its first measurement. The same rule and the same ordering choose among them.

The confirmation on the held-out set (`heldout`): the 400 instances of `bench/tuning/heldout.lst` (D-0267's
flattened files, `/scratch/arthur/compare2/fzn`), 300 s, both modes, the same settings, arms `def` and the choice.
None of the held-out instances is run before the choice is written in D-0326. The choice is CONFIRMED iff in both
modes:

- (H1) net complete answers (gained minus lost against `def`) at least -1, D-0315's noise floor on the same set (on `dfs`), and the floor
  of D-0329's `s1` on the new default (see the amended context above)
  and limits (its `defb` was 0 and -1);
- (H2) time where both complete: not WORSE, WORSE meaning that the 95 % interval of the geometric mean of the
  ratio lies entirely above 1.03;
- (H3) resource stops (memory stops as above, and every exit 5): at most `def`'s.

The incumbents, the peak resident memory and (t2) are reported beside it and do not decide. A confirmed choice
becomes the default in `bin/main.ml` by `Gc.set`, leaving alone every parameter `OCAMLRUNPARAM` (or
`CAMLRUNPARAM` when it is unset) names. Otherwise the default stays.

## The result (2026-12-05, D-0326)

`sweep1` on the CDCL loop (binary `584f8cc4`): no arm passes, every one fails (m), because no setting removes a single
memory stop (the 37 stops of `def` are the heap budget on the live heap at a cycle end). The rule gives `sweep2` no arm
(no o*, no s*), so neither `sweep2` nor the held-out campaign is run, and the defaults stay. Tables in
`/cluster/arthur/baguette-results/gc/cdcl/` (`sweep1.txt`, `determinism.txt`, `sweep1-out.tgz`).

## Files

`select.py`, `fetch_fzn.sh` (the lists), `memory.lst`, `ordinary.lst`, `job.sh`, `sched.sh`, `launch.sh`,
`mkjobs.py` (the campaigns), `determinism.py`, `analyse.py` (the tables and the verdicts), `gcprobe.ml`. Tables
in `/cluster/arthur/baguette-results/gc/`, run outputs under `/scratch/arthur/gc/` on fataepyc-06.
