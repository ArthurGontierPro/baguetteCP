# bench/reif -- the rung form of a reification against a constant (D-0314) and its reasons (D-0324)

The tools of D-0314 (M11-complexity-T24): the census of the instances whose `.opb` changes under
`BAGUETTE_REIF_ROWS=clauses` (`census_*`), campaign A on D-0311's reified list (`a_*`), the held-out
campaign B (`ho_*`, compare5's tools with the arms renamed, made by `setup_ho.sh`), and the item list of
the differential lanes (`diff_items.py`). `affected.lst` is the census's answer, the 219 held-out instances
whose model changes. D-0314 has the tables.

## D-0324: `BAGUETTE_REIF_REASON=rung`, the rule written before the held-out run

The question (ROADMAP M11-complexity-T25, the user on 2026-12-04, "mesure puis décide"). Under the rung form
a piece that prunes records, by default, the bound the variable has (`bound`). `BAGUETTE_REIF_REASON=rung`
records the rung literal itself, so the learned clauses change and the search changes. D-0314 measured it on
D-0311's list only (24 instances chosen for their reified rows), where it verified more answers within the
hour and lost one. This is the held-out measurement that decides it.

**What runs.** One binary, the release build (`make release`) of the commit that holds this section, main
`60bcc470` (D-0323's `--full-proof` in, and `BAGUETTE_PB_GATE=always` still the default: the gate's default was
held back on 2026-12-04 because a guard of `bench/gap` loses its answer under `auto`). Three arms, settings of
that one binary:

| arm | setting |
|---|---|
| `def` | nothing set: today's default (`BAGUETTE_REIF_ROWS=clauses`, `BAGUETTE_REIF_REASON=bound`, `BAGUETTE_PB_GATE=always`, `BAGUETTE_OPT=lns2`) |
| `defb` | the same again, the noise floor |
| `clr` | `BAGUETTE_REIF_REASON=rung` |

Two sets, in one job list (`bench/tuning/pb/mkjobs_verdict.py`), so that the runs of one instance are
adjacent, the arm order rotates by one per instance and the mode order alternates:

- the 219 held-out instances of `affected.lst`. On the other 181 the rung form is never used, so the three
  arms are one program;
- the 40 guards and the 6 codes instances of `bench/gap` (`guard.lst`, `codes.lst`).

Each run as D-0315's verdict (`bench/tuning/pb/job.sh`): 300 s, `--stats --max-heap-mb 8192`, its own scope
with `MemoryMax=32G`, `--no-proof` (N) and with proof (P), veripb 3.0.2 on every complete answer for at most
3 600 s with `MemoryMax=64G`, each proof deleted after its check (kept and the campaign stopped if REJECTED),
at most 250 GB of proofs on disk at a time.

**The rule.** D-0307's (section 3 there), as `bench/tuning/pb/README.md` copies it, with `clr` the candidate,
`def` the base and `defb` the floor. In EACH mode, on the 219 held-out instances:

- (a) best-objective share of `clr` against `def` on the instances neither completes (ties a half) at least
  `defb`'s share + 0.05;
- (b) net complete answers (VERIFIED with proof) at least -|net(`defb`)|;
- (c) solve time where both complete: geometric-mean ratio `clr`/`def` with a 95 % bootstrap interval (2 000
  resamples). WORSE iff the interval lies entirely above 1;
- (d) resource stops (exit 5, rc 137): WORSE iff `clr`'s count exceeds `def`'s by more than |`defb` - `def`|;
- (e) 0 REJECTED proofs, in any arm of either set.

And on the guards and codes of `bench/gap`, in each mode:

- (f) no instance complete under `def` (VERIFIED, with proof) is lost under `clr`. A guard more than 1.5 times
  slower is named in the record with its cause (`bench/gap/README.md`, step 6).

`clr` BECOMES THE DEFAULT iff (a), (b), (e) and (f) hold and (c), (d) are not WORSE, in both modes. Then the
default changes in one commit that holds nothing else, and the differential lanes are re-recorded in their own
commit. Otherwise it stays off, and the record says what was measured.

**Reported beside the rule, not part of it**, because the rung reason exists for the checker: with proof, for
each arm, the complete answers, the VERIFIED ones, the complete answers NOT verified within the hour (checker
time or memory limit), and veripb's time on the instances that both `clr` and `def` verify (geometric-mean
ratio with its 95 % bootstrap interval, `defb`/`def` beside it as the floor), and the proof bytes.

**Stopped on 2026-12-04 at 15:35 UTC and deleted** (D-0324): the rung reasons change what is learned, and the
search's backjump was about to change (D-0328). The campaign restarts from zero on the new default's release binary.
Before that run the paragraph "What runs" above is rewritten for that binary and that default, in a commit of its
own, and nothing else of the rule changes.

Tools: `rr_prep.sh` (the instance directory and the job list), `rr_checker.py` (the checker's columns), and
D-0315's `bench/tuning/pb/` for the rest (`launch.sh`, `sched.sh`, `job.sh`, `stamp.py`, `analyse.py`). Tables
and outputs in `/cluster/arthur/baguette-results/defaults/`.
