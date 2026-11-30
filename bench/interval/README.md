# bench/interval: interval literals on the checker alone (D-0282)

A design-study instrument, no solver code. `gen.py` writes hand-made `.opb` + `.pbp`
pairs for a toy family in two arms, `run.sh` checks each pair with VeriPB and writes one
TSV row per pair. The write-up is `docs/reports/2026-11-30-interval-literals.md`.

- **order**: baguette's eager order encoding (`x_ge_v` and the ladder in the `.opb`,
  element as clause rows), PROOF-FORMAT section 3.
- **interval**: the bits encoding of PROOF-FORMAT section 3 (`x_bit_i`, two bound rows,
  element as big-M rows) with an interval-literal layer minted in the `.pbp`: order atoms
  by baguette's `red` pair, `x_in_a_b` and `x_eq_v` by a `red` pair over their two order
  cuts, chain links between neighbouring atoms in three modes (`rup`, `pol` as
  baguette writes them, `none`).

The model (w a power of two, all domains `0..w-1`): `x = [a-1, b+1][ix]`,
`y = [a2-1, b2+1][iy]`, free `zz, uu, vv, ss`, and either `x + y <= c`, `zz + uu <= w-1`, `vv + ss <= cz` (sat) or
`K1 <= x + y <= K2` (unsat). Constants are in `gen.py`'s docstring.

## Scenarios and variants

Every scenario has an `ok` proof that must verify and mutations that must be refused.

| scenario | what the key line claims | mutations (must be REJECTED) |
|---|---|---|
| hole | `x` not in `[a, b]` (interval arm: by a case split on `ix`, three `rup`) | `direct` (one `rup`, no split), `obo` (`[a, b+1]`, b+1 is a value), `flip` |
| eq | `x != v`, v inside the hole, as `~x_eq_v` | `val` (v = b+1, a value of x) |
| lin_rup | `vv + ss <= cz` (two free variables, cz and k odd fractions of w): under `ss >= k`, `vv <= cz-k`, as one `rup` (the interval arm's `ok` is EXPECTED to fail, D-0127) | `val` (one value too far) |
| lin_pol | the same, as baguette's `pol` + `ia` | `val` |
| lin_rup_aligned | the same over `zz + uu <= w-1`: w a power of two and the sum all ones, the coincidence GCS warns about | `val` |
| jump | under `x >= a`, the hole lifts x to b+1 and the row caps y | `flip`; `nopol` drops the `pol` (an ok variant if it verifies: x ends FIXED by its element, so the row is a bound on y alone) |
| cont | containment edge `~R' or R` between two nested intervals of `zz` | `out` (R' sticks out of R) |
| cover | split covering `~R or R1 or R2` of `zz` | `gap` (a value of R in neither child) |
| tree_edges | a dyadic path of log2 w nested intervals of `zz`, containment edge per level, then `~leaf or top` | `sibling` (top replaced by the sibling node) |
| tree_noedges | the same with no containment edges | `sibling` |
| unsat | the root refutation by bounds and the two holes | `flip`; order `oneline` (`rup >= 1` alone); interval `nohole` (no interval literal named: an `ok` variant) |

## Commands

```sh
python3 bench/interval/gen.py OUT 16 1024 65536 1048576   # 30 s, 4 GB RSS, 350 MB on disk
bench/interval/run.sh OUT                                  # sequential, ulimit -v 16 GiB
cut -f1-6,13-17 OUT/results.tsv | column -t -s$'\t'
```

`run.sh` writes its PID to `OUT/run.pid` (kill by that PID only). Checker: VeriPB 3.0.2,
`~/.cargo/bin/veripb` (Rust build, source `d5644ca4`), the one `scripts/checker.sh`
resolves. The results of 2026-11-30 on fataepyc-06 are `results-2026-11-30.tsv` here.

`results.tsv` columns: `mint` (red lines), `link` (chain-link lines), `prop` (the
propagation lines, everything but minting, links and the trailer), `prop_pol` (how many
of those are `pol`), sizes, the checker's exit code, `V`/`R`, wall seconds, peak RSS
(KB), and the checker's wording with the line it refused.
