# bench/interval/names: names and bit encodings (D-0289)

The instruments of `docs/reports/2026-11-30-naming-conventions.md`. Checker: VeriPB 3.0.2,
`~/.cargo/bin/veripb` (source `d5644ca4`).

| file | what |
|---|---|
| `example.fzn` | the user's example (`x in 1000..1007`, `y in 1000..1003`, `x + y <= 2005`), run through baguette with `--proof` |
| `example_c.py` | the same model in offset bits and in two's-complement bits with cake's / GCS's names |
| `charset.py` | which variable names VeriPB accepts in an `.opb` row and minted by `red`; `charset-2026-11-30.tsv` |
| `gen_names.py`, `run_names.sh` | offset against two's-complement bits for lo in {0, 1000, 10^9, -w/2, -10^9} and w in {16, 1024, 65536, 2^20}: a propagation `pol`, a reified bound, an UNSAT, each with a mutation, plus the cost of one comment line per variable at 10^5 and 10^6 variables; `results-2026-11-30.tsv` |
| `scan_lo.py` | lower bounds of the integer declarations of a flattened Challenge set and the bits each encoding needs; `lo_scan-series-20261128.tsv` (run on fataepyc-07 over `/scratch/arthur/series-20261128/flat`, one process at nice 19, idle I/O class) |

```sh
python3 bench/interval/names/gen_names.py OUT && bench/interval/names/run_names.sh OUT   # 2 min
python3 bench/interval/names/charset.py OUT2
python3 -I bench/interval/names/scan_lo.py FLATDIR > lo_scan.tsv                         # 26 GB, about 10 min
```
