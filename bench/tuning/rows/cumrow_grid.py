#!/usr/bin/env python3
"""D-0362 (agent-cumrow): the perturbation grid. BAGUETTE_SEED moves nothing on perfect_square 57 (no tie of score
and domain size there: C with the row off makes the same 32 725 conflicts under seeds unset, 1, 2, 3), so the
trajectory is perturbed by the restart unit instead, `--restarts luby:U` for U in 80..130 (100 is the default),
which leaves propagation, learning and the proof untouched.

  cumrow_grid.py FZNDIR INSTANCE...

Variants: `on` (the row, BAGUETTE_CUMULATIVE_ROW unset = auto), `off` (BAGUETTE_CUMULATIVE_ROW=off), and the
DIAGNOSTIC build's experiments (BAGUETTE_CUMROW_EXP, a local patch of search.ml, never committed): `rich` (a row
richer than a clause whose analysis read a cumulative row is not stated, the 1UIP clause is learned instead, as
for a capped row), `stronger` (any row whose analysis read a cumulative row gives way to the 1UIP clause unless
the row implies it). Arms C and Q = C'. Without proof. `--round 2` before the arguments gives the variants
of VARS2 instead.
"""
import sys

C = ("BAGUETTE_PB_ONLY=on,BAGUETTE_PB_WAKE=count,BAGUETTE_PB_CLAUSE=rowclause,BAGUETTE_PB_PROPAGATE_MAX=50,"
     "BAGUETTE_PB_COUNT_OPEN=on,BAGUETTE_PB_HYBRID=on")
ARMS = {"C": C, "Q": C + ",BAGUETTE_PB_MAX_TERMS=50"}
VARS = {"on": "", "off": ",BAGUETTE_CUMULATIVE_ROW=off", "rich": ",BAGUETTE_CUMROW_EXP=rich",
        "stronger": ",BAGUETTE_CUMROW_EXP=stronger"}
# the second round (`--round 2`): which inferences hand their row, in the diagnostic build's cumulative.ml
# (BAGUETTE_CUMULATIVE_ROW=tt: the time-table's pushes and overloads only; =energy: the energy rules' only)
VARS2 = {"tt": ",BAGUETTE_CUMULATIVE_ROW=tt", "energy": ",BAGUETTE_CUMULATIVE_ROW=energy"}
UNITS = [80, 90, 100, 110, 120, 130]

# the third round (`--round 3`), on the lazy-rung build: the row on and off only, twelve units, and the FIRST
# instance with proof too (mode P)
UNITS3 = [60, 70, 80, 90, 100, 110, 120, 130, 140, 150, 160, 170]
args = sys.argv[1:]
modes = {"N": "--no-proof"}
if args[:2] == ["--round", "2"]:
    VARS, args = VARS2, args[2:]
elif args[:2] == ["--round", "3"]:
    VARS, UNITS, args = {"on": VARS["on"], "off": VARS["off"]}, UNITS3, args[2:]
    modes = {"N": "--no-proof", "P": "--proof"}
fzndir, insts = args[0], args[1:]
for k, inst in enumerate(insts):
    for mode, mflag in modes.items():
        if mode == "P" and k > 0:
            continue
        for u in UNITS:
            for arm, env in ARMS.items():
                for v, venv in VARS.items():
                    print(f"{inst}.{arm}{v}L{u}{mode} {env}{venv} {mflag};--restarts;luby:{u} "
                          f"{fzndir}/{inst}.baguette.fzn")
