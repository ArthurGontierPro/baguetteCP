#!/usr/bin/env python3
"""D-0362 (agent-cumrow): the job list of the cumulative-row study, one `NAME ENV FLAGS FZN` per line.

  cumrow_jobs.py FZNDIR SEEDED_INSTANCE OTHER_INSTANCE...

Arms: C (D-0356's six settings) and Q = C' (C + BAGUETTE_PB_MAX_TERMS=50, D-0358), each with cumulative's row
on (BAGUETTE_CUMULATIVE_ROW unset, `auto`) and off; both modes (N without proof, P with). The first instance
gets four draws (BAGUETTE_SEED unset, 1, 2, 3); every instance gets one draw under BAGUETTE_DIAG=1 (name suffix
`.d`), whose counters change no decision but whose clocks cost time, so times are read from the runs without it.
"""
import sys

C = ("BAGUETTE_PB_ONLY=on,BAGUETTE_PB_WAKE=count,BAGUETTE_PB_CLAUSE=rowclause,BAGUETTE_PB_PROPAGATE_MAX=50,"
     "BAGUETTE_PB_COUNT_OPEN=on,BAGUETTE_PB_HYBRID=on")
ARMS = {"C": C, "Q": C + ",BAGUETTE_PB_MAX_TERMS=50"}
ROWS = {"on": "", "off": ",BAGUETTE_CUMULATIVE_ROW=off"}
MODES = {"N": "--no-proof", "P": "--proof"}

fzndir, seeded, others = sys.argv[1], sys.argv[2], sys.argv[3:]
for inst in [seeded] + others:
    fzn = f"{fzndir}/{inst}.baguette.fzn"
    seeds = ["0", "1", "2", "3"] if inst == seeded else ["0"]
    for mode, flags in MODES.items():
        for arm, env in ARMS.items():
            for row, renv in ROWS.items():
                for s in seeds:
                    senv = "" if s == "0" else f",BAGUETTE_SEED={s}"
                    print(f"{inst}.{arm}{row}s{s}{mode} {env}{renv}{senv} {flags} {fzn}")
                print(f"{inst}.{arm}{row}s0{mode}.d {env}{renv},BAGUETTE_DIAG=1 {flags} {fzn}")
