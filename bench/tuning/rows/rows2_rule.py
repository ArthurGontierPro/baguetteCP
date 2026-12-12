#!/usr/bin/env python3
"""D-0368 (agent-rows2): does a family's row pay under `C'`? D-0359 section 4's rule word for word with `C'` for `C`.

    rows2_rule.py IDS_DIR OUT FZN_DIR FAMILIES_TSV [FAMILY ...]     (FAMILY default: alldiff cumulative element)

rows_rule.py's main, imported and run unchanged (its statistics are pbcost4_rule.py's `cross`, its floor the C side's
own four draws on the family's instances). In this campaign's files the arms named `C CS1 CS2 CS3` ARE the `C'` side
(rows2_jobs.py), so every `C` that rows_rule.py prints reads `C'` here, and every family arm carries `C'`'s seven
settings."""
import os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rows_rule as rr  # noqa: E402

if __name__ == "__main__":
    print("D-0368: the arms C CS1 CS2 CS3 below are the C' side (C + BAGUETTE_PB_MAX_TERMS=50)")
    rr.main(sys.argv[:5] + (sys.argv[5:] or ["alldiff", "cumulative", "element"]))
