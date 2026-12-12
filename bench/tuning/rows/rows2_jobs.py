#!/usr/bin/env python3
"""D-0368 (agent-rows2): the job list of campaign `rows2`, D-0359's rows_jobs.py under `C'` instead of `C`.

    rows2_jobs.py FZN_DIR IDS_DIR [FAMILY ...] > rows2.jobs

rows_jobs.py imported, never copied, with its module constant C replaced by `C'` (D-0358, D-0365): `C`'s six settings
plus BAGUETTE_PB_MAX_TERMS=50. So the arm LETTERS are rows_jobs.py's and, in this campaign's files, `C CS1 CS2 CS3` is
the `C'` side (seed unset, 1, 2, 3), `A` all_different's `tight` row, `K` cumulative's row off, `E` element's row on,
each with `C'`'s seven settings. FAMILY defaults to alldiff cumulative element (gcc's row is out, D-0359 section 5)."""
import os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rows_jobs as rj  # noqa: E402

CPRIME = rj.C + ",BAGUETTE_PB_MAX_TERMS=50"

if __name__ == "__main__":
    rj.C = CPRIME
    rj.main(sys.argv[:3] + (sys.argv[3:] or ["alldiff", "cumulative", "element"]))
