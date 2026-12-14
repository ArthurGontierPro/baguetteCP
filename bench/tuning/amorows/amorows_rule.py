#!/usr/bin/env python3
"""D-0385 (agent-amorows): the decision of the seeded campaign `amorows` for its ONE candidate, written before the runs
(D-0385 section 4). D-0381's minimise_rule.py with the record's name and ONE mode.

    amorows_rule.py NAME HELDOUT_IDS OUTSIDE68_IDS CODES_IDS FAMILIES OUT FZN_DIR [ALL_IDS]

The rule is D-0356 section 3's word for word with the candidate NAME (`AM`) for `C` and today's default for `L`, read in
the with-proof mode only: the candidate changes the .opb rows and never the search (D-0385 section 2), so the campaign
runs that mode alone and the rule's "in both modes" / "in EACH mode" reads "in the with-proof mode". This script runs
pbcamp2_rule.py (imported, never copied; it runs pbcamp_rule.py's decision over pbcost4_rule.py's statistics and floor)
with the candidate's arms NAME, NAMES1, NAMES2, NAMES3 as the X side and the default's arms L, S1, S2, S3 as the L side,
with pbcamp_rule.MODES restricted to the with-proof mode. pbcamp_rule.main then prints the mode's block and, having one
mode of two, "INCOMPLETE" as its last line; the verdict below reads that block's own words (its "=> BEATS L", its
"(f) ...: yes", its "=> PARITY" and its "codes lost:" line) and applies section 3's two routes to the one mode. In the
printout "C" reads as the candidate and "L" as today's default."""
import io, os, re, sys
from contextlib import redirect_stdout

name = sys.argv[1]
os.environ["PBCAMP2_XARMS"] = " ".join([name] + ["%sS%d" % (name, k) for k in (1, 2, 3)])
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "..", "cdcl"))
import pbcamp2_rule as r2  # noqa: E402

r2.rule.MODES = (("P", "with proof"),)

if __name__ == "__main__":
    argv = [sys.argv[0]] + sys.argv[2:]
    print("D-0385 campaign amorows, candidate %s: X side %s, L side (today's default) %s; with proof only" % (
        name, " ".join(r2.pr.XS), " ".join(r2.pr.LS)))
    buf = io.StringIO()
    with redirect_stdout(buf):
        r2.rule.main(argv[:7])
    text = buf.getvalue()
    print(text, end="")
    held = r2.rule.ids_of(argv[1])
    block = text.split("THE DECISION", 1)[1] if "THE DECISION" in text else ""
    complete = "# with proof" in block and "INCOMPLETE" not in block.split("codes lost:")[0]
    beats = bool(re.search(r"=> BEATS L\b", block))
    f_ok = bool(re.search(r"\(f\) net_bar on the 337 \S+ >= -\S+: yes", block))
    parity = "=> PARITY" in block
    m = re.search(r"codes lost: (.*)", block)
    lost = m.group(1).strip() if m else "?"
    print("\n" + "=" * 100)
    print("D-0385 SECTION 4, THE ONE MODE (with proof)")
    print("=" * 100)
    if not complete or lost == "?":
        print("CANDIDATE BECOMES THE DEFAULT: INCOMPLETE (not every run is in)")
    else:
        rule = beats and f_ok and lost == "none"
        par = (not rule) and (beats and f_ok or parity) and lost == "none"
        print("beats with (f): %s; parity: %s; codes lost: %s" % ("yes" if beats and f_ok else "no",
                                                                "yes" if parity else "no", lost))
        print("by the rule: %s; by the parity clause: %s" % ("YES" if rule else "no", "YES" if par else "no"))
        print("CANDIDATE BECOMES THE DEFAULT: %s" % ("YES, by the rule" if rule else (
            "YES, by the parity clause" if par else "NO")))
    if len(argv) > 7:
        r2.seeds(argv[7], argv[5], argv[6])
