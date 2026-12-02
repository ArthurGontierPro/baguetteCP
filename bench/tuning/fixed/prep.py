#!/usr/bin/env python3
"""M19-config-T14 (D-0309): make the objective an output variable of a flattened file, in place, as
scripts/compare_run.sh's prep does, so that every solution prints `<objective> = V;` and stamp.py can
read the incumbent's timeline. prep.py FILE.fzn ...   Prints `file<TAB>sense<TAB>name<TAB>edited|kept`.
A file whose objective is not a plain declared variable is left alone and reported `skipped`."""
import re, sys

for path in sys.argv[1:]:
    lines = open(path).read().split("\n")
    solve = [l for l in lines if l.startswith("solve")]
    m = re.search(r"\b(minimize|maximize)\s+([A-Za-z_][A-Za-z0-9_]*)\s*;", solve[0]) if solve else None
    if not m:
        print("%s\t-\t-\tskipped" % path)
        continue
    sense, name = m.group(1), m.group(2)
    decl = re.compile(r"^var\s+[^:]+:\s*%s\b(?!\w)" % re.escape(name))
    state = "skipped"
    for k, l in enumerate(lines):
        if decl.match(l):
            if "output_var" in l:
                state = "kept"
            else:
                head, _, rest = l.partition(": " + name)
                lines[k] = head + ": " + name + " :: output_var" + rest
                state = "edited"
            break
    if state == "edited":
        open(path, "w").write("\n".join(lines))
    print("%s\t%s\t%s\t%s" % (path, sense, name, state))
