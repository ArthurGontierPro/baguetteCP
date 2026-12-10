#!/usr/bin/env python3
"""D-0344 (agent-pbcost2): reads `perf script -F period,sym` of a --call-graph dwarf profile on stdin and answers,
for a function F (a regex on the symbol): its inclusive share of all samples, then the split of those samples by
F's immediate callee (the frame just below F's innermost occurrence) and by leaf.   pbcost2_stacks.py F [TOP]"""
import re, sys, collections
pat = re.compile(sys.argv[1]); top = int(sys.argv[2]) if len(sys.argv) > 2 else 15
tot = 0; inc = 0; child = collections.Counter(); leaf = collections.Counter()
def strip(s):
    return re.sub(r"_\d+$", "", s)
stack = []; per = 0
def flush():
    global tot, inc
    if not stack: return
    tot += per
    # stack[0] is the leaf
    for i, s in enumerate(stack):
        if pat.search(s):
            inc += per
            child[strip(stack[i - 1]) if i > 0 else "(self)"] += per
            leaf[strip(stack[0])] += per
            break
for line in sys.stdin:
    if not line.strip():
        flush(); stack = []; continue
    if not line.startswith("\t"):
        flush(); stack = []
        nums = re.findall(r"\b(\d+)\b", line)
        per = int(nums[-1]) if nums else 1
        continue
    parts = line.split()
    if len(parts) >= 2:
        sym = parts[1].split("+")[0]
        stack.append(sym)
flush()
print("inclusive %.2f%% of %d events" % (100.0 * inc / max(tot, 1), tot))
print("by callee:"); [print("  %6.2f%%  %s" % (100.0 * v / tot, k)) for k, v in child.most_common(top)]
print("by leaf:"); [print("  %6.2f%%  %s" % (100.0 * v / tot, k)) for k, v in leaf.most_common(top)]
