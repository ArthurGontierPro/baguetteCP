# agent-isfam (D-0390): applies the veripb-count MEASUREMENT instrumentation (wcount.rs) to a copy of VeriPB 3.0.2
# (source d5644ca4) that already carries D-0386 veripb-prof.patch. Run from anywhere: python3 patch_wcount2.py <source root>.
# patch_wcount.py hooks the watcher and prof.rs dump; patch_wcount2.py adds the per-line record. Never a checker of record.
import sys
root = sys.argv[1]
p = root + "/veripb-checker/src/prof.rs"
s = open(p).read()
old = "            p.calls += 1;\n"
assert s.count(old) == 1
s = s.replace(old, "            veripb_propagator::wcount::line_end(line);\n" + old)
open(p, "w").write(s)
print("ok")
