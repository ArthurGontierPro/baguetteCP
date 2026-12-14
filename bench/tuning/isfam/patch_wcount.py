# agent-isfam (D-0390): applies the veripb-count MEASUREMENT instrumentation (wcount.rs) to a copy of VeriPB 3.0.2
# (source d5644ca4) that already carries D-0386 veripb-prof.patch. Run from anywhere: python3 patch_wcount.py <source root>.
# patch_wcount.py hooks the watcher and prof.rs dump; patch_wcount2.py adds the per-line record. Never a checker of record.
import sys
root = sys.argv[1]
p = root + "/veripb-propagator/src/general_pb_watcher.rs"
s = open(p).read()
old = """            let index = self
                .watched_but_not_contributing
                .iter()
                .position(|&(lit, _)| lit == old_watch)
                .expect("literal should be watched");
"""
new = old + """            if crate::wcount::on() {
                let mc = self.max_coeff.clone();
                crate::wcount::search(
                    crate::wcount::key(&self.constraint),
                    index + 1,
                    self.watched_but_not_contributing.len(),
                    self.sorted_terms.len(),
                    &|| format!("{}", mc),
                );
            }
"""
assert s.count(old) == 1
s = s.replace(old, new)
old2 = """    fn reset_not_contributing(&mut self, assign: &Assignment<BooleanVar>) {
"""
new2 = old2 + """        if crate::wcount::on() && !self.watched_but_not_contributing.is_empty() {
            let mc = self.max_coeff.clone();
            crate::wcount::reset(
                crate::wcount::key(&self.constraint),
                self.watched_but_not_contributing.len(),
                self.sorted_terms.len(),
                &|| format!("{}", mc),
            );
        }
"""
assert s.count(old2) == 1
s = s.replace(old2, new2)
open(p, "w").write(s)
p = root + "/veripb-propagator/src/lib.rs"
s = open(p).read()
if "pub mod wcount;" not in s:
    s += "pub mod wcount;\n"
open(p, "w").write(s)
p = root + "/veripb-checker/src/prof.rs"
s = open(p).read()
old3 = "fn dump(p: &mut Prof, done: bool) {\n"
assert s.count(old3) == 1
s = s.replace(old3, old3 + "    veripb_propagator::wcount::dump_env();\n")
open(p, "w").write(s)
print("ok")
