#!/usr/bin/env python3
# D-0277: share citations and pool literals only once the table holds [share_from] nodes.
src = open("/scratch/arthur/hashcons-work/expl.311.ml").read()

old_enter = """and hc_enter e level =
  share_lits e;
"""
new_enter = """and hc_enter e level =
  if sharing () then share_lits e;
"""
assert old_enter in src
src = src.replace(old_enter, new_enter, 1)

old_tbl = "\nlet table : Hc.tbl = Hc.create 4096\n"
new_tbl = """
let table : Hc.tbl = Hc.create 4096

(* WHEN the memory rules of D-0277 apply: once the table holds [!share_from] written nodes.
   They are content only, so applying them or not changes no byte, and what they save is
   proportional to the table: on whirlpool d29 (4.27 M nodes at node 75) 1.3 GB, on a run
   whose table stays small a few MB, for a cost per node that is not small there (costas13,
   free search with the proof, +0.85 % instructions per node with the rules always on, a
   table of a few thousand nodes). A ref so that a test can apply them to a small table. *)
let share_from = ref (1 lsl 16)
let[@inline] sharing () = Hc.length table >= !share_from
"""
assert old_tbl in src
src = src.replace(old_tbl, new_tbl, 1)

for c in ["Clause", "Linear", "Cut", "Combine", "Resolve"]:
    o = "  | %s r when coeff = 1 -> shared_cite e r.cite\n" % c
    assert o in src, c
    src = src.replace(o, "  | %s r when coeff = 1 && sharing () -> shared_cite e r.cite\n" % c, 1)
open("/scratch/arthur/hashcons-work/expl.thr.ml", "w").write(src)
