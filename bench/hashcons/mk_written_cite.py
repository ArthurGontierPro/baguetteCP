#!/usr/bin/env python3
# D-0277 variant: cache a node's shared citation only once the node is written (has a line).
src = open("/scratch/arthur/hashcons-work/expl.311.ml").read()
old = """let[@inline] shared_cite e s =
  match s with
  | Term _ -> s
  | _ ->
      let t = Term (1, e) in
      (match e with
      | Clause r -> r.cite <- t
      | Linear r -> r.cite <- t
      | Cut r -> r.cite <- t
      | Combine r -> r.cite <- t
      | Resolve r -> r.cite <- t
      | Decision _ | Model_row _ | Deferred _ -> ());
      t
"""
new = """let[@inline] shared_cite e s line =
  match s with
  | Term _ -> s
  | _ -> (
      let t = Term (1, e) in
      match line with
      | No_line -> t
      | Line _ ->
          (match e with
          | Clause r -> r.cite <- t
          | Linear r -> r.cite <- t
          | Cut r -> r.cite <- t
          | Combine r -> r.cite <- t
          | Resolve r -> r.cite <- t
          | Decision _ | Model_row _ | Deferred _ -> ());
          t)
"""
assert old in src
src = src.replace(old, new, 1)
for c in ["Clause", "Linear", "Cut", "Combine", "Resolve"]:
    o = "  | %s r when coeff = 1 -> shared_cite e r.cite\n" % c
    assert o in src, c
    src = src.replace(o, "  | %s r when coeff = 1 -> shared_cite e r.cite r.line\n" % c, 1)
open("/scratch/arthur/hashcons-work/expl.wc.ml", "w").write(src)
