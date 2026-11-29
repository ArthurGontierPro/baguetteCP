#!/usr/bin/env python3
# D-0277 probe only: move gclog above heap_overrun and log each forced cycle's start and end.
import re

src = open("/scratch/arthur/hashcons-work/encoding.gclog.ml").read()
start = src.index("\n(* D-0277 PROBE ONLY: a line per major-cycle end")
end = src.index("\nlet gclog_full () =")
block = src[start:end]
src = src[:start] + src[end:]
anchor = "\nlet forcing = ref false\n"
i = src.index(anchor)
src = src[:i] + block + src[i:]
src = src.replace(
    "    forcing := true;\n",
    "    gclog (Printf.sprintf \"force-start est=%d\" (heap_estimate ()));\n    forcing := true;\n",
    1,
)
src = src.replace(
    "    forced_at := !base_major;\n",
    "    forced_at := !base_major;\n    gclog \"force-end\";\n",
    1,
)
open("/scratch/arthur/hashcons-work/encoding.gclog3.ml", "w").write(src)
