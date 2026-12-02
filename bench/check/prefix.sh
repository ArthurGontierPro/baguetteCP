#!/bin/bash
# M11-complexity-T22 (D-0311). The first N lines of a proof as a proof of its own: every line of a
# baguette proof is accepted on its own (PROOF-FORMAT section 5, an interrupted proof), so a prefix
# closed by `output NONE ; conclusion NONE ; end` is checked as far as it goes. Used to time the
# checker on the same lines under two renderings (plain, and veripb's own elaboration with hints).
#   prefix.sh PROOF.pbp N > PREFIX.pbp
set -u
head -n "$2" "$1"
printf 'output NONE ;\nconclusion NONE ;\nend pseudo-Boolean proof ;\n'
