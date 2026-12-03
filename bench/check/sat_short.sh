#!/bin/bash
# M11-complexity-T22 (D-0311). The SOLUTION-ONLY proof of a SAT answer on a satisfaction model.
#   sat_short.sh PROOF.pbp > SHORT.pbp
# A proof that ends `conclusion SAT` needs none of its derivations: the checker accepts the header,
# the last `sol` line and the three end lines, and it still judges the solution (a `sol` that
# falsifies a row of the .opb is refused with "The given assignment falsifies the constraint with
# ID n"). This script cuts that proof out of the full one, to measure what writing it would give.
# It refuses a proof that does not end `conclusion SAT`.
set -u
p="$1"
tail -c 200 "$p" | grep -q '^conclusion SAT ;$' || { echo "not a SAT proof: $p" >&2; exit 1; }
head -n 2 "$p"
# the sol line is in the last lines of the file; a solution can be tens of MB, so read from the end
tac "$p" | grep -m1 '^sol '
printf 'output NONE ;\nconclusion SAT ;\nend pseudo-Boolean proof ;\n'
