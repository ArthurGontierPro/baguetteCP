#!/bin/bash
# D-0344 (agent-pbcost2): reads pbcost2_prof.sh's OUT: a flat report per finished run (OUT/<run>.rep), then the
# categories of pbcost2_cat.py in millions of instructions a conflict. Excluded from the conflicts: none (the setup
# is in the profile; at the budgets of D-0344 it is under 2 % of a run).    pbcost2_read.sh OUT
OUT=$1; D=$(dirname $0)
args=()
for x in $OUT/*.exit; do r=${x%.exit}
  [ -f $r.rep ] || perf report -i $r.data --no-children --sort symbol --stdio > $r.rep 2>/dev/null
  cf=$(grep -o 'conflicts=[0-9]*' $r.err | head -1 | cut -d= -f2)
  args+=("$r.rep:${cf:-1}")
done
python3 $D/pbcost2_cat.py "${args[@]}"
