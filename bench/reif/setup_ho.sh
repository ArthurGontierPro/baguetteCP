#!/bin/bash
# D-0314 (agent-reif): the held-out campaign's tools, made from slack400's (D-0304, themselves compare5's, D-0301)
# by substitution, so that the protocol and the measures are the same and the records compare. Run once.
#   arms: off and offb (BAGUETTE_REIF_ROWS=bigm), cl (BAGUETTE_REIF_ROWS=clauses)
set -eu
S=/cluster/arthur/baguette-results/slack400/tools
R=/cluster/arthur/baguette-results/reif
T=$R/tools
mkdir -p "$T" "$R/camp" /scratch/arthur/reif/ho
for f in job.sh sched.sh launch.sh progress.sh pidexec.sh analyse.py mkjobs.py; do
  sed -e 's|/scratch/arthur/slack400|/scratch/arthur/reif/ho|g' \
      -e 's|/cluster/arthur/baguette-results/slack400|/cluster/arthur/baguette-results/reif|g' \
      -e 's|BAGUETTE_PB_WAKE=all|BAGUETTE_REIF_ROWS=bigm|g' \
      -e 's|BAGUETTE_PB_WAKE=slack|BAGUETTE_REIF_ROWS=clauses|g' \
      -e 's|"slack"|"cl"|g' -e "s|'slack'|'cl'|g" \
      -e 's|"cl": "slack"|"cl": "clauses"|' \
      -e 's|- slack: %s|- clauses: %s|' \
      "$S/$f" > "$T/ho_$f"
done
chmod +x "$T"/ho_*.sh "$T"/ho_*.py
# the tools call each other by their old names
sed -i -e 's|tools/pidexec.sh|tools/ho_pidexec.sh|' "$T/ho_job.sh"
sed -i -e 's|\$T/job.sh|$T/ho_job.sh|' "$T/ho_sched.sh"
sed -i -e 's|tools/sched.sh|tools/ho_sched.sh|' "$T/ho_launch.sh"
# the scheduler reads its width from a file at every launch, so that it can be widened when the other campaign ends
sed -i -e 's|    mine=\$(running)|    [ -f $C/MAXP ] \&\& MAXP=$(cat $C/MAXP)\n    mine=$(running)|' "$T/ho_sched.sh"
grep -n 'slack\|PB_WAKE' "$T"/ho_* || echo "no leftover"
