#!/bin/bash
# D-0337 addendum (agent-pbcost): criterion (v) re-measured. Run ON fataepyc-07 (copied there with job.sh and
# stamp.py into $C/tools): three runs of W and three of I on X2_q48_fix_orbit_e1 with proof, started together, each
# pinned to its own physical core (one W and one I on each of three core complexes of socket 0). The PIDs of the
# detached job leaders go to $C/x2.pids; stopping is kill $(cat $C/x2.pids), nothing else.
set -euo pipefail
C=/scratch/arthur/cdcl/pbcost07
export C BIN=$C/bin/main-a218e108.exe TOOLS=$C/tools TL=300
Z=$C/fzn/X2_q48_fix_orbit_e1.baguette.fzn
W=BAGUETTE_PB_ONLY=on,BAGUETTE_PB_WAKE=watch
I=$W,BAGUETTE_PB_TERMS=int
uptime > $C/x2.uptime
: > $C/x2.pids
for spec in "W1 $W 18" "I1 $I 20" "W2 $W 24" "I2 $I 26" "W3 $W 30" "I3 $I 32"; do
  set -- $spec
  setsid nohup taskset -c $3 bash $TOOLS/job.sh X2.$1 $2 --proof $Z > $C/x2.$1.log 2>&1 < /dev/null &
  echo $! >> $C/x2.pids
done
cat $C/x2.pids
