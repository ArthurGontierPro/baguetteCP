#!/bin/bash
# D-0367 (agent-pbcamp3): the fallback of D-0367 section 2. Starts a SECOND scheduler for JOBS in a campaign directory C
# that pbcost4_launch.sh already set up on NODE (fzn, binary and tools in place; nothing is copied again except JOBS).
# Its PID goes to $C/sched2.pid (the first scheduler's $C/sched.pid is kept). dflt2_sched.sh counts the live jobs of
# every $C/*.jobs.pids as "mine", so both schedulers stay under MAXP together.
#   pbcamp3_launch2.sh NODE C JOBS        (MAXP, NODECAP, OTHERCPU as for pbcost4_launch.sh)
set -euo pipefail
NODE=$1; C=$2; J=$3
case "$C" in /scratch/arthur/cdcl/?*) ;; *) echo "C=$C is not under /scratch/arthur/cdcl" >&2; exit 2 ;; esac
scp -q "$J" "$NODE:$C/"
ssh "$NODE" "uptime; ps -u arthur -o comm= | grep -cE '^(main|veripb)'; cd $C || exit 1; test -x $C/bin/main || exit 1; \
  C=$C BIN=$C/bin/main TOOLS=$C/tools TL=${TL:-300} MAXP=${MAXP:-80} NODECAP=${NODECAP:-92} \
  OTHERCPU=${OTHERCPU:-400} MINFREE=${MINFREE:-2000} PROOFCAP=${PROOFCAP:-300} \
  setsid nohup bash -c 'echo \$\$ > $C/sched2.pid; exec taskset -c 0-95 bash $C/tools/sched.sh $C/$(basename $J)' \
  > $C/sched2.log 2>&1 < /dev/null & sleep 2; cat $C/sched2.pid"
