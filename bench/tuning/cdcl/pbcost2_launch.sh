#!/bin/bash
# D-0344 (agent-pbcost2): one half of the campaign `pbcost2` on one node, after pbclause_launch07.sh.
#   pbcost2_launch.sh NODE C SRC JOBS BIN       (NODE: fataepyc-07, or "local" for the node this runs on)
# SRC holds fzn/ and fzn.md5; JOBS was made by mkjobs.py with FZN_DIR $C/fzn. Copies the instances, the binary and
# the tools (job.sh, stamp.py, bench/tuning/pb/dflt2_sched.sh as sched.sh: D-0323's scheduler, whose OTHERCPU check
# makes the campaign wait while another experiment uses the node) to the node's /scratch, checks the md5s, and starts
# the scheduler there, detached and pinned to cores 0-95; its PID goes to $C/sched.pid, its jobs' PIDs to
# $C/<jobs>.pids. Stopping: touch $C/STOP on that node (running jobs finish). uptime and ps -u arthur are printed first.
set -euo pipefail
NODE=$1; C=$2; SRC=$3; J=$4; B=$5
case "$C" in /scratch/arthur/cdcl/?*) ;; *) echo "C=$C is not under /scratch/arthur/cdcl" >&2; exit 2 ;; esac
T=$(cd "$(dirname "$0")" && pwd)
if [ "$NODE" = local ]; then R() { bash -c "$1"; }; CP() { cp -r "$1" "$2"; }
else R() { ssh "$NODE" "$1"; }; CP() { scp -q -r "$1" "$NODE:$2"; }; fi
R "uptime; ps -u arthur -o pid,etime,pcpu,comm --sort=-pcpu | head -8"
R "mkdir -p $C/tools $C/fzn $C/bin"
if [ "$NODE" = local ]; then rsync -aL "$SRC/fzn/" $C/fzn/; else rsync -aL "$SRC/fzn/" $NODE:$C/fzn/; fi
CP "$SRC/fzn.md5" $C/fzn.md5
CP "$T/job.sh" $C/tools/; CP "$T/stamp.py" $C/tools/
CP "$T/../pb/dflt2_sched.sh" $C/tools/sched.sh
CP "$B" $C/bin/
CP "$J" $C/
R "cd $C/fzn && md5sum -c --quiet ../fzn.md5 && echo fzn md5 ok; md5sum $C/bin/$(basename $B)"
R "cd $C && uptime > launch.uptime && md5sum bin/$(basename $B) > launch.md5 && \
  C=$C BIN=$C/bin/$(basename $B) TOOLS=$C/tools TL=${TL:-300} MAXP=${MAXP:-40} NODECAP=${NODECAP:-84} \
  OTHERCPU=${OTHERCPU:-0} MINFREE=${MINFREE:-2000} PROOFCAP=${PROOFCAP:-300} \
  setsid nohup taskset -c 0-95 bash $C/tools/sched.sh $C/$(basename $J) > $C/sched.log 2>&1 < /dev/null & \
  echo \$! > $C/sched.pid; cat $C/sched.pid"
