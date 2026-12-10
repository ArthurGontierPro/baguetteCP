#!/bin/bash
# D-0341 (agent-pbclause): the campaign `pbclause` on fataepyc-07, launched from fataepyc-06; pbcost_launch07.sh
# with its own directory.
#   [C07=dir-on-07] pbclause_launch07.sh SRC JOBS BIN   (C07 default /scratch/arthur/cdcl/pbclause07/camp)
# SRC holds fzn/ (the instances, symlinks are followed) and fzn.md5; JOBS was made by mkjobs.py with FZN_DIR
# /scratch/arthur/cdcl/pbclause07/camp/fzn. Copies the instances, the binary and the tools (job.sh, stamp.py, and
# bench/tuning/pb/dflt2_sched.sh as sched.sh: D-0323's scheduler, whose OTHERCPU check makes the campaign wait while
# another experiment uses the node) to 07's local /scratch, checks the md5s, and starts the scheduler there, detached
# and pinned; its PID goes to $C/sched.pid on 07, its jobs' PIDs to $C/<jobs>.pids. Stopping: touch $C/STOP on 07.
# CLAUDE.md: fataepyc-07 is for baguette while idle; uptime and ps -u arthur are read before, and printed.
set -euo pipefail
SRC=$1; J=$2; B=$3
C=${C07:-/scratch/arthur/cdcl/pbclause07/camp}
T=$(cd "$(dirname "$0")" && pwd)
ssh fataepyc-07 "uptime; ps -u arthur -o pid,etime,pcpu,comm --sort=-pcpu | head -12"
ssh fataepyc-07 "mkdir -p $C/tools $C/fzn $C/bin"
rsync -aL "$SRC/fzn/" fataepyc-07:$C/fzn/
scp -q "$SRC/fzn.md5" fataepyc-07:$C/fzn.md5
scp -q "$T/job.sh" "$T/stamp.py" fataepyc-07:$C/tools/
scp -q "$T/../pb/dflt2_sched.sh" fataepyc-07:$C/tools/sched.sh
scp -q "$B" fataepyc-07:$C/bin/
scp -q "$J" fataepyc-07:$C/
ssh fataepyc-07 "cd $C/fzn && md5sum -c --quiet ../fzn.md5 && echo fzn md5 ok; md5sum $C/bin/$(basename $B)"
ssh fataepyc-07 "cd $C && uptime > launch.uptime && md5sum bin/$(basename $B) > launch.md5 && \
  C=$C BIN=$C/bin/$(basename $B) TOOLS=$C/tools TL=${TL:-300} MAXP=${MAXP:-40} NODECAP=${NODECAP:-84} \
  OTHERCPU=${OTHERCPU:-400} MINFREE=${MINFREE:-2000} PROOFCAP=${PROOFCAP:-300} \
  setsid nohup taskset -c 0-95 bash $C/tools/sched.sh $C/$(basename $J) > $C/sched.log 2>&1 < /dev/null & \
  echo \$! > $C/sched.pid; cat $C/sched.pid"
