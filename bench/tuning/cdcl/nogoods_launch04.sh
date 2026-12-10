#!/bin/bash
# D-0343 (agent-nogoods): the campaign `nogoods` on fataepyc-04, launched from fataepyc-06; pbcost_launch07.sh with
# its own node and directory, and nogoods_job.sh as the job.
#   nogoods_launch04.sh SRC JOBS BIN
# SRC holds fzn/ (the instances, symlinks are followed) and fzn.md5; JOBS was made by mkjobs.py with FZN_DIR
# /scratch/arthur/cdcl/nogoods04/camp/fzn. Copies the instances, the binary and the tools (nogoods_job.sh as job.sh,
# stamp.py, and bench/tuning/pb/dflt2_sched.sh as sched.sh: D-0323's scheduler, whose OTHERCPU check makes the
# campaign wait while another experiment uses the node) to 04's local /scratch, checks the md5s, and starts the
# scheduler there, detached and pinned; its PID goes to $C/sched.pid on 04, its jobs' PIDs to $C/<jobs>.pids.
# Stopping: touch $C/STOP on 04 (the running jobs finish by their own --time-limit).
# CLAUDE.md: uptime and ps -u arthur on the node are read before, and printed; at most 92 runs at once (MAXP 80
# jobs of mine, NODECAP 92 main + veripb of arthur's).
set -euo pipefail
SRC=$1; J=$2; B=$3
H=${NODE:-fataepyc-04}
C=/scratch/arthur/cdcl/nogoods04/camp
T=$(cd "$(dirname "$0")" && pwd)
ssh $H "uptime; ps -u arthur -o pid,etime,pcpu,comm --sort=-pcpu | head -12; df -h /scratch | tail -1"
ssh $H "mkdir -p $C/tools $C/fzn $C/bin"
rsync -aL "$SRC/fzn/" $H:$C/fzn/
scp -q "$SRC/fzn.md5" $H:$C/fzn.md5
scp -q "$T/nogoods_job.sh" $H:$C/tools/job.sh
scp -q "$T/stamp.py" $H:$C/tools/
scp -q "$T/../pb/dflt2_sched.sh" $H:$C/tools/sched.sh
# dune leaves the binary read-only, so a copy from an earlier launch is removed first
ssh $H "rm -f $C/bin/$(basename $B)"
scp -q "$B" $H:$C/bin/
scp -q "$J" $H:$C/
ssh $H "cd $C/fzn && md5sum -c --quiet ../fzn.md5 && echo fzn md5 ok; md5sum $C/bin/$(basename $B)"
# the background job is the scheduler alone, its fds redirected, so that ssh returns (a backgrounded && list would
# keep ssh's stdout open in its subshell until the campaign ends)
ssh $H "cd $C && uptime > launch.uptime && ps -u arthur -o pid,etime,comm,args | cut -c1-160 > launch.ps && \
  md5sum bin/$(basename $B) > launch.md5; cd $C || exit 1; \
  C=$C BIN=$C/bin/$(basename $B) TOOLS=$C/tools TL=${TL:-300} MAXP=${MAXP:-80} NODECAP=${NODECAP:-92} \
  OTHERCPU=${OTHERCPU:-400} MINFREE=${MINFREE:-2000} PROOFCAP=${PROOFCAP:-300} \
  setsid nohup taskset -c 0-95 bash $C/tools/sched.sh $C/$(basename $J) > $C/sched.log 2>&1 < /dev/null & \
  echo \$! > $C/sched.pid; cat $C/sched.pid"
