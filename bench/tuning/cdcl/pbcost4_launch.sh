#!/bin/bash
# D-0348 (agent-pbcost4): one third of the campaign `pbcost4` on one node, after D-0347's recseed_launch04.sh.
#   pbcost4_launch.sh NODE C SRC JOBS BIN        (NODE: fataepyc-07, fataepyc-04, or "local" for this node)
# SRC holds fzn/ and fzn.md5; JOBS was made by pbcost4_jobs.sh with FZN_DIR $C/fzn. Copies the instances, the binary
# and the tools to the node's /scratch, checks the md5s, and starts the scheduler there detached: seed_start.sh writes
# its own PID to $C/sched.pid and execs D-0323's scheduler (bench/tuning/pb/dflt2_sched.sh, cores 0-95), each job is
# seed_job.sh (its PID to $C/out/NAME.pid, then D-0343's nogoods_job.sh). CLAUDE.md: uptime, ps -u arthur and the free
# space on /scratch are printed first; at most MAXP (default 30) jobs of this campaign at once on the node, so that the
# three nodes hold at most 90; NODECAP caps arthur's main + veripb processes on the node; OTHERCPU makes the scheduler
# wait while another experiment uses the node. Stopping: touch $C/STOP on that node (running jobs end by their limit).
set -euo pipefail
NODE=$1; C=$2; SRC=$3; J=$4; B=$5
case "$C" in /scratch/arthur/cdcl/?*) ;; *) echo "C=$C is not under /scratch/arthur/cdcl" >&2; exit 2 ;; esac
T=$(cd "$(dirname "$0")" && pwd)
if [ "$NODE" = local ]; then R() { bash -c "$1"; }; CP() { cp "$1" "$2"; }; RS() { rsync -aL "$1" "$2"; }
else R() { ssh "$NODE" "$1"; }; CP() { scp -q "$1" "$NODE:$2"; }; RS() { rsync -aL "$1" "$NODE:$2"; }; fi
R "uptime; ps -u arthur -o pid,etime,pcpu,comm --sort=-pcpu | head -10; df -h /scratch | tail -1"
R "mkdir -p $C/tools $C/fzn $C/bin"
RS "$SRC/fzn/" $C/fzn/
CP "$SRC/fzn.md5" $C/fzn.md5
CP "$T/seed_job.sh" $C/tools/job.sh
CP "$T/nogoods_job.sh" $C/tools/nogoods_job.sh
CP "$T/seed_start.sh" $C/tools/seed_start.sh
CP "$T/stamp.py" $C/tools/stamp.py
CP "$T/../pb/dflt2_sched.sh" $C/tools/sched.sh
CP "$B" $C/bin/
CP "$J" $C/
R "cd $C/fzn && md5sum -c --quiet ../fzn.md5 && echo fzn md5 ok; md5sum $C/bin/$(basename $B)"
# the background job is the scheduler alone, its fds redirected, so that the call returns
R "cd $C && uptime > launch.uptime && ps -u arthur -o pid,etime,comm,args | cut -c1-160 > launch.ps && \
  md5sum bin/$(basename $B) > launch.md5; cd $C || exit 1; \
  C=$C BIN=$C/bin/$(basename $B) TOOLS=$C/tools TL=${TL:-300} MAXP=${MAXP:-30} NODECAP=${NODECAP:-88} \
  OTHERCPU=${OTHERCPU:-400} MINFREE=${MINFREE:-2000} PROOFCAP=${PROOFCAP:-300} \
  setsid nohup bash $C/tools/seed_start.sh $C/$(basename $J) > $C/sched.log 2>&1 < /dev/null & \
  sleep 2; cat $C/sched.pid"
