#!/bin/bash
# D-0385 (agent-amorows): one node's part of the seeded campaign `amorows` (D-0381's minimise_launch.sh), after
# pbcost4_launch.sh (D-0348), whose machinery it keeps: D-0323's scheduler (bench/tuning/pb/dflt2_sched.sh, cores 0-95,
# started detached by seed_start.sh, which writes its PID to $C/sched.pid), each job amorows_job.sh (its PID to
# $C/out/NAME.pid). The job is amorows_job.sh (minimise_job.sh unchanged), copied as tools/job.sh.
#   amorows_launch.sh NODE C SRC JOBS BIN        (NODE: a node name, or "local" for this node)
# SRC holds fzn/ and fzn.md5 (the instances, links resolved by rsync -L); JOBS names $C/fzn. Copies the instances, the
# binary and the tools to the node's /scratch, checks the md5s, prints uptime, ps -u arthur and the free space first
# (CLAUDE.md), and starts the scheduler there detached. At most MAXP (default 80) jobs of this campaign at once on the
# node, NODECAP (default 92) caps arthur's main + veripb processes on the node (every session's), OTHERCPU (default 400)
# makes the scheduler wait while another experiment uses 4 cores or more (0 turns that check off). Name the binary
# `main` so that NODECAP counts it. Stopping: touch $C/STOP on that node (running jobs end by their limit); cleaning up
# is by the PID files, never by a name.
set -euo pipefail
NODE=$1; C=$2; SRC=$3; J=$4; B=$5
case "$C" in /scratch/arthur/cdcl/?*) ;; *) echo "C=$C is not under /scratch/arthur/cdcl" >&2; exit 2 ;; esac
[ "$(basename $B)" = main ] || { echo "the binary must be named main (NODECAP counts it by name)" >&2; exit 2; }
T=$(cd "$(dirname "$0")" && pwd)
if [ "$NODE" = local ]; then R() { bash -c "$1"; }; CP() { cp "$1" "$2"; }; RS() { rsync -aL "$1" "$2"; }
else R() { ssh "$NODE" "$1"; }; CP() { scp -q "$1" "$NODE:$2"; }; RS() { rsync -aL "$1" "$NODE:$2"; }; fi
R "uptime; ps -u arthur -o pid,etime,pcpu,comm --sort=-pcpu | head -10; df -h /scratch | tail -1"
R "mkdir -p $C/tools $C/fzn $C/bin"
RS "$SRC/fzn/" $C/fzn/
CP "$SRC/fzn.md5" $C/fzn.md5
CP "$T/amorows_job.sh" $C/tools/job.sh
CP "$T/../cdcl/seed_start.sh" $C/tools/seed_start.sh
CP "$T/../cdcl/stamp.py" $C/tools/stamp.py
CP "$T/../pb/dflt2_sched.sh" $C/tools/sched.sh
CP "$B" $C/bin/
CP "$J" $C/
R "cd $C/fzn && md5sum -c --quiet ../fzn.md5 && echo fzn md5 ok; md5sum $C/bin/main"
R "cd $C && uptime > launch.uptime && ps -u arthur -o pid,etime,comm,args | cut -c1-160 > launch.ps && \
  md5sum bin/main > launch.md5; cd $C || exit 1; \
  C=$C BIN=$C/bin/main TOOLS=$C/tools TL=${TL:-300} MAXP=${MAXP:-80} NODECAP=${NODECAP:-92} \
  OTHERCPU=${OTHERCPU:-400} MINFREE=${MINFREE:-2000} PROOFCAP=${PROOFCAP:-300} \
  setsid nohup bash $C/tools/seed_start.sh $C/$(basename $J) > $C/sched.log 2>&1 < /dev/null & \
  sleep 2; cat $C/sched.pid"
