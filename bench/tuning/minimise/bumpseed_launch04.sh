#!/bin/bash
# D-0354 (agent-roadcons): the campaign `bumpseed`, D-0349s recseed2_launch04.sh with its own directory and the tools path. D-0349 (agent-recseed): the campaign `recseed2`, D-0347s recseed_launch04.sh with its own directory. D-0347: the campaign `recseed` on fataepyc-04, D-0345's seed_launch04.sh with its own directory. D-0345: the campaign `seed` on fataepyc-04, launched from fataepyc-06. nogoods_launch04.sh with its own
# directory, seed_job.sh as the job (it writes its PID, then execs nogoods_job.sh) and seed_start.sh as the detached
# scheduler (it writes $C/sched.pid itself, then execs D-0323's scheduler).
#   seed_launch04.sh SRC JOBS BIN
# SRC holds fzn/ (the instances, symlinks followed) and fzn.md5; JOBS was made by mkjobs.py with FZN_DIR
# /scratch/arthur/cdcl/recseed2_04/camp/fzn. Stopping: touch $C/STOP on 04 (the running jobs end by their own time limit).
# CLAUDE.md: uptime and ps -u arthur on the node are read before and printed; at most 92 runs at once (MAXP 80 jobs
# of mine, NODECAP 92 main + veripb of arthur's).
set -euo pipefail
SRC=$1; J=$2; B=$3
H=${NODE:-fataepyc-04}
C=/scratch/arthur/cdcl/bumpseed04/camp
T=$(cd "$(dirname "$0")/../cdcl" && pwd)
ssh $H "uptime; ps -u arthur -o pid,etime,pcpu,comm --sort=-pcpu | head -12; df -h /scratch | tail -1"
ssh $H "mkdir -p $C/tools $C/fzn $C/bin"
rsync -aL "$SRC/fzn/" $H:$C/fzn/
scp -q "$SRC/fzn.md5" $H:$C/fzn.md5
scp -q "$T/seed_job.sh" $H:$C/tools/job.sh
scp -q "$T/nogoods_job.sh" "$T/seed_start.sh" "$T/stamp.py" $H:$C/tools/
scp -q "$T/../pb/dflt2_sched.sh" $H:$C/tools/sched.sh
ssh $H "rm -f $C/bin/$(basename $B)"
scp -q "$B" $H:$C/bin/
scp -q "$J" $H:$C/
ssh $H "cd $C/fzn && md5sum -c --quiet ../fzn.md5 && echo fzn md5 ok; md5sum $C/bin/$(basename $B)"
# the background job is the scheduler alone, its fds redirected, so that ssh returns (a backgrounded && list would keep
# ssh's stdout open in its subshell until the campaign ends: nogoods_launch04.sh's note)
ssh $H "cd $C && uptime > launch.uptime && ps -u arthur -o pid,etime,comm,args | cut -c1-160 > launch.ps && \
  md5sum bin/$(basename $B) > launch.md5; cd $C || exit 1; \
  C=$C BIN=$C/bin/$(basename $B) TOOLS=$C/tools TL=${TL:-300} MAXP=${MAXP:-80} NODECAP=${NODECAP:-92} \
  OTHERCPU=${OTHERCPU:-400} MINFREE=${MINFREE:-2000} PROOFCAP=${PROOFCAP:-300} \
  setsid nohup bash $C/tools/seed_start.sh $C/$(basename $J) > $C/sched.log 2>&1 < /dev/null & \
  sleep 2; cat $C/sched.pid"
