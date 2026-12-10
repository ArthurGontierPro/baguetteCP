#!/bin/bash
# D-0347 (agent-recseed): seed_sync.sh for the campaign `recseed`. D-0345: copy the campaign's run files (no proofs) from fataepyc-04 to the results directory, with the
# scheduler's logs; prints the number of runs done.
C=/scratch/arthur/cdcl/recseed04/camp
D=/cluster/arthur/baguette-results/recseed
mkdir -p $D/out $D/camp
rsync -a --exclude '*.lock' fataepyc-04:$C/out/ $D/out/
rsync -a fataepyc-04:$C/recseed.jobs fataepyc-04:$C/recseed.jobs.launchlog fataepyc-04:$C/launch.uptime \
  fataepyc-04:$C/launch.ps fataepyc-04:$C/launch.md5 fataepyc-04:$C/sched.log fataepyc-04:$C/sched.pid $D/camp/ 2>/dev/null
ssh fataepyc-04 "ls $C/recseed.jobs.done $C/ALARM $C/recseed.jobs.stopped 2>/dev/null" > $D/camp/state.txt
ls $D/out/*.done 2>/dev/null | wc -l
