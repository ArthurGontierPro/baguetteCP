#!/bin/bash
# M19-config-T18 (D-0315), after D-0309's sched.sh. sched.sh JOBS: each line "NAME ENV FLAGS FZN" through
# job.sh, in file order, pinned by the launcher. Re-checked every 10 s before each launch:
#   - at most MAXP of mine running (the PIDs of my job.sh in JOBS.pids, checked by kill -0);
#   - arthur's main* + veripb processes on the node under NODECAP, mine included (fataepyc-06: other agents'
#     campaigns and the gates; fataepyc-07: another experiment that starts makes this one wait);
#   - /scratch has at least MINFREE GB free (default 2000);
#   - the campaign's proofs on disk are under PROOFCAP GB (default 250: a proof is deleted after its check);
#   - no $C/STOP and no $C/ALARM file (a REJECTED proof stops new launches, running jobs finish);
#   - D-0323 section 4 (agent-defaults2), for fataepyc-07, where another experiment may start under another
#     name than main or veripb: with LOADSLACK > 0, the 1-minute load average is under mine + LOADSLACK, so a
#     process of anyone's that takes cores makes this campaign wait (CLAUDE.md: stop launching on 07 if another
#     experiment starts). LOADSLACK=0, the default, is bench/tuning/cdcl/sched.sh unchanged.
JOBS=$1; LOADSLACK=${LOADSLACK:-0}; MAXP=${MAXP:-28}; NODECAP=${NODECAP:-88}; MINFREE=${MINFREE:-2000}; PROOFCAP=${PROOFCAP:-250}
proofs() { if [ -d $C/proofs ]; then du -s -BG $C/proofs 2>/dev/null | cut -f1 | tr -dc 0-9; else echo 0; fi; }
: > $JOBS.pids
running() { local n=0; for p in $(cat $JOBS.pids); do kill -0 $p 2>/dev/null && n=$((n+1)); done; echo $n; }
node() { ps -u arthur -o comm= | grep -cE '^(main|veripb)'; }
echo "first launch $(date -Is) node=$(node)" > $JOBS.started
while read -r line; do
  [ -z "$line" ] && continue
  while :; do
    if [ -f $C/STOP ] || [ -f $C/ALARM ]; then echo "stopped $(date -Is)" > $JOBS.stopped; wait; exit 0; fi
    mine=$(running)
    n=$(node)
    free=$(df -BG --output=avail /scratch | tail -1 | tr -dc 0-9)
    load=$(cut -d' ' -f1 /proc/loadavg | cut -d. -f1)
    if [ "$LOADSLACK" -gt 0 ] && [ "$load" -ge $((mine + LOADSLACK)) ]; then sleep 10; continue; fi
    if [ "$mine" -lt "$MAXP" ] && [ "$n" -lt "$NODECAP" ] && [ "$free" -gt "$MINFREE" ] && [ "$(proofs)" -lt "$PROOFCAP" ]; then break; fi
    sleep 10
  done
  echo "$(date -Is) node=$n mine=$mine load=$load $line" | cut -d" " -f1-5 >> $JOBS.launchlog
  $TOOLS/job.sh $line &
  echo $! >> $JOBS.pids
  sleep 0.3
done < $JOBS
wait
echo ALLDONE > $JOBS.done
