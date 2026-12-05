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
#     name than main or veripb: with OTHERCPU > 0, the processes of anyone whose command line does not hold this
#     campaign's directory, alive for 30 s or more, use less than OTHERCPU % of a core in all (ps's pcpu, summed), so an experiment that
#     starts there makes this campaign wait (CLAUDE.md: stop launching on 07 if another experiment starts). The
#     command line is read to COUNT, never to signal anything. OTHERCPU=0, the default, turns the check off.
#     (A first version compared the 1-minute load with this campaign's running jobs plus a slack; the load lags a
#     minute behind the jobs that end, so it held this campaign back on its own jobs.)
#   - "mine" counts the live PIDs of EVERY job list of this campaign ($C/*.jobs.pids), so two schedulers of one
#     campaign, or a new one started while an old one's jobs finish, stay under MAXP together.
JOBS=$1; OTHERCPU=${OTHERCPU:-0}; MAXP=${MAXP:-28}; NODECAP=${NODECAP:-88}; MINFREE=${MINFREE:-2000}; PROOFCAP=${PROOFCAP:-250}
proofs() { if [ -d $C/proofs ]; then du -s -BG $C/proofs 2>/dev/null | cut -f1 | tr -dc 0-9; else echo 0; fi; }
: > $JOBS.pids
running() { local n=0; for p in $(cat $C/*.jobs.pids 2>/dev/null); do kill -0 $p 2>/dev/null && n=$((n+1)); done; echo $n; }
others() { ps -eo pcpu=,etimes=,args= | grep -vF "$C/" | awk '$2 >= 30 {s += $1} END {printf "%d", s}'; }
node() { ps -u arthur -o comm= | grep -cE '^(main|veripb)'; }
echo "first launch $(date -Is) node=$(node)" > $JOBS.started
while read -r line; do
  [ -z "$line" ] && continue
  while :; do
    if [ -f $C/STOP ] || [ -f $C/ALARM ]; then echo "stopped $(date -Is)" > $JOBS.stopped; wait; exit 0; fi
    mine=$(running)
    n=$(node)
    free=$(df -BG --output=avail /scratch | tail -1 | tr -dc 0-9)
    oc=0; [ "$OTHERCPU" -gt 0 ] && oc=$(others)
    if [ "$OTHERCPU" -gt 0 ] && [ "$oc" -ge "$OTHERCPU" ]; then sleep 10; continue; fi
    if [ "$mine" -lt "$MAXP" ] && [ "$n" -lt "$NODECAP" ] && [ "$free" -gt "$MINFREE" ] && [ "$(proofs)" -lt "$PROOFCAP" ]; then break; fi
    sleep 10
  done
  echo "$(date -Is) node=$n mine=$mine others=$oc $line" | cut -d" " -f1-5 >> $JOBS.launchlog
  $TOOLS/job.sh $line &
  echo $! >> $JOBS.pids
  sleep 0.3
done < $JOBS
wait
echo ALLDONE > $JOBS.done
