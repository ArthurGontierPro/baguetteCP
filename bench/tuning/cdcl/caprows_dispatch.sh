#!/bin/bash
# D-0377 (agent-caprows): run a unit list (caprows_jobs.py) on fataepyc-06 and, once enabled, on fataepyc-04.
#   setsid nohup caprows_dispatch.sh LIST CTL > CTL/dispatch.log 2>&1 < /dev/null &
# One process hands out the units, so no claim can race (mkdir on /cluster is not atomic between two clients: two
# workers once both ran unit 1). CTL/cap06 and CTL/cap04 hold how many units may run at once on each node (re-read
# before every launch; cap04 starts at 0, so nothing goes to 04 until it is written). A unit on 04 runs through ssh.
# CTL/STOP stops the launching. The dispatcher's PID in CTL/dispatch.pid; unit i's start in CTL/u.i (node and time),
# its end in CTL/u.i.done.
L=$1; C=$2
mkdir -p "$C"
echo $$ > "$C/dispatch.pid"
[ -e "$C/cap06" ] || echo 2 > "$C/cap06"
[ -e "$C/cap04" ] || echo 0 > "$C/cap04"
declare -a P06=() P04=()
alive() { local out=() p; for p in "$@"; do kill -0 "$p" 2> /dev/null && out+=("$p"); done; echo "${out[@]}"; }
mapfile -t LINES < "$L"
i=0
n=${#LINES[@]}
while [ $i -lt $n ]; do
  [ -e "$C/STOP" ] && break
  read -r -a P06 <<< "$(alive "${P06[@]}")"
  read -r -a P04 <<< "$(alive "${P04[@]}")"
  c06=$(cat "$C/cap06"); c04=$(cat "$C/cap04")
  line=${LINES[$i]}
  k=$((i + 1))
  if [ ${#P06[@]} -lt "$c06" ]; then
    echo "06 $(date -u +%H:%M:%S)" > "$C/u.$k"
    (bash -c "$line" < /dev/null; touch "$C/u.$k.done") &
    P06+=($!)
    i=$k
  elif [ ${#P04[@]} -lt "$c04" ]; then
    echo "04 $(date -u +%H:%M:%S)" > "$C/u.$k"
    (ssh -o BatchMode=yes fataepyc-04 "$line" < /dev/null; touch "$C/u.$k.done") &
    P04+=($!)
    i=$k
  else
    sleep 2
  fi
done
wait
touch "$C/dispatch.done"
