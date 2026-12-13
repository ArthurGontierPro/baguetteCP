#!/bin/bash
# D-0379 (agent-shortrow): run a unit list on fataepyc-06 and fataepyc-07, caprows_dispatch.sh's (D-0377) with 07 in
# place of 04.
#   setsid nohup shortrow_dispatch.sh LIST CTL > CTL/dispatch.log 2>&1 < /dev/null &
# One process hands out the units. CTL/cap06 and CTL/cap07 hold how many units may run at once on each node (re-read
# before every launch; a unit is one line of the list, which may start several runs). A unit on 07 runs through ssh.
# CTL/STOP stops the launching. The dispatcher's PID in CTL/dispatch.pid; unit i's start in CTL/u.i, its end in
# CTL/u.i.done.
L=$1; C=$2
mkdir -p "$C"
echo $$ > "$C/dispatch.pid"
[ -e "$C/cap06" ] || echo 2 > "$C/cap06"
[ -e "$C/cap07" ] || echo 0 > "$C/cap07"
declare -a P06=() P07=()
alive() { local out=() p; for p in "$@"; do kill -0 "$p" 2> /dev/null && out+=("$p"); done; echo "${out[@]}"; }
mapfile -t LINES < "$L"
i=0
n=${#LINES[@]}
while [ $i -lt $n ]; do
  [ -e "$C/STOP" ] && break
  read -r -a P06 <<< "$(alive "${P06[@]}")"
  read -r -a P07 <<< "$(alive "${P07[@]}")"
  c06=$(cat "$C/cap06"); c07=$(cat "$C/cap07")
  line=${LINES[$i]}
  k=$((i + 1))
  if [ ${#P07[@]} -lt "$c07" ]; then
    echo "07 $(date -u +%H:%M:%S)" > "$C/u.$k"
    (ssh -o BatchMode=yes fataepyc-07 "$line" < /dev/null; touch "$C/u.$k.done") &
    P07+=($!)
    i=$k
  elif [ ${#P06[@]} -lt "$c06" ]; then
    echo "06 $(date -u +%H:%M:%S)" > "$C/u.$k"
    (bash -c "$line" < /dev/null; touch "$C/u.$k.done") &
    P06+=($!)
    i=$k
  else
    sleep 2
  fi
done
wait
touch "$C/dispatch.done"
