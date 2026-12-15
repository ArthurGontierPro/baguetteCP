#!/bin/bash
# agent-hints (D-0397): stop the pairs of pair.sh's DIR named in LIST that are still solving (either arm), by the
# PIDs pair.sh wrote (the solves' timeouts, then the checks the instance's subshell starts on the cut proofs), and
# move their files to DIR/stopped/ so that they can be run again. Nothing but PIDs from DIR's pidfiles is signalled.
#   stopset.sh DIR LIST
D="$1"; L="$2"; mkdir -p "$D/stopped"
for i in $(cat "$L"); do
  [ -e "$D/$i.old.pid" ] || continue
  if [ -e "$D/$i.old.solved" ] && [ -e "$D/$i.new.solved" ]; then continue; fi
  for a in old new; do [ -e "$D/$i.$a.solved" ] || kill "$(cat "$D/$i.$a.pid")" 2>/dev/null; done
  for k in 1 2 3 4 5 6 7 8 9 10; do
    sleep 2
    for a in old new; do [ -e "$D/$i.$a.cpid" ] && kill "$(cat "$D/$i.$a.cpid")" 2>/dev/null; done
    [ -e "$D/$i.end" ] && break
  done
  find "$D" -maxdepth 1 -name "$i.*" -exec mv {} "$D/stopped/" \;
  echo "stopped $i"
done
