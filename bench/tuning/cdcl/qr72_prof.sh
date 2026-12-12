#!/bin/bash
# D-0363 (agent-qr72): dwarf call-graph profiles on cycles, ONE AT A TIME, of a list "NAME ENV MODE NODES FZN" (ENV
# comma-separated or "-", MODE N or P). Each: its own scope (MemoryMax=32G), BAGUETTE_NODE_LIMIT=NODES, perf record -e
# cycles:u -F $F (299 by default) --call-graph dwarf; then qr72_split.py (NAME.split) and D-0355's fold.py (NAME.fold),
# and the data and the proof deleted. Writes its own PID to OUT/seq.pid and each run's to OUT/NAME.pid.
#   setsid nohup qr72_prof.sh OUT BIN LIST > OUT/seq.log 2>&1 < /dev/null &
OUT=$1; BIN=$2; LIST=$3; F=${F:-299}; HERE=$(cd "$(dirname "$0")" && pwd)
echo $$ > $OUT/seq.pid
while read -r N E MODE NODES Z; do
  [ -z "$N" ] && continue
  o=$OUT/$N; [ "$E" = "-" ] && E=""
  if [ "$MODE" = P ]; then PF="--proof $o"; else PF="--no-proof"; fi
  env ${E//,/ } BAGUETTE_NODE_LIMIT=$NODES systemd-run --user --scope -q -p MemoryMax=32G \
    perf record -e cycles:u -F $F --call-graph dwarf -o $o.data -- $BIN $PF --stats --max-heap-mb 8192 \
    --time-limit 3000 $Z > $o.out 2> $o.err &
  echo $! > $o.pid; wait $!; echo $? > $o.exit
  perf script -i $o.data -F period,ip,sym 2>/dev/null > $o.script
  python3 $HERE/qr72_split.py < $o.script > $o.split 2>&1
  python3 /scratch/arthur/pbbits/tools/fold.py 'Engine.propagate_inner' 'Search.cdcl' < $o.script > $o.fold 2>&1
  rm -f $o.data $o.script $o.pbp $o.opb
  touch $o.done
done < $LIST
touch $OUT/seq.done
