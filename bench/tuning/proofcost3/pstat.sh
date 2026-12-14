#!/bin/bash
# agent-proofcost3 (D-0393), after D-0391's paired rounds. pstat.sh OLD NEW LIST OUT ROUNDS MODE [VAR=VALUE ...]:
# ROUNDS rounds; in each, every instance of LIST ("id<TAB>kind<TAB>family<TAB>N", budget.tsv's layout) solved by
# OLD and NEW at the same time at BAGUETTE_NODE_LIMIT=N (none when N is 0) under perf stat (run1.sh PERFSTAT=1, the series' flags),
# MODE proof or noproof, KEEP=0 (the .opb and .pbp hashed then deleted). PAR instances at a time (default 22).
# OUT/r<k>/<id>.<old|new>.{sum,pstat}. Pidfile OUT/pid. NEWENV (VAR=VALUE) is given to NEW alone.
set -u
S=/cluster/arthur/baguette-results/proofcost3/scripts
OLD=$1; NEW=$2; LIST=$3; OUT=$4; R=$5; MODE=$6; shift 6
mkdir -p "$OUT"; echo $$ > "$OUT/pid"
export OLD NEW S MODE EXTRA="$*" INST=${INST:-/scratch/arthur/proofcost3/inst}
for k in $(seq 1 "$R"); do
  mkdir -p "$OUT/r$k"; export D="$OUT/r$k"
  cut -f1,4 "$LIST" | xargs -P "${PAR:-22}" -L 1 bash -c 'id=$0; n=$1
    lim=; [ "$n" != 0 ] && lim=BAGUETTE_NODE_LIMIT=$n
    PERFSTAT=1 KEEP=0 $S/run1.sh $OLD $INST/$id.fzn $D/$id.old $MODE ${TO:-1200} $lim $EXTRA > /dev/null &
    PERFSTAT=1 KEEP=0 $S/run1.sh $NEW $INST/$id.fzn $D/$id.new $MODE ${TO:-1200} $lim ${NEWENV:-} $EXTRA > /dev/null &
    wait'
done
touch "$OUT/DONE"
