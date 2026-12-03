#!/bin/bash
# M19-config-T18 (D-0315): the cost of a conflict on the same tree, for several binaries.
#   percall.sh OUT LIST CORE NAME=BIN[,ENV...] ...
# LIST holds "FZN NODES" lines. Each instance is run --no-proof under BAGUETTE_NODE_LIMIT=NODES and
# BAGUETTE_DIAG=1 by each arm, pinned to CORE, with perf stat counting user instructions. An arm is a name, a
# binary and optional environment settings (BAGUETTE_PB_ANALYSIS=off for the clause path alone). One line per
# run in OUT/table.tsv: instance, arm, nodes, conflicts, instructions, instructions per conflict, the CPU the
# analysis reports (learned + fallback), its calls, and the md5 of stdout (the trees are the same when the
# nodes and that hash agree between the arms).
OUT=$1; LIST=$2; CORE=$3; shift 3
mkdir -p "$OUT"
printf 'instance\tarm\tnodes\tconflicts\tinstructions\tkI_per_conflict\tpb_cpu\tpb_calls\tstdout_md5\n' > "$OUT/table.tsv"
while read -r Z N; do
  [ -z "$Z" ] && continue
  I=$(basename "$Z" .fzn); I=${I%.baguette}
  for ARM in "$@"; do
    A=${ARM%%=*}; R=${ARM#*=}; B=${R%%,*}; E=""
    [ "$R" != "$B" ] && E=${R#*,}
    E=${E//,/ }
    o="$OUT/$I.$A"
    env BAGUETTE_DIAG=1 BAGUETTE_NODE_LIMIT=$N $E taskset -c $CORE perf stat -e instructions:u -x, -o "$o.perf" \
      "$B" --no-proof --stats "$Z" > "$o.stdout" 2> "$o.stderr"
    ins=$(grep -m1 instructions "$o.perf" | cut -d, -f1)
    nodes=$(sed -n 's/^stats: nodes *\([0-9]*\).*/\1/p' "$o.stderr")
    confl=$(sed -n 's/^stats: conflicts *\([0-9]*\).*/\1/p' "$o.stderr")
    cpu=$(sed -n 's/^diag: pb .*cpu_learned=\([0-9.]*\) cpu_fallback=\([0-9.]*\).*/\1+\2/p' "$o.stderr")
    calls=$(sed -n 's/^diag: pb calls=\([0-9]*\).*/\1/p' "$o.stderr")
    per=$(python3 -c "print(round($ins/1000/max(1,${confl:-0})))")
    printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$I" "$A" "$nodes" "$confl" "$ins" "$per" "${cpu:--}" "${calls:--}" \
      "$(md5sum < "$o.stdout" | cut -c1-8)" >> "$OUT/table.tsv"
  done
done < "$LIST"
