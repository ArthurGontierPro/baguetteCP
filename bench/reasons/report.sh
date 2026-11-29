#!/usr/bin/env bash
# usage: report.sh TAG...   one line per (instance, arm, tag): end, nodes, phase, answer, peak RSS MB
W=/scratch/arthur/reasons-work
for TAG in "$@"; do
  for ARM in B D; do
    for e in $W/runs/$TAG/$ARM/*.err; do
      [ -f "$e" ] || continue
      id=$(basename $e .err)
      lim=$(grep -m1 '^limit:' $e)
      sig=$(echo "$lim" | grep -o 'signal=[a-z-]*' | cut -d= -f2)
      ph=$(echo "$lim" | grep -o 'phase=[a-z]*' | cut -d= -f2)
      nodes=$(echo "$lim" | grep -o ' nodes=[0-9]*' | cut -d= -f2)
      out=$W/runs/$TAG/$ARM/$id.out
      sol=$(grep -c '^----------' $out 2> /dev/null)
      fin=$(grep -c '^==========\|UNSATISFIABLE' $out 2> /dev/null)
      [ -z "$lim" ] && sig=done
      rss=$(awk -F': ' '/Maximum resident/ {printf "%d", $2/1024}' $W/runs/$TAG/$ARM/$id.time 2> /dev/null)
      wall=$(awk -F': ' '/Elapsed/ {print $2}' $W/runs/$TAG/$ARM/$id.time 2> /dev/null)
      ps=$(cat $W/runs/$TAG/$ARM/$id.proofsize 2> /dev/null)
      printf "%s\t%s\t%s\t%s\t%s\tnodes=%s\tsol=%s\tfinal=%s\trss=%s\twall=%s\tproof=%s\t%s\n" \
        "$id" "$ARM" "$TAG" "${sig:-?}" "${ph:-?}" "${nodes:--}" "$sol" "$fin" "$rss" "$wall" "${ps:--}" \
        "$(cat $W/runs/$TAG/$ARM/$id.rc 2> /dev/null)"
    done
  done
done
