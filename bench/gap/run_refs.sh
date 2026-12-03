#!/bin/bash
# bench/gap/run_refs.sh -- run the REFERENCE solvers once on core.lst and cache their numbers
# (M25-gap-T1, D-0316).
#
#   (nohup setsid bench/gap/run_refs.sh > refs.log 2>&1 < /dev/null &)
#
# Four arms, Chuffed and Gecode under the free search (`-f`) and under the fixed search (the
# model's annotation), GAP_LIMIT seconds each (300), one pinned core per run, GAP_REF_PAR runs at
# a time (16). Outputs in GAP_OUT/refs/<solver>-<arm>/, the pidfile is GAP_OUT/refs/pool.pid.
# At the end read_gap.py writes bench/gap/refs.tsv, which is committed: a diagnosis reads it and
# nobody runs the references again until the workload is refreshed (README.md). Resumable: a job
# whose .meta exists is skipped. Needs flatten.sh first.
set -u
. "$(dirname "$0")/common.sh"
dir="$GAP_OUT/refs"
mkdir -p "$dir"
: > "$dir/jobs.tsv"
for arm in free fixed; do
  for pair in chuffed:chu gecode:gec; do
    s="${pair%%:*}" lib="${pair##*:}"
    gap_ids "$GAP_HERE/core.lst" | while read -r id; do
      [ -s "$GAP_FZN/$lib/$id.fzn" ] && printf '%s\t%s\t%s\t%s\t%s\n' "$s" "$arm" "$id" "$GAP_FZN/$lib/$id.fzn" "$dir/$s-$arm"
    done
  done
done >> "$dir/jobs.tsv"
# Interleave the arms so that a loaded hour does not fall on one of them.
sort -t$'\t' -k3,3 -k1,2 "$dir/jobs.tsv" -o "$dir/jobs.tsv"
"$GAP_HERE/pool.sh" "$dir/jobs.tsv" "${GAP_REF_PAR:-16}" "$dir" || exit $?
for a in chuffed-free chuffed-fixed gecode-free gecode-fixed; do
  awk -F'\t' -v a="$a" '$1 "-" $2 == a' "$dir/jobs.tsv" > "$dir/jobs-$a.tsv"
  python3 -I "$GAP_HERE/read_gap.py" collect "$dir/jobs-$a.tsv" "$dir/$a/results.tsv" --limit "$GAP_LIMIT"
done
python3 -I "$GAP_HERE/read_gap.py" refs "$dir" "$GAP_HERE/refs.tsv"
mkdir -p "$GAP_KEEP/refs"
cp "$GAP_HERE/refs.tsv" "$dir/pool.log" "$dir/cores.txt" "$GAP_KEEP/refs/"
{
  echo "date=$(date -Is)"
  echo "limit=$GAP_LIMIT"
  echo "chuffed_md5=$(md5sum "$MZNBIN/fzn-chuffed" | cut -d' ' -f1)"
  echo "gecode_md5=$(md5sum "$MZNBIN/fzn-gecode" | cut -d' ' -f1)"
  echo "host=$(hostname)"
} > "$GAP_KEEP/refs/refs.conf"
