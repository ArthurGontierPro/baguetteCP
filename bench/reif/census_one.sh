#!/bin/bash
# D-0314 (agent-reif): does BAGUETTE_REIF_ROWS change anything on this instance? The model compiled and
# the search run for 300 nodes under bigm and under clauses (Linear's reasons), with proof; one line in
# /scratch/arthur/reif/census/NAME.tsv:
#   NAME  rc_bigm rc_cl  opb_bytes_bigm opb_bytes_cl  rows_bigm rows_cl  terms_bigm terms_cl
#         same_opb same_pbp same_stdout same_counters  wall_bigm wall_cl
# same_counters compares the stats: lines of stderr without their clocks. 600 s at most a run, MemoryMax=32G,
# pinned to $CPU. The proofs are deleted.
#   census_one.sh NAME FZN
W=/scratch/arthur/reif/census
T=/cluster/arthur/baguette-results/reif/tools
BIN=/scratch/arthur/reif/bin/main.exe
mkdir -p $W
n="$1"; fzn="$2"
[ -f "$W/$n.tsv" ] && exit 0
for a in bigm clauses; do
  p="$W/$n.$a"
  s=$(date +%s.%N)
  ( export BAGUETTE_REIF_ROWS=$a BAGUETTE_REIF_REASON=bound BAGUETTE_NODE_LIMIT=300
    ulimit -v 16777216
    exec systemd-run --user --scope -q -p MemoryMax=32G taskset -c "${CPU:-100}" \
      "$T/ho_pidexec.sh" "$p.pid" timeout -k 10 600 "$BIN" --stats --max-heap-mb 8192 --proof "$p" "$fzn" ) > "$p.out" 2> "$p.err"
  echo $? > "$p.rc"
  e=$(date +%s.%N)
  echo "$e - $s" | bc > "$p.wall"
  if [ -f "$p.opb" ]; then
    stat -c%s "$p.opb" > "$p.opbsize"
    grep -c '^@c' "$p.opb" > "$p.rows"
    LC_ALL=C mawk '/^@c/ { t += (NF - 4) / 2 } END { print t + 0 }' "$p.opb" > "$p.terms"
    md5sum < "$p.opb" | cut -c1-32 > "$p.opbmd5"
  else
    echo 0 > "$p.opbsize"; echo 0 > "$p.rows"; echo 0 > "$p.terms"; echo none > "$p.opbmd5"
  fi
  if [ -f "$p.pbp" ]; then md5sum < "$p.pbp" | cut -c1-32 > "$p.pbpmd5"; else echo none > "$p.pbpmd5"; fi
  grep -a '^stats:' "$p.err" | grep -a -v -E 'time|wall|cpu|seconds| s  |rss|heap|bytes|MB|alloc' | md5sum | cut -c1-32 > "$p.cnt"
  rm -f "$p.opb" "$p.pbp" "$p.pid"
done
b="$W/$n.bigm"; c="$W/$n.clauses"
eq() { if [ "$(cat "$1")" = "$(cat "$2")" ]; then echo same; else echo DIFF; fi; }
so=$(if cmp -s "$b.out" "$c.out"; then echo same; else echo DIFF; fi)
printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$n" "$(cat $b.rc)" "$(cat $c.rc)" \
  "$(cat $b.opbsize)" "$(cat $c.opbsize)" "$(cat $b.rows)" "$(cat $c.rows)" "$(cat $b.terms)" "$(cat $c.terms)" \
  "$(eq $b.opbmd5 $c.opbmd5)" "$(eq $b.pbpmd5 $c.pbpmd5)" "$so" "$(eq $b.cnt $c.cnt)" "$(cat $b.wall)" "$(cat $c.wall)" > "$W/$n.tsv"
