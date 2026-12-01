#!/bin/bash
# D-0304 (compare5's smoke.sh, D-0301): the switch are accepted and act on this binary, and off/off-b are identical. Three instances
# (pillars-and-planks p-d2, rotating-workforce e-100-s-2, bacp-22), 2 000 nodes, three arms --no-proof (counters, an
# unknown setting would exit 2) and with proof (veripb, .opb md5). Output $S/smoke.txt, then $S/smoke.done.
C=/scratch/arthur/slack400
S=$C/smoke; mkdir -p $S
B=$C/bin/main.exe
run() {
  i=$1; n=$2; w=$3; Z=/scratch/arthur/compare2/fzn/$i.baguette.fzn
  env BAGUETTE_NODE_LIMIT=2000 BAGUETTE_PB_WAKE=$w systemd-run --user --scope -q -p MemoryMax=32G \
    timeout 600 $B --no-proof --stats --max-heap-mb 8192 --time-limit 300 $Z > $S/$i.$n.N.out 2> $S/$i.$n.N.err
  echo $? > $S/$i.$n.N.rc
  env BAGUETTE_NODE_LIMIT=2000 BAGUETTE_PB_WAKE=$w systemd-run --user --scope -q -p MemoryMax=32G \
    timeout 600 $B --proof $S/$i.$n.P --stats --max-heap-mb 8192 --time-limit 300 $Z > $S/$i.$n.P.out 2> $S/$i.$n.P.err
  systemd-run --user --scope -q -p MemoryMax=32G timeout 1800 /users/grad/arthur/.cargo/bin/veripb $S/$i.$n.P.opb $S/$i.$n.P.pbp > $S/$i.$n.P.veripb 2>&1
  md5sum < $S/$i.$n.P.opb | cut -c1-8 > $S/$i.$n.P.opbmd5
  rm -f $S/$i.$n.P.opb $S/$i.$n.P.pbp $S/$i.$n.P.*.rows
}
I="2020_pillars-and-planks_p-d2 2022_rotating-workforce-scheduling_rws-instance-e-100-s-2 2011_bacp_bacp-22"
for i in $I; do
  run $i off all & run $i offb all & run $i slack slack &
done
wait
for i in $I; do
  for n in off offb slack; do
    k=$(grep -E '^(stats|limit):' $S/$i.$n.N.err | sed -E 's/(cpu|wall)=[0-9.]+s//g' | grep -v -E 'time|seconds' | md5sum | cut -c1-8)
    echo "$i $n rc=$(cat $S/$i.$n.N.rc) counters=$k nodes=$(grep -E '^stats: nodes' $S/$i.$n.N.err | awk '{print $3}') opb=$(cat $S/$i.$n.P.opbmd5) verified=$(grep -c 's VERIFIED' $S/$i.$n.P.veripb) rejected=$(grep -c -E 'Checking error|Verification error' $S/$i.$n.P.veripb)"
  done
done > $S/smoke.txt
touch $S/smoke.done
