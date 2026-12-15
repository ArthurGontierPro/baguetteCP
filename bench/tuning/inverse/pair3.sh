#!/bin/bash
# agent-inverse (D-0396). pair3.sh ID SENSE N OUT BIN_OFF BIN_ON [GB]: pair.sh with a disk gate by RESERVATION: one instance at an EQUAL node budget N
# (BAGUETTE_NODE_LIMIT; 0 = no budget, the run ends where the search ends), both arms at the same time:
# OFF is BIN_OFF with BAGUETTE_INVERSE_AMO=off, ON is BIN_ON with BAGUETTE_INVERSE_AMO=on. Flags are the
# series' (D-0378): --stats --max-heap-mb 8192 --proof, 16 GiB address space, MemoryMax=32G (run1.sh),
# killed at $TO s (default 3600). Then both proofs checked at the same time by VeriPB 3.0.2
# (scripts/checker.sh's resolution) under MemoryMax=64G, killed at 3 660 s; verdict by compare.py.
# NOPROOF=1 also runs both arms with --no-proof (the search compared without proof). Every proof is
# deleted once judged. One row per arm: OUT/ID.{off,on}.row. INST is the instance directory.
set -u
id=$1; sense=$2; N=$3; OUT=$4; BOFF=$5; BON=$6; TO=${TO:-3600}
S=/cluster/arthur/baguette-results/inverse/scripts
INST=${INST:-/scratch/arthur/inverse/inst}
. "$S/checker.sh"; baguette_resolve_veripb || exit 1
mkdir -p "$OUT"
lim=(); [ "$N" != 0 ] && lim=(BAGUETTE_NODE_LIMIT=$N)
# The disk gate by reservation (outside every timing): the pair's expected proofs, GB (7th argument, both arms), are
# reserved in /scratch/arthur/inverse/res/ before it starts and released when its proofs are deleted; it starts only
# when the reservations held plus its own stay within RES_GB (default 280), so the proofs held at once stay under it.
GB=${7:-10}; RES=/scratch/arthur/inverse/res; mkdir -p "$RES"
while true; do
  exec 9> "$RES/.lock"; flock 9
  held=$(cat "$RES"/r.* 2>/dev/null | awk '{s+=$1} END {print s+0}')
  if [ $((held + GB)) -le "${RES_GB:-280}" ]; then echo "$GB" > "$RES/r.$(basename "$OUT").$id"; flock -u 9; break; fi
  flock -u 9; sleep 60
done
dig() { # the search's counters, without times or the proof's
  grep -E '^stats: +(nodes|decisions|conflicts|maxdepth|exhausted|skipped|learned|restarts|props|passes|deductions|wakes|glob-prune|glob-confl|pb-learned|pb-tried) ' "$1" \
    | awk '{print $2, $3}' | md5sum | cut -c1-12; }
solve() { tag=$1; bin=$2; set=$3; mode=$4
  KEEP=1 "$S/run1.sh" "$bin" "$INST/$id.fzn" "$OUT/$id.$tag$mode" $mode "$TO" BAGUETTE_INVERSE_AMO=$set "${lim[@]}" > /dev/null; }
solve off "$BOFF" off proof & solve on "$BON" on proof & wait
check() { p=$OUT/$id.$1proof
  rc=$(sed -n 's/^rc=\([0-9]*\).*/\1/p' $p.sum)
  cls=$(python3 "$S/compare.py" classify baguette "$rc" $p.out $p.err "$sense" - 153); status=$(printf "%s" "$cls" | cut -f1)
  verdict=-; ct=-
  if [ -s $p.pbp ] && [ -s $p.opb ]; then
    t0=$(date +%s.%N)
    timeout -k 30 3660 systemd-run --user --scope -q -p MemoryMax=64G -p MemorySwapMax=0 "$VERIPB" $p.opb $p.pbp > $p.vp 2>&1
    vrc=$?; ct=$(echo "$(date +%s.%N) - $t0" | bc)
    verdict=$(python3 "$S/compare.py" verdict $vrc $p.vp "$status" - | cut -f1)
  fi
  find "$OUT" -maxdepth 1 \( -name "$id.$1proof.pbp" -o -name "$id.$1proof.opb" \) -delete
  echo "$status $verdict $ct" > $p.chk; }
check off & check on & wait
rm -f "$RES/r.$(basename "$OUT").$id"
if [ "${NOPROOF:-0}" = 1 ]; then solve off "$BOFF" off noproof & solve on "$BON" on noproof & wait; fi
for tag in off on; do
  p=$OUT/$id.${tag}proof; q=$OUT/$id.${tag}noproof
  np="- - - -"; [ -e $q.sum ] && np="$(sed -n 's/.*wall=\([^ ]*\).*/\1/p' $q.sum) $(sed -n 's/.*nodes=\([^ ]*\).*/\1/p' $q.sum) $(sed -n 's/.*md5_out=\([^ ]*\).*/\1/p' $q.sum) $(dig $q.err)"
  printf "%s\t%s\t%s\t%s\t%s\t%s\t%s\n" "$id" "$tag" "$N" "$(cat $p.chk)" "$(dig $p.err)" "$np" "$(cat $p.sum)" > "$OUT/$id.$tag.row"
done
