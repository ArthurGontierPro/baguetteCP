#!/bin/bash
# agent-proofcost3 (D-0393). models_hint.sh BIN OUT [VAR=VALUE ...]: every test model solved by BIN with the proof
# under the given environment (BAGUETTE_DIAG=1 added), each proof checked by VeriPB 3.0.2 (scripts/checker.sh's
# resolution). One line per model in OUT/<model>.res: the checker's verdict word, the D-0393 diag line, the number
# of hinted `rup` lines (" : ~ ") in the proof. Pidfile OUT/pid. PAR models at a time (default 16).
set -u
BIN=$1; OUT=$2; shift 2
ROOT=$(cd "$(dirname "$0")/../../.." && pwd)
mkdir -p "$OUT"; echo $$ > "$OUT/pid"
. "$ROOT/scripts/checker.sh"; baguette_resolve_veripb || exit 1
export BIN OUT VERIPB ENVV="$*"
ls "$ROOT"/test/models/*.fzn | xargs -P "${PAR:-16}" -n 1 bash -c 'f=$0; b=$(basename $f .fzn); p=$OUT/$b
  (ulimit -v 4000000; env BAGUETTE_DIAG=1 $ENVV timeout 300 $BIN ${FLAGS:-} --proof $p $f > $p.out 2> $p.err; echo "exit $?" >> $p.out)
  d=$(grep -o "hinted=[0-9]* unhinted=[0-9]*" $p.err | head -1)
  nh=$(grep -c " : ~ " $p.pbp 2>/dev/null)
  v=-
  if [ -s $p.pbp ]; then (ulimit -v 8000000; timeout 300 $VERIPB $p.opb $p.pbp > $p.vp 2>&1); vrc=$?
    if grep -q "^s VERIFIED" $p.vp; then v=VERIFIED; elif [ $vrc = 0 ]; then v=OK-rc0; else v="FAILED($vrc)"; fi; fi
  echo "$b $v ${d:-none} hinted_lines=$nh" > $p.res
  [ "$v" = VERIFIED ] && rm -f $p.opb $p.pbp'
cat "$OUT"/*.res > "$OUT/RESULT"
echo "models=$(wc -l < $OUT/RESULT) verified=$(grep -c " VERIFIED " $OUT/RESULT) with_hints=$(grep -vc "hinted_lines=0" $OUT/RESULT)"
