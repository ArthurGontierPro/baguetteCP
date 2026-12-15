#!/bin/bash
# agent-proofcost3 (D-0393), after D-0391 and D-0384. models_id.sh OLD NEW OUT [FLAGS...]: every test model under both binaries, with proof, FLAGS
# (e.g. --fixed-search, or none for the default search): stdout, exit code, .opb and .pbp md5 compared. Prints the counts.
OLD=$1; NEW=$2; OUT=$3; shift 3
mkdir -p "$OUT"; echo $$ > "$OUT/pid"
export OLD NEW OUT FLAGS="$*" ENVV="${ENVV:-}"
ls ${MODELS:-/scratch/arthur/wt-proofcost3/test/models}/*.fzn | xargs -P ${PAR:-32} -n 1 bash -c 'f=$0; b=$(basename $f .fzn)
  for s in old new; do bin=$OLD; [ $s = new ] && bin=$NEW
    (ulimit -v 4000000; timeout 300 env $ENVV $bin $FLAGS --proof $OUT/$b.$s $f > $OUT/$b.$s.out 2>/dev/null; echo "exit $?" >> $OUT/$b.$s.out)
    { md5sum < $OUT/$b.$s.opb; md5sum < $OUT/$b.$s.pbp; } 2>/dev/null | cut -c1-32 >> $OUT/$b.$s.out
    rm -f $OUT/$b.$s.opb $OUT/$b.$s.pbp
  done
  if cmp -s $OUT/$b.old.out $OUT/$b.new.out; then echo SAME; else echo DIFFERENT; fi > $OUT/$b.verdict'
echo "models=$(ls $OUT/*.verdict | wc -l) same=$(cat $OUT/*.verdict | grep -c SAME) different=$(cat $OUT/*.verdict | grep -c DIFFERENT) old_md5=$(md5sum < $OLD | cut -c1-8) new_md5=$(md5sum < $NEW | cut -c1-8) flags=[$FLAGS]" | tee "$OUT/RESULT"
