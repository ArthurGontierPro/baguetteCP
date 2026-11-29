#!/usr/bin/env bash
# D-0277 (after D-0275) byte-identity check: OLD and NEW binary on every test model, four configurations (free and
# fixed search, with and without proof): stdout + rc + .opb + .pbp + the --stats counters (clocks cut).
# usage: cmp.sh OLD NEW OUTFILE [P]       one line per differing (model, config), then a count
set -u
OLD=$1; NEW=$2; OUTF=$3; P=${4:-8}
export OLD NEW
T=$(mktemp -d /scratch/arthur/hashcons-work/cmp.XXXX); export T
one() {
  f=$1; b=$(basename $f .fzn); d=$T/$b; mkdir -p $d
  for s in free fixed nfree nfixed; do
    fl=(); case $s in fixed) fl=(--fixed-search) ;; nfree) fl=(--no-proof) ;; nfixed) fl=(--no-proof --fixed-search) ;; esac
    for w in old new; do
      bin=$OLD; [ $w = new ] && bin=$NEW
      pr=(--proof $d/$w); case $s in n*) pr=() ;; esac
      ( ulimit -v 4000000; timeout 120 $bin --stats "${fl[@]}" "${pr[@]}" $f > $d/$w.out 2> $d/$w.err )
      echo "rc=$?" >> $d/$w.out
      grep '^stats:' $d/$w.err | grep -v -i 'time\|secs\|seconds\| ms \|rss\|heap\|MB in all' | awk '{print $2, $3}' > $d/$w.st
    done
    same=1
    cmp -s $d/old.out $d/new.out || same=0
    cmp -s $d/old.st $d/new.st || same=0
    for x in opb pbp; do
      if [ -f $d/old.$x ] || [ -f $d/new.$x ]; then cmp -s $d/old.$x $d/new.$x || same=0; fi
    done
    [ $same = 0 ] && echo "DIFF $b $s"
    echo "RUN $b $s"
    rm -f $d/old.* $d/new.*
  done
  rmdir $d
}
export -f one
ls /scratch/arthur/wt-hashcons/test/models/*.fzn | xargs -P $P -I{} bash -c 'one {}' > $OUTF.raw 2>&1
grep DIFF $OUTF.raw > $OUTF
echo "compared $(grep -c '^RUN' $OUTF.raw) differing $(grep -c '^DIFF' $OUTF.raw)" >> $OUTF
rm -rf $T
date -Is > $OUTF.done
