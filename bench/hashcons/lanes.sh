#!/usr/bin/env bash
# D-0277 verification lanes, sequential, each to its own log under lanes/; J parallel jobs
# (fuzz at -j FJ). usage: lanes.sh J FJ
set -u
J=${1:-4}; FJ=${2:-8}
W=/scratch/arthur/hashcons-work
L=$W/lanes; mkdir -p $L
cd /scratch/arthur/wt-hashcons
eval "$(opam env --switch=baguette)"
echo $$ > $L/pid
rm -f $L/ALL.done
dune build --root . bin/ > $L/build.log 2>&1 || { echo "BUILD FAILED" > $L/ALL.done; exit 1; }
md5sum _build/default/bin/main.exe > $L/dev.md5
git log --oneline -1 > $L/commit.txt
run() { n=$1; shift; s=$(date +%s); "$@" > $L/$n.log 2>&1; echo "rc=$? secs=$(( $(date +%s) - s ))" > $L/$n.rc; }
run widths python3 scripts/check_test_widths.py
run fmt bash scripts/check_fmt.sh
run runtest bash -c "ulimit -v 4000000; /usr/bin/time -v -o $L/runtest.time timeout 1800 dune runtest --root . --force -j $J"
run models bash scripts/run_model_tests.sh
run freemodels bash scripts/free_model_tests.sh
run determinism bash scripts/check_determinism.sh
run diff bash scripts/diff_lane.sh --tier all -j $J
run diffdebug bash scripts/diff_lane.sh --tier all --debug -j $J
run scaling bash scripts/scaling_lane.sh -j $J
run e2e bash scripts/e2e_lane.sh -j$J
run factor bash scripts/factor_lane.sh -j $J
run fuzz bash scripts/fuzz_lane.sh -j $FJ $W/fuzz-out
date -Is > $L/ALL.done
