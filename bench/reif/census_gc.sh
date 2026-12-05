#!/bin/bash
# D-0324 (agent-defaults2): does the rung form change the model of an instance? The .opb written under
# BAGUETTE_REIF_ROWS=bigm and under today's default (clauses) compared byte for byte, the search stopped at
# its first node (BAGUETTE_NODE_LIMIT=1). Where the two are equal no reification is in rung form, so
# BAGUETTE_REIF_REASON has nothing to choose and `rung` is the default's program. One line per instance:
#   census_gc.sh BIN OUT_DIR ID FZN     ->  OUT_DIR/ID.tsv: ID  same|differs  rc_bigm rc_clauses  bytes_bigm bytes_clauses
# 600 s a run at most, its own scope with MemoryMax=32G. The proofs are deleted. OUT_DIR must be under
# /scratch/arthur/cdcl (this script deletes files in it).
B=$1; W=$2; n=$3; z=$4
case "$W" in /scratch/arthur/cdcl/?*) ;; *) echo "census_gc.sh: $W is not under /scratch/arthur/cdcl" >&2; exit 2 ;; esac
mkdir -p "$W"
[ -s "$W/$n.tsv" ] && exit 0
for a in bigm clauses; do
  p=$W/$n.$a
  BAGUETTE_REIF_ROWS=$a BAGUETTE_NODE_LIMIT=1 systemd-run --user --scope -q -p MemoryMax=32G \
    timeout -k 10 600 "$B" --max-heap-mb 8192 --proof "$p" "$z" > /dev/null 2> "$p.err"
  echo $? > "$p.rc"
  if [ -f "$p.opb" ]; then stat -c %s "$p.opb" > "$p.bytes"; md5sum < "$p.opb" | cut -c1-32 > "$p.md5"; else echo - > "$p.bytes"; echo - > "$p.md5"; fi
  rm -f "$p.opb" "$p.pbp"
done
s=differs
[ "$(cat $W/$n.bigm.md5)" = "$(cat $W/$n.clauses.md5)" ] && s=same
[ "$(cat $W/$n.bigm.md5)" = "-" ] && s=unknown
printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$n" "$s" "$(cat $W/$n.bigm.rc)" "$(cat $W/$n.clauses.rc)" \
  "$(cat $W/$n.bigm.bytes)" "$(cat $W/$n.clauses.bytes)" > "$W/$n.tsv"
