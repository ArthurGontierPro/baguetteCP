#!/bin/bash
# M11-complexity-T22 (D-0311). Check every solution-only proof of TAG (NAME.short.pbp, cut by
# prune.sh) and print one row per instance: name, bytes of the short proof, seconds, verdict.
# As a control, the same proof with its first solution literal flipped must be REFUSED on the
# checker's wording "falsifies the constraint" (or it is reported as NOT-JUDGED).
#   short_check.sh TAG > short.tsv
set -u
W=/scratch/arthur/check
cd "$W/run/$1" || exit 1
printf 'name\tshort_bytes\tcheck_s\tverdict\tflipped\n'
for s in *.short.pbp; do
  n="${s%.short.pbp}"
  t0=$(date +%s.%N)
  v=$(taskset -c "${CPU:-176}" "$HOME/.cargo/bin/veripb" "$n.opb" "$s" 2>&1 | grep -m1 '^s \|rror')
  t1=$(date +%s.%N)
  # the control: flip the first literal of the sol line
  awk '$1 == "sol" && !done { if (substr($2, 1, 1) == "~") $2 = substr($2, 2); else $2 = "~" $2; done = 1 } { print }' "$s" > "$n.flip.pbp"
  f=$(taskset -c "${CPU:-176}" "$HOME/.cargo/bin/veripb" "$n.opb" "$n.flip.pbp" 2>&1 | grep -c 'falsifies the constraint\|conflicting')
  rm -f "$n.flip.pbp"
  [ "$f" -ge 1 ] && fl=REFUSED || fl=NOT-JUDGED
  printf '%s\t%s\t%.2f\t%s\t%s\n' "$n" "$(stat -c%s "$s")" "$(echo "$t1 - $t0" | bc)" "$v" "$fl"
done
