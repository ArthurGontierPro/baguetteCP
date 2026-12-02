# M11-complexity-T22 (D-0311). One pass over a .pbp: lines, bytes and terms per rule kind, and
# the size of the derived database each rup line faces (derived ids alive, counted from the proof's
# own del lines; model rows are not in it).
#   LC_ALL=C mawk -f kinds.awk PROOF.pbp > PROOF.kinds
# Output, one `key value` per line. live_* count derived constraints only.
{
  b = length($0) + 1
  if (substr($1, 1, 2) == "@c") {
    k = $2
    n[k]++; by[k] += b
    live++
    if (live > peak) peak = live
    if (k == "rup") {
      # terms of the clause: fields are `@c rup (coef lit)* >= d ;` and an optional hint tail
      t = int((NF - 5) / 2); terms += t
      if (t == 1) unit++
      if (t > maxt) maxt = t
      livesum += live
    } else if (k == "pol") {
      polf += NF - 3
      if (NF - 3 > maxpol) maxpol = NF - 3
    }
  } else if ($1 == "del") {
    k = "del_" $2
    n[k]++; by[k] += b
    if ($2 == "id") { d = NF - 3; if ($NF != ";") d = NF - 2; live -= d; deleted += d }
    else if ($2 == "range") { d = substr($4, 3) - substr($3, 3); live -= d; deleted += d }
  } else if ($1 == "%") {
    if ($2 == "level") { n["level"]++; by["level"] += b } else { n["comment"]++; by["comment"] += b }
  } else {
    n[$1]++; by[$1] += b
  }
  total += b
}
END {
  for (k in n) printf "lines_%s %d\nbytes_%s %d\n", k, n[k], k, by[k]
  printf "bytes_total %d\nlines_total %d\n", total, NR
  printf "rup_terms %d\nrup_unit %d\nrup_max_terms %d\n", terms, unit, maxt
  printf "pol_tokens %d\npol_max_tokens %d\n", polf, maxpol
  printf "deleted %d\nlive_peak %d\nlive_end %d\n", deleted, peak, live
  if (n["rup"] > 0) printf "live_mean_at_rup %.0f\n", livesum / n["rup"]
}
