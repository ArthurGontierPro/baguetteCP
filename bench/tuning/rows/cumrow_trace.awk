# D-0362 (agent-cumrow): aggregate the per-conflict lines of the DIAGNOSTIC build (BAGUETTE_CUMROW_TRACE=1, not
# in the solver: a local patch of search.ml and pb_analysis.ml), one line per CDCL conflict:
#   T <n> d=<level> <row|clause|fallback> len=<terms> h=<hash> jump=<j> target=<t> cum=<cumulative rows handed>
#     an=<row:terms:degree:richer:steps | fb:reason> vs=<class:rowjump:clausejump:clauselen | ->
# Splits the conflicts by whether the analysis was handed a cumulative row (cum>0), and counts what was learned.
/^T / {
  split($3,a,"="); d=a[2]; split($5,a,"="); len=a[2]; split($8,a,"="); tg=a[2]; split($9,a,"="); cum=a[2]
  an=substr($10,4); vs=substr($11,4); split(an,A,":"); split(vs,V,":")
  k = (cum>0) ? "cum" : "nocum"
  n[k]++; skip[k]+= (d-1-tg>0)? d-1-tg : 0
  if ($4=="row") {
    if (A[4]==1) { rich[k]++; richlen[k]+=len; cls[k" "V[1]]++ } else { rowcl[k]++; rowcllen[k]+=len; clcls[k" "V[1]]++ }
  } else if ($4=="clause") {
    clause[k]++; clen[k]+=len
    if (A[1]=="row" && A[2]>50) { capped[k]++; cappedlen[k]+=A[2] }
    else if (A[1]=="fb" && A[2]=="too_long") toolong[k]++
    else other[k]++
  } else fb[k]++
}
END {
  for (k in n) {
    printf "%s conflicts=%d skipped_levels/conflict=%.2f\n", k, n[k], skip[k]/n[k]
    printf "  stated richer rows=%d (mean %.1f terms) vs clause: eq=%d rowS=%d clS=%d inc=%d\n", rich[k], (rich[k]?richlen[k]/rich[k]:0), cls[k" eq"], cls[k" rowS"], cls[k" clS"], cls[k" inc"]
    printf "  stated clause rows=%d (mean %.1f terms) vs clause: eq=%d clS=%d inc=%d\n", rowcl[k], (rowcl[k]?rowcllen[k]/rowcl[k]:0), clcls[k" eq"], clcls[k" clS"], clcls[k" inc"]
    printf "  1UIP clause learned=%d (mean %.1f lits): capped row (>50 terms, mean %.1f)=%d, too_long give-up=%d, other=%d; fallback nogood=%d\n", clause[k], (clause[k]?clen[k]/clause[k]:0), (capped[k]?cappedlen[k]/capped[k]:0), capped[k], toolong[k], other[k], fb[k]
  }
}
