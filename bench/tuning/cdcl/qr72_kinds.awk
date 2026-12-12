# D-0363 (agent-qr72): a .pbp's lines and bytes by kind (the rule's word, after a label "@cN" if any; "del" split by its
# second word), and for rup the literals summed. Output: "kind lines bytes [literals]" per kind, then "total lines bytes".
{ k = $1; i = 1; if (k ~ /^@/) { k = $2; i = 2 }
  if (k == "del") k = "del-" $(i + 1)
  c[k]++; b[k] += length($0) + 1; tl++; tb += length($0) + 1
  if (k == "rup" || k == "ia") { n = 0; for (j = i + 1; j <= NF; j++) if ($j ~ /^[+-][0-9]+$/) n++; lit[k] += n } }
END { for (k in c) print k, c[k], b[k], (k in lit ? lit[k] : ""); print "total", tl, tb }
