#!/bin/bash
# D-0346: waits for the campaign pbcost3 (both halves done, or an ALARM), checking every 300 s.
while :; do
  d6=$(ls /scratch/arthur/cdcl/pbcost3/camp/out/ 2>/dev/null | grep -c '\.done$')
  d7=$(ssh fataepyc-07 "ls /scratch/arthur/cdcl/pbcost3_07/camp/out/ | grep -c '\.done$'" 2>/dev/null)
  a6=$(ls /scratch/arthur/cdcl/pbcost3/camp/ALARM 2>/dev/null | wc -l)
  a7=$(ssh fataepyc-07 "ls /scratch/arthur/cdcl/pbcost3_07/camp/ALARM 2>/dev/null | wc -l")
  echo "$(date -Is) 06=$d6/1266 07=$d7/1272 alarm=$a6/$a7" >> /scratch/arthur/pbcost3/camp/wait.log
  if [ "$a6" != 0 ] || [ "$a7" != 0 ]; then echo ALARM; exit 1; fi
  if [ "${d6:-0}" -ge 1266 ] && [ "${d7:-0}" -ge 1272 ]; then echo DONE; exit 0; fi
  sleep 300
done
