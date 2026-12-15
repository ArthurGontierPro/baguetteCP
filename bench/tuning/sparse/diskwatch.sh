#!/bin/bash
# agent-sparse (D-0394): every 60 s, the GB held under DIR (du), appended to OUT with the time, until STOPFILE exists.
#   diskwatch.sh DIR OUT STOPFILE     (PID in OUT.pid)
set -u
echo $$ > "$2.pid"
while [ ! -e "$3" ]; do
  echo "$(date -u +%H:%M) $(du -s --block-size=1G "$1" 2>/dev/null | cut -f1)" >> "$2"
  sleep 60
done
