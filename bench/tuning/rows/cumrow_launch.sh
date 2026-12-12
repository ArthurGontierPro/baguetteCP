#!/bin/bash
# D-0362 (agent-cumrow): run a job list (one `NAME ENV FLAGS FZN` per line) with cumrow_job.sh, at most J at
# once:   C=/scratch/arthur/cdcl/<dir> BIN=<solver> cumrow_launch.sh JOBS J
# Launched detached by the caller, which writes this script's PID next to the list; each job writes its own.
JOBS=$1; J=${2:-16}
HERE=$(cd "$(dirname "$0")" && pwd)
export C BIN TL
xargs -P "$J" -L 1 bash "$HERE/cumrow_job.sh" < "$JOBS"
echo "DONE $(date -Is)" > "$C/launch.done"
