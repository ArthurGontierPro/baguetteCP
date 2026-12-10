#!/bin/bash
# D-0345 (agent-seed): the job of the campaign `seed`. It writes its own PID to $C/out/NAME.pid (CLAUDE.md: every
# detached run writes its PID, and cleaning up is by that file, never by a name), then execs nogoods_job.sh (D-0343's
# job, copied beside it as nogoods_job.sh) under the same PID, so the file names the job that runs. Same arguments:
#   seed_job.sh NAME ENV FLAGS FZN
mkdir -p "$C/out"
echo $$ > "$C/out/$1.pid"
exec bash "$TOOLS/nogoods_job.sh" "$@"
