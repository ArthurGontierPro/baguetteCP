#!/bin/bash
# D-0345 (agent-seed): started detached by seed_launch04.sh on the node. Writes its own PID to $C/sched.pid, then execs
# D-0323's scheduler (tools/sched.sh, pinned to cores 0-95) under that PID.
#   seed_start.sh JOBS        (C, BIN, TOOLS, TL, MAXP, NODECAP, OTHERCPU, MINFREE, PROOFCAP from the environment)
echo $$ > "$C/sched.pid"
exec taskset -c 0-95 bash "$C/tools/sched.sh" "$1"
