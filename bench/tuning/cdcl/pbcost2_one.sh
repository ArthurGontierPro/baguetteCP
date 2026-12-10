#!/bin/bash
# D-0344 (agent-pbcost2): ONE detached run, its own PID written by itself (so the pidfile names the process that
# owns the run, never an intermediate parent):   pbcost2_one.sh O MEM ENV CMD ...
# ENV comma-separated or "-"; MEM the scope's MemoryMax (32G). Writes O.pid, O.out, O.err, O.exit. Launch it as
#   setsid nohup pbcost2_one.sh ... > /dev/null 2>&1 < /dev/null &
# Stopping: kill -- -$(cat O.pid) (its own process group, setsid made it the leader), nothing else.
O=$1; MEM=$2; E=$3; shift 3
echo $$ > $O.pid
[ "$E" = "-" ] && E=""
env ${E//,/ } systemd-run --user --scope -q -p MemoryMax=$MEM "$@" > $O.out 2> $O.err
echo $? > $O.exit
