#!/bin/sh
# D-0287: write this process's PID to $1, then become the command that follows (exec keeps the PID), so the
# pidfile names the process to stop and not a wrapper. A file rather than `sh -c`, because systemd-run
# expands `$` in its arguments.
echo $$ > "$1"
shift
exec "$@"
