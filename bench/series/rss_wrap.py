#!/usr/bin/env python3
# M17-bench-series-T1: copied from M10-search-strategy-T5 (itself from m8t4): run argv[2:] as a child, write its peak RSS (ru_maxrss, KB) to argv[1],
# exit as the child did (signal re-raised), so compare_run.sh classifies exactly as without us.
# SIGTERM/SIGINT are ignored here: `timeout` signals the whole process group, the child gets it.
import os, signal, sys
out = sys.argv[1]
for s in (signal.SIGTERM, signal.SIGINT, signal.SIGXFSZ):
    signal.signal(s, signal.SIG_IGN)
parent = os.getpid()
pid = os.fork()
if pid == 0:
    for s in (signal.SIGTERM, signal.SIGINT, signal.SIGXFSZ):
        signal.signal(s, signal.SIG_DFL)
    # D-0281: the child dies with this wrapper. Two GCS runs of the free campaign outlived their
    # `timeout -k 30`: the wrapper was killed (no .rss written, wall 1 230 s), the solver went on as an
    # orphan for 30 min and 5 h, writing 0.26 and 6.1 TB of proof that the harness had already unlinked.
    # PR_SET_PDEATHSIG (1) sends SIGKILL to the child when its parent exits, however it exits.
    try:
        import ctypes
        ctypes.CDLL(None, use_errno=True).prctl(1, signal.SIGKILL, 0, 0, 0)
    except (OSError, AttributeError):
        pass
    if os.getppid() != parent:
        os._exit(137)
    os.execv(sys.argv[2], sys.argv[2:])
while True:
    try:
        _, st, ru = os.wait4(pid, 0)
        break
    except InterruptedError:
        continue
with open(out, "w") as f:
    f.write("rss_kb=%d\n" % ru.ru_maxrss)
if os.WIFSIGNALED(st):
    sig = os.WTERMSIG(st)
    # SIGKILL (a cgroup memory kill, D-0211) and SIGSTOP cannot have a handler set: signal.signal raised
    # `OSError: [Errno 22]` there and the death was reported as an ordinary failure of exit 1.
    try:
        signal.signal(sig, signal.SIG_DFL)
    except OSError:
        pass
    os.kill(os.getpid(), sig)
    sys.exit(128 + sig)
sys.exit(os.WEXITSTATUS(st))
