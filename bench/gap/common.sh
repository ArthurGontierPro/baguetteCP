# bench/gap/common.sh -- sourced by the gap scripts (M25-gap-T1, D-0316). No side effect but variables.
#
# The node's rules are built in here (CLAUDE.md, "The nodes are shared"; scripts/README.md section 3):
# every run is pinned to one core, sits in its own cgroup with a real memory limit, and belongs to
# a pool whose process group id is written to a pidfile (pool.sh). Nothing is ever killed by name.
# To stop a pass and only it:
#     kill -- -"$(cat <dir>/pool.pid)"
# Cores 84 to 95 and their siblings 180 to 191 are never taken (reserved, the orchestrator's
# message of 2026-12-03). GAP_AVOID_CORES changes that list.

GAP_HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
GAP_ROOT="$(cd "$GAP_HERE/../.." && pwd)"
GAP_OUT="${GAP_OUT:-/scratch/arthur/gap}"                  # run outputs, disposable
GAP_KEEP="${GAP_KEEP:-/cluster/arthur/baguette-results/gap}" # tables worth keeping
GAP_FZN="${GAP_FZN:-$GAP_OUT/fzn}"                         # flattened files, flatten.sh rebuilds them
GAP_CORPUS="${GAP_CORPUS:-/scratch/arthur/mznc}"            # the Challenge models, <YEAR>/<problem>/
MZNBIN="${MZNBIN:-/scratch/arthur/mzn/MiniZincIDE-2.10.1-x86_64-linux-gnu/bin}"
GAP_VERIPB="${GAP_VERIPB:-$HOME/.cargo/bin/veripb}"
GAP_LIMIT="${GAP_LIMIT:-300}"                              # solve limit, seconds
GAP_PAR="${GAP_PAR:-24}"                                   # pinned cores of one pass
GAP_MEM="${GAP_MEM:-32G}"                                  # MemoryMax of one run
GAP_VMEM_KB="${GAP_VMEM_KB:-16777216}"                     # address space of one solver, as the series
GAP_HEAP_MB="${GAP_HEAP_MB:-8192}"                         # baguette --max-heap-mb, as the series
GAP_AVOID_CORES="${GAP_AVOID_CORES:-84-95,180-191}"
GAP_MAX_RUNS="${GAP_MAX_RUNS:-92}"                         # the node's ceiling, every experiment included

gap_die() { echo "gap: $*" >&2; exit 2; }

# The ids of a list file (first column, `#` lines skipped).
gap_ids() { grep -v '^#' "$1" | cut -f1 | grep -v '^$'; }

# How many solver or checker processes the user already runs on the node. Read, never acted on
# beyond refusing to start.
gap_runs_now() {
  ps -u "$(id -un)" -o comm= | grep -c -E '^(main|veripb|fzn-|minizinc)' || true
}
