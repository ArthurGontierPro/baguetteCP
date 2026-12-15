#!/bin/bash
# agent-inverse (D-0396): one status line of the runs on fataepyc-07: rows per set, proofs held (GB), arthur's solvers and checkers.
cd /scratch/arthur/inverse
r() { ls $1/*.row 2>/dev/null | wc -l; }
gb=$(find /scratch/arthur/inverse -name '*.pbp' -printf '%s\n' 2>/dev/null | awk '{s+=$1} END {printf "%d", s/1e9}')
np=$(ps -u arthur -o comm | grep -cE 'inv-|main-|veripb')
echo "$(date +%H:%M) S=$(r S) K2=$(r K2) K2b=$(r K2b) RR=$(ls rr*/*.row 2>/dev/null | wc -l) proofs=${gb}GB procs=$np load=$(cut -d' ' -f1 /proc/loadavg)"
