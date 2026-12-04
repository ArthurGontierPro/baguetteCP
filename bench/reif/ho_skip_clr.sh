#!/bin/bash
# D-0314 (agent-reif): the held-out campaign drops its fourth arm (clauses with rung reasons) for the runs
# not yet started, to end within the night: ho_job.sh leaves a job whose .done exists. Each skipped run gets
# NAME.skipped beside NAME.done, so the analysis can tell it from a run. The rung reasons stay measured on
# campaign A.
C=/scratch/arthur/reif/ho
n=0
while read -r name rest; do
  case "$name" in
    *.clrN | *.clrP)
      if [ ! -e "$C/out/$name.stdout" ] && [ ! -e "$C/out/$name.done" ]; then
        touch "$C/out/$name.skipped" "$C/out/$name.done"; n=$((n + 1))
      fi ;;
  esac
done < $C/all.jobs
echo "skipped $n"
