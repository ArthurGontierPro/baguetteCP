#!/bin/bash
# agent-inverse (D-0396): the hand reservation of K2's four travelling-thief pairs (started before pair3.sh), released
# when their eight rows exist. Pidfile /scratch/arthur/inverse/res/release2.pid.
echo $$ > /scratch/arthur/inverse/res/release2.pid
until [ "$(ls /scratch/arthur/inverse/K2/*travelling*n*_k*.row 2>/dev/null | grep -vc k3_c5000_l10000_u10100)" -ge 8 ]; do sleep 60; done
rm -f /scratch/arthur/inverse/res/r.K2.manual.travelling
