#!/usr/bin/env bash
# D-0277: which mechanism costs costas13's free search with proof its +0.85 % per node:
# each intermediate binary at N=1 and N=3000, sequentially.
cd /scratch/arthur/hashcons-work
for t in m1 m2 m3 m4; do
  bash pernode1.sh $t costas13 pf free 1
  bash pernode1.sh $t costas13 pf free 3000
done
date -Is > costas_bisect.done
