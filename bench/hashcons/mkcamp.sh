#!/usr/bin/env bash
# D-0277: the final campaign queue, old (base) and new interleaved instance by instance,
# with and without proof.  usage: mkcamp.sh > q_camp.txt
for id in 2013_nmseq_395 2013_nmseq_478 2015_nmseq_393 2017_crosswords_grid-19.05_dict-80 \
  2017_crosswords_grid-23.10_dict-35 2013_black-hole_18 2020_whirlpool_d12 2020_whirlpool_d29; do
  for arm in B D; do
    echo "$id $arm base"
    echo "$id $arm new"
  done
done
