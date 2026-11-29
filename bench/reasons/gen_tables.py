#!/usr/bin/env python3
"""D-0275: the probe tables of the record (main's probe against the final code's, equal nodes)."""
import sys
sys.path.insert(0, '/scratch/arthur/reasons-work')
R = '/scratch/arthur/reasons-work/runs'


def load(f):
    rows = [l.rstrip('\n').split('\t') for l in open(f)]
    tag = [r[1] for r in rows if r[0] == 'phase'][-1]
    live = trail = 0
    nodes = '?'
    ent = {}
    for r in rows:
        if len(r) > 3 and r[1] == tag:
            nodes = r[3]
            if r[0] == 'gc' and r[4] == 'live_words':
                live = int(r[5]) * 8
            if r[0] == 'kind' and r[4] == 'store.trail':
                trail = int(r[5]) * 8
            if r[0] == 'entries':
                ent[r[4]] = dict(x.split('=', 1) for x in r[5:])
    return nodes, live, trail, ent


def mb(x):
    return f"{x/1e6:,.0f}".replace(',', ' ')


def num(x):
    return f"{int(x):,}".replace(',', ' ')


rows = [
    ("tdtsp 20_56", "base2/PB/2026_tdtsp_inst_20_56_00", "final2b/PB/2026_tdtsp_inst_20_56_00"),
    ("tdtsp 20_56", "base/PB/2026_tdtsp_inst_20_56_00", "final2/PB/2026_tdtsp_inst_20_56_00"),
    ("tdtsp 20_25", "base/PB/2015_tdtsp_inst_20_25_00", "final2/PB/2015_tdtsp_inst_20_25_00"),
    ("warehouse oly20", "base/PB/2026_warehouse_oly20", "final2/PB/2026_warehouse_oly20"),
    ("warehouse wlp02", "base/PB/2026_warehouse_wlp02", "final2/PB/2026_warehouse_wlp02"),
    ("warehouse wlp02, no proof", "base/PD/2026_warehouse_wlp02", "final2/PD/2026_warehouse_wlp02"),
    ("warehouse wlp22", "base/PB/2026_warehouse_wlp22", "final2/PB/2026_warehouse_wlp22"),
    ("warehouse wlp22, no proof", "base/PD/2026_warehouse_wlp22", "final2/PD/2026_warehouse_wlp22"),
    ("nside HARD", "base/PB/2019_nside_HARD_2000_500", "final2/PB/2019_nside_HARD_2000_500"),
    ("nside MEDIUM", "base/PB/2026_nside_MEDIUM_2000_500", "final2/PB/2026_nside_MEDIUM_2000_500"),
    ("ihtc i11", "base/PB/2025_ihtc-2024-marte_i11", "final2/PB/2025_ihtc-2024-marte_i11"),
    ("ihtc i11, no proof", "base/PD/2025_ihtc-2024-marte_i11", "final2/PD/2025_ihtc-2024-marte_i11"),
    ("connect 0083_02 (tuning)", "base2/PB/2021_MZNC_connect_connect__0083_02", "final2/PB/2021_MZNC_connect_connect__0083_02"),
]
if sys.argv[1:] == ['probe']:
    for name, a, b in rows:
        try:
            na, la, ta, ea = load(f"{R}/{a}.probe.tsv")
            nb, lb, tb, eb = load(f"{R}/{b}.probe.tsv")
        except Exception as e:
            print(f"| {name} | missing ({e}) | | |")
            continue
        top = max(ea, key=lambda k: int(ea[k]['bytes']))
        x, y = ea[top], eb.get(top, {'n': '0', 'mean': '0', 'max': '0'})
        print(f"| {name}, {na} | {mb(la)} -> {mb(lb)} | {mb(ta)} -> {mb(tb)} | {top}: {num(x['n'])}, {num(x['mean'])} -> {num(y['mean'])} (max {num(x['max'])} -> {num(y['max'])}) |")
elif sys.argv[1:] == ['tune']:
    ids = [l.strip() for l in open('/cluster/arthur/baguette-results/instances/tuning10.lst') if l.strip()]
    tot = [0, 0]
    for i in ids:
        n0, l0, t0, _ = load(f"{R}/base2/PB/{i}.probe.tsv")
        n1, l1, t1, _ = load(f"{R}/final2/PB/{i}.probe.tsv")
        tot[0] += l0
        tot[1] += l1
        print(f"| {i} | {n0} | {mb(l0)} -> {mb(l1)} ({100*(l1-l0)/l0:+.1f} %) | {mb(t0)} -> {mb(t1)} |")
    print(f"| the ten | | {mb(tot[0])} -> {mb(tot[1])} ({100*(tot[1]-tot[0])/tot[0]:+.1f} %) | |")
