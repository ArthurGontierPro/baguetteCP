#!/usr/bin/env python3
# agent-proofcost2 (D-0391), after agent-proofcost (D-0384). stackagg.py PERF.data [ROOT_PATTERN]: inclusive shares from a frame-pointer
# profile (perf script). Each function counted once per sample (its numeric suffix stripped). With
# ROOT_PATTERN, only the samples whose stack holds a frame matching it, and shares of the whole.
# Also a bucket table: each sample to the first of an ordered list of contexts found leaf-to-root.
import sys, subprocess, re, collections
f = sys.argv[1]; root = re.compile(sys.argv[2]) if len(sys.argv) > 2 and sys.argv[2] else None
p = subprocess.Popen(['perf', 'script', '-i', f, '-F', 'ip,sym'], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
strip = re.compile(r'_\d+$')
inc = collections.Counter(); total = 0; kept = 0
B = [  # (bucket, regex on a frame), the first frame from the LEAF that matches decides
 ('gc', r'^(caml_call_gc|caml_alloc_small_dispatch|caml_poll_gc_work|caml_major_collection_slice|caml_empty_minor|oldify|do_some_marking|pool_sweep|caml_shared_try_alloc|caml_alloc_shr|mark_slice)'),
 ('kernel_write', r'^(__libc_write|write|ksys_write|vfs_write|caml_write_fd|caml_flush)'),
 ('text', r'^Baguette_proof\.Text\.'),
 ('pol_write', r'^Baguette_proof\.(Writer\.(walk|spine|write_with|write_labelled)|Pol\.)'),
 ('writer', r'^Baguette_proof\.Writer\.'),
 ('opb', r'^Baguette_proof\.Opb\.'),
 ('encoding', r'^Baguette_proof\.Encoding\.'),
 ('justify', r'^Baguette_core\.Justify\.'),
 ('explanation', r'^Baguette_core\.Explanation\.'),
]
B = [(n, re.compile(r)) for n, r in B]
CTX = [  # the outermost proof context, from the ROOT
 ('trace', re.compile(r'^Baguette_core\.Trace\.emit')),
 ('wipe', re.compile(r'^Baguette_(proof\.Writer|core\.Justify)\.wipe_level')),
 ('retention', re.compile(r'^Baguette_core\.Retention\.')),
 ('learn', re.compile(r'^Baguette_core\.(Learn|Pb_analysis|Analysis)\.')),
 ('opb', re.compile(r'^Baguette_proof\.(Opb|Encoding)\.')),
 ('justify', re.compile(r'^Baguette_core\.Justify\.')),
 ('writer', re.compile(r'^Baguette_proof\.Writer\.')),
]
ctxb = collections.Counter()
frames = []
def flush():
    global total, kept
    if not frames: return
    total += 1
    fr = [strip.sub('', x) for x in frames]
    if root and not any(root.search(x) for x in fr): return
    kept += 1
    for x in set(fr): inc[x] += 1
    leaf = 'other'
    for x in fr:
        for n, r in B:
            if r.search(x): leaf = n; break
        if leaf != 'other': break
    ctx = 'search'
    for x in reversed(fr):
        hit = None
        for n, r in CTX:
            if r.search(x): hit = n; break
        if hit: ctx = hit; break
    ctxb[(ctx, leaf)] += 1
for line in p.stdout:
    s = line.strip()
    if not s:
        flush(); frames = []
    else:
        t = s.split(None, 1)
        frames.append(t[1].replace(' (inlined)', '') if len(t) > 1 else t[0])
flush()
print(f'# {f}: {total} samples, {kept} kept')
cs = collections.Counter(); ls = collections.Counter()
for (c, l), n in ctxb.items(): cs[c] += n; ls[l] += n
print('# context (outermost proof frame) : ' + '  '.join(f'{c} {n/total*100:.1f}' for c, n in cs.most_common()))
print('# leaf activity                   : ' + '  '.join(f'{c} {n/total*100:.1f}' for c, n in ls.most_common()))
for c, _ in cs.most_common():
    print(f'#   {c:10s}: ' + '  '.join(f'{l} {n/total*100:.1f}' for (cc, l), n in sorted(ctxb.items(), key=lambda kv: -kv[1]) if cc == c and n / total > 0.002))
N = int(sys.argv[3]) if len(sys.argv) > 3 else 70
for x, n in inc.most_common(N):
    print(f'{n/total*100:6.2f}  {x[:120]}')
