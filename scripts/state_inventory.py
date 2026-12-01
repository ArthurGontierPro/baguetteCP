#!/usr/bin/env python3
"""Inventory of the process-wide mutable state under lib/ and bin/ (M22-review-T11, D-0297).

A top-level binding is a `let` at column 0, or at column 2 directly inside a
`module X = struct` at column 0. It is mutable state when its right-hand side (the rest of
its line, or the next line when the line ends at `=`) starts with one of the constructors
below. Bindings inside functions are not top-level and are not reported. A top-level
record LITERAL is reported as "record"; whether its type has a mutable field is checked by
hand in the table of D-0297 (a script cannot see the type).

Usage: python3 scripts/state_inventory.py lib bin (from the checkout)   -- prints `file:line kind name` per binding.
"""
import os
import re
import sys

roots = sys.argv[1:]
CTORS = [
    (r'ref\b', 'ref'),
    (r'Atomic\.make\b', 'Atomic'),
    (r'Hashtbl\.create\b', 'Hashtbl'),
    (r'[A-Z][A-Za-z_]*\.create\b', 'table (X.create)'),
    (r'Array\.make\b', 'array'),
    (r'Array\.init\b', 'array'),
    (r'Bytes\.(create|make|init)\b', 'bytes'),
    (r'\{', 'record (literal; mutable if its type has a mutable field)'),
    (r'Buffer\.create\b', 'buffer'),
    (r'Queue\.create\b', 'queue'),
    (r'Stack\.create\b', 'stack'),
    (r'Weak\.create\b', 'weak'),
    (r'Ephemeron\.', 'ephemeron'),
    (r'Domain\.DLS\.new_key\b', 'DLS'),
    (r'Lazy\.from_fun\b|lazy\b', None),  # lazy values are not mutable state
]
let_re = re.compile(r'^( {0}| {2})let (?:rec )?([a-z_][A-Za-z0-9_\']*)\s*(?::[^=]*)?=\s*(.*)$')
mod_re = re.compile(r'^module [A-Z][A-Za-z0-9_]* (?::[^=]*)?= struct')

for dirpath, _, files in (w for r in roots for w in os.walk(r)):
    for f in sorted(files):
        if not f.endswith('.ml'):
            continue
        p = os.path.join(dirpath, f)
        lines = open(p, encoding='utf-8', errors='replace').read().split('\n')
        in_mod = False
        in_comment = 0
        for i, l in enumerate(lines):
            # crude comment tracking: skip lines entirely inside a comment
            opened = l.count('(*') - l.count('*)')
            was = in_comment
            in_comment = max(0, in_comment + opened)
            if was > 0:
                continue
            if mod_re.match(l):
                in_mod = True
                continue
            if in_mod and l.startswith('end'):
                in_mod = False
                continue
            m = let_re.match(l)
            if not m:
                continue
            indent, name, rhs = m.group(1), m.group(2), m.group(3).strip()
            if indent == '  ' and not in_mod:
                continue
            if rhs == '' and i + 1 < len(lines):
                rhs = lines[i + 1].strip()
            rhs = re.sub(r'^\(\s*', '', rhs)
            for pat, kind in CTORS:
                if re.match(pat, rhs):
                    if kind is not None:
                        print(f'{p}:{i + 1} {kind} {name}')
                    break
