"""Duplicate-declaration scan of this package against its (transitive) dependencies.

Usage: python -I scripts/dupscan.py
Reports (a) fully qualified name collisions, (b) declarations whose normalized text (name
stripped, whitespace collapsed) is identical to a declaration of a dependency, and the overlap
percentage (lines of duplicated declarations / lines of all declarations of this package).
"""
import os
import re
import hashlib

ROOT = 'C:/lean/bklot_general'
DEPS = {
    'bklot_partite': 'C:/lean/bklot_general_deps/bklot_partite',
    'egj_pseudorandom': 'C:/lean/bklot_general_deps/egj',
    'montgomery_partite': 'C:/lean/bklot_general_deps/montgomery_partite',
    'partite_fractional': 'C:/lean/bklot_general_deps/partite_fractional',
    'dross': 'C:/lean/bklot_general_deps/dross',
    'erdos81_paper1': 'C:/lean/bklot_general_deps/erdos81_paper1',
}
KW = r'(theorem|lemma|def|abbrev|structure|inductive|instance|class)'
DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|partial)\s+)*'
                  + KW + r'\s+([^\s:({\[]+)')
TOP = re.compile(r'^(?:@\[|/--|/-!|end\b|namespace\b|section\b|open\b|variable\b|set_option\b|'
                 r'(?:private|protected|noncomputable)\s|' + KW + r'\b|#)')


def lean_files(base):
    for dp, dn, fn in os.walk(base):
        dn[:] = [d for d in dn if d not in ('.lake', '.git', 'checks', '.tmp', 'scripts')]
        for f in fn:
            if f.endswith('.lean'):
                yield os.path.join(dp, f)


def decls(path):
    lines = open(path, encoding='utf-8', errors='replace').read().replace('\r\n', '\n').split('\n')
    ns = []
    out = []
    i = 0
    while i < len(lines):
        ln = lines[i]
        m = re.match(r'^namespace\s+(\S+)', ln)
        if m:
            ns.append(m.group(1))
        m = re.match(r'^end\s+(\S+)', ln)
        if m and ns and ns[-1] == m.group(1):
            ns.pop()
        m = DECL.match(ln)
        if m:
            name = m.group(2)
            j = i + 1
            while j < len(lines) and not TOP.match(lines[j]):
                j += 1
            block = '\n'.join(lines[i:j])
            full = '.'.join(ns + [name]) if not name.startswith('_root_.') else name[7:]
            body = block.replace(name, '§', 1)
            norm = ' '.join(body.split())
            out.append((full, j - i, norm, path))
            i = j
            continue
        i += 1
    return out


ours = []
for f in lean_files(ROOT):
    ours += decls(f)
theirs = {}
names = {}
for dep, base in DEPS.items():
    for f in lean_files(base):
        for full, n, norm, p in decls(f):
            h = hashlib.sha1(norm.encode()).hexdigest()
            theirs.setdefault(h, []).append((dep, full, p))
            names.setdefault(full, []).append((dep, p))

tot = sum(n for _, n, _, _ in ours)
dup_lines = 0
print('declarations in this package:', len(ours), 'lines:', tot)
print('--- name collisions (fully qualified) ---')
for full, n, norm, p in ours:
    if full in names:
        print(' ', full, os.path.relpath(p, ROOT), '<->', names[full][0][0])
print('--- identical declaration texts (name stripped) ---')
for full, n, norm, p in ours:
    h = hashlib.sha1(norm.encode()).hexdigest()
    if h in theirs and len(norm) >= 60:
        dup_lines += n
        d = theirs[h][0]
        print('  %s (%s, %d lines) == %s:%s' % (full, os.path.relpath(p, ROOT), n, d[0], d[1]))
print('duplicated lines: %d / %d = %.2f%%' % (dup_lines, tot, 100.0 * dup_lines / max(tot, 1)))
