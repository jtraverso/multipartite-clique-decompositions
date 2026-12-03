"""Generate the Fin nc versions of the r = 3 vortex files (Section 7 of BKLOT).

Generic declarations (no class type) are NOT copied: they are referenced as `BKLOT.<name>`
from the required dependency. Declarations mentioning the classes are re-stated for
`part : W -> Fin nc` in namespace `BKLOTGen.Vortex`.
"""
import re
import sys

SRC = "C:/lean/bklot_general_deps/bklot_partite/BKLOT/"
DST = "C:/lean/bklot_general/BKLOTGen/"

HEADER = """/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

"""

DECL = re.compile(r"^(?:noncomputable\s+)?(?:private\s+)?(theorem|lemma|def|structure|abbrev)\s+([\w.']+)")


def blocks(path):
    txt = open(path, encoding="utf-8").read()
    i = txt.index("namespace BKLOT" + chr(10)) + len("namespace BKLOT") + 1
    j = txt.rindex("end BKLOT")
    body = txt[i:j].split(chr(10))
    out = []
    cur = []
    curname = None
    docpending = False
    indoc = False
    for line in body:
        if indoc:
            cur.append(line)
            if "-/" in line:
                indoc = False
            continue
        top = bool(line) and not line[0].isspace()
        if not top:
            cur.append(line)
            continue
        m = DECL.match(line)
        if line.startswith("/--"):
            if cur:
                out.append((curname, chr(10).join(cur)))
            cur = [line]
            curname = None
            docpending = True
            if "-/" not in line[3:]:
                indoc = True
            continue
        if docpending:
            cur.append(line)
            if m:
                curname = m.group(2)
                docpending = False
            continue
        if cur:
            out.append((curname, chr(10).join(cur)))
        cur = [line]
        curname = m.group(2) if m else None
    if cur:
        out.append((curname, chr(10).join(cur)))
    return out


doc_open = False

FILES = {
    "VortexPart": ["Partition71", "PartitionSeq", "PartitionSeqDeg"],
    "VortexSeq": ["PartitionSeqMain", "PartSeqStruct", "PartSeqChild"],
    "VortexReserve": ["Lemma74"],
    "VortexCor75": ["Cor75"],
    "VortexCor75Exists": ["Cor75Exists"],
}
KEEP_RE = re.compile(r"Fin 3|\bcls\b|card_eq_three_mul|3 \* N \* 2")

allblocks = {}
for out, srcs in FILES.items():
    allblocks[out] = []
    for s in srcs:
        allblocks[out] += blocks(SRC + s + ".lean")

# kept names: transitive closure
named = [(n, t) for bl in allblocks.values() for (n, t) in bl if n]
kept = set(n for n, t in named if KEEP_RE.search(t))
changed = True
while changed:
    changed = False
    for n, t in named:
        if n in kept:
            continue
        for k in list(kept):
            if re.search(r"(?<![\w.'])" + re.escape(k) + r"(?![\w'])", t):
                kept.add(n)
                changed = True
                break
dropped = set(n for n, t in named if n not in kept)
# names from the generic parts of BKLOT (not in these files) used here
EXTRA_GENERIC = ["nbIn", "dg", "codeg", "mem_nbIn", "nbIn_subset", "exists_reserve", "eqSizes",
                 "eqSizes_sum", "eqSizes_length", "mem_eqSizes", "eqSizes_pairwise",
                 "exists_degree_split"]
generic = sorted(dropped | set(EXTRA_GENERIC), key=len, reverse=True)
print("kept:", sorted(kept))
print("generic:", sorted(dropped))

RENAME = {"card_eq_three_mul": "card_eq_mul_cls"}


def transform(t):
    for g in generic:
        t = re.sub(r"(?<![\w.'])" + re.escape(g) + r"(?![\w'])", "BKLOT." + g, t)
    for a, b in RENAME.items():
        t = re.sub(r"(?<![\w.'])" + re.escape(a) + r"(?![\w'])", b, t)
    t = t.replace("Fin 3", "Fin nc")
    t = t.replace("3 * N * 2", "nc * N * 2")
    t = t.replace("#X = 3 * N", "#X = nc * N")
    return t


IMPORTS = {
    "VortexPart": ["BKLOT.Cor75Exists"],
    "VortexSeq": ["BKLOTGen.VortexPart"],
    "VortexReserve": ["BKLOTGen.VortexSeq"],
    "VortexCor75": ["BKLOTGen.VortexReserve"],
    "VortexCor75Exists": ["BKLOTGen.VortexCor75"],
}

for out, bl in allblocks.items():
    parts = []
    for n, t in bl:
        if n is not None and n not in kept:
            continue
        if n is None:
            s = t.strip()
            if not s:
                continue
            if s.startswith("variable {W"):
                if any("variable {W" in p for p in parts):
                    continue
                t = t.replace("variable {W : Type*} [Fintype W] [DecidableEq W]",
                              "variable {W : Type*} [Fintype W] [DecidableEq W] {nc : ℕ}")
        parts.append(transform(t).rstrip())
    body = "\n\n".join(parts)
    imps = "\n".join("public import " + i for i in IMPORTS[out])
    txt = (HEADER + imps + "\n\n/-!\n# " + out + " (Section 7 of BKLOT for `nc` classes)\n\n"
           "Re-statement for `part : W → Fin nc` of the class-dependent declarations of the `r = 3` files "
           + ", ".join("`BKLOT." + s + "`" for s in FILES[out]) +
           "; the class-free declarations are used from the required dependency.\n-/\n\n"
           "@[expose] public section\n\nopen Finset\n\nnamespace BKLOTGen.Vortex\n\n"
           + body + "\n\nend BKLOTGen.Vortex\n")
    open(DST + out + ".lean", "w", encoding="utf-8", newline="\n").write(txt)
    print(out, len(txt.splitlines()))
