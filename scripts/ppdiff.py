"""Compare the pp.all output of checks/CheckChallenge.lean and checks/CheckSolution.lean.

Usage: python -I scripts/ppdiff.py .tmp/chain.log
Prints OK if the #check / #print outputs agree, and the #print axioms lines of the Solution.
"""
import sys

log = open(sys.argv[1], encoding="utf-8", errors="replace").read()
i = log.index("=== checks/CheckChallenge.lean")
j = log.index("=== checks/CheckSolution.lean")
k = log.find("ALLOK", j)
chal = log[i:j].splitlines()[1:]
sol = log[j:k].splitlines()[1:]


def strip(lines):
    out = []
    for ln in lines:
        if "jobassign" in ln:
            continue
        # drop file:line:col prefixes of info messages
        if ln.startswith("checks/"):
            parts = ln.split(": ", 1)
            ln = parts[1] if len(parts) > 1 else ln
        out.append(ln)
    return out


c = strip(chal)
s = strip(sol)
ax = [ln for ln in s if "depends on axioms" in ln or "does not depend" in ln]
idx = next((n for n, ln in enumerate(s) if "depends on axioms" in ln or "does not depend" in ln),
           len(s))
s_main = s[:idx]
if c == s_main:
    print("PPALL OK: %d lines identical" % len(c))
else:
    print("PPALL DIFF")
    import difflib
    for d in list(difflib.unified_diff(c, s_main, lineterm=""))[:60]:
        print(d.encode("ascii", "replace").decode())
for a in ax:
    print(a.encode("ascii", "replace").decode())
