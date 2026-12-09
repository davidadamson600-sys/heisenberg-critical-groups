"""Elaborate the manuscript comparison and inspect the proof dependency graph."""
import re

from verify import ALLOWED, run

names = {"Manuscript." + s for s in
         "graph_matches matrix_matches membership formulas group_matches exact_exponent trees".split()}
out = run("lake", "env", "lean", "verification/Manuscript.lean")
pairs = re.findall(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", out, re.M)
if {n for n, _ in pairs} != names or len(pairs) != len(names):
    raise SystemExit("Missing or duplicate manuscript report")
if any({s.strip() for s in axs.split(",")} - ALLOWED for _, axs in pairs):
    raise SystemExit("Unexpected axiom in manuscript check")
run("lake", "env", "lean", "--run", "scripts/Dependencies.lean")
print("All seven manuscript statements and both dependency checks passed.")
