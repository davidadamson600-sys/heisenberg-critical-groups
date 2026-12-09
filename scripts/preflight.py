"""Static guardrails. The Lean kernel and the axiom checks remain authoritative."""
import hashlib
import json
from pathlib import Path
import re
import sys

from make_audit import declarations, reachable

ROOT = Path(__file__).resolve().parent.parent
MAIN = """classification classificationEquiv uniform_classification multiplicities_unique
no_higher_factor primary_exponent primary_annihilated isomorphic_iff_exceptional
exceptional_pair exceptional_count exceptional_19 exceptional_residues
exceptional_iff_square next_vanishes_iff_19 multiplicities_19
spanning_tree_valuation spanning_tree_closed_formula primary_card_tree_part
mem_primary_iff_order graphTwistIso connected degree_six Kirchhoff.undirected_matrix_tree""".split()


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def hashes():
    records = (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    listed = set()
    for line in records:
        digest, name = line.split("  ", 1)
        path = ROOT / name
        require(not path.is_symlink() and path.is_file() and path.resolve().is_relative_to(ROOT),
                "Missing or unsafe path " + name)
        require(name not in listed, "Repeated path " + name)
        require(hashlib.sha256(path.read_bytes()).hexdigest() == digest, "Hash mismatch " + name)
        listed.add(name)
    actual = {str(p.relative_to(ROOT).as_posix()) for p in ROOT.rglob("*")
              if p.is_file() and p.relative_to(ROOT).parts[0] not in
              {".lake", ".git", "SHA256SUMS"} and "__pycache__" not in p.parts}
    require(listed == actual, "Manifest inventory mismatch " + repr(sorted(listed ^ actual)))
    print(f"Verified {len(listed)} files against SHA256SUMS.")


def main():
    if "--hashes" in sys.argv:
        hashes()
    require((ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.19.0",
            "Unexpected Lean version")
    deps = json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
    pins = json.loads((ROOT / "verification/source-trees.json").read_text())
    require(len(deps) == len(pins)-1 == 9, "Unexpected dependency set")
    for p in deps:
        ref = pins[p["name"]]
        require(p["type"] == "git" and re.fullmatch("[a-f0-9]{40}", p["rev"]) and
                p["rev"] == ref["revision"] and p["url"] == ref["repository"],
                "Unpinned dependency " + p["name"])
    files = sorted((ROOT / "Heisenberg").rglob("*.lean"))
    proof_files = [ROOT / "Heisenberg.lean", *files, ROOT / "verification/Manuscript.lean"]
    drivers = sorted((ROOT / "scripts").glob("*.lean"))
    blocked = re.compile(r"\b(?:sorry|admit|sorryAx|mkSorry|native_decide|ofReduceBool|ofReduceNat|"
                         r"reduceBool|reduceNat|implemented_by|extern|unsafe|partial|opaque|"
                         r"run_tac|run_cmd|by_elab|elab|elab_rules|macro|macro_rules|syntax|"
                         r"initialize|builtin_initialize)\b|#(?:eval|run|guard_msgs)\b")
    for source in proof_files + drivers:
        s = source.read_text(encoding="utf-8")
        for rx in (blocked, re.compile(r"(?m)^\s*(?:(?:private|protected|noncomputable)\s+)*"
                                       r"(?:axiom|axioms|constant|constants)\b")):
            m = rx.search(s)
            require(m is None, f"Blocked Lean construct in {source.name}: {m}")
        if source in proof_files:
            require(not re.search(r"\baxiom\b", s), "Axiom keyword in " + source.name)
        for opt in re.findall(r"\bset_option\s+(\S+)", s):
            require(opt in {"maxRecDepth", "maxHeartbeats", "synthInstance.maxHeartbeats",
                            "exponentiation.threshold", "linter.unusedSectionVars",
                            "linter.unnecessarySeqFocus"}, "Unexpected option " + opt)
    closure = reachable()
    require(set(closure) | {"Audit"} == {p.stem for p in files}, "Unexpected proof modules")
    require((ROOT / "Heisenberg.lean").read_text().strip() == "import Heisenberg.Main",
            "Unexpected root module")
    expected = set()
    for mod in closure:
        expected.update(declarations(ROOT / "Heisenberg" / (mod + ".lean")))
    audit = (ROOT / "Heisenberg/Audit.lean").read_text()
    regenerated = "import Heisenberg.Main\n\n" + "".join(
        f"#print axioms {name}\n" for name in sorted(expected))
    require(audit == regenerated, "Axiom report list is stale")
    require(len(expected) >= 1718, "Short audit")
    for name in MAIN:
        require("Heisenberg." + name in expected, "Missing main declaration " + name)
    print(f"Scanned {len(proof_files)+len(drivers)} Lean files. "
          f"Checked {len(expected)} audit commands, including {len(MAIN)} required results.")
    print("Lean toolchain declaration and nine dependency pins checked.")


if __name__ == "__main__":
    main()
