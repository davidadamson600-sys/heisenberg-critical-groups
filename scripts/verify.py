#!/usr/bin/env python3
"""Build, independently elaborate the main file, and check the printed axiom lists."""
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(*command):
    print("$ " + " ".join(command), flush=True)
    result = subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    return result.stdout


def main():
    run("lean", "--version")
    run("lake", "--version")
    run("lake", "build")
    run("lake", "env", "lean", "Heisenberg/Main.lean")
    report = run("lake", "env", "lean", "Heisenberg/Audit.lean")
    expected = set(re.findall(r"^#print axioms (\S+)", (ROOT / "Heisenberg/Audit.lean").read_text(), re.M))
    seen = set()
    pattern = r"'([^\n]+?)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
    for name, text in re.findall(pattern, report):
        dependencies = {x.strip() for x in text.split(",") if x.strip()}
        if extra := dependencies - ALLOWED:
            sys.exit(f"{name} uses unexpected axioms {sorted(extra)}")
        seen.add(name)
    if seen != expected:
        sys.exit(f"Unexpected or missing axiom reports {sorted(seen ^ expected)}")
    print(f"Checked the axiom reports for {len(seen)} declarations.")


if __name__ == "__main__":
    main()
