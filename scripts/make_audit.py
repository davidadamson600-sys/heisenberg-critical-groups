#!/usr/bin/env python3
"""Generate a literal #print axioms command for each public result in the project."""
import re
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent
DIR = ROOT / "Heisenberg"

def reachable():
    seen = set()
    todo = ["Main"]
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        code = (DIR / (name + ".lean")).read_text()
        todo.extend(re.findall(r"^import Heisenberg\.([A-Za-z0-9_]+)", code, re.M))
    return sorted(seen)

def declarations(path):
    stack = []
    text = re.sub(r"/-.*?-/", "", path.read_text(), flags=re.S)
    for s in text.splitlines():
        op = re.match(r"^(?:noncomputable )?(namespace|section|end)(?:\s+([\w.']+))?\s*$", s)
        if op:
            kind, name = op.groups()
            if kind == "end":
                if not stack:
                    raise ValueError((path, s))
                stack.pop()
            else:
                stack.append(name if kind == "namespace" else "")
            continue
        match = re.match(r"^(?:@\[[^\]]+\]\s+)?(?:(?:noncomputable|protected)\s+)*(?:theorem|lemma|def|abbrev)\s+([^\s{(:]+)",s)
        if match:
            name = match.group(1)
            yield name[7:] if name.startswith("_root_.") else ".".join(x for x in stack + [name] if x)

if __name__ == "__main__":
    names = set()
    files = reachable()
    for f in files:
        names.update(declarations(DIR / (f + ".lean")))
    (DIR / "Audit.lean").write_text("import Heisenberg.Main\n\n" + "".join(f"#print axioms {x}\n" for x in sorted(names)))
    print(f"Generated {len(names)} checks across {len(files)} modules.")
