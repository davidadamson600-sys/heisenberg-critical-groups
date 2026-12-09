"""Optional. Fetch only Mathlib imports used by this project and their dependencies."""
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parents[1]
mods = {m for p in (root / "Heisenberg").glob("*.lean")
        for m in re.findall(r"^import (Mathlib(?:\.\w+)+)\s*$", p.read_text(), re.M)}
if not mods:
    raise SystemExit("No direct Mathlib imports found")
print(f"Requesting the cache for {len(mods)} direct Mathlib imports.", flush=True)
subprocess.run(["lake", "exe", "cache", "get", *sorted(mods)], check=True, cwd=root)
