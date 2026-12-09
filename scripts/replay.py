#!/usr/bin/env python3
"""Run the Lean kernel replay in independent batches after lake build."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent


def plan():
    # Equal-depth modules cannot import one another. Keep large arithmetic
    # certificates apart so they can be processed in parallel.
    depths = {}
    def visit(mod):
        if mod in depths:
            return depths[mod]
        source = (ROOT / (mod.replace(".", "/") + ".lean")).read_text()
        inputs = re.findall(r"^import (Heisenberg\.\w+)", source, re.M)
        depths[mod] = 1 + max((visit(m) for m in inputs), default=0)
        return depths[mod]
    visit("Heisenberg")
    batches = {}
    for mod in sorted(depths):
        alone = re.search(r"(LayersCert\d+|NineteenSlice\d+|NineteenTransferData|AbelianPairing|GridSeven|TruncatedCosh|CyclicCertificates)$", mod)
        batches.setdefault((depths[mod], mod if alone else ""), []).append(mod)
    return sorted(batches.values(), key=lambda b: -sum(
        (ROOT / (x.replace(".", "/") + ".lean")).stat().st_size for x in b))


def check(batch):
    proc = subprocess.run(["lean", "--run", "scripts/Replay.lean", *batch],
        cwd=ROOT, env=dict(os.environ, LEAN_NUM_THREADS="1"), text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    match = re.fullmatch(r"Checked (\d+) declarations in (\d+) modules\.\s*", proc.stdout)
    if proc.returncode or not match or int(match[2]) != len(batch):
        raise RuntimeError(f"{batch}: exit {proc.returncode}\n{proc.stdout}")
    return int(match[1])


def main():
    batches = plan()
    count = 0
    modules = 0
    with ThreadPoolExecutor(max_workers=int(os.environ.get("REPLAY_JOBS","4"))) as pool:
        jobs = {pool.submit(check, batch):batch for batch in batches}
        for job in as_completed(jobs):
            batch = jobs[job]
            size = job.result()
            print(f"Checked {size} declarations in " + ", ".join(batch), flush=True)
            count += size
            modules += len(batch)
    print(f"Kernel replay completed successfully. {modules} modules and {count} declaration checks.")


if __name__ == "__main__":
    main()
