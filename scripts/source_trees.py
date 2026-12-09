"""Recreate Git tree IDs for dependency source directories, without a Git index."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat

ROOT = Path(__file__).resolve().parents[1]
EXPECTED = json.loads((ROOT / "verification/source-trees.json").read_text())


def object_digest(kind, data):
    return hashlib.sha1(kind + b" " + str(len(data)).encode() + b"\0" + data).digest()


def tree(path, ignored=()):
    items = []
    for p in path.iterdir():
        if p.name in ignored:
            continue
        st = p.lstat()
        name = os.fsencode(p.name)
        key = name
        if stat.S_ISLNK(st.st_mode):
            mode = b"120000"
            digest = object_digest(b"blob", os.fsencode(os.readlink(p)))
        elif stat.S_ISDIR(st.st_mode):
            mode = b"40000"
            key += b"/"
            digest = tree(p)
            if digest is None:
                continue
        elif stat.S_ISREG(st.st_mode):
            mode = b"100755" if st.st_mode & stat.S_IXUSR else b"100644"
            digest = object_digest(b"blob", p.read_bytes())
        else:
            raise ValueError("unexpected file type")
        items.append((key, mode + b" " + name + b"\0" + digest))
    if not items:
        return None
    return object_digest(b"tree", b"".join(item[1] for item in sorted(items)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sources", nargs="*", metavar="NAME=DIRECTORY",
                        help="default: all nine Lake dependencies in .lake/packages")
    args = parser.parse_args()
    pkgs = json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
    refs = {p["name"]: p["rev"] for p in pkgs}
    if refs != {k: v["revision"] for k, v in EXPECTED.items() if k != "lean4"}:
        raise SystemExit("Dependency manifest mismatch")
    paths = ({k: Path(v) for k, v in (s.split("=", 1) for s in args.sources)}
             if args.sources else {name: ROOT / ".lake/packages" / name for name in refs})
    failures = []
    for name, path in sorted(paths.items()):
        ignored = {".git", ".lake"}
        if name == "lean4":
            ignored.add("build")
        digest = tree(path, ignored).hex()
        ok = digest == EXPECTED[name]["tree"]
        print(f"{name} {digest} {'OK' if ok else 'MISMATCH'}", flush=True)
        if not ok:
            failures.append(name)
    if failures:
        raise SystemExit("Source tree mismatch: " + ", ".join(failures))


if __name__ == "__main__":
    main()
