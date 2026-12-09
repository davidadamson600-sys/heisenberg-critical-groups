"""Repack the checked inventory with fixed member metadata. Run from a clean release."""
from hashlib import sha256
from pathlib import Path
import sys
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo
from preflight import ROOT, hashes

STEM = "heisenberg-critical-groups-v1.0.0"


def main():
    hashes()
    target = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else ROOT.parent / (STEM + ".zip")
    if target.is_relative_to(ROOT):
        raise SystemExit("Choose an output outside the release directory")
    paths = [line[66:] for line in (ROOT / "SHA256SUMS").read_text().splitlines()]
    paths.append("SHA256SUMS")
    with ZipFile(target, "x") as z:
        for rel in sorted(paths):
            info = ZipInfo(STEM + "/" + rel, date_time=(2026, 12, 9, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            info.extra = b""
            info.comment = b""
            z.writestr(info, (ROOT / rel).read_bytes(), compress_type=ZIP_DEFLATED, compresslevel=9)
    with ZipFile(target) as z:
        if z.testzip() is not None or len(z.infolist()) != len(paths):
            raise SystemExit("ZIP test failed")
    print(f"{sha256(target.read_bytes()).hexdigest()}  {target.name}")


if __name__ == "__main__":
    main()
