#!/usr/bin/env python3
"""Optional shallow preparation of the nine input repositories for replay.py."""
import argparse
from pathlib import Path
import hashlib
import json
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("destination", type=Path, help="new directory, outside lean/ and evidence/")
    dest = p.parse_args().destination.resolve()
    if any(t == dest or t in dest.parents for t in (ROOT / "lean", ROOT / "evidence")):
        p.error("Choose a new directory outside lean/ and evidence/")
    sums = (ROOT / "lean" / "SHA256SUMS").read_bytes()
    if hashlib.sha256(sums).hexdigest() != "6e82a13f159ec7625365cdb52319d47f9282c0e84a4fcdd04e5ff10be5ea32af":
        p.error("Unexpected input manifest")
    data = (ROOT / "lean" / "lake-manifest.json").read_bytes()
    if (hashlib.sha256(data).hexdigest() + "  lake-manifest.json") not in sums.decode().splitlines():
        p.error("Unexpected Lake dependency manifest")
    dest.mkdir(parents=True, exist_ok=False)
    for pkg in json.loads(data)["packages"]:
        name, url, rev = pkg["name"], pkg["url"], pkg["rev"]
        path = dest / name
        path.mkdir()
        for args in (["init", "-q"], ["remote", "add", "origin", url],
                     ["fetch", "-q", "--depth=1", "origin", rev],
                     ["checkout", "-q", "--detach", rev]):
            subprocess.run(["git", *args], cwd=path, check=True)
        actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()
        if actual != rev:
            raise SystemExit("Wrong revision for " + name)
        print(name, actual, url, flush=True)


if __name__ == "__main__":
    main()
