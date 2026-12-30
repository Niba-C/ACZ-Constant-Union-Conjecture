#!/usr/bin/env python3
"""Reproduce the ACZ artifact in a fresh working tree. Python 3.9+, stdlib only."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
MODULE = "ACZ.CompleteLiteralAll"
LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MANIFEST = "6e82a13f159ec7625365cdb52319d47f9282c0e84a4fcdd04e5ff10be5ea32af"
DECLARATIONS = "591ce2189be040f55e34fade7b8637e11a5486e09034eac2efa90446bfc7f1b3"
EXPORT = "51b7d2afe010377f0bc0462e0bfd0bc43554bd08ffe4c9e9b56fbb447be5b169"
SIZE = (1967819, 103997658)
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
FORBIDDEN = re.compile(
    r"\b(sorry|admit|sorryAx|axiom|axioms|native_decide|trustCompiler|"
    r"ofReduceBool|ofReduceNat|unsafe|implemented_by|extern)\b"
)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def read(path):
    return path.read_text(encoding="utf-8")


def save(path, data):
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def sources(lean):
    sums = lean / "SHA256SUMS"
    require(sha(sums) == MANIFEST, "Unexpected lean/SHA256SUMS")
    files = {}
    for row in read(sums).splitlines():
        digest, rel = row.split("  ", 1)
        path = lean / rel
        require(sha(path) == digest, f"SHA-256 mismatch in {path}")
        files[rel] = digest
        if rel.endswith(".lean"):
            for i, line in enumerate(read(path).splitlines(), 1):
                # Deliberately conservative text scan, in addition to Lean's axiom reports.
                hit = FORBIDDEN.search(re.sub(r"^\s*#print\s+axioms\s+", "", line))
                require(not hit, f"Disallowed token at {rel}:{i}: {line.strip()}")
    actual = {p.relative_to(lean).as_posix() for p in (lean / "ACZ").rglob("*.lean")}
    actual.update(p.name for p in lean.glob("*.lean"))
    require(actual == {p for p in files if p.endswith(".lean")}, "Unlisted/missing Lean file")
    return files


def evidence():
    directory = ROOT / "evidence"
    listing = directory / "declarations.txt"
    require(sha(listing) == DECLARATIONS, "Unexpected declaration list or ordering")
    names = read(listing).splitlines()
    require(len(names) == len(set(names)) == 23, "Expected 23 distinct names")
    first = f"{EXPORT}  proof.ndjson"
    second = f"{EXPORT}  proof-repeat.ndjson"
    require(read(directory / "uncompressed-sha256.txt").splitlines() == [first],
            "Unexpected reference export hash")
    require(read(directory / "repeat-verification.txt").splitlines() == [first, second],
            "Unexpected repeat hash")
    require(read(directory / "export-size.txt").strip() ==
            f"{SIZE[0]} lines, {SIZE[1]} bytes (proof.ndjson)", "Unexpected reference size")
    return names


def audit(names, raw):
    """Match the two information messages to the two command lines per name."""
    messages = {}
    for row in raw.splitlines():
        if not row.strip():
            continue
        msg = json.loads(row)
        line = msg["pos"]["line"]
        require(msg["severity"] == "information" and line not in messages,
                f"Unexpected Lean diagnostic at line {line}: {msg['data']}")
        messages[line] = msg["data"].strip()
    reports = {}
    for i, name in enumerate(names):
        signature = messages.pop(2 + 2 * i, "")
        report = " ".join(messages.pop(3 + 2 * i, "").split())
        require(re.match(re.escape(name) + r"(?=\s|\.\{)", signature) and ":" in signature,
                f"Missing or unexpected signature for {name}")
        axioms = []
        if report != f"'{name}' does not depend on any axioms":
            match = re.fullmatch("'" + re.escape(name) + r"' depends on axioms: \[([^\]]+)\]", report)
            require(match, f"Missing or malformed axiom report for {name}: {report}")
            axioms = [item.strip() for item in match.group(1).split(",")]
            require(set(axioms) <= set(AXIOMS), f"Unpermitted axiom in {report}")
        reports[name] = {"signature": signature, "axioms": axioms}
    require(not messages, "Unexpected extra Lean messages")
    return reports


def export_info(path):
    with path.open("rb") as f:
        first = f.readline()
        meta = json.loads(first)["meta"]
        count = 1 + sum(chunk.count(b"\n") for chunk in iter(lambda: f.read(1024 * 1024), b""))
    return {"sha256": sha(path), "lines": count, "bytes": path.stat().st_size, "meta": meta}


def check_export(info):
    meta = info["meta"]
    require(meta["exporter"] == {"name": "lean4export", "version": "3.1.0"}
            and meta["format"]["version"] == "3.1.0"
            and meta["lean"]["version"] == "4.36.0"
            and meta["lean"]["githash"] == LEAN_COMMIT, "Unexpected export metadata")
    require((info["lines"], info["bytes"]) == SIZE and info["sha256"] == EXPORT,
            "Export differs from the archived reference. Inspect exports.json.")


def run_replay(args, out, result):
    lean = out / "lean"
    files = sources(ROOT / "lean")
    names = evidence()
    result.update(source_manifest=MANIFEST, files_checked=len(files), declarations=names)
    print(f"Verified {len(files)} input files and the ordered list of {len(names)} declarations.")
    if args.inputs_only:
        return
    for rel in [*files, "SHA256SUMS"]:
        dst = lean / rel
        dst.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(ROOT / "lean" / rel, dst)
    sources(lean)
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_PACKAGES_DIR",
                "LAKE_HOME", "ELAN_TOOLCHAIN", "GIT_DIR", "GIT_WORK_TREE"):
        env.pop(key, None)
    env["GIT_TERMINAL_PROMPT"] = "0"

    def run(label, *argv, stdin=None, stdout=None, cwd=lean):
        cmd = list(map(str, argv))
        log = out / (label + ".log")
        print(f"Running {label} ...", flush=True)
        with log.open("wb") as err:
            if stdout is None:
                proc = subprocess.run(cmd, cwd=cwd, env=env, input=stdin,
                                      stdout=err, stderr=subprocess.STDOUT)
            else:
                with stdout.open("wb") as data:
                    proc = subprocess.run(cmd, cwd=cwd, env=env, input=stdin,
                                          stdout=data, stderr=err)
        result["commands"].append({"cwd": str(cwd), "argv": cmd, "log": log.name,
                                   "exit": proc.returncode})
        require(proc.returncode == 0, f"{label} exited {proc.returncode}. See {log}")
        return log

    run("prefix", "lean", "--print-prefix", stdout=out / "prefix.txt")
    prefix = Path(read(out / "prefix.txt").strip())
    require(prefix.is_absolute(), "Expected an absolute path from lean --print-prefix")
    tools = {}
    binaries = ["lean", "lake"] + ([] if args.native_only else ["leanexport", "nanoda_bin", "con-ron"])
    result["binaries"] = {}
    for name in binaries:
        exe = prefix / "bin" / (name + (".exe" if os.name == "nt" else ""))
        require(exe.is_file(), f"Missing {exe}. Use the official Lean 4.36.0 distribution.")
        tools[name] = exe
        result["binaries"][name] = {"path": str(exe), "sha256": sha(exe)}
    env["PATH"] = os.pathsep.join([str(prefix / "bin"), env.get("PATH", "")])
    lake = tools["lake"]
    result["versions"] = {
        name: read(run(name + "-version", exe, "--version")).strip()
        for name, exe in [("git", "git"), ("lean", tools["lean"]), ("lake", lake)]
    }
    version = result["versions"]["lean"]
    require("Lean (version 4.36.0," in version and LEAN_COMMIT in version, "Wrong Lean build")
    deps = json.loads(read(lean / "lake-manifest.json"))
    if args.git_sources:
        for package in deps["packages"]:
            name = package["name"]
            dest = lean / deps["packagesDir"] / name
            run(name + "-clone", "git", "clone", "--no-hardlinks", "--no-checkout",
                args.git_sources.resolve() / name, dest)
            run(name + "-origin", "git", "remote", "set-url", "origin", package["url"], cwd=dest)
            run(name + "-checkout", "git", "checkout", "--detach", package["rev"], cwd=dest)
    if args.cache:
        modules = sorted({m for rel in files if rel.endswith(".lean")
                          for m in re.findall(r"^import (Mathlib(?:\.\w+)+)", read(lean / rel), re.M)})
        require(len(modules) == 32, "Unexpected set of direct Mathlib imports")
        run("mathlib-cache", lake, "exe", "cache", "get", *modules)
    run("build", lake, "build", "+" + MODULE)
    sources(lean)
    result["dependencies"] = {}
    for package in deps["packages"]:
        name = package["name"]
        cwd = lean / deps["packagesDir"] / name
        require((cwd / ".git").exists(), f"No Git checkout for {name}")
        rev = read(run(name + "-head", "git", "rev-parse", "--verify", "HEAD", cwd=cwd)).strip()
        require(rev == package["rev"], f"Wrong revision for {name}: {rev}")
        status = run(name + "-status", "git", "status", "--porcelain", "-uno", cwd=cwd)
        require(not read(status).strip(), f"Modified tracked files in {name}")
        result["dependencies"][name] = rev

    lines = ["import " + MODULE]
    for name in names:
        lines.extend(("#check " + name, "#print axioms " + name))
    src = ("\n".join(lines) + "\n").encode("utf-8")
    (out / "Audit.lean").write_bytes(src)
    raw = out / "lean.ndjson"
    run("audit", lake, "env", tools["lean"], "--json", "--stdin", stdin=src, stdout=raw)
    reports = audit(names, read(raw))
    save(out / "declarations.json", reports)
    result["declarations_checked"] = len(reports)
    if args.native_only:
        return

    banner = read(run("nanoda-help", tools["nanoda_bin"], "--help")).splitlines()[0]
    require(banner == "nanoda_bin 0.4.17", f"Unexpected Nanoda version: {banner}")
    result["versions"]["nanoda_bin"] = banner
    result["con_ron_release_pin"] = "0.1.0 @ cb54c9a4e5f604a678b0230f96b8358b9fd73c82"
    exports = {}
    for stem in ("proof", "proof-repeat"):
        output = out / (stem + ".ndjson")
        run(stem, lake, "env", tools["leanexport"], MODULE, "--", *names, stdout=output)
        exports[stem] = export_info(output)
        save(out / "exports.json", exports)
    require(exports["proof"] == exports["proof-repeat"], "Exports differ. See exports.json.")
    check_export(exports["proof"])
    result["export"] = exports["proof"]
    proof = out / "proof.ndjson"
    config = out / "nanoda.json"
    save(config, {"export_file_path": str(proof), "use_stdin": False,
                  "permitted_axioms": AXIOMS, "unpermitted_axiom_hard_error": True,
                  "nat_extension": True, "string_extension": True,
                  "print_success_message": True, "pp_to_stdout": True})
    nano = run("nanoda", tools["nanoda_bin"], config)
    require("Checked 18681 declarations with no errors" in read(nano).splitlines(),
            "Unexpected Nanoda report. See nanoda.log.")
    con = run("con-ron", tools["con-ron"], "--verified", "--jobs=2", proof)
    require("con-ron: accepted 17547 declarations (--verified)" in read(con).splitlines(),
            "Unexpected con-ron report. See con-ron.log.")
    require(sha(proof) == EXPORT, "Checker input changed during verification")
    result["accepted"] = {"nanoda": 18681, "con-ron --verified": 17547}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--inputs-only", action="store_true", help="Verify source and reference inputs only")
    modes.add_argument("--native-only", action="store_true", help="Stop after Lean's 23 declaration checks")
    parser.add_argument("--cache", action="store_true", help="Fetch mathlib's binary cache before building")
    parser.add_argument("--git-sources", type=Path, help="Clone fresh packages from a directory of named Git repositories")
    parser.add_argument("--out", type=Path, default=Path("replay-out"), help="New output directory")
    args = parser.parse_args()
    if (args.cache or args.git_sources) and args.inputs_only:
        parser.error("--cache/--git-sources do not apply to --inputs-only")
    out = args.out.resolve()
    if any(p == out or p in out.parents for p in (ROOT / "lean", ROOT / "evidence")):
        parser.error("Keep --out outside lean/ and evidence/")
    try:
        out.mkdir(parents=True, exist_ok=False)
    except OSError as exc:
        parser.error(f"Choose a new writable output directory. {exc}")
    mode = "inputs-only" if args.inputs_only else "native-only" if args.native_only else "full"
    result = {"mode": mode, "status": "FAILED", "started_utc": datetime.now(timezone.utc).isoformat(),
              "python": sys.version, "platform": platform.platform(), "commands": [],
              "script_sha256": sha(Path(__file__))}
    try:
        run_replay(args, out, result)
        result["status"] = "PASS"
    except (OSError, ValueError, KeyError, IndexError, TypeError, KeyboardInterrupt) as exc:
        result["error"] = str(exc) or type(exc).__name__
        print(f"FAILED ({mode}): {result['error']}", file=sys.stderr)
        return 1
    finally:
        result["finished_utc"] = datetime.now(timezone.utc).isoformat()
        result["output_sha256"] = {p.name: sha(p) for p in sorted(out.iterdir()) if p.is_file()}
        save(out / "report.json", result)
    print(f"PASS ({mode}) - {out / 'report.json'}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
