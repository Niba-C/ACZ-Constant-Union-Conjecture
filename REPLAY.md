# Replaying the 23 ACZ declarations

Run the following commands from the directory containing `lean/`, `evidence/`
and `tools/`. Use Python 3.9 or later (standard library only). The first check
needs neither Lean nor network access.

```sh
python3 tools/replay.py --inputs-only --out input-check
```

## Reproduce from a new project

Install Git and [Elan](https://github.com/leanprover/elan) and expose
Elan's binaries on PATH. Alternatively, unpack the [official distribution](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
and put its `bin` first on PATH. In that case skip the Elan line below.
Use LF line endings. Allow space for the toolchain, dependency sources,
build products, and two 104 MB exports. The recorded full runs used Linux
x86-64. The Python scripts use the standard library only.

The following uses shallow Git checkouts to avoid fetching full package
histories. `fetch_pins.py` reads the frozen lock file and retains exactly
one revision of each named dependency in a **new** directory. The driver
then clones from those Git objects without copying build products. It
restores each original remote and checks out the locked revision.

```sh
elan toolchain install leanprover/lean4:v4.36.0
python3 tools/fetch_pins.py pinned-sources
python3 tools/replay.py --git-sources pinned-sources --cache --out full-run
```

A successful full replay exits with code 0 and prints `PASS (full)`.
Each run requires a **new** output directory. The script copies only the
manifest and its 59 listed files into `<out>/lean/`, leaving the supplied
sources and evidence untouched. Without `--git-sources`, Lake fetches
the dependencies itself. Avoid `lake update` on the artifact.

The `--cache` option calls [mathlib's cache tool](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Cache/README.md)
on the 32 directly imported Mathlib modules. It retrieves the transitive
dependencies but no ACZ products. For a run without the Mathlib binary
cache, use the same Git inputs and a fresh directory. This compiles the
required dependency modules and ACZ using the official Lean toolchain.

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 python3 tools/replay.py \
    --git-sources pinned-sources --out source-run
```

### All project constants

After a build, the following command inspects every constant recorded in
the 55 ACZ modules loaded by the target. It verifies the transitive axiom
allowlist even for constants outside the 23 named proofs. It runs on an
already built environment. Run the command below from the package root.
Check the exit status and the final `PASS` line.

```sh
(cd full-run/lean && lake env lean ../../tools/AuditAll.lean) > all.tsv
tail -1 all.tsv
```

The recorded modules contain 1,100 constants, 907 tagged as theorem
records, including auxiliaries. They are not 907 independent mathematical
results. Use `records/linux-cache/all.tsv` for comparison.

For the Lean checks alone, use the following command. This mode skips both
exports and both external checkers.

```sh
python3 tools/replay.py --native-only --git-sources pinned-sources --out lean-run
```

## Reading the results

- **Inputs.** The script pins the digest of `lean/SHA256SUMS`, verifies each
  entry, scans all 55 Lean files for proof placeholders and selected sensitive
  tokens, and checks the ordered names, export hashes and size in `evidence/`.
  The token scan is a conservative text check that also sees comments.
- **Lean.** The script runs `lake build +ACZ.CompleteLiteralAll`, rechecks
  source hashes and compares all nine package HEADs with `lake-manifest.json`.
  It rejects tracked changes. `Audit.lean` issues one `#check` and one
  `#print axioms` per name. `declarations.json` pairs the resulting types with
  axiom lists, each restricted to a subset of `propext`, `Classical.choice`
  and `Quot.sound`. Inspect those types when comparing with the paper.
- **Full replay.** Both exports must match each other and the reference
  SHA-256 in `evidence/uncompressed-sha256.txt` (1,967,819 lines,
  103,997,658 bytes each). Both checkers read the first export. Nanoda must
  report 18,681 declarations without errors. The verified con-ron command
  must accept 17,547. Each checker counts declarations in its own way.
- **Diagnostics.** Read `<out>/report.json` for the mode, status, commands,
  versions, executable digests and hashes of top-level output files.
  Inspect `build.log`, `lean.ndjson`, `exports.json`, `nanoda.log` or
  `con-ron.log` at the first failure. Logs and generated configuration can
  contain local paths. A differing export hash fails exact reproduction
  before external checking, even if the native declarations passed.

## Tool provenance

Use the binaries under the pinned toolchain's `bin/`. The script discovers
that directory from `lean --print-prefix` inside its fresh project. The
[Lean 4.36.0 build](https://github.com/leanprover/lean4/blob/v4.36.0/src/CMakeLists.txt)
includes the [leanexport executable](https://github.com/leanprover/lean4/blob/v4.36.0/src/LeanExport.lean)
and pins the two Rust projects below. No separate exporter checkout is
needed. If a binary is missing from a custom build, use the official
distribution or run the native checks only.

| Program | Expected version and source |
| --- | --- |
| Lean | [4.36.0, commit 611c117b](https://github.com/leanprover/lean4/commit/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) |
| leanexport | [lean4export and format 3.1.0](https://github.com/leanprover/lean4/blob/v4.36.0/src/LeanExport/Basic.lean), read from the NDJSON header |
| nanoda_bin | [0.4.17](https://github.com/ammkrn/nanoda_lib/blob/4c544ed4099c8227f07d5de77ad1e69fb0740a27/Cargo.toml), checked via `--help` |
| con-ron | [0.1.0](https://github.com/leanprover/con-ron/blob/cb54c9a4e5f604a678b0230f96b8358b9fd73c82/crates/con-ron/Cargo.toml), from the release pin. The script records its binary digest and uses [`--verified --jobs=2`](https://github.com/leanprover/con-ron/blob/cb54c9a4e5f604a678b0230f96b8358b9fd73c82/crates/con-ron/src/bin/con-ron.rs). |

The historical Nanoda log includes an axiom printing diagnostic.
The new [configuration](https://github.com/ammkrn/nanoda_lib/blob/4c544ed4099c8227f07d5de77ad1e69fb0740a27/README.md#configuration-options)
sets `pp_to_stdout` to true to supply a printing destination. It keeps
`unpermitted_axiom_hard_error` enabled and permits only the three axioms
above. The original `lean/scripts/check-external.sh` is preserved.

## Original command sequence

This is also a fallback if parsing a Lean diagnostic in the new driver
fails. Work on a fresh copy, without any previous ACZ build products.
From the package root, on a POSIX shell with the pinned toolchain installed,
use the following. In this example `sha256sum -c` can be replaced by
`shasum -a 256 -c` on macOS. Choose an unused export directory.

```sh
set -eu
cd lean
sha256sum -c SHA256SUMS
prefix=$(lean --print-prefix)
export PATH="$prefix/bin:$PATH"
lean --version
lake --version
lake build +ACZ.CompleteLiteralAll
lake env lean ../tools/Audit.lean
test ! -e ../raw-replay
sh scripts/check-external.sh ACZ.CompleteLiteralAll ../raw-replay \
    $(cat ../evidence/declarations.txt)
(cd ../raw-replay && sha256sum -c ../evidence/uncompressed-sha256.txt)
```

The ordered declaration file contains one whitespace-free identifier per
line. The shell expansion passes all 23 names as separate arguments.
`tools/Audit.lean` is a convenience file generated from that same list
in this revision. Inspect each type and each printed axiom set.
The shell checker uses the original configuration, which may report the
printing diagnostic described above. To repeat with an explicit output
destination, run these commands while still in `lean/`.

```sh
python3 - <<'PY'
import json
from pathlib import Path
p = Path("../raw-replay/nanoda.json")
cfg = json.loads(p.read_text())
cfg["pp_to_stdout"] = True
p.with_name("nanoda-stdout.json").write_text(json.dumps(cfg) + "\n")
PY
nanoda_bin ../raw-replay/nanoda-stdout.json
```

To inspect the exact source locations for the exported declarations,
consult `supplement/Source-statements.txt` and `records/lookup.log`.
The original checker script, the standalone Lean audit files, input-only
mode and full mode were run on Linux. Native-only mode takes the same path
through the Lean audit and stops there.

For the recorded build logs, declaration types and external checks, see
[the verification record](records/Verification.md). The full driver generates
new logs and a local configuration for each run.
