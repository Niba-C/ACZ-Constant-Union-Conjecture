# Exact cross-intersection and the constant-union conjecture
Research preprint and reproducibility artifact. The manuscript credits
Shaohang Ni as project initiator and coordinator and describes AI contribution.
The original 1989 ACZ conjecture is proved for every feasible parameter; the
explicit block equality characterization is formalized in both directions.

Read the PDF in paper/ and verification supplement. This repository is not a
peer-reviewed publication and does not claim global priority. The repository does not constitute a journal submission.

## Reproduce
Install the pinned Lean toolchain, Lake, Git, and Python 3. Then:
```sh
cd lean
shasum -a 256 -c SHA256SUMS
lake build +ACZ.CompleteLiteralAll
```
The initial dependency fetch may take time. The integrated native target passed 3645
jobs; standard axiom reports only. To repeat the exact independent export and checks
with Leanexport, Nanoda and con-ron on PATH:
```sh
sh scripts/check-external.sh ACZ.CompleteLiteralAll evidence-replay $(cat ../evidence/declarations.txt)
```
The 23 named final declarations were accepted by strict Nanoda (18681 declarations)
and con-ron --verified (17547). Export SHA256 is in evidence/uncompressed-sha256.txt.
The two exports were byte-identical. The raw export is reproducible locally and
preserved in the private evidence archive; it is omitted here for compactness.
