# Exact cross-intersection and the constant-union conjecture

**Shaohang Ni** · Research preprint

[Read the paper](paper/Exact-Cross-Intersection-and-Constant-Union.pdf) · [Formal verification supplement](supplement/Verification-Supplement.pdf) · [Lean proofs](lean/ACZ) · [Reproduction guide](REPLAY.md)

For two set families on the same finite ground set, suppose every set in the first family has the same union size with every set in the second. The paper determines the largest product of the two family sizes for every feasible parameter and describes all pairs attaining it. Complementation gives the equivalent formulation with a fixed intersection size.

## Paper and proof

| Material | Contents |
| --- | --- |
| [Paper source](paper/Exact-Cross-Intersection-and-Constant-Union.tex) | Theorems 1.1–1.3 and Corollary 1.4, with proofs |
| [Supplement source](supplement/Verification-Supplement.tex) | Correspondence between the article and the 23 exported declarations |
| [Source statements](supplement/Source-statements.txt) | Lean statements with file names and line numbers |
| [Verification record](records/Verification.md) | Build logs, axiom lists, proof export digests and independent kernel checks |
| [Finite checks](checks/extrema.csv) | All 45 feasible parameter pairs through eight elements |

The paper and supplement cite the [original Lean revision](https://github.com/Niba-C/ACZ-Constant-Union-Conjecture/tree/7f61abbc97487f7edd27b102deced9a6806cf57c/lean). Those proof inputs are unchanged. The PDFs linked above contain the revised exposition. The supplement gives the full name of the declaration for Lemma 3.1, [`ACZ.Rigidity.affine_rigidity`](lean/ACZ/Rigidity.lean#L213). The previous supplement's historical notes remain in `supplement/verification-history.tex`.

## Reproduce the results

Run the following from a fresh checkout with Python 3.10 or later. The first command checks the files against the repository manifest. On macOS use `shasum -a 256 -c MANIFEST.sha256`.

```sh
sha256sum -c MANIFEST.sha256
python3 tools/replay.py --inputs-only --out input-check
python3 checks/finite.py > reproduced.csv
cmp checks/extrema.csv reproduced.csv
```

The input check and finite enumeration run offline. For a full Lean build and external checks with Nanoda and con-ron, follow [REPLAY.md](REPLAY.md). The driver regenerates the 103,997,658-byte proof export and checks its digest against the [reference](evidence/uncompressed-sha256.txt).

Both TeX documents compile independently with pdfLaTeX. Each contains its own references.

## Contributions and status

Shaohang Ni initiated and coordinated the project. AI systems carried out most of the proof development, Lean formalization, review and drafting. Section 7 of the paper details these contributions and author responsibility. This preprint makes no claim of journal peer review, independent human verification of the full proof or global priority.
