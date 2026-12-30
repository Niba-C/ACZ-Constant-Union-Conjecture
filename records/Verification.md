# Verification of the ACZ formalization

The proof inputs are identical to the [pinned Lean source](https://github.com/Niba-C/ACZ-Constant-Union-Conjecture/tree/7f61abbc97487f7edd27b102deced9a6806cf57c/lean). [REPLAY.md](../REPLAY.md) gives the tool versions, installation steps and reproduction commands.

## Two Linux builds on 30 December 2026

Each run started from a fresh ACZ working directory with nine dependencies at the locked revisions. The second run compiled the required dependency modules from source without using the Mathlib binary cache. Both used the official Lean 4.36.0 toolchain.

| Run | Lake jobs | Declarations and axioms | External checks | Exports |
| --- | ---: | --- | --- | --- |
| [Mathlib cache](linux-cache/build.log) | 3,645 | [23 statements](linux-cache/declarations.json) · [All project constants](linux-cache/all.tsv) | [Nanoda](linux-cache/nanoda.log) · [con-ron](linux-cache/con-ron.log) | [Two digests](linux-cache/exports.json) |
| [From source](linux-source/build.log) | 3,652 | [23 statements](linux-source/declarations.json) · [All project constants](linux-source/all.tsv) | [Nanoda](linux-source/nanoda.log) · [con-ron](linux-source/con-ron.log) | [Two digests](linux-source/exports.json) |

The [source locations](lookup.log) follow the [export order](../evidence/declarations.txt). Both runs reported the same 23 types and axiom lists. Each project-wide audit covered 1,100 constants in 55 modules, including 907 theorem records with generated auxiliaries. The combined axiom list was `propext`, `Classical.choice` and `Quot.sound`.

The external checkers read the dependencies of the 23 selected declarations. For example, the Lean source combines the two parts of Lemma 3.1 in [`ACZ.Rigidity.affine_rigidity`](../lean/ACZ/Rigidity.lean#L213). The proof export contains `ACZ.Rigidity.affine_coefficients_unit` and `ACZ.Rigidity.affine_binary_canonical` individually. The combined declaration appears in the project-wide audit.

The four exports had the same [SHA-256 digest](../evidence/uncompressed-sha256.txt). For each build, Nanoda checked 18,681 declarations and con-ron accepted 17,547 in verified mode. Their counting conventions differ. The historical files under [evidence](../evidence) record an earlier run. The [reproduction guide](../REPLAY.md) explains the historical Nanoda printing diagnostic.

## Finite enumeration

The [enumerator](../checks/finite.py) and [results](../checks/extrema.csv) cover every feasible parameter pair on zero to eight labelled elements. The search found 114,927 ordered maximizing pairs. All agreed with the block models and the numerical formulas. Section 5 of the [supplement](../supplement/Verification-Supplement.pdf) describes the algorithm and its scope.
