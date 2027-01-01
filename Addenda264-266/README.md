# R²D · Enclosing multiplicity and the Ising model

Josh E. Baker · January 1, 2027 · Author-approved canon publication

## Manuscripts

| Addendum | Manuscript | Theorems and lemmas by source module |
| --- | --- | ---: |
| 264 | [What Makes Two Replacements Interact?](addenda/addendum-264-what-makes-two-replacements-interact.md) | 34 |
| 265 | [The Ising Hamiltonian from Enclosing Multiplicity](addenda/addendum-265-the-ising-hamiltonian-from-enclosing-multiplicity.md) | 49 |
| 266 | [The Arithmetic of Enclosing Multiplicity](addenda/addendum-266-the-arithmetic-of-enclosing-multiplicity.md) | 69 |

[Lean theorem index](THEOREMS.md) · [Proof guide](PROOFS.md) · [Axiom audit](verification/axioms.log) · [Checksums](SHA256SUMS)

The enclosing comparison specifies what counts as one completion. The manuscripts distinguish preservation under continuation, dependence of relative counts and admissible changes of state. In 265 the graph is supplied. On a triangle-free graph, absence of conditional dependence across nonedges is equivalent to a pair factorization. Uniformity and degree six give the cubic formulas. The dimensional calibration and the choice of geometry remain separate inputs.

The coefficients and the pressure in 266 are those of [Li, Li, Qi and Sun](https://arxiv.org/abs/2612.31314v1). The paper gives an R²D reading, written derivations and a separate coefficient calculation. This package contains no upstream Lean dependency. The scope of the new formal work is itemized in [PROOFS.md](PROOFS.md).

## Reproduce the checks

Use Lean 4.19.0 with Lake and Python 3.10 or later. The selected Lean toolchain must be available locally or downloadable through elan. The project uses the Lean standard library. The numerical programs use the Python standard library. Keep assertions enabled.

Run these from the Addenda264-266 directory. The first command performs a fresh build, prints the statements and axiom dependencies to the verification folder, checks the Lean certificate source against both local CSV files and runs the short examples. The second also recomputes the rooted series through order twelve and compares it to the included rows. It can take several minutes.

```sh
python3 verify.py
python3 verify.py --full
```

For Lean alone, run the following in this same directory.

```sh
lake build
lake env lean Statements.lean
lake env lean Audit.lean
```

The clean build passed with **152 public theorem declarations** across 13 modules. This count includes supporting lemmas and the 24 row and size certificates. Two private helper proofs are excluded from the count. The full dependency audit of the public results uses only ordinary Lean foundations from the set `propext`, `Quot.sound` and `Classical.choice`. No proof placeholders or externally supplied proof axioms occur. Explicit structure laws and theorem hypotheses can be inspected in the sources and the statement log.

## Independent comparison

The [pinned upstream data](https://github.com/DavetheSlayer/3d-ising-formalization-evidence/blob/3c6e9293e33e4cb5f704ebbdc4cbae9515d0adb4/data/b_nk_n1_to_34.csv) were read only after computing the R²D rows. All 168 signed integer entries at orders 1 through 12 matched. The upstream CSV is not bundled. To repeat the external comparison, use the following commands.

```sh
curl --fail --location 'https://raw.githubusercontent.com/DavetheSlayer/3d-ising-formalization-evidence/3c6e9293e33e4cb5f704ebbdc4cbae9515d0adb4/data/b_nk_n1_to_34.csv' --output authors.csv
python3 verify.py --reference authors.csv
```

The upstream CSV used in this check had Git blob ID `41997b5f8b1925b51b7204619d3f06a404c7ef81` and SHA-256 `0d96202bbdc5ed90d2a3b55c3bda7b519380f7eed95b51a73ca820c3696310e5`.

- [pressure.py](checks/pressure.py) uses exact arithmetic on the rooted simple cubic lattice and calculates the density coefficients before any table lookup. It also checks the square, the cube, the four-cycle and the square-face counterexample.
- [density.csv](checks/density.csv) holds the coefficients of the marked fraction. [computed12.csv](checks/computed12.csv) holds the resulting pressure polynomial coefficients. Indices start at power zero within each row.
- [rows.py](checks/rows.py) generates [Rows.lean](R2D/Rows.lean) from these two local files. Lean multiplies the proposed answers back out and compares coefficient lists in the kernel.
- [examples.py](checks/examples.py) enumerates the additional common-reading, group, periodic pair and local filter examples.

The [original comparison log](verification/authors-comparison.log) and [rerun](verification/rerun.log) record the two external checks. The coefficients test the finite calculation. The pressure truncation error is addressed separately in §266.7.

## Authorship and scope

Josh E. Baker authored the software. Josh E. Baker and Julie A. Ellsworth authored the [R²D canon](https://r2dscience.github.io/r2d-canon-publication/). Part I governs primitive definitions. The three Markdown files reproduce the approved addenda. AI assisted with drafting, formalization and testing. See the [rights notice](LICENSE).
