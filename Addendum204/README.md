# R²D Addendum 204 — When Can the Ones Be Replaced Separately?

**Josh E. Baker · December 24, 2026 · Revised December 25, 2026 · Author-approved for canon publication**

The same six separate into four and two. A change of reference can give five and one or one and five. Open [Which signs survive?](text/R2D-Which-Signs-Survive.html) locally and reverse either mark. The example uses signed planar marks to distinguish common reversal from two independent reversals.

## Reading the addendum

- [Canon manuscript](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-204-when-can-the-ones-be-replaced-separately.html)
- [Editable Markdown](text/addendum-204-when-can-the-ones-be-replaced-separately.md)
- [Proof index and scope](PROOFS.md)
- [Lean imports](R2D204.lean)
- [Build and test results](verification/run.txt)
- [Axiom audit](verification/axioms.txt)

Theorems 204.1–204.3, 204.5 and 204.6 are formalized. For Theorem 204.4 the same six can give both four and two and five and one, yet a third comparison distinguishes the readings. [OneMore.four_way](R2D204/OneMore.lean) proves the equivalence from the real comparison space in (204.26). [OneMore.one_more](R2D204/OneMore.lean) derives the dimension, Hopf representation and full unit coverage from one such distinction and the oblique count identities. The [proof index](PROOFS.md) identifies where the manuscript joins the preceding group and coordinate results.

## Reproducing the checks

Use Lean 4.19.0, Lake, Git and Python 3.10 or later. The toolchain and mathlib revision are pinned. This source package omits the Lean distribution, third-party packages and compiled caches. From the unpacked Addendum204 directory, with Lean installed through elan, run

```sh
lake exe cache get
python3 verify.py
```

The first command fetches mathlib build artifacts. Network access is needed to obtain missing dependencies. If a matching dependency cache is already available, run the second command directly. The verifier builds with warnings treated as errors, checks the mathlib revision, runs 15 Lean examples, audits every named theorem and runs two independent Python programs. The Python programs use the standard library.

To run the Lean steps individually, use

```sh
lake --wfail build R2D204
lake env lean -DwarningAsError=true Tests.lean
lake env lean -DwarningAsError=true Audit.lean
```

The checked source contains 203 named theorem declarations. Of these, 197 belong to the new development and six are reused from Addendum 195. This count includes intermediate lemmas and examples expressed as theorems. The 15 anonymous regression examples are counted separately. The only dependencies reported across the audit are Lean’s standard `propext`, `Classical.choice` and `Quot.sound`.

## Independent checks

[checks.py](checks.py) exhausts the specified finite cases on cyclic groups of orders 2 through 6, the product of two groups of order 2 and the permutation group on three objects. Each test is compared to a separately computed direct product condition.

| Domain | Cases | Direct products | Disagreements |
|:---|---:|---:|---:|
| Ordered pairs of count functions into {0, 1, 2} with exact joint zero | 70,728 | 244 | 0 |
| Ordered pairs of repeatable maps satisfying (204.10) | 6,386 | 22 | 0 |

The same program checks the opening sign example, 14,640 rational calculations on nonzero pairs of planar marks and 456 denominator powers. [shell_checks.py](shell_checks.py) adds 28,560 signed pairs, 314,160 tests at different reference angles and 42,924 pairs of cyclic reference marks. Its last table illustrates numerical convergence of the shell counts. Only that table uses floating point approximations.

For each of three axes, the additional test of §204.7 groups 6,560 marks by their two ordered reports. Of 844 reports, 736 admit two complete readings before folding and none do after folding.

[SHA256SUMS](SHA256SUMS) covers every other file in this project directory, excluding local build artifacts. To check an unchanged copy on a system with GNU Coreutils, run `sha256sum -c SHA256SUMS`.

Copyright © 2026 Josh E. Baker. All rights reserved. See [LICENSE](LICENSE).
