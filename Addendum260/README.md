# R²D Addendum 260 — What Are the Ones Beneath One Bit?

**Josh E. Baker · 31 December 2026 · Author-approved canon publication**

[Canon source](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-260-what-are-the-ones-beneath-one-bit.md) · [Illustrated Markdown](addenda/addendum-260-what-are-the-ones-beneath-one-bit.md) · [Main results](R2D/MainResult.lean) · [Proof guide](PROOFS.md) · [Theorem index](THEOREMS.md) · [Verification record](verification/verification.txt)

## The central result

When the allowed replacements determine exactly two classes, every complete binary reading agrees up to an exchange of 0 and 1. Equal counts alone cannot select the classes. The project also constructs the projection from completed records to the enclosing answer and shows why a fixed answer cannot determine the next distinction. Section 260.2 of the paper explains how this bears on coarse-graining.

## Figure 260.1

[Illustration](addenda/figures/Addendum260/R2D-What-Are-the-Ones-Beneath-One-Bit.png) · [Editable vector source](addenda/figures/Addendum260/R2D-What-Are-the-Ones-Beneath-One-Bit.svg)

The figure follows the detached branch through the relay helix to the spin label. Its four terminal records are 00, 010, 011 and 1. The computer stores a selected answer. Keep the figure folder alongside the manuscript when moving the Markdown file.

## Verify

Run these commands in this folder with Lean 4.19.0, Lake and Python 3.10 or later. There are no external Lean dependencies.

```sh
python3 verify.py
```

The same audit is available through `bash verify.sh`. It rebuilds all seven modules, rechecks each with warnings treated as errors, regenerates the theorem index and `Audit.lean`, and audits the transitive axioms of all 82 theorems and supporting lemmas. It also runs the independent [finite checks](checks/examples.py). The [axiom report](verification/axioms.txt) and [finite results](verification/examples.txt) are included.

For Lean alone, run

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
```

Use `sha256sum -c SHA256SUMS` to check the files as distributed before rebuilding. A different compiler build may change generated files.

[License](LICENSE) · [Previous project](../Addendum259/README.md)
