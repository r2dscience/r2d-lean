# R²D Addendum 261 — What Are You Counting?

**Josh E. Baker · 31 December 2026 · Educational addendum · Author-approved canon publication**

[Canon source](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-261-what-are-you-counting.md) · [Illustrated Markdown](addenda/addendum-261-what-are-you-counting.md) · [Proof guide](PROOFS.md) · [Theorem index](THEOREMS.md) · [Verification record](verification/verification.txt)

The red circle counted once from the blue boundary becomes the boundary that counts three green circles. In the muscle example, both myosin orientations are present in both muscle conditions. The paper asks how myosin mechanochemistry and A. V. Hill’s theory of muscle describe different measurements and how the canon relates their units.

This is a worked illustration of existing R²D results. The manuscript cites the [canon through Addendum 260](https://github.com/r2dscience/r2d-canon-publication/tree/5378ccb7fe43781ab7bfb312abb0dbe24614d507), including Part I §3.2, Appendix A and Addenda 165, 172 and 260.

[Counting](R2D/Counting.lean) · [Nested circles](R2D/Figure.lean) · [Changing the grouping](R2D/Grouping.lean) · [Two muscle conditions and two orientations](R2D/Muscle.lean) · [Hill’s equation](R2D/Hill.lean)

## Figure 261.1

[PNG](addenda/figures/Addendum261/R2D-What-Are-You-Counting.png) · [SVG](addenda/figures/Addendum261/R2D-What-Are-You-Counting.svg)

Keep the manuscript and the figures in their existing relative locations. The original PNG is linked from the Markdown. The geometric check reads the original SVG and verifies the digests of both original files.

## Verify the package

Run the following command from the Addendum261 directory to verify the distributed files before rebuilding.

```sh
sha256sum -c SHA256SUMS
```

Run a full check with Lean 4.19.0, Lake and Python 3.10 or later. The Lean code imports only the standard library and modules in this package. The diagram check uses the Python standard library. No external Lean packages are needed.

```sh
python3 verify.py
```

The equivalent shell command is `bash verify.sh`. The check runs Lake, rechecks all 45 theorems and supporting lemmas across five modules with warnings treated as errors, regenerates the theorem index and the Lean axiom audit, and checks the figure. See [build results](verification/verification.txt), [axiom report](verification/axioms.txt) and [geometry results](verification/figure.txt).

For Lean alone, run the following commands.

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
```

[License](LICENSE) · [Previous project](../Addendum260/README.md)
