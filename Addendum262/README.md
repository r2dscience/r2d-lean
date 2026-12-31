# R²D Addendum 262 — Two States Within Two States

**Josh E. Baker · 31 December 2026 · Educational addendum · Author-approved canon publication**

[Canon source](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-262-two-states-within-two-states.md) · [Illustrated Markdown](addenda/addendum-262-two-states-within-two-states.md) · [Proof guide](PROOFS.md) · [Theorem index](THEOREMS.md) · [Verification record](verification/verification.txt)

The addendum opens with Baker’s account of how muscle research led him to R²D. It asks the reader to follow one head through three attachments and detachments during a single contraction. The table makes it possible to count changes at each boundary without discarding an observation.

The article illustrates the [R²D canon through Addendum 261](https://github.com/r2dscience/r2d-canon-publication/tree/04cfafad5780c860ef6f30b5d2d43daa464708c0). The manuscript links to the primary literature and the relevant passages in the canon. The worked records are illustrations. [The formalization](R2D.lean) proves their counting properties.

[Counting changes](R2D/Trace.lean) · [Two states within two states](R2D/Muscle.lean) · [Comparing observation windows](R2D/Windows.lean)

## Figure 262.1

[PNG for Markdown](addenda/figures/Addendum262/R2D-Two-States-Within-Two-States.png) · [Vector SVG](addenda/figures/Addendum262/R2D-Two-States-Within-Two-States.svg)

Keep the manuscript and the figure directory together. The Markdown links to the PNG. The independent check verifies both figure files and recalculates the table in §262.2.

## Verification

From the Addendum262 directory with Lean 4.19.0, Lake and Python 3.10 or later, run

```sh
sha256sum -c SHA256SUMS
python3 verify.py
```

The first command checks the distributed files. The second builds the three Lean modules, checks all 26 theorems and supporting lemmas with warnings treated as errors, regenerates the index and axiom audit, and checks the worked records and figure. The supplied reports record the [build](verification/verification.txt), [axiom dependencies](verification/axioms.txt) and [checks on the manuscript](verification/record.txt). All checks use the Lean and Python standard libraries. No external Lean packages are needed.

For a Lean-only check use

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
```

[License](LICENSE) · [Previous project](../Addendum261/README.md)
