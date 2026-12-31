# R²D Addendum 259 — From Boltzmann to the Absolute Shtuka

**Josh E. Baker · 30 December 2026 · Author-approved canon publication**

[Canon source](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-259-from-boltzmann-to-the-absolute-shtuka.md) · [Formal verification guide](https://github.com/r2dscience/r2d-canon-publication/blob/main/formal-verification.qmd) · [Previous project](../Addenda251-258/README.md)

## Read the paper

- [Typeset paper including Figure 259.1](R2D-Addendum-259.pdf)
- [Editable Markdown manuscript](addenda/addendum-259-from-boltzmann-to-the-absolute-shtuka.md)
- Figure 259.1 in [PDF](addenda/figures/Addendum259/R2D-Physics-and-Arithmetic.pdf), [PNG](addenda/figures/Addendum259/R2D-Physics-and-Arithmetic.png) and [SVG](addenda/figures/Addendum259/R2D-Physics-and-Arithmetic.svg)

The Markdown file and its sibling `figures` folder travel together. The PDF embeds the vector plate. The four source links at the foot of the plate and the references on the last page are clickable.

## Check the proofs

From the directory containing this README, use Lean 4.19.0, Lake and Python 3. The Lean project uses only the standard library and has no package dependencies. The version is pinned by `lean-toolchain`. With that toolchain installed, run

```sh
python3 verify.py
```

The equivalent shell entry point is `bash verify.sh`. To run the Lean checks alone, execute

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
```

The Python driver builds the library, checks every module with warnings as errors, regenerates [the index](THEOREMS.md) and [the audit](Audit.lean), checks the dependencies of every named theorem and runs [the independent finite examples](checks/examples.py). Those examples require only Python. The checksums in `SHA256SUMS` describe the files as distributed. On systems with GNU coreutils, `sha256sum -c SHA256SUMS` verifies the original distribution before regeneration.

## Understand the result

See [the proof guide](PROOFS.md) for the hypotheses, conclusions and links to the main modules. Start with [MainResult.lean](R2D/MainResult.lean). The two final theorems separate recovery by observing a trajectory from recovery by testing single exchanges. The [verification summary](verification/verification.txt), [axiom report](verification/axioms.txt) and [example results](verification/examples.txt) record the completed run.

## Rebuild the paper

This step is independent of Lean. It requires Python 3, PyMuPDF (imported as `fitz`), Pandoc and a XeLaTeX installation with the packages in [header.tex](render/header.tex). Install the Noto Serif, IBM Plex Sans, DejaVu Sans Mono and Latin Modern Math fonts. Run

```sh
python3 render/render.py
```

The renderer reads the Markdown manuscript, uses the single-page vector figure, and writes `R2D-Addendum-259.pdf`. It runs XeLaTeX twice and restores the four hyperlinks embedded in the original plate. The PDF build does not affect the Lean checks.

© 2026 Josh E. Baker. All rights reserved. See [LICENSE](LICENSE).
