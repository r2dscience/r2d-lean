# What counts as one unit?

**R²D Formal Foundations · Research companion to Addendum 187**  
Josh E. Baker · December 22, 2026

**The enclosing comparison defines what counts as one.** An infinite attachment record can specify one nested whole. Counting that whole as one and counting the points it contains are two different operations. Jaswal’s shrinking theorem establishes when those two counts agree for the satellite nests in Addendum 187.

[Results and assumptions](Report.md) · [Lean index](Index.md) · [Examples](Tests.lean) · [Verification](Verification.txt)

## Start with the unit

1. [Unit.lean](Resolution/Unit.lean) takes one compatible pair of a record and a parameter. An explicit map specifies what counts as one. The proof reuses Part I’s recovery criterion.
2. [Reading.lean](Resolution/Reading.lean#L91) proves that a continuous reading can be localized uniformly to arbitrary precision exactly when each complete record determines one value of that reading.
3. [Bands.lean](Resolution/Bands.lean#L46) fixes the complete record and the geometry. The same segment counts as one whole, any prescribed positive number of occupied bands, or a continuum of individual points.
4. [Conclusion.lean](Resolution/Conclusion.lean) separates the unconditional count of attachment histories from the count of individual parameters. [Analytic.lean](Resolution/Analytic.lean) derives shrinking from the two geometric bounds used in the final step of Jaswal’s proof.

The new modules are in [Resolution](Resolution/). They import the included Part I and Addendum 187 sources. The [original Lean project](../Addendum187/README.md) and the [revised Addendum 187](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-187-even-a-point-requires-an-explanation.html) give the context for this extension.

## Reproduce

Install Elan, Git and Python 3.10 or newer. From the extracted project directory run

```sh
python3 verify.py --get-cache
```

An initialized checkout can use `python3 verify.py`. For a preinstalled dependency tree, supply `--packages PATH` with a Lake package override file. The project pins Lean and Mathlib to v4.19.0. No cloud computation is required. The script checks the build, 18 examples, the theorem index and the saved axiom audit. The 130 new named theorems exclude generated helper declarations. Each of the 12 new modules has an entry in the [index](Index.md).

## Credit

Software by Josh E. Baker. R²D canon by Josh E. Baker and Julie A. Ellsworth. AI assisted with formalization, testing and documentation. Copyright © 2026 Josh E. Baker. All rights reserved. See [LICENSE](LICENSE). Third-party dependencies retain their own terms.
