# Entropy as squared length

**R²D Formal Foundations · Addendum 189**  
Josh E. Baker · December 23, 2026

A change in the unit of count can change a squared distance. Merge the first two classes of sizes 1, 1 and 2. If every original realization counts once, the lost distinction is half a bit. Give each of the three classes one count, apply the same merger and the loss is two thirds of a bit. [Both calculations](Tests.lean) are checked in Lean.

[Canon chapter](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-189-entropy-as-squared-length.html) · [Results and assumptions](Report.md) · [Theorem index](Index.md) · [Verification record](Verification.txt)

## Main results

- [Theorem 189.1](R2D189/Geometry.lean#L125) derives the exact squared distance between nested readings, including unequal class sizes, from four explicit metric hypotheses. [The substitution tables](R2D189/Tables.lean) give the same number by counting.
- [Theorem 189.2](R2D189/Vectors.lean) constructs points in a common sequence space for each finite exponent at least one. The same comparisons preserve the counts at every such exponent. [Two independent bits](R2D189/Hilbert.lean) separate the squared-length construction from the orthogonality rule in the adelic model.
- [Theorem 189.3](R2D189/Signs.lean) proves exactly which even score preserves the mean across all collections of reversible unit contributions.
- [Theorem 189.4](R2D189/Digits.lean) counts shared positions, proves the logarithmic scale law and passes from finite prefix sums to the pairing integral for convergent approximations.

The project states its geometric inputs explicitly. The application to the independently developed adelic cone is explained in the [proof guide](Report.md#the-connection-to-the-adelic-cone). No outside arithmetic proof is imported here.

## Reproduce

Install Elan, Git and Python 3.10 or later. Run the following in this directory.

```sh
python3 verify.py --get-cache
```

Subsequent runs can use `python3 verify.py`. Matching local Lake packages are supported with `python3 verify.py --packages /path/to/overrides.json`. The project pins Lean 4.19.0 and Mathlib v4.19.0. Initial setup downloads dependencies. The finite checks alone use the Python standard library and run offline with `python3 checks.py`.

A clean build checked 153 explicitly named theorems in 19 library modules and 14 separate examples. The [audit](Audit.lean) traverses all library theorems including generated helpers. The [finite checks](checks.txt) complement the proofs.

This is a separate research companion in the main repository. The existing version 0.1.0 archive and DOI identify the earlier release. [Rights reserved](LICENSE).
