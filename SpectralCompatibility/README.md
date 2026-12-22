# Enclosing compatibility and the spectral value

**R²D Formal Foundations · Josh E. Baker · Lean 4.19.0 · Mathlib v4.19.0**

[Addendum 183](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-183-enclosing-compatibility-and-the-spectral-value.html) · [Theorem index](Index.md) · [Verification record](Verification.txt) · [Proof guide](Guide.md) · [Background in Addendum 182](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-182-counting-before-the-shared-index.html)

Addendum 183 places the counting geometry of R²D before the numerical valuation of a tensor. Under the spectral assumptions below, the permitted comparisons and the geometry assigned to shared indices determine the full set of compatible joint values. Each spectral functional is one numerical projection of those relationships.

## A concrete example

Allow all 256 settings of eight switches. In table A each setting has two realizations. In table B each has three realizations if an even number of switches are on and one if an odd number are on.

| Count | A | B |
|---|---:|---:|
| Total realizations | 512 | 512 |
| Completions of any fixed seven switches | 4 | 4 |
| Realizations with even parity minus those with odd parity | 0 | 256 |
| Equivalent shared label size under local linear maps | 1 | 2 |

[Switches.lean](R2DSpectral/Switches.lean) proves that the two counts agree for every partial assignment that leaves at least one switch free. It proves that there are exactly 6,305 such assignments, including the empty assignment. Explicit integer matrices give both directions of the comparison up to a common positive multiplier. At a placement with positive extent, the usual spectral normalization assigns zero to A and the extent of the sites to B.

[ParityConverse.lean](R2DSpectral/ParityConverse.lean) proves the converse for the counts in this example. If every setting remains permitted, exactly three positive integer tables give these partial counts. The third table interchanges the even and odd multiplicities of B. Reversing one switch exchanges the two imbalanced tables, so they have the same spectral value. The classification uses only the Lean standard library.

## Two general theorems

**1. Joint compatibility.** Under the hypotheses below, a finite list of proposed values occurs in one coherent system exactly when every permitted finite comparison in every larger enclosure respects those values. One finite comparison witnesses exclusion. Acceptance may involve infinitely many tests.

**2. Sharp upper and lower values.** Compare independent copies of a target with products of shared labels and tagged alternatives. The greatest compatible value equals the infimum of the net costs of producing the target. The least equals the supremum of the net values recovered from it. Their equality is the exact test for uniqueness at that target. This leaves open whether all systems agree in general.

| Result | Lean declaration |
|---|---|
| Three tables compatible with all 6,305 partial counts | [ParityConverse.eight_all_counts](R2DSpectral/ParityConverse.lean#L209) |
| Any positive number of switches | [ParityConverse.classification](R2DSpectral/ParityConverse.lean#L87) and [proper_iff_edges](R2DSpectral/ParityConverse.lean#L202) |
| Joint projection and finite witness | [Whole.Tower.projection and exclusion](R2DSpectral/Whole.lean) |
| Exact net cost and recovery formulas | [Extrema.upper_formula and lower_formula](R2DSpectral/Extrema.lean) |
| Test for a unique reading | [Extrema.unique_iff](R2DSpectral/Extrema.lean) |
| Rational maps on integer tables | [Integers.rational_iff_balanced](R2DSpectral/Integers.lean) |
| Two-site linear factorization | [RankExample.factors_iff](R2DSpectral/RankExample.lean) |
| Both costs at unit distance | [RankExample.both_costs](R2DSpectral/RankExtrema.lean) |

All project declarations use the namespace `R2DSpectral`.

## What the proofs assume

The general proofs are implications. [Stage and Tower](R2DSpectral/Whole.lean) expose the inputs explicitly. Each finite enclosure supplies a compact space of raw spectral points, continuous positive joint evaluations, a positive scale, reference widths and a comparison relation satisfying monotonicity and strict spectral comparison. Restriction between calibrated spaces must be continuous, consistent under composition and normalized for the change of scale. The extremal formulas use nonempty calibrated spaces and nonempty finite reference families.

Lean proves the projection and cost theorems from these hypotheses. The construction of the general complex tensor spectrum, the planar width law, the strict comparison theorem itself, and the field-extension theorem are external mathematical inputs for the ATG interpretation. The separate ATG approximation bound lies outside this project. The two-site diagonal example supplies an actual model and discharges the comparison hypotheses by linear algebra over any field.

## Reproduce the verification

Install Lean through Elan, Git and Python 3.10 or later. From the repository root run

```sh
python3 SpectralCompatibility/verify.py --get-cache
```

For an existing installation of the pinned dependencies run `python3 SpectralCompatibility/verify.py`. The driver builds all 17 source modules with warnings treated as errors and runs [Audit.lean](Audit.lean). The source inventory contains 133 public theorems and 20 private supporting theorems. The audit also checks the theorems generated by Lean. It rejects project logical axioms and any transitive theorem dependency outside `propext`, `Classical.choice` and `Quot.sound`.

## Attribution

Software by Josh E. Baker. The R²D canon is by Josh E. Baker and Julie A. Ellsworth. AI assisted with formalization, testing and documentation. This project is the companion to Addendum 183 and is separate from the archived v0.1.0 release. [Rights reserved](../LICENSE).
