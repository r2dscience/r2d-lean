# R²D Formal Foundations · Recovery and substitutions at the two horizons

Lean research companion · December 22, 2026  
Software by Josh E. Baker · R²D canon by Josh E. Baker and Julie A. Ellsworth  
All rights reserved. See [LICENSE](LICENSE).

[Proof guide](Theorems.md) · [Index of 215 new results](Index.md) · [Application checks](Tests.lean) · [Verification record](Verification.txt) · [Dependency audit](audit.txt)

## What the observer can recover

A single enclosing occurrence can have 1,024 compatible realizations that all give the same answer to a particular question. A second rule can admit the same number of realizations and leave two answers possible. The first ten modules prove 111 results on recovery, including the [two-to-one replacements](R2DProofs/RecursivePairs.lean) and the [test for loss under every invariant reference](R2DProofs/ReplacementChains.lean).

The next ten modules prove 104 results about which substitutions preserve a specified record. Consider an observer who counts 144 closures of one peer. Each closure has twelve subordinate completions. The observer counts ordered pairs on an eight-position ring at each separation, pooling the origins. At the enclosing level the observer reads the effect of every local advance without a separate signal at group completion.

| Count or relationship | A | B |
|---|---:|---:|
| Marked positions on the ring | 0, 1, 2, 5 | 3, 4, 6, 7 |
| Largest gap in steps | 3 | 4 |
| Middle closures | 144 | 144 |
| Enclosing groups | 4 of 36 | 3 of 48 |
| Directed recurrence per middle closure | 1/36 | 1/48 |
| Largest gap times directed recurrence | 1/12 | 1/12 |

The [common comparison](R2DProofs/OuterComparison.lean) preserves the product under fixed positive reference factors. The [counting proof](R2DProofs/AdmittedCounts.lean) determines which enclosing counts can realize both alternatives under the chosen calibration. A comparison of three consecutive positions separates the rings. A lamp toggled after each group separates the groupings. Either test would recover both answers in the paired example.

The [fixed-observer proof](R2DProofs/OppositeLimits.lean) takes both comparisons from the middle boundary. The [continuation proof](R2DProofs/JointContinuations.lean) tests each joint outcome at each permitted setting. The [repeated comparison](R2DProofs/RepeatedBoundary.lean) keeps the same alternatives across the prescribed family of finite comparisons.

### Scope

These are mathematical constructions under stated hypotheses. Recursive replacement alone leaves open whether a specified distinction can be recovered. The paired example assumes a common domain, a calibration, an admitted set of alternatives and a family of readable responses. Applying it to a blackbody or gravitational horizon requires physical evidence for those assumptions. A fixed directed coefficient or an additional calibrated reference can exclude the substitution.

The project extends the [published Lean companion to Addendum 185](https://github.com/r2dscience/r2d-lean/tree/5192425fc8136eaace8a7847ece63c8f354478cf/Addendum185). It includes earlier source modules for standalone verification. See [Part I, §§3.8–3.9 and 6](https://r2dscience.github.io/r2d-canon-publication/canon/part-i.html), [Part III, §§2.3–2.4, 4.18 and 9.7–9.11](https://r2dscience.github.io/r2d-canon-publication/canon/part-iii.html) and [Addendum 185, §§185.2 and 185.5–185.9](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-185-recursive-replacement-finite-resolving-power-and-the-two-readability-horizons.html).

## Verify locally

With Elan, Git and Python 3.10 or later, run this command from the repository root.

```sh
python3 HorizonSubstitutions/verify.py --get-cache
```

Lean and mathlib are pinned to 4.19.0. Omit `--get-cache` if matching dependencies are already available. The verifier builds both libraries, checks the 57 examples, compares the audit with the saved report and verifies the source links for the 215 new named results.

The recorded build used local copies of the pinned dependencies. The 1,076 audited declarations include earlier work and generated helpers. The audit rejects project logical axioms and checks that proof dependencies are confined to `propext`, `Quot.sound` and `Classical.choice`. Application checks run separately from the library. From this directory, `sha256sum -c SHA256SUMS` checks the distributed files with GNU coreutils.

AI assisted with formalization, documentation and testing.
