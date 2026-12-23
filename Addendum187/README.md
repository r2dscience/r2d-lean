# Addendum 187 · Even a Point Requires an Explanation

**Josh E. Baker** · R²D Formal Foundations · December 22, 2026 · Lean 4.19.0

[Canon](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-187-even-a-point-requires-an-explanation.html) · [Proof guide](Theorems.md) · [Theorem index](Index.md) · [Verification](Verification.txt) · [Axiom audit](audit.txt)

**A complete list of periods can leave a continuum of points indistinguishable. A single missing rotation can leave exactly four.** In the satellite construction of Addendum 187 the periods recover every denominator. The attachment at each level determines which child of the current parent contains the point.

| Result | What Lean proves |
| --- | --- |
| [Theorem 187.1](R2D187/Continuum.lean#L117) | For an unbounded schedule with factors at least two, every legal finite prefix admits a continuum of parameters. Shrinking gives a unique point for each complete address. |
| [Theorem 187.2](R2D187/Topology.lean#L20) | One finite depth suffices for any positive tolerance, uniformly over branches. Conversely, a sufficiently accurate location recovers any prescribed finite prefix. |
| [Corollary 187.3](R2D187/Recovery.lean#L104) | With all periods and all other rotations held fixed, omitting position $j$ leaves exactly $\varphi(q_j)$ points under shrinking. The same expression is a lower bound before shrinking. |
| [Coastline, equation (187.4)](R2D187/Coastline.lean#L195) | In the planar Koch construction, polygonal length diverges while each selected subarc shrinks to one point. Opposite endpoints have identical readings at every level. |

## Beyond a single omission

Under the same hypotheses, discard the omitted positions with denominator two. Each of those turns is forced. If the remaining set is finite, multiply the totients at its positions. If it is infinite, a continuum of points remains. [The classification](R2D187/Omissions.lean#L54) rules out a countably infinite intermediate case.

For example, omitting denominators 2, 5 and 6 leaves $1\times4\times2=8$ points even when every later rotation is known. The [examples](Tests.lean) also check infinitely many forced omissions and a model where a complete record still leaves two points.

## Scope of the proof

Lean starts from the [quadratic orbit](R2D187/Mandelbrot.lean), proves the radius-two criterion, compactness and cardinality of the Mandelbrot set, and derives separation from [wake hypotheses](R2D187/Wakes.lean). The [satellite application](R2D187/Satellites.lean#L26) specifies the required tuning, nesting and wake facts. The [diameter estimate](R2D187/Records.lean#L23) needed for uniqueness is a separate geometric input from the argument cited in the addendum. Lean proves how an estimate at new maximum denominators suffices. Constructing the satellite data, proving Jaswal’s analytic estimates and establishing local connectivity of the ambient Mandelbrot set remain outside this formalization.

The [Koch curve](R2D187/Coastline.lean) is constructed directly in the complex plane. Its results require no satellite hypotheses.

## Reproduce the checks

Install Elan, Git and Python 3.10 or later. Run this command from the repository root to fetch dependencies and check the companion.

```sh
python3 Addendum187/verify.py --get-cache
```

For an initialized checkout, omit `--get-cache`. The script checks file hashes and source links, builds the library, checks 24 examples and compares the transitive dependency audit with its saved record. The [index](Index.md) covers 135 explicit theorems across 12 proof modules. The audit includes generated helper declarations. Local package overrides can be supplied with `--packages FILE`.

## Source and credit

[Canonical text used for the proofs](https://github.com/r2dscience/r2d-canon-publication/blob/6ac67bbb3d4ef58cdf5fb2fe798c66693a36b3e3/addenda/addendum-187-even-a-point-requires-an-explanation.md) · [R²D Formal Foundations](../README.md)

Software by Josh E. Baker. R²D canon by Josh E. Baker and Julie A. Ellsworth. AI assisted with formalization, documentation and testing. Copyright © 2026 Josh E. Baker. All rights reserved. See [LICENSE](LICENSE).
