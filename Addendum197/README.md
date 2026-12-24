# R²D Formal Foundations · Addendum 197

**What Counts as One Event?**  
Josh E. Baker · 23 December 2026 · Published proof companion

[Proof guide](Report.md) · [Theorem index](Index.md) · [Build record](Verification.txt) · [Audit](audit.txt) · [Canon](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-197-what-counts-as-one-event.html) · [Manuscript](text/addendum-197-what-counts-as-one-event.md)

## Reproduce the checks

The project pins Lean 4.19.0 and Mathlib v4.19.0. Start in this directory with Git, [Elan](https://github.com/leanprover/elan) and Python 3.10 or later. The first run needs network access for the toolchain, dependencies and Mathlib cache.

```sh
python3 verify.py --get-cache
```

For later runs with the dependencies already available, use `python3 verify.py`. The supplied verification record used a clean project directory with matching dependencies already available via Lake package overrides. The source archive omits the compiler and downloaded packages.

To run individual stages after dependency setup, use

```sh
lake --wfail build R2D197
lake env lean -DwarningAsError=true Tests.lean
lake env lean -DwarningAsError=true Audit.lean
python3 checks.py
```

The full verifier also compares the output with the saved audit, theorem index, exact arithmetic checks and companion checksums. It checks the supplied snapshot. After editing a proof, the individual commands let you test the revised source independently of those records.

## What was checked

- The 14 source modules have 115 publicly named theorems, including intermediate results. The [proof guide](Report.md) maps the numbered claims and assumptions to the relevant declarations. The [index](Index.md) links to the source lines.
- [Tests.lean](Tests.lean) contains 30 further examples. [Audit.lean](Audit.lean) checks 296 theorem declarations in the project, including private proofs and generated helpers. The only transitive axiom dependencies are `propext`, `Quot.sound` and `Classical.choice`. No proof placeholders or project axioms are used.
- [checks.py](checks.py) independently enumerates all 5,912 matchings for two through seven marks and checks 11,550 candidate orders by explicit integer witnesses or cancellations. It also tests the two baseline thresholds, pair frequencies, common intersections, nonlinear reversal and exchange of histories. The ranges and totals appear in [checks.txt](checks.txt).
- The formal comparison with bounded real projections starts from a specified mathematical model. The physical meaning of an event, the selection of a clock and the application of the Lorentz transformation are set out in the manuscript.

## Provenance

[Identification.lean](R2D197/Identification.lean) and [Rank.lean](R2D197/Rank.lean) adapt the twelve public results of the preliminary R²D event-order study. The remaining twelve modules add 103 public results. [R2D197.lean](R2D197.lean) imports every module. No prior R²D project is required.

The build record comes from a fresh project directory using the pinned compiler and matching local Mathlib packages. Project files, scripts, saved outputs and documentation are covered by the supplied checksums. The first network setup on another computer may require a broader Mathlib download.

© 2026 Josh E. Baker. All rights reserved. See [LICENSE](LICENSE).
