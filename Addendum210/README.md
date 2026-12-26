# R²D Addendum 210 — What Closes at Perihelion?

*Mercury’s perihelion advance and the count across two shells*  
Josh E. Baker · December 25, 2026 · Author-approved for canon publication

## Read the addendum

- [Authoritative text in the R²D canon](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-210-what-closes-at-perihelion.md) · [Manuscript at verification](text/addendum-210-what-closes-at-perihelion.md)
- [Proof index](PROOFS.md) for all 19 theorems and six corollaries
- [Lean entry point](R2D210.lean), [regression examples](Tests.lean) and [audit commands](Audit.lean)
- [Build and test record](verification/run.txt) and [theorem dependencies](verification/axioms.txt)

## The outward crossing

Sections 210.19–22 add four numbered theorems, two corollaries and 39 Lean theorem declarations in five new modules. The original theorem and equation numbers are preserved.

Start with [Crossing](R2D210/Crossing.lean) for the swept angle and [Marked](R2D210/Marked.lean) for the compatible count. The family of Theorem 210.14 agrees at every perihelion and aphelion. Its greatest angular separation occurs at the two crossings of the harmonic mean of the turning radii. At the nominal Mercury elements the outward difference is about 1.10 milliarcseconds for a unit change in parameter. It changes sign on the inward passage and cancels over the radial cycle. This is a comparison of profiles at fixed inputs.

## The completed return

A radial cycle closes at closest approach. Its direction can advance relative to the same reference. The opening twelve-place clock shows how much of that advance a return time leaves undetermined.

For the main result, read §§210.11–12 alongside [Dyadic](R2D210/Dyadic.lean) and [Bridge](R2D210/Bridge.lean). Theorem 210.11 relates the leading angle to the first correction in a ratio of compatible extension counts at radii R and 2R. Section 210.6 states the physical identification that makes the comparison possible.

The reciprocal calibration gives 42.98 arcseconds per nominal Julian century at the stated Mercury elements. [Certificate](R2D210/Certificate.lean) bounds both the integral and its four-mark approximation. Sections 210.16–17 show why a single orbital scale leaves the shell profile undetermined and how a family of nearly circular orbits can recover it.

## Verify the proofs

Use Git, Lean via elan and Python 3.10 or later. Keep the supplied manifest. The project pins Lean 4.19.0 and mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The first build requires access to these external packages. The project contains its own Lean sources and uses the pinned external dependencies.

Run the following from the Addendum210 directory.

```sh
lake exe cache get
python3 verify.py
```

On a POSIX shell, `lake exe cache get $(cat imports.txt)` requests the imported mathlib modules and their dependencies. The full cache is optional. Run Python with assertions enabled. The script builds with warnings treated as errors, checks the mathlib revision, compiles the examples, audits the theorem declarations and runs three independent check scripts. Passing `--record` replaces the copy of the axiom report in the working directory.

The Lean steps can also be run individually.

```sh
lake --wfail build R2D210
lake env lean -DwarningAsError=true Tests.lean
lake env lean -DwarningAsError=true Audit.lean
```

The recorded build checks 196 named theorem declarations across 20 modules, including intermediate results. All 56 additional regression examples passed. The only logical dependencies in the complete axiom audit are `propext`, `Classical.choice` and `Quot.sound`. The [proof index](PROOFS.md) distinguishes the formal statements from the geometric and physical arguments in the manuscript.

## Independent checks

[checks.py](checks.py) tests 8,730 rotations of paired marks and 279 exact turning-point factorizations. It compares the angular integral with numerical integration of the orbit equation for Mercury, S2 and a synthetic example. It also evaluates the alternative gravitational comparisons in §210.13.

[clock_checks.py](clock_checks.py) checks 3,825 first returns, 33,656 conditional counts across 67 profiles and 1,440 exact shell comparisons. It checks 300 four-mark approximations and 600 changes of calibration, and repeats the Mercury arithmetic at high precision.

[crossing_checks.py](crossing_checks.py) enumerates 243 five-label families, checks 45 interval comparisons and integrates the difference between the original angular densities at six phases for each of 100 parameter combinations. All three scripts use only the Python standard library. Numerical integration and decimal arithmetic are cross-checks. The Lean inequalities supply the certified intervals.

The [license](LICENSE) reserves rights to the original work. External dependencies retain their respective licenses. SHA256SUMS covers the distributed files before any local rebuild.
