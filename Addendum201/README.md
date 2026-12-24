# R²D Addendum 201 — Geometry, Matter, and Motion

**Three Readings of One Enclosing Multiplicity**  
Josh E. Baker · 24 December 2026 · Author-approved canon companion

## Read the argument

Start with [the canon manuscript](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-201-geometry-matter-and-motion.html) or its [Markdown snapshot](text/addendum-201-geometry-matter-and-motion.md). The [theorem index](Index.md) maps the five results to their hypotheses, equations and Lean declarations.

Open [the interactive comparison](text/R2D-Occupancy-and-Circulation.html) locally in a browser. Select **One tour** and then **Hide E**. The same return now has five fine departures and four visible departures. Compare **Out and back** with **Tour + detour**. Their endpoint occupancies agree, while the signed crossing counts differ.

## Reproduce the proofs

Use Lean 4.19.0 through elan. The project pins mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The project contains project sources and the dependency manifest. An initial build needs the dependencies and toolchain locally or access to download them. Run these commands from the directory containing `lakefile.toml`.

```sh
lake exe cache get Mathlib.Tactic Mathlib.Data.ZMod.Basic Mathlib.LinearAlgebra.Matrix.NonsingularInverse Mathlib.GroupTheory.Perm.Cycle.Basic
lake --wfail build R2D201
lake env lean -DwarningAsError=true Tests.lean
lake env lean -DwarningAsError=true Audit.lean
python3 checks.py
```

The cache command speeds up a first build. A local mathlib installation with compiled dependencies can use the remaining commands directly. The last command requires Python 3.10 or later and uses only its standard library. Leave assertions enabled.

- [R2D201.lean](R2D201.lean) imports the ten proof modules. [Tests.lean](Tests.lean) checks 17 concrete examples.
- [Audit.lean](Audit.lean) prints dependencies for all 123 public theorem declarations. [audit.txt](audit.txt) records the output.
- [checks.py](checks.py) independently enumerates small finite cases. [checks.txt](checks.txt) records the counts.
- [Verification.txt](Verification.txt) describes the build and its scope. [SHA256SUMS](SHA256SUMS) lists the files as packaged. Run `sha256sum -c SHA256SUMS` on systems providing that command.

## Scope

A relative reading identifies a sign assignment with its simultaneous reversal. The first result recovers the cycle from incompatible pair targets at the sharp threshold. The second identifies the smallest changes. The third studies ordered records of those changes on an indexed cycle. The fourth compares the same record before and after retaining fewer marks. The fifth recognizes the weighted family directly from pair counts, assuming they come from joint binary readings.

The proofs distinguish an allowed comparison from a realized history. The counting results impose no physical clock or ruler. The interpretation of persistent occupancy as matter and the Part I realization assumptions in (201.24) are discussed in the manuscript.

© 2026 Josh E. Baker. All rights reserved. See [LICENSE](LICENSE).
