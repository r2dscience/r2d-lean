# R²D Addendum 219 — What Does the Magic Angle Count?

*Simultaneous distinguishability within one enclosing multiplicity*  
Josh E. Baker · December 27, 2026 · Author-approved for canon publication

[Authoritative manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-219-what-does-the-magic-angle-count.md) · [Text at verification](text/addendum-219-what-does-the-magic-angle-count.md) · [Proof guide](PROOFS.md) · [Theorem index](verification/theorems.csv) · [Axiom audit](verification/axioms.txt) · [Build record](verification/run.txt)

This is a standalone Lean 4.19.0 project. The proof guide specifies which parts of each argument are formalized.

## Principal result

Fix an enclosing catalogue, a partition into nonempty contributions and a classification by readable label. Count ordered pairs that agree in label. Write $T$ for all agreements, $B_i$ for agreements beginning in part $i$, and $Q_i$ for agreements internal to that part. The central theorem gives

$$
\exists i,\qquad n B_i^2\ge TQ_i.
$$

Every part attains equality simultaneously exactly when distinct parts share no labels and $nQ_i=T$ for each part. For three parts, the common squared projection at this limit is $1/3$. Equality of the angles by itself leaves the common value undetermined.

## Reproduce the verification

Install Lean and Lake at the version pinned in `lean-toolchain` and use Python 3.10 or later. The project uses the standard libraries of Lean and Python. It has no mathlib dependency. If Elan manages the toolchain, the first use may download Lean 4.19.0.

In the extracted `Addendum219` directory run

```sh
python3 verify.py
```

The verifier checks the manifest, copies the sources to a temporary directory, builds all modules with warnings treated as errors, audits theorem dependencies, reconstructs the source index and compares all three numerical tables. It leaves the delivered records unchanged. For the Lean steps alone run

```sh
lake --wfail build R2D219
lake env lean -DwarningAsError=true Audit.lean
```

To recompute just the CSV examples, run `python3 checks.py` on a working copy. This rewrites the three example tables. The manifest describes the original distribution.

## Verification record

The eight source modules contain 90 public theorems and five private helper theorems. The larger count reported by Lean's environment includes automatically generated declarations. The audit permits only dependencies on `propext`, `Quot.sound` and `Classical.choice`. It rejects an admitted proof that depends on `sorryAx`.

- [Run log](verification/run.txt)
- [Source theorem index](verification/theorems.csv)
- [Environment audit](verification/axioms.txt)
- [Cyclic profiles](verification/cyclic.csv), [directional contrasts](verification/contrast.csv) and [tidal comparisons](verification/tides.csv)

The application to spectroscopy and the Moon assumes the response laws specified in the manuscript. The angle conversions and the illustrative physical coefficients are evaluated separately from the integer theorems.

Copyright © 2026 Josh E. Baker. All rights reserved.

