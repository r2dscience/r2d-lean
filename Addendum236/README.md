# R²D Addendum 236 — The Angular Form of an Atomic Orbital

Josh E. Baker · December 28, 2026  
Author-approved for canon publication

[Authoritative manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-236-the-angular-form-of-an-atomic-orbital.md) · [Verified text](text/addendum-236-the-angular-form-of-an-atomic-orbital.md) · [Checksums](SHA256SUMS)

A zero of one axial contribution at the magic angle allows the crystal doublet to retain up to one third of the total weight. Opposite signed occupancy differences give a normalized angular partition for every order before the cap fraction is assigned an angle.

This project contains 68 named theorems in 2 source modules and uses Lean 4.19.0 with its standard library. It has no external package dependencies.

[Proof map](PROOFS.md) · [Source index](verification/theorems.csv) · [Axiom audit](verification/axioms.txt) · [Clean build](verification/run.txt)

## Verify the project

With Python 3.10 or later and the toolchain specified in [lean-toolchain](lean-toolchain), run the following command from this directory.

```sh
python3 verify.py
```

The verifier checks file digests, copies the source inputs to a temporary directory, builds with warnings treated as errors, audits dependencies and checks the source index against the recorded results. The audit includes generated theorems. The reported count of 68 includes only named source theorems. The permitted foundational dependencies are `propext`, `Quot.sound` and `Classical.choice`.

To run the Lean steps directly, use the following commands.

```sh
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
```

## Independent calculations

The calculations use NumPy 2.3.5, SciPy 1.17.0 and SymPy 1.14.0. Run the following commands from this directory to reproduce the [recorded checks](verification/checks.txt). These scripts run separately from the Lean build.

```sh
python3 tests/check_angular.py
```

## Scope

The integer parameters A and B represent the cap and its complement before division by their sum. In Contrasts, the output index j is ℓ − m. The functions `F` and `G` are the two unnormalized coefficients U and V of (236.15). The theorem `normalize` sums their products to (A+B) raised to twice the angular order. The theorems `mass_nonneg`, `opposite_mass` and `equal_opposites` identify the nonnegative weights, including the two poles.

The polynomial comparisons in Partition take their directional shares as inputs. The cap calibration, real extension, differentiation, identification with spherical harmonics and comparison with the manganese spectra are given in the manuscript.
