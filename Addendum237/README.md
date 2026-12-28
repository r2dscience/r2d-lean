# R²D Addendum 237 — The Radial Form of an Atomic Orbital

Josh E. Baker · December 28, 2026  
Author-approved for canon publication

[Authoritative manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-237-the-radial-form-of-an-atomic-orbital.md) · [Verified text](text/addendum-237-the-radial-form-of-an-atomic-orbital.md) · [Checksums](SHA256SUMS) · [Supplement](text/supplement-237-common-response-and-radial-node.md)

The hydrogenic $2s$ and $2p$ states have different radial nodes and the same reciprocal mean length $4a$. The separate weights, common totals and two-mark comparison determine a common replacement rule. Its incidence counts lead to the inverse-count term and a radial difference equation.

This project contains 70 named theorems in 5 source modules and uses Lean 4.19.0 with its standard library. It has no external package dependencies.

[Proof map](PROOFS.md) · [Source index](verification/theorems.csv) · [Axiom audit](verification/axioms.txt) · [Clean build](verification/run.txt)

## Verify the project

With Python 3.10 or later and the toolchain specified in [lean-toolchain](lean-toolchain), run the following command from this directory.

```sh
python3 verify.py
```

The verifier checks file digests, copies the source inputs to a temporary directory, builds with warnings treated as errors, audits dependencies and checks the source index against the recorded results. The audit includes generated theorems. The reported count of 70 includes only named source theorems. The permitted foundational dependencies are `propext`, `Quot.sound` and `Classical.choice`.

To run the Lean steps directly, use the following commands.

```sh
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
```

## Independent calculations

The calculations use SymPy 1.14.0. Run the following commands from this directory to reproduce the [recorded checks](verification/checks.txt). These scripts run separately from the Lean build.

```sh
python3 tests/check_bias.py
python3 tests/check_doublet.py
python3 tests/check_incidence.py
python3 tests/check_routes.py
```

## Scope

Edits uses nonnegative integer weights for the common rule and square rates for the cleared change of measure. Lifts separates the angular order on a division of marks. Channels uses p/q for the squared decay. The theorem `all_orders` is uniform in the polynomial order k and the count t. The theorem `state_nonzero` verifies the endpoint when p is nonzero and d is positive.

Shell starts with the factorial moment functional obtained in the text by integration by parts. Its monic coefficient hypotheses are explicit. Routes accepts derivative values and the independence of two tests as inputs. The analytic arguments for summability, the continuum limit, actual integrals, regularity and the physical length calibration appear in the manuscript. The supplementary perturbation argument is checked separately by symbolic calculation.
