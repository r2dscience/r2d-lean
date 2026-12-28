# R²D Addendum 238 — Three Modes and the Pauli Principle

Josh E. Baker · December 28, 2026  
Author-approved for canon publication

[Authoritative manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-238-three-modes-and-the-pauli-principle.md) · [Verified text](text/addendum-238-three-modes-and-the-pauli-principle.md) · [Checksums](SHA256SUMS)

Two orders of transfer give the same three spatial occupations and leave different pairs in a spin singlet. Under separate composition and the common transfer identities, the only finite positive capacity of a complete mode is one. Unlimited repetition also satisfies the identities. A nonzero same-orbital singlet selects the binary law for electrons.

This project contains 77 named theorems in 8 source modules and uses Lean 4.19.0 with its standard library. It has no external package dependencies.

[Proof map](PROOFS.md) · [Source index](verification/theorems.csv) · [Axiom audit](verification/axioms.txt) · [Clean build](verification/run.txt) · [Independent checks](verification/checks.txt)

## Verify the project

With Python 3.10 or later and the toolchain specified in [lean-toolchain](lean-toolchain), run the following command from this directory.

```sh
python3 verify.py
```

The verifier checks file digests, copies the source inputs to a temporary directory, builds with warnings treated as errors, audits dependencies and checks the source index against the recorded results. It also reproduces the independent examples using the Python standard library. The audit includes generated theorems. The reported count of 77 includes only named source theorems. The permitted foundational dependencies are `propext`, `Quot.sound` and `Classical.choice`.

To run the Lean steps directly, use the following commands.

```sh
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
```

## Scope

The proofs separate the two roles of the mode comparison. Theorem 238.1 classifies the possible occupation laws under separate composition and the common transfers. Theorem 238.2 uses the same-orbital singlet as a physical input to select the binary law. Theorem 238.3 uses the disappearance of repeated words and preservation of zero by a summed change of one entry.

The structure `Rank.Modes` records the existence and proportionality tests implied by the product dimension, together with isolated transfers and cancellation. `Rank.Three` adds the local three-mode comparisons and the distinction of integer multiples of a nonzero vector. The inequalities on dimensions and the obstruction at a last occupancy are proved from those hypotheses. The complex vector-space interpretation, the general exterior-product identity, the identification with physical spin and the spectroscopic assignments are in the manuscript.

The atomic checks compare each magnetic projection with its multiplicity in the stated LS terms. The spin examples compute signed coefficients and the squared overlap with the denominator cleared. Run `python3 check.py` for the separate numerical checks of the models, their returns and the atomic examples.

[Rights notice](LICENSE)
