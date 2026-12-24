# R²D Addendum 196 — Enclosing Compatibility Before Computational Construction

Proof development accompanying the author-approved December 23, 2026 addendum by Josh E. Baker. Published as a standalone research companion.

This project uses Lean 4.19.0 and mathlib v4.19.0, pinned by the supplied manifest. Twenty-four named theorems are checked without admitted proofs.

- `R2D196.lean`: finite rank and transport laws, interval routing, optimal matched fiber capacity, deficit identities, balance, and local access obstruction.
- `Audit.lean`, `audit-local.txt`, `audit.py`: theorem/axiom audit.
- `Index.md`: theorem-to-addendum correspondence.
- `Verification.txt`: verification scope and environment.
- `checks.py`, `check-results.txt`: independent standard-library Python diagnostics.
- `text/`: author-approved addendum Markdown.

From this directory, with Lean/elan and network access to the pinned dependencies, run `./verify.sh`. For the diagnostics only run `python3 checks.py`. This project was locally checked using an existing cache of the pinned Lean and mathlib, not a fresh networked Lake dependency download. The tests concern a finite mathematical model, not a new encryption scheme, its computational security, or benchmarks of a cryptographic implementation.

Rights reserved; see LICENSE. Third-party dependencies retain their own licenses.
