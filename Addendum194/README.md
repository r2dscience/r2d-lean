# R²D Addendum 194 — Deniable Computation

**Author-approved companion, December 23, 2026.** Software by Josh E. Baker. Canon by Josh E. Baker and Julie A. Ellsworth. Published separately from the archived v0.1.0 release.

This package contains the manuscript, finite counting proofs, an axiom audit,
and independent exhaustive diagnostic tests. It is not an implementation of
deniable encryption, a proof of Note 129, or a cryptographic security claim.

## Replay

Requires Lean **4.19.0** and Mathlib **v4.19.0** (commit pinned in
`lake-manifest.json`). Hall's theorem is imported from
`Mathlib.Combinatorics.Hall.Finite`; it is not asserted as a new R²D theorem.
Other dependencies are Mathlib finite types, finite sums, and finite-set
lattice operations. Run `lake update` if needed, then
`lake exe cache get` (requires network access), and `./verify.sh`.
If your installation already has the pinned dependencies compiled, the same
source can be checked with `lean` and its dependency search path without Lake.

`Index.md` gives the scope of each component. The manuscript contains
the supplementary proofs (normalization, the randomized lower bound,
profile compression, and the protocol factorization) not represented as
cryptographic or measure-theoretic formalizations. The mathematics is conditional
on the specified native count domains and admissible replacement relation.

Original code and documentation: Josh E. Baker; rights reserved, see LICENSE.
External Lean/Mathlib dependencies retain their own licenses.
