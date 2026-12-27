# Addendum 215 — Proof guide

The entry point is R2D215.lean. Each module has its own namespace under R2D215. The [source index](verification/theorems.csv) lists 68 public theorem declarations and 17 private helpers. The [axiom audit](verification/axioms.txt) covers all 160 theorems including generated declarations. The numbering below refers to results in the text. A theorem in the text can require several formal statements, and some results use additional arguments given in the manuscript.

| Text | Lean module | What the formal statements establish |
|---|---|---|
| §§215.1–3 | Pairing, Refinement | Ordered pairs, the dispersion identity, its equality case, replication, the unique integer-cleared weighting under proportional subdivision and the four-place count |
| Theorem 215.2 | Inverse | Proportionality, normalized uniqueness and coefficient uniqueness for integer realizations |
| Theorem 215.3 | Inverse | Necessary and sufficient square condition, construction, recovery of the factor, the four-place example and the two-place obstruction |
| Corollary 215.3.1 | Area | The cleared local clock-to-phase ratio implied by a realized profile |
| Theorem 215.4 | Clock | For registered finite phase marks, equality of normalized reciprocal profiles is equivalent to equality of normalized clocks. A shared positive total fixes every entry. |
| Theorem 215.5 | Pairing, Refinement, Area | Exact denominator change, monotonicity and equality cases for forward refinement. For integer-scaled inverse roots, the inverse contribution decreases weakly under a split, with equality exactly at matching densities. The gap and ordering of the arithmetic factors of the sample formula are also checked. |
| §215.7 | Clock | Both four-place profiles, totals, identical normalized coefficients and failure of agreement at the registered marks |
| Theorem 215.7 | Area, Inverse | Finite normalization and cleared local weight identity. The integral reconstruction and cosine test are proved in the text. |
| Theorem 215.8 | Pairing, Area | Exact sum and difference tables, the two shares, the zero case and the opening arithmetic |
| Theorem 215.10 | Shells | The cross-product obstruction for a table with two strictly positive additive shifts, including the obstruction to common row scaling |
| Theorem 215.11 | Returns | Indistinguishable ordinary records, one- and two-lap return rules, nonexistence of a decoder from the ordinary record and terminal product, and separation with additional readings |
| Proposition 215.12 | Returns | The representative comparison for an integer count ratio and equal weighted totals. The manuscript treats general positive ratios. |

## Which quantities are counted?

For equal reference cells, let the list of phase counts have length M, sum K and sum of squares Q. Pairing represents the factor by the ordered pair of natural numbers (K², M Q). It proves the identities before any division. The coefficient needs a positive total.

For unequal cells Inverse.Realizes uses a list of registered cells, clock counts n, angle counts g, phase counts k and common positive multipliers A,D. The equation is A kᵢ² = D nᵢ gᵢ. Assuming positive clock counts and occupied totals, this is the cleared form of (215.6). With N, G and K denoting the three totals, the factor is A K²/(D N G). With Xᵢ=nᵢgᵢ and positive pivot X₀, the code proves the square criterion and recovers the normalized phase profile. The numeral 0 identifies a chosen pivot in the prose. The code permits any occupied position.

For the inverse split, r²=z n c and s²=z m d with a common positive scale z. The theorem compares (r+s)² and z(n+m)(c+d) even if the latter has no integer square root. The displayed analytic arguments in the manuscript do not require integrality.

The visible record in Returns can have an arbitrary value at each ordinary mark of each lap. The extra reading supplied to the hypothetical decoder is the terminal product at a positive even lap count. Granting every intermediate product would change the problem.

## Limits and physical identifications

The integrals, uniform convergence, Fourier averaging in (215.17)–(215.18), total variation, the test of an ellipse in Theorem 215.7 and the differential orbital reconstruction in Theorem 215.9 are analytic arguments in the manuscript. Python checks examples, including the second harmonic that passes the scalar comparison and fails the phase test. The Lean modules use natural numbers with denominators cleared. They do not import a real-analysis library.

Identifying the muscle interval weights, a particular supported clock, a completion fraction, a joint return or a source of replenishment requires physical premises. No formal declaration asserts those identifications. In particular, neither magnitude of the two marks in §215.9 is assigned to ATP or to an enclosing gravitational source.
