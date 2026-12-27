# Addendum 218 — Proof guide

Each source file has a namespace under R2D218. The [index](verification/theorems.csv) gives the declaration name, location and audited axiom dependencies. The manuscript uses signed real weights when comparing instantaneous rates. Lean proves the integer statements, including the corresponding rational identities with denominators cleared.

| Text | Module | What Lean checks |
|---|---|---|
| Proposition 218.1 | [Samples](R2D218/Samples.lean) | The reciprocal expression after clearing denominators, valid denominators, strict order at fixed total, common replication and four worked values |
| Proposition 218.2 | [Winding](R2D218/Winding.lean) | A compensating shift preserves the sum. Knowing both the sum and the difference determines the two entries. Apply to each signed quadrature separately. |
| Theorem 218.3 | Winding | The kernel of the unwrapped integer substitution, necessity and sufficiency, its two specializations, and the two-row versus three-row inverse |
| Theorem 218.5 and Corollary 218.5.1 | [Area](R2D218/Area.lean) | Inversion, admissibility, uniqueness, and both exact rational examples of §218.8 |
| Theorem 218.6 | [Joint](R2D218/Joint.lean) | Equivalence to fixed margins, the full set of assignments, its size, the obstruction to decoding without a further measurement and the sufficiency of one cell |
| Theorem 218.7 | [Rates](R2D218/Rates.lean) | Injectivity of the scaled linear transformation, equivalence to one exchange, the scale total and the two rows of the worked example |
| Theorem 218.8 and Corollary 218.8.1 | [Contrast](R2D218/Contrast.lean) | The exact difference under exchange, the condition on a fourth reading, cancellation of total power and separate recovery from either subtotal |

## Conventions

Winding uses q for the extra radial integer called r in the manuscript. The weight of the additional row q = 2 is a counting example. Angular arguments are unwrapped where the comparison counts turns. The argument about opposite phases is a separate complex signal calculation.

Area represents slopes by m = 3u − 3v and n = 3u − 2v. These u and v are local to the inverse proof, with u/v the area fraction. They are unrelated to the entries in the tidal table. For R = p/q with q positive and 0 < u < v, the criterion is 3p < 2q. The normalization permits any common nonzero factor after sign and denominator adjustment. The decimal inputs are exact only as printed numbers.

Joint orders the entries as M₂, N₂, O₁, Q₁. Its enumeration assumes nonnegative integer weights. The signed exchange identity itself allows all integers. Rates writes β = b/d, then uses the triple (X + Y, b(X + Y) − dX, Z). The second entry is dE/K and the third is B/H. The proof requires d nonzero. The divisions by K and H belong to the fixed calibration.

Contrast uses a, b, c, d for four coefficients. The exchange changes their weighted sum by k(a − b − c + d). The necessity of nonzero contrast on a restricted feasible set presupposes at least two admissible tables. For total dissipation the coefficient vector is (2f − 2g, 2f − 3g, f − 2g, f − 3g). Its contrast is zero, while the two row contributions have contrasts g and −g.

## Scope of the verification

The manuscript supplies the continuous calculation in (218.7a), the action identity in Proposition 218.4, the differentiation in (218.14), and the physical interpretation of the rate and heat equations. The Lean files do not assume those empirical identifications as axioms. The model reduction uses the selected terms of Daher et al., at a fixed state with common coefficients and all other contributions held fixed.

The Python checks use exact fractions for printed decimals, synthetic rational coefficients to test the exchange over all 2,514 admissible shifts in the chosen unit, and a separate SI evaluation for the example power. The rounding envelopes vary printed values by half their last displayed place. These are arithmetic sensitivity bounds, not confidence intervals. The full exchange is a constructed comparison. An independent measurement would require sufficient experimental resolution and isolation of the specified components.
