# Proof index for Addendum 210

The [manuscript](text/addendum-210-what-closes-at-perihelion.md) contains nineteen numbered theorems and six corollaries. The [entry point](R2D210.lean) imports all twenty modules. Each list below uses the short names within the linked module. The full name of the main result is `R2D210.Bridge.count_to_angle`. The [audit](verification/axioms.txt) lists dependencies for all 196 declarations, including supporting lemmas. The [tests](Tests.lean) give 56 additional examples.

The orbit calculation measures the excess in turns. Multiply the mean excess η by 2π for the angle δ in radians. The shell compactness t = m/R varies over the cycle. The orbital scale x = m/p stays fixed. At radial phase χ, q = e cos χ and t = x(1 + q). The function C is the completion fraction relative to its value at infinity.

## What survives one return?

### Theorem 210.1 · §§210.1–2

[Turns](R2D210/Turns.lean) · `translates`, `relative`, `radial_history`, `at_return`, `same_endpoint`, `endpoint_count`, `closed_laps`, `return_iff`, `period`, `stationary`, `opposite`.

The joint clock returns after L times the additive order of h modulo K. The endpoint map after n cycles has exactly gcd(K,n) preimages at each attainable endpoint. These counts distinguish observing a return time from knowing the next direction.

### Theorem 210.2 · §210.3

[Labels](R2D210/Labels.lean) · `common`, `move_origin`, `reverse`, `differential`, `rotate_focus`, `rotate_balance`, `preserve_size`, `combined`, `circular`, `detect`, `unchanged`, `moving_reference`, `relative_return`, `accumulated`, `closed`.

A common phase preserves the directed complex marker of Addendum 209. Opposite phases multiply it by the square of the phase. The moving-reference identity separates the change of the marker from the change of the comparison direction. Cancellation requires a nonzero marker.

### Theorem 210.3 · §210.4

[Catalog](R2D210/Catalog.lean) · `uniform`, `full`, `total`, `same_distribution`, `update_iff`, `cut`, `realize`.

At each shell the allowed differences between two cyclic labels form a subset of prescribed size. A single joint catalog realizes the chosen finite profile. The visible distribution stays uniform. Fixing the surroundings counts exactly the selected subset.

## What fixes the angular comparison?

### Theorem 210.4 · §210.5

[Static](R2D210/Static.lean) · `total_derivative`, `circular_iff`, `integration`, `normalized`, `exterior`.

The differential relation R²NN′ = m makes N² + 2m/R constant on the positive exterior ray. Normalization at infinity fixes the constant. The manuscript supplies the circular geodesic interpretation of the differential relation.

### Theorem 210.5 · §210.6

[Static](R2D210/Static.lean) · `common_support`, `conserved_iff`, `fraction_iff`, `fraction_reciprocal`.

Given the circular relation, Q = 1/(NH). The identification fQ = f∞ is equivalent to NH = C. The area ruler, limiting count and identification with support enter as physical assumptions from the comparison in Addendum 208.

### Theorem 210.6 · §210.7

[Radial](R2D210/Radial.lean) · `semilatus`, `normalization`, `clock`, `endpoint_coefficient`, `factorization`, `gap_factors`.

Starting with the normalization and conserved quantities specified in the text, the two turning labels fix the coefficient in the radial polynomial. The factorization separates the turning gap from the remaining linear factor in y = p/R.

### Theorem 210.7 · §210.8

[Radial](R2D210/Radial.lean) · `derivative`, `acceleration`, `gap_positive`, `anomaly`, `rem_at`, `positive_iff`, `ratio`, `return_ratio`, `reciprocal_slope`.

The proof checks the substitution, sign conditions and positive angular ratio on the open arcs. The text chooses increasing azimuth and extends the ratio to the endpoints by continuity. [Profile](R2D210/Profile.lean) defines the interval mean for general C. [Orbit](R2D210/Orbit.lean) gives the reciprocal specialization.

### Theorem 210.8 · §210.9

[Mean](R2D210/Mean.lean) · `identity`, `remainder`, `local_bound`.  
[Orbit](R2D210/Orbit.lean) · `cos_zero`, `cos_square`, `moments`, `polynomial`, `integral_bound`, `coefficients`.

An algebraic bound on the reciprocal square root is integrated over the entire interval from 0 to 2π. The remainder after the two terms 3x and (3/8)(36 + 2e²)x² is at most 512x³ for 0 ≤ x ≤ 1/16 and |e| ≤ 1.

### Theorem 210.9 and Corollary 210.9.1 · §210.10

[Mean](R2D210/Mean.lean) · `moments`, `finite_bound`, `first`, `quarter_moments`, `four_bound`, `comparison`, `pair_bound`, `pair_limits`, `pair_matches`.  
[Orbit](R2D210/Orbit.lean) · `four_error`.

The finite list reproduces the first two coefficients when its first two moments agree with the phase mean. Four equally spaced phases work at every origin. An opposite pair preserves the second coefficient precisely when 2q² = e². The samples evaluate the model’s angular density at prescribed radial phases.

## How does a count enter the angle?

### Theorem 210.10 · §210.11

[Bridge](R2D210/Bridge.lean) · `shells`.  
[Dyadic](R2D210/Dyadic.lean) · `ratio`, `difference`, `cascade`, `threshold`, `change_iff`, `transfer`.

The normalized two-shell count is C(t/2)/C(t). Summing the differences at successive halvings proves that twice the deficit of this ratio divided by t has limit β exactly when (C(t) − 1)/t has the same limit. No differentiability hypothesis is needed for this equivalence.

### Theorem 210.11 and Corollary 210.11.1 · §210.12

[Profile](R2D210/Profile.lean) · `split`, `close`, `approx`, `transfer`.  
[Bridge](R2D210/Bridge.lean) · `origin`, `extend`, `restore`, `same_reading`, `count_to_angle`, `three_iff`.

The extended slope is continuous at zero. Its weighted contribution to the phase mean divided by x tends to β. Adding the reciprocal part gives 3 + β. Under the stated existence hypothesis the coefficient is three exactly when β = 0. Lean uses a continuous profile on the real line. For a profile given only near zero one may restrict to a small closed interval and extend constantly past its ends. Only values on 0 ≤ t ≤ 2x enter the limit.

### Theorem 210.12 · §210.13

[Control](R2D210/Control.lean) · `gradient`, `readings`, `clock`, `endpoint_coefficient`, `solved`, `factorization`, `positive`, `return_ratio`, `coefficient_slope`, `rem_slope`, `angle_slope`.  
[Radial](R2D210/Radial.lean) · `general_slope`, `flat_slope`, `increment`.

For the second clock N = 1 − t and H = 1, Lean computes the local coefficient 3/2 at every radial mark. The compact-interval argument for averaging this derivative is in the manuscript. The text also specializes the slope formula to the family H = N raised to the power −γ.

## What does Mercury determine?

### Theorem 210.13 and Corollary 210.13.1 · §§210.14–15

[Mercury](R2D210/Mercury.lean) · `turning_size`, `x_bounds`, `period_bounds`, `per_return`, `leading`, `flat_radial`, `support_only`, `full`.  
[Certificate](R2D210/Certificate.lean) · `integral`, `any_origin`, `difference`, `radial_part`.

With the decimals in (210.29) fixed, the leading value lies between 42.98047540973 and 42.98047540974 arcseconds per nominal Julian century. The integral and all four-mark estimates lie between 42.98048057139 and 42.98048057140. These bounds concern arithmetic and approximation at a common nominal period. Observational uncertainty and physical perturbations are outside the certificate.

### Theorem 210.14 · §210.16

[Blind](R2D210/Blind.lean) · `normalized`, `rewrite`, `band`, `distinct`, `zero_mean`, `equal_advance`.

Fix one scale x. Each altered profile stays positive on the band. Its signed change in angular density is a multiple of q − q³. The integral of this change is exactly zero for every eccentricity. A shell with q = 1/2 distinguishes the altered profile from the reciprocal profile on the full band when the multiplier is nonzero.

### Theorem 210.15 and Corollary 210.15.1 · §210.17

[Inverse](R2D210/Inverse.lean) · `at_zero`, `circular`, `recover`, `unique`.  
[Static](R2D210/Static.lean) · `diagnostic`, `read_fraction`.

For 0 < x < 1/6, taking the limit through small positive eccentricities recovers C(x) by multiplying the limiting frequency ratio by √(1 − 6x). Varying x moves the center of the comparison. The clock test follows by substitution.

## Scope of §210.18

The formal results use the stated readings of the clock, support and compatible count. Identifying them physically, adopting test-body geodesic motion and assigning the quoted elements to turning labels are steps in the manuscript. The S2 calculation and independent integration in [checks.py](checks.py) are numerical checks. [clock_checks.py](clock_checks.py) provides additional finite and high-precision checks.

## What survives one crossing?

In §§210.19–22, Φ is a swept angle in radians from the initial direction. Lean uses **a** and **b** for the profile parameters λ and μ, **u** for χ and **l** for the label assignment. The polynomial Jₑ is called **wave** and g is called **gain**. The interval integral is taken directly over the profile of Theorem 210.14. These integral identities hold for arbitrary real parameters λ and μ. The text restricts their physical use to the positive band verified in that theorem.

### Theorem 210.16 · §210.19 · (210.40)–(210.42)

[Crossing](R2D210/Crossing.lean) · `harmonic`, `radius_iff`, `direction`, `two_passages`, `rate_split`, `integral_drift`, `swept`, `difference`, `apses`.

The harmonic mean of the turning radii equals p. At the two marks the radial derivatives are pe and −pe. After the square root in the profile cancels the denominator, direct integration gives the difference between angles at an arbitrary phase. Aphelion and the full return both erase it. The harmonic identity assumes p > 0. The integral uses 0 < x ≤ 1/16 and |e| ≤ 1.

### Theorem 210.17 and Corollary 210.17.1 · §210.20 · (210.43)–(210.46)

[Signal](R2D210/Signal.lean) · `at_one`, `odd`, `circle`, `origin`, `mono`, `positive`, `zero_iff`, `magnitude`, `bound`, `peak_iff`.  
[Crossing](R2D210/Crossing.lean) · `at_shell`, `outward`, `inward`, `recover`, `separation`, `greatest_iff`.

For 0 < e < 1 the gain is positive. For distinct parameters the absolute angular separation reaches its upper bound exactly at R = p, where the rates agree. The sign distinguishes the two passages for a given nonzero change in parameter. One exact outward reading recovers λ in the specified family. At zero eccentricity the polynomial vanishes identically.

### Theorem 210.18 and Corollary 210.18.1 · §210.21 · (210.47)–(210.49)

[AngleCounts](R2D210/AngleCounts.lean) · `constant`, `single`, `affine`, `unmarked`.  
[Marked](R2D210/Marked.lean) · `erased`, `retained`, `outward_count`, `unique_outward`, `direction_dropped`, `overlap`, `resolution`.

The count is the cardinality of the labels in a fiber. Theorems for the actual integrals specialize the affine counting identity to the phase-dependent response. Each turning angle retains the full label count. Each nonturning mark preserves the multiplicity of the parameter, including repeated labels. The sum for an unmarked crossing concerns **signed differences from the corresponding reciprocal angle**. The two occurrences remain distinct even if their numerical values agree. The resolution theorem characterizes overlap of closed intervals by the weak inequality. Its negation is precisely (210.49). Intervals touching at one point overlap.

### Theorem 210.19 · §210.22 · (210.50)

[CrossingMercury](R2D210/CrossingMercury.lean) · `radians`, `milliarcseconds`.  
[Marked](R2D210/Marked.lean) · `mercury_angle`.

The first two certificates bound the gain in radians and milliarcseconds for the rational inputs of (210.29). The final certificate identifies the difference of two definite integrals for λ = 1 and λ = 0 with that same interval. The conversion uses 648000000/π milliarcseconds per radian and no period factor. [Independent checks](crossing_checks.py) compare the two original angular densities by numerical quadrature and enumerate small finite families exactly.
