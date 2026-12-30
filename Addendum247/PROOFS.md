# Addendum 247 · Reading the proofs

The most direct entry point is [Synthesis247.lean](mathlib/Synthesis247.lean). Its theorem **common_enclosure** joins the selection counts, exact additive continuations, Dirichlet character and cyclotomic Galois character at the same least period. The table below identifies the supporting statements.

## Correspondence between the text and Lean

| Paper | Main Lean results | What the statement checks |
|---|---|---|
| 247.1, equation 247.1 | [single_pair_full](lean/R2D247/Multiplicity.lean), [choose_agrees, fourth_root_imaginary, binomial_sine](mathlib/Synthesis247.lean) | The earlier Pascal counts agree with Mathlib for all indices. At every natural count, the two parities produce the imaginary part of a power of i and the real sine value. |
| 247.2 | [sameFibres_iff, translate_unique, intertwine, Four.odd_sameFibres, Four.profiles_iff](lean/R2D247/TwoReadings.lean) | Equal classifications give a unique matching of attained outputs. Compatible operations descend. The two odd signs match the two arithmetic actions on the generator. The even positions are distinguished by their next outputs. |
| 247.3 | [finite_states_give_finite_profiles, profiles_are_states, state_refines_residue, isolated_exception](lean/R2D247/Consequences.lean) | A finite deterministic record and finite continuation types imply each other. The isolated first entry shows why the nonzero condition is needed. |
| Theorem 247.1 | [finite_implies_eventual, LeastPeriod.profile_iff](lean/R2D247/Profiles.lean), [Scalar.erase_transient, Scalar.shorten, Scalar.units, exact_classification](lean/R2D247/Reciprocity.lean) | Repetition implies eventual periodicity. Multiplication and cancellation remove the transient. Nonzero readings are precisely the units modulo the least period. |
| 247.4 | [finite_profiles_iff_dirichlet_of_mul](mathlib/Characters247.lean) | Standard Mathlib Dirichlet characters of positive level satisfy the exact equivalence over a nontrivial commutative monoid with zero and nonzero cancellation, in particular over the complex numbers. |
| Theorem 247.2 | [realize_span, adequacy_iff, exact_panel, reads_iff_character](lean/R2D247/Multiplicity.lean), [panel_iff_dirichlet](mathlib/Synthesis247.lean) | Every positive period occurs as the least common multiple of the chosen cutoffs. A record suffices exactly when its return is a multiple of the least period. The record-to-character equivalence does not need the extra nonzero assumption. |
| Proposition 247.3 | [factors_unique, omegaCount_mul, read_invariant, sign_no_tail](lean/R2D247/PrimeFlip.lean), [product_profiles_iff, additive_profiles_iff](lean/R2D247/Consequences.lean) | A recursively computed factor count is independent of prime order. There are two multiplicative signs. Every distinct pair of positive starts has a different additive continuation. |
| Theorem 247.4, finite part | [simultaneous_nonsquares, every_sample_has_negative_signs, chi53_values](lean/R2D247/Samples.lean), [all_finite_jacobi](mathlib/Jacobi247.lean), [all_finite_dirichlet](mathlib/Cyclotomic247.lean) | A finite list of primes admits a single Jacobi character with all the prescribed negative signs, including the prime 2. The proof constructs simultaneous nonsquare residues and uses Mathlib quadratic reciprocity. |
| Theorem 247.4, global part | [primesOneMod_mathlib](mathlib/Primes247.lean), [no_global_dirichlet, masked_profiles_infinite](mathlib/Cyclotomic247.lean) | Every candidate character fails at some prime outside any fixed finite exclusion set. The prime-existence premise of the standalone core is discharged. |
| 247.7, uniform bound | [fixed_family_iff, uniform_bound_iff](lean/R2D247/Samples.lean), [one_prime_defeats_bound](mathlib/Synthesis247.lean) | The abstract finite-family result assumes finitely many candidates below the chosen bound. For prime reversal a single prime defeats every complex character of every positive level up to the bound. |
| Corollary 247.5 | [powerAut_zeta, pullback_powerAut, finite_to_cyclotomic](mathlib/Cyclotomic247.lean), [common_enclosure](mathlib/Synthesis247.lean) | The pullback is a homomorphism on the automorphism group of the rational cyclotomic field. Its action on the primitive root and its value at every coprime positive exponent are proved. |

## Exact assumptions and boundaries

- All starts and multiplier arguments in the classification theorem are positive integers. Functions in Lean have domain Nat for convenience. Their value at zero is unused there. The binomial sine identity includes zero.
- The scalar reading is normalized and completely multiplicative, including on pairs with a common factor. Finiteness of the range, a finite list of exceptional primes and an initial period are not assumptions.
- The continuation characterization uses a nonzero value at some integer greater than one. The selection-record and positive-period characterizations do not require it. Modulus one covers the constant character.
- The least period refers to the entire function including its zeros. An inducing primitive character can have a different conductor.
- At a fixed positive modulus there are finitely many complex Dirichlet characters. Each is determined by its values on a finite group whose elements have finite order. The general uniform-bound lemma takes finite candidate lists as a premise. The stronger prime-flip obstruction for all bounded levels is proved directly.
- The prime-flip system is an example of a recursively compatible rule. Establishing the precise relation of that model to the R²D ontology is an interpretation in the paper. Its arithmetic behavior is formalized.
- Lean verifies the power automorphism and the pullback at every exponent coprime to the modulus. Calling the power automorphism at a prime arithmetic Frobenius uses [the classical cyclotomic formula](https://math.mit.edu/classes/18.785/2015fa/LectureNotes20.pdf#page=2). Coverage of all finite abelian Galois extensions of the rationals uses Kronecker–Weber. These two field-theoretic results are external to this package. No theorem asserts higher-rank reciprocity.
- The physical use of binomial multiplicities assumes the occupancy model in the [2022 Langmuir paper](https://doi.org/10.1021/acs.langmuir.2c01622). The mathematics counts the admitted selections. It makes no empirical statement about a sinusoidal time course.

## Continuity with the canon

The core builds the earlier [Selections](https://github.com/r2dscience/r2d-lean/blob/main/Addenda245-246/lean/R2D245/Selections.lean) and [Panels](https://github.com/r2dscience/r2d-lean/blob/main/Addenda245-246/lean/R2D246/Panels.lean) sources locally. The proof uses their actual selection-digit and joint-remainder theorems. The two imported modules remain separate from the 119 new core declarations and the 28 new Mathlib declarations.

## Verification record

The combined audits examined 363 core theorem declarations including imported R²D and generated proofs, and 45 in the Mathlib supplement including generated proofs. The audit checks each transitive axiom dependency against propext, Quot.sound and Classical.choice. These totals do not count independent discoveries. See [the index](THEOREMS.md) for the 147 named results written for Addendum 247. The separate [integer examples](checks/reproduce.py) provide a numerical check of the displayed formulas. Only the Lean proofs establish the quantified statements.
