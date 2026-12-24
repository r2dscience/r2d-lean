# Correspondence between manuscript and Lean

All declarations are in namespace R2D203 in R2D203.lean.

| Manuscript | Principal verified declarations | Supporting declarations |
|---|---|---|
| 203.1 | prime_entropy_atom, entropy_prime_sum | entropy_mul, entropy_injective_pos |
| 203.2 | recurrence_classification | shift_many, stable_period, stable_reduce, residue_shift, residue_return, residue_period_unique, residue_readings_count |
| 203.3 | prime_index_replacement | refinement_iff_dvd, refinement_log, prime_history_unique |
| 203.4 | joint_mem_iff, joint_count, shared_multiplicity | coprime_full_pairing, shared_greatest, full_pairing_iff_coprime |
| 203.5 | arithmetic_entropy_increment, arithmetic_entropy_growth | R_pos, R_dvd_iff, prime_pow_dvd_R, R_nonprimepow_step, R_primepow_step |

Theorem 203.2 takes an arbitrary Setoid on natural-number marks, with simultaneous shift equivalence and a positive return. It derives the least positive period and the classification, rather than assuming that it is a residue relation. Theorem 203.3's Cover definition models all intermediate divisors as available; the classification theorem and refinement criterion justify this for the full cyclic lattice. Theorem 203.4 constructs the joint domain as a finite image of the common recurrence, then derives the exact count and membership criterion. Theorem 203.5 proves the prime-power increments of the defined recursive least common multiple, not an assumed formula for von Mangoldt.

The finite fiber cardinality and prime-power max/min equations discussed in the manuscript are elementary corollaries of the joint/residue count results, supported by the included finite checks. The proof bodies of all 29 declarations are kernel checked.
