import R2D181

/-!
This file prints the transitive axiom dependencies of each theorem.
Run:  lake build && lake env lean Audit.lean
-/

#check R2D.stable_iff_update
#check R2D.can_merge_iff
#check R2D.Stairs.least_presentations
#check R2D.Stairs.addendum181

#print axioms R2D.stable_iff_update
#print axioms R2D.exact_of_step
#print axioms R2D.stable_predicts
#print axioms R2D.Exact.same_of_merge
#print axioms R2D.Same.after_step
#print axioms R2D.profile_exact
#print axioms R2D.profile_coarsest
#print axioms R2D.can_merge_iff
#print axioms R2D.profiles_covered
#print axioms R2D.Stairs.old_experiments_preserved
#print axioms R2D.Stairs.flip_light
#print axioms R2D.Stairs.light_exact
#print axioms R2D.Stairs.reversal_class
#print axioms R2D.Stairs.both_off_split
#print axioms R2D.Stairs.light_not_stable
#print axioms R2D.Stairs.recover_positions
#print axioms R2D.Stairs.extended_class
#print axioms R2D.Stairs.extended_separates
#print axioms R2D.Stairs.with_movement
#print axioms R2D.Stairs.least_presentations
#print axioms R2D.Stairs.two_suffice
#print axioms R2D.Stairs.two_necessary
#print axioms R2D.Stairs.code_roundtrip
#print axioms R2D.Stairs.four_suffice
#print axioms R2D.Stairs.four_necessary
#print axioms R2D.Stairs.reversal_minimum
#print axioms R2D.Stairs.extended_minimum
#print axioms R2D.Stairs.addendum181
