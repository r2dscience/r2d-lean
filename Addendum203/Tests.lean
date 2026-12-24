import R2D203

open R2D203

example : EntropyAtom 11 := (prime_entropy_atom 11).2 (by decide)
example : ¬ EntropyAtom 12 := by rw [prime_entropy_atom]; decide
example : Cover 2 6 := by
  exact (prime_index_replacement 2 3 (by decide) (by decide)).2 (by decide)
example : ¬ Cover 1 4 := by
  have h := prime_index_replacement 1 4 (by decide) (by decide)
  simp at h
  exact fun H => (by decide : ¬ Nat.Prime 4) (h.mp H)
example : (readings 12 4).card = 4 := by decide
example : (joint 6 8).card = 24 := by decide
example : (0,1) ∉ joint 6 8 := by decide
example : joint 3 4 = (Finset.range 3) ×ˢ (Finset.range 4) := by
  exact coprime_full_pairing 3 4 (by decide) (by decide) (by decide)
example : R 8 = 840 := by decide
example : R 9 = 2520 := by decide
example : R 10 = R 9 := by decide
example : entropy (R 9) - entropy (R 8) = Real.log 3 := by
  rw [show R 9 = R 8 * 3 by decide, refinement_log _ _ (R_pos 8) (by decide)]
  rfl
