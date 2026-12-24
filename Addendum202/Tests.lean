import R2D202
open R2D202

-- Two receiving identities, of which the first has three continuations
-- and the second only the common reference.
def unequal (x : Fin 2) (b : Fin 3) : Prop := x = 0 ∨ b = 0

example : Nat.card (Quotient (Setoid.ker (@receive _ _ unequal))) = 2 := by
  rw [common_section_count unequal 0 (by intro x; exact Or.inr rfl)]
  simp [Nat.card_eq_fintype_card]

example : Nat.card (PairDomain D0) = 18 :=
  common_background_not_neutral.2.2.2.1
example : Nat.card (PairDomain D1) = 12 :=
  common_background_not_neutral.2.2.2.2

example : Real.log ((6*18:ℝ)/(4*12)) =
    2*Real.log (3/2) := by
  rw [excess_log_exact (6:ℝ) 4 18 12 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  ring_nf

example : |Real.log ((101:ℝ)/100)| ≤ 1/100 :=
  defect_log_bound 101 100 100 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

example : Nat.card (Plus 6 4 2 3) = 144 := by
  rw [plus_card]
  decide

example : Nat.card (Ref 4 3) = 64 := by
  rw [ref_card]
  decide

-- Arbitrary correlated extensions with an admitted common continuation.
def jointC (x : Plus 6 4 2 3) (b : Fin 3) : Prop :=
  b = 0 ∨ x.1 0 = 0

def jointD (x : Ref 4 3) (b : Fin 3) : Prop :=
  b = 0 ∨ (x 0 = 0 ∧ x 1 = 1)

example : Nat.card (Quotient (Setoid.ker (@receive _ _ jointC))) = 144 := by
  rw [common_section_count jointC 0 (by intro x; exact Or.inl rfl), plus_card]
  decide

example : Nat.card (Quotient (Setoid.ker (@receive _ _ jointD))) = 64 := by
  rw [common_section_count jointD 0 (by intro x; exact Or.inl rfl), ref_card]
  decide
