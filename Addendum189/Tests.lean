import R2D189

/-! Concrete regressions and type-level checks for the published claims. -/
noncomputable section
open R2D189
namespace Examples

def fine (a : Fin 4) : ℕ := min a.val 2
def merged (x : ℕ) : Bool := decide (x ≥ 2)
def coarse : Fin 4 → Bool := merged ∘ fine
def three (a : Fin 3) : ℕ := a.val

theorem nesting : Nested fine coarse :=
  fun _ _ h => congrArg merged h

example : ¬Nested coarse fine := by
  intro h
  exact (by decide : fine 0 ≠ fine 1) (h 0 1 rfl)

theorem computable_size {Ω α : Type} [Fintype Ω] [DecidableEq α] (X : Ω → α) (a : Ω) :
    size X a = (Finset.univ.filter fun b => X b = X a).card := by
  rw [size_filter]
  congr

theorem four_counts : tables fine = 4 ∧ tables coarse = 16 := by
  simp only [tables_prod, computable_size]
  decide

theorem three_counts : tables three = 1 ∧ tables (merged ∘ three) = 4 := by
  simp only [tables_prod, computable_size]
  decide

theorem first_loss : entropy fine - entropy coarse = Real.log 2 / 2 := by
  rw [entropy_ratio, four_counts.1, four_counts.2, Fintype.card_fin]
  norm_num
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num
  ring

example : entropy three - entropy (merged ∘ three) = 2 * Real.log 2 / 3 := by
  rw [entropy_ratio, three_counts.1, three_counts.2, Fintype.card_fin]
  norm_num
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

example {P : Type} [PseudoMetricSpace P] (G : Geometry P) :
    dist (G.point fine) (G.point coarse) ^ 2 = Real.log 2 / 2 :=
  (G.nested_distance _ _ nesting).trans first_loss

example {P : Type} [PseudoMetricSpace P] (G : Geometry P) :
    0 < dist (G.point fine) (G.point coarse) := by
  have ne : ¬Nested coarse fine := fun h => (by decide : fine 0 ≠ fine 1) (h 0 1 rfl)
  exact lt_of_le_of_ne dist_nonneg (Ne.symm (mt (G.zero_iff _ _ nesting).mp ne))

example : dist (Probes.point fine 2 (by norm_num)) (Probes.point coarse 2 (by norm_num)) ^ 2 =
    Real.log 2 / 2 :=
  (Probes.squared_gap (X := fine) (Y := coarse) (fun a b => nesting b a)).trans first_loss

example : dist (Probes.point fine 1 (by norm_num)) (Probes.point coarse 1 (by norm_num)) =
    Real.log 2 / 2 :=
  (Probes.linear_gap (X := fine) (Y := coarse) (fun a b => nesting b a)).trans first_loss

example : Signs.total Signs.sq 2 0 = 8 := rfl
example : Signs.total Int.natAbs 2 0 = 4 := rfl
example : Signs.multiplicity 2 0 = 2 := rfl
example : Signs.total Signs.visibleBits 2 0 = 6 := Signs.two_sign_entropy_gap.2.2.2.1
example : (Coupling.rank (3 : Fin 5) (1 : Fin 3)).val = 2 := by decide
example : (Finset.univ.filter (fun p : Fin 5 × Fin 3 => Coupling.rank p.1 p.2 = 1)).card = 5 :=
  Coupling.fiber_card _ _ _
example : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
example : Digits.prefixPairs 2 (fun i => if i < 2 then 1 else 0)
    (fun i => if i < 2 then 1 else 0) * Real.log 3 = Real.log (3 ^ 2) :=
  Digits.uniform_digits _ _

end Examples
