import R2DSpectral.Whole
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# A two-site model of the joint projection theorem

At two sites the size-m diagonal is the identity matrix. A restriction to
the size-n diagonal factors the n-dimensional identity through the
m-dimensional space. This module proves that comparison criterion over
any field. It then instantiates the abstract hypotheses of the projection
theorem and computes the possible prices at unit separation.
-/

namespace R2DSpectral.RankExample

open Joint Whole

noncomputable section

variable (K : Type*) [Field K]

/-- The two local matrices must give the smaller identity when composed.
The matrix on the right is written in its transposed orientation. -/
def factors (m n : ℕ) : Prop :=
  ∃ (f : (Fin m → K) →ₗ[K] (Fin n → K)) (g : (Fin n → K) →ₗ[K] (Fin m → K)),
    Function.LeftInverse f g

theorem factors_iff (m n : ℕ) : factors K m n ↔ n ≤ m := by
  constructor
  · rintro ⟨f, g, hg⟩
    simpa only [Module.finrank_fin_fun] using
      LinearMap.finrank_le_finrank_of_injective (f := g) hg.injective
  · intro h
    let f : (Fin m → K) →ₗ[K] (Fin n → K) :=
      { toFun := fun v i => v (Fin.castLE h i)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let g : (Fin n → K) →ₗ[K] (Fin m → K) :=
      { toFun := fun v i => if hi : i.val < n then v ⟨i.val, hi⟩ else 0
        map_add' := by
          intro a b
          funext i
          by_cases hi : i.val < n <;> simp [hi]
        map_smul' := by
          intro a b
          funext i
          by_cases hi : i.val < n <;> simp [hi] }
    refine ⟨f, g, fun v => ?_⟩
    funext i
    exact dif_pos i.isLt

variable {T : Type*} [Fintype T]

/-- Tagged alternatives add the number of diagonal labels. Independent
choices multiply it. Empty labels and the empty product are allowed. -/
def size (s : T → ℕ) : Expr T → ℕ
  | .lit k => k
  | .var i => s i
  | .add p q => size s p + size s q
  | .mul p q => size s p * size s q
  | .pow p n => size s p ^ n
  | .total f => ∑ i, size s (f i)

theorem size_cast (s : T → ℕ) (p : Expr T) :
    (size s p : ℝ) = p.eval (fun i => (s i : ℝ)) := by
  induction p <;> simp_all only [size, Expr.eval, Nat.cast_add, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_sum]

/-- Reference labels use the three nonempty subsets of a pair of sites.
The pair (none) has rank two and either singleton has rank one. -/
def ranks (r : T → ℕ) : T ⊕ Option Bool → ℕ
  | .inl t => r t
  | .inr none => 2
  | .inr (some _) => 1

variable (r : T → ℕ) (hr : ∀ t, 0 < r t)

/-- All comparisons in the stage are actual identity factorizations.
Strict comparison holds with one copy for every power. -/
def stage : Stage T (Option Bool) Unit where
  scale := 1
  scale_pos := zero_lt_one
  width l := if l.isNone then 1 else 0
  point _ j := ↑(ranks r j)
  point_cont := continuous_const
  point_pos := by
    intro _ j
    apply Nat.cast_pos.mpr
    rcases j with t | (_ | b)
    · exact hr t
    · exact Nat.zero_lt_succ _
    · exact Nat.zero_lt_succ _
  arrow p q := factors K (size (ranks r) p) (size (ranks r) q)
  sound := by
    intro p q hpq _
    rw [← size_cast, ← size_cast]
    exact Nat.cast_le.mpr ((factors_iff K _ _).mp hpq)
  strict := by
    intro p q h
    have hlt := (h ()).2
    rw [← size_cast, ← size_cast] at hlt
    refine ⟨1, Nat.zero_lt_one, fun n _ => (factors_iff K _ _).mpr ?_⟩
    simp only [size, one_mul]
    exact Nat.pow_le_pow_left (Nat.cast_lt.mp hlt).le _

/-- The sole spectral point satisfies the prescribed widths and is
therefore in the calibrated space. -/
theorem calibrated : () ∈ (stage K r hr).fiber := by
  intro l
  cases l <;> simp [stage, ranks]

/-- A single enclosure consisting of this pair of sites. -/
def tower : Tower (fun _ : Unit => stage K r hr) where
  restrict _ := id
  restrict_cont _ := continuous_id
  restrict_id _ := rfl
  restrict_comp _ _ _ := rfl
  normalize := by
    intro _ _ _ _ _
    simp [stage]

theorem prices (h : T → ℝ) :
    h ∈ (tower K r hr).system.values ↔ h = fun i => Real.logb 2 (r i) := by
  rw [Extension.System.mem_values_iff]
  constructor
  · intro hp
    obtain ⟨x, hx⟩ := hp ()
    rw [← hx]
    funext i
    change (stage K r hr).price x i = _
    simp [Stage.price, stage, ranks]
  · rintro rfl _
    refine ⟨⟨(), calibrated K r hr⟩, ?_⟩
    funext i
    change (stage K r hr).price _ i = _
    simp [Stage.price, stage, ranks]

/-- The finite comparison tests determine every rank price simultaneously. -/
theorem passes_iff (h : T → ℝ) :
    (stage K r hr).passes h ↔ h = fun i => Real.logb 2 (r i) := by
  rw [← prices K r hr, (tower K r hr).projection]
  exact ⟨fun hp _ => hp, fun hp => hp ()⟩

end

end R2DSpectral.RankExample
