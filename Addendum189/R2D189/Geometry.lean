import R2D189.Limit
import R2D189.LabelCost
import R2D189.Tables

/-!
# Exact distance for nested readings

This is an implication from explicitly stated metric hypotheses. The Lean file
does not import or postulate an instance of the adelic construction. The
hypotheses below require equality only for a complete uniform record, plus
invariance under independent products, and the one-sided refinement bound.
-/

noncomputable section
open scoped Classical
open Real
namespace R2D189
open Average

/-- A reading Y is determined by X if equal X readings always have equal Y readings. -/
def Nested {Ω α β : Type} (X : Ω → α) (Y : Ω → β) : Prop :=
  ∀ a b, X a = X b → Y a = Y b

/-- Finite consequences of the geometric model used in the proof.
Every variable in a single distance has the same underlying sample space.
No equality for general nonuniform nested readings is required here. -/
structure Geometry (P : Type) [PseudoMetricSpace P] where
  point : ∀ {Ω α : Type} [Fintype Ω], (Ω → α) → P
  /-- One-sided projection estimate. -/
  projection : ∀ {Ω α β : Type} [Fintype Ω] [Nonempty Ω]
    (X : Ω → α) (Y : Ω → β), Nested X Y →
    dist (point X) (point Y) ^ 2 ≤ entropy X - entropy Y
  /-- The first reading retains the full original outcome. Both readings
  ignore a fresh coordinate with M values. -/
  uniform : ∀ {Ω β : Type} [Fintype Ω] [Nonempty Ω] (Y : Ω → β)
    (M : ℕ), 0 < M →
    dist (point (fun z : Ω × Fin M => z.1)) (point (fun z : Ω × Fin M => Y z.1)) ^ 2 =
    log (Fintype.card Ω) - entropy Y
  /-- The independent-product law on n identical pairs of readings. -/
  replicate : ∀ {Ω α β : Type} [Fintype Ω] [Nonempty Ω]
    (X : Ω → α) (Y : Ω → β) (n : ℕ), 0 < n →
    dist (point (copies n X)) (point (copies n Y)) ^ 2 =
      n * dist (point X) (point Y) ^ 2
  /-- The independent-product law on one pair and a uniform label
  compared with a constant. Independence is stated by exact fibre sizes. -/
  adjoin : ∀ {Ω α β : Type} [Fintype Ω] [Nonempty Ω]
    (X : Ω → α) (Y : Ω → β) (M : ℕ) (R : Ω × Fin M → Fin M), 0 < M →
    Nested X Y →
    (∀ a : Ω, ∀ r : Fin M,
      Fintype.card {z : Ω × Fin M // X z.1 = X a ∧ R z = r} = size X a) →
    dist (point (fun z : Ω × Fin M => (X z.1, R z)))
      (point (fun z : Ω × Fin M => Y z.1)) ^ 2 =
      dist (point X) (point Y) ^ 2 + log M

variable {P Ω α β γ : Type} [PseudoMetricSpace P] [Fintype Ω] [Nonempty Ω]

theorem entropy_swap (X : Ω → α) (Y : Ω → β) :
    entropy (fun a => (X a,Y a)) = entropy (fun a => (Y a,X a)) := by
  apply (nested_entropy_eq_iff (X := fun a => (X a,Y a))
    (Y := fun a => (Y a,X a)) (by simp [and_comm])).mpr
  simp [and_comm]

omit [Fintype Ω] [Nonempty Ω] in
theorem nested_copies {X : Ω → α} {Y : Ω → β} (h : Nested X Y) (n : ℕ) :
    Nested (copies n X) (copies n Y) :=
  fun a b eq => funext fun i => h (a i) (b i) (congrFun eq i)

omit [Nonempty Ω] in
theorem entropy_le_total (X : Ω → α) : entropy X ≤ log (Fintype.card Ω) :=
  sub_le_self _ (mean_nonneg X)

namespace Geometry
variable (G : Geometry P)

/-- Apply the one-sided estimate twice to the two projections of the joint reading. -/
theorem via_joint (X : Ω → α) (Y : Ω → β) {e : ℝ}
    (hx : entropy (fun a => (X a,Y a)) - entropy X ≤ e)
    (hy : entropy (fun a => (Y a,X a)) - entropy Y ≤ e) :
    dist (G.point X) (G.point Y) ≤ 2 * √e := by
  let J (a : Ω) := (X a,Y a)
  rw [entropy_swap Y X] at hy
  have h₁ : dist (G.point J) (G.point X) ^ 2 ≤ e :=
    (G.projection J X (fun _ _ h => (Prod.mk.inj h).1)).trans hx
  have h₂ : dist (G.point J) (G.point Y) ^ 2 ≤ e :=
    (G.projection J Y (fun _ _ h => (Prod.mk.inj h).2)).trans hy
  have tri := dist_triangle (G.point X) (G.point J) (G.point Y)
  rw [dist_comm (G.point X) (G.point J)] at tri
  rw [two_mul]
  exact tri.trans (add_le_add (Real.le_sqrt_of_sq_le h₁) (Real.le_sqrt_of_sq_le h₂))

/-- A finite inequality, before replication or passage to a limit. -/
theorem compare_label (X : Ω → α) (Y : Ω → β) (h : Nested X Y)
    (M : ℕ) (hm : 0 < M) {e : ℝ}
    (cost : log 3 + avg (fun a => |log (size X a) - log M|) ≤ e) :
    |√(log (Fintype.card Ω) - entropy Y) -
     √(dist (G.point X) (G.point Y) ^ 2 + log M)| ≤ 2 * √e := by
  letI : NeZero M := ⟨hm.ne'⟩
  let A (z : Ω × Fin M) := z.1
  let B (z : Ω × Fin M) := (X z.1, label X M z)
  let C (z : Ω × Fin M) := Y z.1
  have hb := G.via_joint A B ((label_cost_forward X M hm).trans cost)
    ((label_cost_backward X M hm).trans cost)
  have hu := G.uniform Y M hm
  have hi := G.adjoin X Y M (label X M) hm h (label_fiber X M)
  rw [← hu, ← hi, Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg]
  exact (abs_dist_sub_le (G.point A) (G.point B) (G.point C)).trans hb

/-- Each tensor power gives a numerical bound on the very same unknown squared distance. -/
theorem replica_bound (X : Ω → α) (Y : Ω → β) (h : Nested X Y) (n : ℕ) (hn : 0 < n) :
    |√(log (Fintype.card Ω) - entropy Y) -
     √(dist (G.point X) (G.point Y)^2 + log (alphabet (avg (logSize X)) n)/n)| ≤
    2 * √((log 6 + √((n:ℝ)*variance (logSize X)))/n) := by
  have c := G.compare_label (copies n X) (copies n Y) (nested_copies h n)
    _ (alphabet_pos _ n) (label_error n X)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, copies_entropy,
      ← mul_sub, G.replicate X Y n hn] at c
  apply comparison_bound (by positivity : (0:ℝ) < n)
    (sqrt_nonneg _) (sqrt_nonneg _)
    (add_nonneg (log_nonneg (by norm_num : (1:ℝ) ≤ 6)) (sqrt_nonneg _)) _ _ c
  · exact Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (entropy_le_total Y)))
  · have hp := alphabet_pos (avg (logSize X)) n
    exact Real.sq_sqrt (add_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hp)))

/-- Theorem 189.1, including arbitrary unequal, nonempty fibres. -/
theorem nested_distance (X : Ω → α) (Y : Ω → β) (h : Nested X Y) :
    dist (G.point X) (G.point Y) ^ 2 = entropy X - entropy Y := by
  have e := comparison_limit (mean_nonneg X) (variance_nonneg (logSize X))
    (sub_nonneg.mpr (entropy_le_total Y)) (sq_nonneg (dist (G.point X) (G.point Y)))
    (G.replica_bound X Y h)
  rw [e, sub_right_comm]
  rfl

theorem distance_tables (X : Ω → α) (Y : Ω → β) (h : Nested X Y) :
    dist (G.point X) (G.point Y) ^ 2 =
    log ((tables Y : ℝ) / tables X) / Fintype.card Ω :=
  (G.nested_distance X Y h).trans (entropy_ratio X Y)

/-- No metric loss precisely when the second reading recovers the first. -/
theorem zero_iff (X : Ω → α) (Y : Ω → β) (h : Nested X Y) :
    dist (G.point X) (G.point Y) = 0 ↔ Nested Y X := by
  rw [← sq_eq_zero_iff, G.nested_distance X Y h, sub_eq_zero]
  exact nested_entropy_eq_iff h

theorem nested_pythagoras (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (h : Nested X Y) (k : Nested Y Z) :
    dist (G.point X) (G.point Z)^2 =
      dist (G.point X) (G.point Y)^2 + dist (G.point Y) (G.point Z)^2 := by
  rw [G.nested_distance X Z (fun a b e => k a b (h a b e)),
      G.nested_distance X Y h, G.nested_distance Y Z k]
  ring

end Geometry
end R2D189
