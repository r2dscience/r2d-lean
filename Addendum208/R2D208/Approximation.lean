import R2D208.Binomial
import R2D208.Estimates
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# A bounded shift of the squared threshold

The cube in the definition of the closed ball only ensures finiteness.
Membership is exactly the real squared-distance comparison, including at
integer boundary points and at negative arguments. The gap of one unit
in slack is used to pass from a closed ball to the strict native test.
-/

namespace R2D208.Approximation
open R2D208.Binomial Finset
set_option autoImplicit false
noncomputable section

def radiusSq (t : Triple) : ℝ :=
  (t.1.natAbs:ℝ)^2 + (t.2.1.natAbs:ℝ)^2 + (t.2.2.natAbs:ℝ)^2

def ball (s : ℝ) : Finset Triple :=
  (box ⌈Real.sqrt s⌉₊).filter (fun t => radiusSq t ≤ s)

def slack (D : ℝ) : ℝ := 4*(D/2 + 4*D^2) + 1

theorem slack_pos {D : ℝ} (hd : 0 < D) : 0 < slack D := by
  unfold slack
  positivity

theorem in_box {s : ℝ} {j : ℕ} {t : Triple} (h : radiusSq t ≤ s)
    (hu : Real.sqrt s ≤ j) : t ∈ box j := by
  unfold radiusSq at h
  have bound (a : ℕ) (ha : (a:ℝ)^2 ≤ s) : a ≤ j :=
    Nat.cast_le.mp ((Real.le_sqrt_of_sq_le ha).trans hu)
  apply mem_box.mpr
  exact ⟨bound _ (by nlinarith [sq_nonneg (t.2.1.natAbs:ℝ),sq_nonneg (t.2.2.natAbs:ℝ)]),
    bound _ (by nlinarith [sq_nonneg (t.1.natAbs:ℝ),sq_nonneg (t.2.2.natAbs:ℝ)]),
    bound _ (by nlinarith [sq_nonneg (t.1.natAbs:ℝ),sq_nonneg (t.2.1.natAbs:ℝ)])⟩

theorem mem_ball {s : ℝ} {t : Triple} : t ∈ ball s ↔ radiusSq t ≤ s := by
  rw [ball,mem_filter]
  exact and_iff_right_of_imp (fun h => in_box h (Nat.le_ceil _))

theorem ball_iff {s : ℝ} {t : Triple} :
    t ∈ ball s ↔ (t.1:ℝ)^2 + (t.2.1:ℝ)^2 + (t.2.2:ℝ)^2 ≤ s := by
  simp only [mem_ball,radiusSq,Nat.cast_natAbs,Int.cast_abs,sq_abs]

theorem increments : Estimates.Increments q :=
  ⟨zero,fun _ _ h => log_increment h⟩

theorem estimate {m j : ℕ} {D : ℝ} {t : Triple} (hm : 0 < m) (hj : 2*j ≤ m)
    (hc : (j:ℝ)^2 ≤ D*m) (ht : t ∈ box j) :
    |(m:ℝ)*(Q m t - q m j) - (radiusSq t - (j:ℝ)^2)| ≤ 4*(D/2 + 4*D^2) := by
  obtain ⟨ha,hb,hc'⟩ := mem_box.mp ht
  have a := abs_le.mp (Estimates.uniform increments hm hj ha hc)
  have b := abs_le.mp (Estimates.uniform increments hm hj hb hc)
  have c := abs_le.mp (Estimates.uniform increments hm hj hc' hc)
  have d := abs_le.mp (Estimates.uniform increments hm hj le_rfl hc)
  unfold radiusSq Q
  rw [abs_le]
  constructor <;> linarith

theorem sandwich_sets {m j : ℕ} {D : ℝ} (hm : 0 < m) (hj : 2*j ≤ m)
    (hd : 0 < D) (hc : (j:ℝ)^2 ≤ D*m) :
    ball ((j:ℝ)^2 - slack D) ⊆ below m j ∧ below m j ⊆ ball ((j:ℝ)^2 + slack D) := by
  have hpos : 0 < (m:ℝ) := by exact_mod_cast hm
  have hle : j ≤ m := by omega
  constructor
  · intro t ht
    have hh := mem_ball.mp ht
    have hrad := hh.trans (sub_le_self _ (slack_pos hd).le)
    have hjt : t ∈ box j := in_box hrad (Real.sqrt_sq (by positivity)).le
    have b := (abs_le.mp (estimate hm hj hc hjt)).2
    rw [below_iff hle]
    refine ⟨?_,?_⟩
    · obtain ⟨hr,hs,hu⟩ := mem_box.mp hjt
      exact mem_box.mpr ⟨hr.trans hle,hs.trans hle,hu.trans hle⟩
    apply (mul_lt_mul_left hpos).mp
    unfold slack at hh
    linarith
  · intro t ht
    obtain ⟨hr,hs,hu⟩ := inside hle ht
    have hjt : t ∈ box j := mem_box.mpr ⟨hr.le,hs.le,hu.le⟩
    have b := (abs_le.mp (estimate hm hj hc hjt)).1
    have h := mul_lt_mul_of_pos_left ((below_iff hle).mp ht).2 hpos
    rw [mem_ball,slack]
    linarith

theorem sandwich {m j : ℕ} {D : ℝ} (hm : 0 < m) (hj : 2*j ≤ m)
    (hd : 0 < D) (hc : (j:ℝ)^2 ≤ D*m) :
    (ball ((j:ℝ)^2 - slack D)).card ≤ F m j ∧ F m j ≤ (ball ((j:ℝ)^2 + slack D)).card := by
  obtain ⟨h₁,h₂⟩ := sandwich_sets hm hj hd hc
  exact ⟨card_le_card h₁,card_le_card h₂⟩

end
end R2D208.Approximation
