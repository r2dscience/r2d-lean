import R2D208.Approximation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Comparing the projected count and its reciprocal replacement product

The projected domain includes its threshold. It is the zero-coordinate
section of the non-strict joint test. The only geometric limit hypothesis
in this module is the asymptotic count for a planar integer disk.
-/

namespace R2D208.Projected
open R2D208.Binomial R2D208.Approximation Finset Filter Real
open scoped Topology
set_option autoImplicit false
noncomputable section

abbrev Pair := ℤ × ℤ

def embed (p : Pair) : Triple := (p.1,p.2,0)

def pairs (m : ℕ) := axis m ×ˢ axis m

def labels (m j : ℕ) := (pairs m).filter
  (fun p => B m 0 * B m j ≤ B m p.1.natAbs * B m p.2.natAbs)

def N (m j : ℕ) := (labels m j).card

def disk (s : ℝ) :=
  (pairs ⌈√s⌉₊).filter (fun p => radiusSq (embed p) ≤ s)

/-- A separate input about the ordinary integer disk, parametrized by squared radius. -/
def DiskLaw : Prop := Tendsto (fun s : ℝ => ((disk s).card:ℝ)/s) atTop (𝓝 π)

theorem pair_iff {p : Pair} {m : ℕ} : p ∈ pairs m ↔ embed p ∈ box m := by
  simp [pairs,mem_box,embed,mem_axis]

theorem disk_iff {p : Pair} {s : ℝ} : p ∈ disk s ↔ radiusSq (embed p) ≤ s := by
  rw [disk,mem_filter,pair_iff]
  exact and_iff_right_of_imp (fun h => in_box h (Nat.le_ceil _))

theorem disk_coordinates {p : Pair} {s : ℝ} :
    p ∈ disk s ↔ (p.1:ℝ)^2 + (p.2:ℝ)^2 ≤ s := by
  rw [disk_iff,← mem_ball,ball_iff]
  simp [embed]

theorem labels_iff {m j : ℕ} {p : Pair} (hj : j ≤ m) :
    p ∈ labels m j ↔ embed p ∈ box m ∧ Q m (embed p) ≤ q m j := by
  rw [labels,mem_filter,pair_iff]
  refine and_congr_right (fun ht => ?_)
  obtain ⟨ha,hb,_⟩ := mem_box.mp ht
  have h0 := B_real (Nat.zero_le m)
  have h1 := B_real hj
  have h2 := B_real ha
  have h3 := B_real hb
  simp only [embed] at ha hb h2 h3
  simp only [embed,Q,Int.natAbs_zero,zero,add_zero,q_eq ha,q_eq hb,q_eq hj]
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul h0.ne' h1.ne',Real.log_mul h2.ne' h3.ne']
  constructor <;> intro h <;> linarith

theorem projected_iff {m j : ℕ} {p : Pair} (hj : j ≤ m) :
    p ∈ labels m j ↔ p ∈ pairs m ∧ q m p.1.natAbs + q m p.2.natAbs ≤ q m j := by
  rw [labels_iff hj,pair_iff]
  simp only [Q,embed,Int.natAbs_zero,zero,add_zero]

theorem bounded {m j : ℕ} {p : Pair} (hj : j ≤ m) (hp : p ∈ labels m j) :
    embed p ∈ box j := by
  obtain ⟨ht,h⟩ := (labels_iff hj).mp hp
  obtain ⟨ha,hb,hc⟩ := mem_box.mp ht
  have hx := q_nonneg ha
  have hy := q_nonneg hb
  have hz := q_nonneg hc
  unfold Q at h
  rw [mem_box]
  refine ⟨?_,?_,?_⟩
  · by_contra! h'
    linarith [q_strict h' ha]
  · by_contra! h'
    linarith [q_strict h' hb]
  · by_contra! h'
    linarith [q_strict h' hc]

theorem disk_sandwich {m j : ℕ} {D : ℝ} (hm : 0 < m) (hj : 2*j ≤ m)
    (hd : 0 < D) (hc : (j:ℝ)^2 ≤ D*m) :
    (disk ((j:ℝ)^2 - slack D)).card ≤ N m j ∧ N m j ≤ (disk ((j:ℝ)^2 + slack D)).card := by
  have hle : j ≤ m := by omega
  constructor
  · apply card_le_card
    intro p hp
    have h := (sandwich_sets hm hj hd hc).1 (mem_ball.mpr (disk_iff.mp hp))
    obtain ⟨hb,hs⟩ := (below_iff hle).mp h
    exact (labels_iff hle).mpr ⟨hb,hs.le⟩
  · apply card_le_card
    intro p hp
    have h := (abs_le.mp (estimate hm hj hc (bounded hle hp))).1
    have hh := mul_le_mul_of_nonneg_left ((labels_iff hle).mp hp).2 (Nat.cast_nonneg (α := ℝ) m)
    rw [disk_iff,slack]
    linarith

theorem disk_shift {j : ℕ → ℕ} {x : ℝ} (h : DiskLaw) (hx : 0 < x)
    (hl : Tendsto (fun m : ℕ => (j m:ℝ)^2/m) atTop (𝓝 (x^2))) (b : ℝ) :
    Tendsto (fun m : ℕ => ((disk ((j m:ℝ)^2+b)).card:ℝ)/m) atTop (𝓝 (π*x^2)) := by
  have ht : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun m : ℕ => ((j m:ℝ)^2+b)/m) atTop (𝓝 (x^2)) := by
    simpa only [add_div,add_zero] using hl.add (ht.const_div_atTop b)
  have hv : Tendsto (fun m : ℕ => (j m:ℝ)^2+b) atTop atTop := by
    apply (hu.pos_mul_atTop (by positivity) ht).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    exact div_mul_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)
  unfold DiskLaw at h
  apply ((h.comp hv).mul hu).congr'
  filter_upwards [hv.eventually (eventually_gt_atTop (0:ℝ))] with m hm
  change 0 < (j m:ℝ)^2+b at hm
  simp only [Function.comp_apply]
  rw [← mul_div_assoc,div_mul_cancel₀ _ hm.ne']

theorem count_limit {j : ℕ → ℕ} {x : ℝ} (h : DiskLaw) (hx : 0 < x)
    (hl : Tendsto (fun m : ℕ => (j m:ℝ)^2/m) atTop (𝓝 (x^2)))
    (he : ∀ᶠ m in atTop, 0 < m ∧ 2*j m ≤ m ∧ (j m:ℝ)^2 ≤ (x^2+1)*m) :
    Tendsto (fun m : ℕ => (N m (j m):ℝ)/m) atTop (𝓝 (π*x^2)) := by
  have lo := disk_shift h hx hl (-slack (x^2+1))
  have hi := disk_shift h hx hl (slack (x^2+1))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [he] with m hm
    obtain ⟨hm,hj,hc⟩ := hm
    rw [← sub_eq_add_neg]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (disk_sandwich hm hj (by positivity) hc).1) (Nat.cast_nonneg _)
  · filter_upwards [he] with m hm
    obtain ⟨hm,hj,hc⟩ := hm
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (disk_sandwich hm hj (by positivity) hc).2) (Nat.cast_nonneg _)

theorem log_limit {j : ℕ → ℕ} {x : ℝ} (h : DiskLaw) (hx : 0 < x)
    (hl : Tendsto (fun m : ℕ => (j m:ℝ)^2/m) atTop (𝓝 (x^2)))
    (he : ∀ᶠ m in atTop, 0 < m ∧ 2*j m ≤ m ∧ (j m:ℝ)^2 ≤ (x^2+1)*m) :
    Tendsto (fun m : ℕ => (N m (j m):ℝ)*log (1 + 1/(m:ℝ))) atTop (𝓝 (π*x^2)) := by
  have ht := (Real.tendsto_mul_log_one_plus_div_atTop 1).comp tendsto_natCast_atTop_atTop
  have hp := (count_limit h hx hl he).mul ht
  rw [mul_one] at hp
  apply hp.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  simp only [Function.comp_apply]
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]

theorem log_product {m : ℕ} (hm : 0 < m) (n : ℕ) :
    log ((B m 0:ℝ)^n/(B m 1:ℝ)^n) = (n:ℝ) * log (1+1/(m:ℝ)) := by
  rw [← div_pow,Real.log_pow]
  have he := log_increment hm
  rw [zero,sub_zero, Nat.cast_zero,add_zero,sub_zero] at he
  have he' : ((m:ℝ)+1)/m = 1+1/(m:ℝ) := by rw [add_div,div_self (by positivity)]
  rw [he'] at he
  exact congrArg ((n:ℝ) * ·) he

theorem product_limit {j : ℕ → ℕ} {x : ℝ} (h : DiskLaw) (hx : 0 < x)
    (hl : Tendsto (fun m : ℕ => (j m:ℝ)^2/m) atTop (𝓝 (x^2)))
    (he : ∀ᶠ m in atTop, 0 < m ∧ 2*j m ≤ m ∧ (j m:ℝ)^2 ≤ (x^2+1)*m) :
    Tendsto (fun m : ℕ => log ((B m 0:ℝ)^N m (j m)/(B m 1:ℝ)^N m (j m)))
      atTop (𝓝 (π*x^2)) := by
  apply (log_limit h hx hl he).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  exact (log_product hm _).symm

end
end R2D208.Projected
