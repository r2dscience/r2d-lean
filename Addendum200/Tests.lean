import R2D200
open R2D200
open Filter Topology
example : W 2 2 / W 2 3 = (3:ℝ)/2 := by
  rw [elementary_ratio 2 (by decide)]
  norm_num
example : W 2 3 ^ 2 / (W 2 2 * W 2 4) = (8:ℝ)/3 := by
  rw [reciprocal_ratio 2 3 (by decide) (by decide)]
  norm_num
example : ownerPlus 6 4 3 5 = 3456 := by decide
example : ownerRef 4 5 = 1024 := by decide
example : ownerPlus 6 4 3 5 * 4^3 = 6^3 * ownerRef 4 5 :=
  owner_cross 6 4 3 5 (by decide)
example : nativeLog 10 20 ≤ 2 := by
  have h := (native_bounds 10 20 (by decide)).2
  norm_num at h
  exact h
example : reciprocalLog 10 0 = unitLog 10 := reciprocal_center 10
example : nativeLog 10 20 = 2*nativeLog 10 10 := by
  exact_mod_cast copied_comparison 10 10 2
example : Tendsto (fun m : ℕ => (m:ℝ)*unitLog m) atTop (𝓝 1) := unit_limit
example : (3:ℝ) = 12/(4*1^2) := horizon_quarter 12 3 1 (by norm_num) (by norm_num)
