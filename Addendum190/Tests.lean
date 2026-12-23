import R2D190

/-! Independent instantiations of the public results. -/
open R2D190 R2D190.Pairs R2D190.Placement R2D190.Examples
noncomputable section

example : Switches.permitted.length = 90 := Switches.permitted_count
example : (Switches.family .p34).length = 15 := Switches.count_each_direction _
example : Switches.placements Switches.normalized .p12 (-1) = (1,1,1) :=
  Switches.normalized_12.2

example (h : ℝ → ℝ) (S : Score h) :
    9 * delta (Extension.uniform 3) 3 h 0 2 = h 2 - 4 * h 1 :=
  Extension.nine_pairs S _ _

example : delta unequal 30 six 0 0 = 0 := by
  rw [delta, triple_gap unequal_balanced score_six]
  norm_num [unequal, six]

example : delta unequal 30 six 0 1 = 1/3 := shifted_gap
example : (∑ j, delta unequal 30 six 0 j) / 3 = 2/9 := pooled.2

-- Pooled equality with a genuinely nonuniform row.
example : (∑ j, delta unequal 30 four 0 j) / 3 = 0 ∧ delta unequal 30 four 0 0 ≠ 0 := by
  exact ⟨(pooled_iff unequal_balanced (by decide) score_four 0).mpr (by norm_num [four]),
    exchanged.2⟩

example (M : Table 3) (B : Balanced M 4) (h : ℝ → ℝ) (S : Score h) (h1 : 0 < h 1) :
    ¬ ∀ j, delta M 4 h 0 j = 0 := by
  exact fun e => (by decide : ¬ 3 ∣ 4) (divisibility B (by decide) S h1 e)

example : (∀ i j, delta uniform 30 four i j = 0) := by
  apply (all_placements uniform_balanced (by decide) score_four (by norm_num [four])).mpr
  exact ⟨by norm_num [four], by decide⟩

example : (∀ i j, delta unequal 30 six i j = 0) → False := by
  intro e
  have a := e 0 1
  rw [shifted_gap] at a
  norm_num at a

example : Extension.Invariant (fun t => t^2 * 6) := Extension.every_scale _
example : Real.sqrt (Real.log (65536:ℝ)) = 4 * Real.sqrt (Real.log 2) := by
  simpa using Bridge.exact_marks 2 4

example : Calibration.areaStep 4 15 30 ≠ Calibration.areaStep 6 15 30 :=
  fun e => (by norm_num : (4:ℝ) ≠ 6)
    ((Calibration.doubling_injective (m := 15) (by decide)).mp e)

example (m : ℕ) (hm : 0 < m) : Calibration.areaStep 4 m (2*m) = 4 * Real.log 2 :=
  Calibration.area_doubling _ hm

example (h : ℝ → ℝ) (S : Score h) (hp : 0 < h 1) (M : Table 3)
    (B : Balanced M 30) (e : ∀ j, delta M 30 h 1 j = 0)
    (γ P : ℝ) (match_scale : γ = h 2 / h 1) :
    P * Calibration.areaStep γ 1 2 = 4 * P * Real.log 2 := by
  exact Calibration.doubling_of_match (m := 1) (by decide) hp
    ((separate_iff B (by decide) S hp 1).mp e).1 match_scale P

example (a : ℝ) : Response.Through (fun _ => ()) (Response.change uniform 30 four 0 a) :=
  (Response.through_placements uniform_balanced (by decide) score_four
    (by norm_num [four]) 0 a).mpr ⟨by norm_num [four], by decide⟩

example (a : ℝ) : ¬ Response.Through (fun _ => ()) (Response.change unequal 30 six 0 a) := by
  intro e
  have u := (Response.one_iff _).mp e 1
  have d := Response.change_gap unequal 30 six 0 1 a
  rw [u, sub_self, shifted_gap] at d
  norm_num at d
