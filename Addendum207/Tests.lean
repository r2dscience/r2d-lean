import R2D207
open R2D207

example : Fintype.card (Histories.History 1 2) = 9 := by rw [Histories.history_count]; rfl
example : (Histories.words 2 2).card = 4 := by rw [Histories.word_count _ _ (by decide)]; rfl
example : (Histories.collisions 1 2).card = 6 := by rw [Histories.collision_count _ _ (by decide)]; rfl
example : Histories.coefficient 1 2 = 32/9 := by
  rw [Histories.coefficient_formula _ _ (by decide)]
  norm_num [Nat.choose]
example : Histories.meanExtensions 1 2 = 9/4 := by
  rw [Histories.extension_ratio _ _ (by decide)]
  norm_num
example : Nat.card (Triangles.JointTables 6) = 7 := Triangles.finite_table_count _
example : Triangles.C (false,false,false) = 3 := by decide
example : Triangles.C (false,false,true) = 5 := by decide
example : Triangles.C (true,false,true) = 8 := by decide
example : Triangles.C (true,true,true) = 12 := by decide
example : Triangles.variance (Triangles.cells 1) = (15/16)^2 := by
  rw [Triangles.variance_cells]; norm_num
example : Triangles.variance (Triangles.cells (-1)) = (21/16)^2 := by
  rw [Triangles.variance_cells]; norm_num
example : Observation.Safe Inference.sigmaPossible (9/8) (3/16) := by
  rw [Inference.sigma_minimax]; norm_num
example : ¬ Regions.Attained 3 1 1 := Regions.three_and_four.1
example : Regions.Attained 4 1 1 := Regions.three_and_four.2
example : Regions.Attained 3 (4/5) (3/5) := by
  rw [Regions.odd_iff (by decide) (by norm_num)]; norm_num
example : Regions.Attained 3 0 1 := by
  rw [Regions.odd_iff (by decide) (by norm_num)]; norm_num
example : Inference.Possible 1 (333/256) := (Inference.certain_variance _).mpr rfl
example : Inference.Possible (3/5) ((333-108*(4/5))/256) := by
  rw [Inference.area_region]; norm_num
example : Inference.widthAt (3/5) = 27/80 := by
  rw [Inference.widthAt,show 1-(3/5:ℝ)^2 = (4/5:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  norm_num
example : (Grid.attainedGrid 3 2).card = 13 := by
  rw [Grid.odd_grid (by decide) (by norm_num) (by decide), Grid.disk_count]
  decide
example : (Grid.attainedGrid 4 2).card = 25 := by
  rw [Grid.even_grid (by decide) (by norm_num) (by decide), Grid.square_count]
  decide
