import R2D198
open scoped BigOperators
open Finset R2D198

example : ((univ : Finset (Fin 4)).powersetCard 2).card = 6 := by decide
example : peak 2 = 6 := by decide
example : (∑ i ∈ range 5, (4 : ℕ).choose i) = 16 := by decide
example : (admitted (fun i : Fin 5 => (4 : ℕ).choose i.val) 2 6).card = 3 := by decide

def twoDirWeight (i : Fin 5 × Fin 5) : ℕ :=
  (4 : ℕ).choose i.1.val * (4 : ℕ).choose i.2.val

/-- The same admitted domain can have a new label count or an inherited weight. -/
example : (admitted twoDirWeight 2 36).card = 5 := by decide
example : (∑ i ∈ admitted twoDirWeight 2 36, twoDirWeight i) = 132 := by decide

example : (Fintype.card (Σ a : Fin 3, Fin (a.val+1))) = 6 := by decide

example : shellAreaCount 4 ^ 2 = Real.pi^4 * 4^3 := by
  exact shell_area_square 4 (by norm_num)

example : (∫ x in (0 : ℝ)..(2*Real.pi), 3*(1-(7/10:ℝ)*Real.cos x)) =
    2*Real.pi*3 := complete_anomaly_count 3 (7/10)
