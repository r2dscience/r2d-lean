import R2D190.Placement

/-! # When a response is defined on the retained reading

Each test in T is available to all realizations in the domain under study.
The retained reading may take the same value on distinct realizations.
-/
noncomputable section
namespace R2D190.Response
open Pairs Placement
variable {X Y T : Type*}

/-- A response can be read using the retained value alone. -/
def Through (q : X → Y) (R : X → T → ℝ) : Prop :=
  ∃ F : Y → T → ℝ, ∀ x t, R x t = F (q x) t

theorem through_iff (q : X → Y) (R : X → T → ℝ) :
    Through q R ↔ ∀ x y, q x = q y → ∀ t, R x t = R y t := by
  classical
  constructor
  · rintro ⟨F, e⟩ x y h t
    rw [e x, e y, h]
  · intro e
    refine ⟨fun a t => if h : ∃ x, q x = a then R h.choose t else 0, ?_⟩
    intro x t
    have h : ∃ y, q y = q x := ⟨x, rfl⟩
    simp only [dif_pos h]
    exact e x h.choose h.choose_spec.symm t

/-- A hidden contribution independent of the test cancels from all changes. -/
theorem change_iff (q : X → Y) (initial : X → ℝ) (final : X → T → ℝ) :
    Through q (fun x t => final x t - initial x) ↔
      ∀ x y, q x = q y → ∀ t, final x t - final y t = initial x - initial y := by
  rw [through_iff]
  constructor <;> intro e x y xy t <;> linarith [e x y xy t]

theorem one_iff (R : Bool → T → ℝ) :
    Through (fun _ => ()) R ↔ ∀ t, R true t = R false t := by
  rw [through_iff]
  constructor
  · exact fun e => e true false rfl
  · intro e x y _ t
    cases x <;> cases y <;> simp [e t]

/-- The two orientations of one triple, compared at each column.
An arbitrary common initial mean is subtracted from the final readings. -/
def change (M : Table 3) (r : ℕ) (h : ℝ → ℝ) (i : Fin 3) (start : ℝ)
    (s : Bool) (j : Fin 3) : ℝ :=
  total M h i j 1 (1/2) (if s then 1 else -1) 1 / (3 * r) - start

theorem change_gap (M : Table 3) (r : ℕ) (h : ℝ → ℝ) (i j : Fin 3) (start : ℝ) :
    change M r h i start true j - change M r h i start false j = delta M r h i j := by
  simp only [change, delta, gap, sub_div, if_true, Bool.false_eq_true, if_false]
  ring

theorem through_placements {M : Table 3} {r : ℕ} {h : ℝ → ℝ}
    (H : Balanced M r) (hr : 0 < r) (S : Score h) (hp : 0 < h 1)
    (i : Fin 3) (start : ℝ) :
    Through (fun _ => ()) (change M r h i start) ↔
      h 2 = 4 * h 1 ∧ ∀ j, 3 * M i j = r := by
  rw [one_iff, ← separate_iff H hr S hp i]
  exact forall_congr' fun j => by rw [← change_gap M r h i j start, sub_eq_zero]

end R2D190.Response
