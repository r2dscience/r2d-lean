import R2D197

/-! Supplementary checks. The indexed statements are in the imported modules. -/

namespace Examples

section Matches

open R2D197.Matching
open R2D197.Matching.Order

example : support 1 abc = [] := by decide
example : support 2 cba = [abc,cba] := by decide
example : support 2 acb = orders := by decide
example : support 2 bac = orders := by decide
example : support 2 bca = orders := by decide
example : support 2 cab = orders := by decide
example : ¬ permitted 20 abc cab := by rw [permitted_iff]; decide
example : permitted 2 acb cab := by rw [permitted_iff]; decide
example : ¬ joint 3 := by rw [joint_iff]; decide
example : joint 4 := by rw [joint_iff]
example : counts 2 acb (-1) 1 = (16,18,14) := by decide
example : counts 2 abc (-1) 1 = (16,16,16) := by decide
example : settings.Nodup ∧ settings.length = 6 := by decide
example : frequencies abc = frequencies acb := by decide
example : jointCount abc abc = 3 ∧ jointCount acb abc = 1 := by decide
example : jointCount abc cab = 0 ∧ jointCount acb cab = 1 := by decide
example : nonlinear (3+2,1,3,1) = 41 := by decide
example : counts 4 acb (-2) 3 = (30,38,28) := by decide

end Matches

section Repetition
open R2D197.Alternative

example (d : Fin 0 → Fin 2 → ℤ) : ∃ w : Fin 2 → ℤ, ∀ i, 0 < ∑ j, d i j * w j := by
  apply (R2D197.Alternative.gordan d).mpr
  rintro ⟨l, hl, _⟩
  cases l with
  | nil => exact hl rfl
  | cons i _ => exact Fin.elim0 i

example (d : Fin 1 → Fin 0 → ℤ) : ¬ ∃ w : Fin 0 → ℤ, ∀ i, 0 < ∑ j, d i j * w j := by
  rw [R2D197.Alternative.gordan d, not_not]
  exact ⟨[0], by simp, fun j => Fin.elim0 j⟩

example (d : Bool → Fin 1 → ℤ) (h : ∀ j, d true j = -2 * d false j) :
    ¬ ∃ w : Fin 1 → ℤ, ∀ i, 0 < ∑ j, d i j * w j := by
  rw [R2D197.Alternative.gordan d, not_not]
  refine ⟨[true, false, false], by simp, ?_⟩
  intro j
  simp [h]
  ring

example (d : Unit → Unit → ℤ) (h : d () () < 0) :
    ¬ ∃ w : Unit → ℤ, (∀ j, 0 < w j) ∧ ∀ i, 0 < ∑ j, d i j * w j := by
  rw [positive_gordan d, not_not]
  refine ⟨[()], by simp, ?_⟩
  intro j
  cases j
  simpa using h.le

example (x : Bool → Bool → ℕ) :
    ¬ ∃ w : Bool → ℕ, (∀ j, 0 < w j) ∧
        ∀ i, R2D197.score [false,true] w (x i) < R2D197.score [false,true] w (x (!i)) := by
  rw [ranking_iff [false,true] (by decide) (by decide) x (fun i => x (!i)), not_not]
  refine ⟨[false,true], by decide, ?_⟩
  intro j
  simp

end Repetition

section Slopes

open R2D197.Sweep

def p3 (i : Fin 3) := (i.val : ℚ)
def q3 (i : Fin 3) : ℚ := if i.val = 1 then 2 else if i.val = 2 then 1 else 0

example : (strictOrders p3 p3).ncard = 2 := by
  rw [count_strict_orders]
  · decide +kernel
  · intro i j h
    apply Fin.ext
    unfold p3 at h
    exact_mod_cast h

example : (strictOrders p3 q3).ncard = 6 := by
  rw [count_strict_orders]
  · decide +kernel
  · intro i j h
    apply Fin.ext
    unfold p3 at h
    exact_mod_cast h

end Slopes

section History

open R2D197.Splicing R2D197.Splicing.Four R2D197.Splicing.Four.Event

example : ¬ Closed completed H₁ := by
  intro h
  have hbad := h (x := [A,B]) (u := [C,D]) (y := [B,A]) (v := [D,C])
    (by simp [H₁, first]) (by simp [H₁, first]) (by decide)
  exact (by decide : [D,C] ≠ [C,D]) ((after_AB _).1.mp hbad)

example : [A,B,D,C] ∈ reconstruct completed H₁ := by
  rw [both_reconstruct.1]
  exact Or.inr ((after_AB _).2.mpr rfl)

end History

section Clock

open R2D197.Clock

example : strictRankings (fun i : ℝ => 2-i) id = {before id, flip (before id)} :=
  (exactly_two (p := fun i : ℝ => 2-i) (m := id) (r₀ := 1) one_pos
    (by intros; simp [score]) Function.injective_id).1

end Clock
end Examples

section Joint

open R2D197

example : (Planar.diskOrders Examples.p3 Examples.q3 1).ncard = 6 := by
  rw [← Planar.strictOrders_eq_diskOrders _ _ one_pos, Sweep.count_strict_orders]
  · decide +kernel
  · intro i j h
    apply Fin.ext
    unfold Examples.p3 at h
    exact_mod_cast h

example : (Extensions.ordersOfCounts 4 (fun i : Fin 3 => (i.val : ℤ) + 1)
    (fun i => if i.val = 1 then 3 else if i.val = 2 then 2 else 1)).ncard = 6 := by
  rw [Extensions.count_extension_orders]
  · decide +kernel
  · intro i j h
    apply Fin.ext
    change (i.val : ℤ) + 1 = (j.val : ℤ) + 1 at h
    omega

end Joint
