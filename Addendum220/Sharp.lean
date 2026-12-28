/-
R²D • Size obstruction without local balance
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std

namespace R2D.Sharp

/-- A list of positive class sizes at most r has at most
r times its excess over one entry per class in directed agreements. -/
theorem class_bound (as : List Nat) (r : Nat) (h : ∀ a ∈ as, 1 ≤ a ∧ a ≤ r) :
    (as.map (fun a => a * (a-1))).sum + r * as.length ≤ r * as.sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
    obtain ⟨hp,hq⟩ := h a (by simp)
    have ha := Nat.mul_le_mul_right (a-1) hq
    have he : r * (a-1) + r = r*a := by
      rw [← Nat.mul_succ, show (a-1).succ = a by omega]
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.mul_add]
    omega

/-- The smaller maximum class size r is no larger than the number
of classes in that classification. The larger maximum on the other
side witnesses this in any simple table. -/
theorem quarter (as : List Nat) (r : Nat) (h : ∀ a ∈ as, 1 ≤ a ∧ a ≤ r)
    (hr : r ≤ as.length) :
    4 * (as.map (fun a => a * (a-1))).sum ≤ as.sum * as.sum := by
  have hh := class_bound as r h
  have hl := Nat.mul_le_mul_left r hr
  have hs : 4*(r*as.sum) ≤ as.sum*as.sum + 4*(r*r) := by
    have aux : ∀ a b : Nat, 2*(a*b) ≤ a*a + b*b := by
      suffices t : ∀ a b : Nat, a ≤ b → 2*(a*b) ≤ a*a + b*b by
        intro a b
        rcases Nat.le_total a b with hle|hle
        · exact t a b hle
        · rw [Nat.mul_comm a b, Nat.add_comm (a*a)]
          exact t b a hle
      intro a b hle
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm d a]
      omega
    have hm := aux (r+r) as.sum
    simp only [Nat.add_mul,Nat.mul_add] at hm
    omega
  omega

/-- Equal positive counts of the three change types leave just N=3 or 4.
The open corner at N=3 cannot be discarded without a further test. -/
theorem only_three_or_four (n a : Nat) (ha : 0 < a)
    (he : 3*a = n*(n-1)) (hu : 4*a ≤ n*n) :
    n = 3 ∨ n = 4 := by
  have hn : 0 < n := by
    by_cases h : n = 0
    · simp [h] at he; omega
    omega
  have hh : n*(n-1)+n = n*n := by
    rw [← Nat.mul_succ, show (n-1).succ = n by omega]
  have h4 : n*n ≤ n*4 := by omega
  have hb := Nat.le_of_mul_le_mul_left h4 hn
  have hc : n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
  rcases hc with h|h|h|h <;> subst n <;> omega

/-- With four entries and four ordered same-answer changes, only
the pattern of two classes of size two survives. The four numbers
count the classes of each possible positive size. -/
theorem four_pattern (a b c d : Nat) (hn : a+2*b+3*c+4*d=4)
    (he : 2*b+6*c+12*d=4) : a=0 ∧ b=2 ∧ c=0 ∧ d=0 := by omega

theorem three_pattern (a b c : Nat) (hn : a+2*b+3*c=3)
    (he : 2*b+6*c=2) : a=1 ∧ b=1 ∧ c=0 := by omega

end R2D.Sharp
