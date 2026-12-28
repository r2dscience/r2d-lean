/-
R²D • What can a gap in the tested settings conceal?
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std
namespace R2D.Window

/-- At a positive setting r the score uses min(p/r,r*q).
    Multiplication by r clears the denominator, u = r². -/
def profile (u p q v w : Int) := min p (u*q) + min v (u*w)

def aligned (u l h : Int) := profile u (l*(h*h)) h (h*(l*l)) l
def swapped (u l h : Int) := profile u (l*(h*h)) l (h*(l*l)) h

theorem below {u l h : Int} (hp : 0 < l) (ho : l ≤ h) (hu : u ≤ l*l) :
    aligned u l h = u*(h+l) ∧ swapped u l h = u*(h+l) := by
  have hl : u ≤ l*h := Int.le_trans hu (Int.mul_le_mul_of_nonneg_left ho (by omega))
  have hh : u ≤ h*h := Int.le_trans hl (Int.mul_le_mul_of_nonneg_right ho (by omega))
  have a : u*h ≤ l*(h*h) := by
    rw [← Int.mul_assoc]; exact Int.mul_le_mul_of_nonneg_right hl (by omega)
  have b : u*l ≤ h*(l*l) := by
    rw [← Int.mul_assoc h, Int.mul_comm h l]; exact Int.mul_le_mul_of_nonneg_right hl (by omega)
  have c : u*l ≤ l*(h*h) := by
    rw [Int.mul_comm l (h*h)]; exact Int.mul_le_mul_of_nonneg_right hh (by omega)
  have d : u*h ≤ h*(l*l) := by
    rw [Int.mul_comm h (l*l)]; exact Int.mul_le_mul_of_nonneg_right hu (by omega)
  unfold aligned swapped profile
  rw [Int.min_eq_right a,Int.min_eq_right b,Int.min_eq_right c,Int.min_eq_right d,Int.mul_add]
  omega

theorem above {u l h : Int} (hp : 0 < l) (ho : l ≤ h) (hu : h*h ≤ u) :
    aligned u l h = l*(h*h)+h*(l*l) ∧ swapped u l h = l*(h*h)+h*(l*l) := by
  have hh : l*h ≤ u := Int.le_trans (Int.mul_le_mul_of_nonneg_right ho (by omega)) hu
  have hl : l*l ≤ u := Int.le_trans (Int.mul_le_mul_of_nonneg_left ho (by omega)) hh
  have a : l*(h*h) ≤ u*h := by
    rw [← Int.mul_assoc]; exact Int.mul_le_mul_of_nonneg_right hh (by omega)
  have b : h*(l*l) ≤ u*l := by
    rw [← Int.mul_assoc h, Int.mul_comm h l]; exact Int.mul_le_mul_of_nonneg_right hh (by omega)
  have c : l*(h*h) ≤ u*l := by
    rw [Int.mul_comm l (h*h)]; exact Int.mul_le_mul_of_nonneg_right hu (by omega)
  have d : h*(l*l) ≤ u*h := by
    rw [Int.mul_comm h (l*l)]; exact Int.mul_le_mul_of_nonneg_right hl (by omega)
  unfold aligned swapped profile
  rw [Int.min_eq_left a,Int.min_eq_left b,Int.min_eq_left c,Int.min_eq_left d]
  exact ⟨rfl,rfl⟩

theorem invisible {u l h : Int} (hp : 0 < l) (ho : l ≤ h) (gap : u ≤ l*l ∨ h*h ≤ u) :
    aligned u l h = swapped u l h := by
  rcases gap with g|g
  · exact (below hp ho g).1.trans (below hp ho g).2.symm
  · exact (above hp ho g).1.trans (above hp ho g).2.symm

theorem roots {l h c : Int} (hc : c*c=l*h) :
    c*h*(c*h)=l*(h*h)*h ∧ c*l*(c*l)=h*(l*l)*l ∧
    l*h*(l*h)=l*(h*h)*l ∧ l*h*(l*h)=h*(l*l)*h := by
  have g (a : Int) : c*a*(c*a)=l*h*(a*a) := by rw [← hc]; ac_rfl
  rw [g h,g l]
  exact ⟨by ac_rfl,by ac_rfl,by ac_rfl,by ac_rfl⟩

theorem distinct {l h c : Int} (hp : 0 < l) (ho : l < h) (hc : c*c=l*h)
    (hc' : 0 < c) : 2*(l*h) < c*h+c*l := by
  have t : 0 < (h-l)*(h-l) := Int.mul_pos (by omega) (by omega)
  have u : (2*c)*(2*c) = 4*(l*h) := by
    rw [← hc,show (4:Int)=2*2 by decide]; ac_rfl
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm h l] at t
  have v : (2*c)*(2*c) < (l+h)*(l+h) := by
    rw [u,Int.add_mul,Int.mul_add,Int.mul_add,Int.mul_comm h l]
    omega
  have w : 2*c < l+h := by
    by_cases x : l+h ≤ 2*c
    · have := Int.mul_le_mul x x (by omega) (by omega)
      omega
    · omega
  have := Int.mul_lt_mul_of_pos_left w hc'
  rw [Int.mul_add,Int.mul_left_comm c 2 c,hc] at this
  omega

end R2D.Window
