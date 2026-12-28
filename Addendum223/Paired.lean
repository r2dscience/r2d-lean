/-
R²D · Temporal comparison of two matched profiles
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std

/-!
A list position represents a common label. The pair at that position
supplies its values in the two profiles. The identities are valid for
arbitrary integers, including orientations, repeated rows and zeros.
-/
namespace R2D.Paired

abbrev Row := Int × Int
abbrev Profile := List Row

def sq (n : Int) := n*n
def P (s : Profile) := (s.map fun r => sq r.1).sum
def Q (s : Profile) := (s.map fun r => sq r.2).sum
def D (s : Profile) := (s.map fun r => r.1*r.2).sum

def same (s : Profile) := (s.map fun r => sq (r.1+r.2)).sum
def opposite (s : Profile) := (s.map fun r => sq (r.1-r.2)).sum

def minor (r t : Row) := r.1*t.2 - r.2*t.1
def against (r : Row) (s : Profile) := (s.map fun t => sq (minor r t)).sum

/-- Each position is paired once with every strictly later position. -/
def minors : Profile → Int
  | [] => 0
  | r::s => against r s + minors s

theorem sq_nonneg (a : Int) : 0 ≤ sq a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  have t : 0 ≤ -a := by omega
  simpa only [Int.neg_mul_neg,sq] using Int.mul_nonneg t t

theorem sq_zero (a : Int) : sq a = 0 ↔ a = 0 := by
  simp [sq,Int.mul_eq_zero]

theorem minor_sq (r t : Row) :
    sq (minor r t) = sq r.1 * sq t.2 + sq r.2 * sq t.1 -
      ((r.1*r.2)*(t.1*t.2)+(r.1*r.2)*(t.1*t.2)) := by
  have h₁ : r.1*t.2*(r.1*t.2) = r.1*r.1*(t.2*t.2) := by ac_rfl
  have h₂ : r.2*t.1*(r.2*t.1) = r.2*r.2*(t.1*t.1) := by ac_rfl
  have h₃ : r.1*t.2*(r.2*t.1) = r.1*r.2*(t.1*t.2) := by ac_rfl
  have h₄ : r.2*t.1*(r.1*t.2) = r.1*r.2*(t.1*t.2) := by ac_rfl
  simp only [sq,minor,Int.sub_mul,Int.mul_sub,h₁,h₂,h₃,h₄]
  omega

theorem against_formula (r : Row) (s : Profile) :
    against r s = sq r.1 * Q s + sq r.2 * P s -
      ((r.1*r.2)*D s + (r.1*r.2)*D s) := by
  induction s with
  | nil => simp [against,P,Q,D]
  | cons t s ih =>
    have e := minor_sq r t
    simp only [against,P,Q,D,List.map_cons,List.sum_cons,Int.mul_add] at ih ⊢
    omega

theorem gram (s : Profile) : P s * Q s - sq (D s) = minors s := by
  induction s with
  | nil => simp [P,Q,D,minors,sq]
  | cons r s ih =>
    have e : sq r.1 * sq r.2 = sq (r.1*r.2) := by unfold sq; ac_rfl
    have f := against_formula r s
    have h := Int.mul_comm (P s) (sq r.2)
    have g := Int.mul_comm (D s) (r.1*r.2)
    simp only [minors,P,Q,D,sq,List.map_cons,List.sum_cons,Int.mul_add,
      Int.add_mul] at e f h g ih ⊢
    omega

theorem against_nonneg (r : Row) (s : Profile) : 0 ≤ against r s := by
  induction s with
  | nil => simp [against]
  | cons t s ih =>
    exact Int.add_nonneg (sq_nonneg (minor r t)) ih

theorem minors_nonneg (s : Profile) : 0 ≤ minors s := by
  induction s with
  | nil => exact Int.le_refl _
  | cons r s ih => exact Int.add_nonneg (against_nonneg r s) ih

theorem upper (s : Profile) : sq (D s) ≤ P s * Q s := by
  have e := gram s
  have n := minors_nonneg s
  omega

theorem against_zero (r : Row) (s : Profile) :
    against r s = 0 ↔ ∀ t ∈ s, minor r t = 0 := by
  induction s with
  | nil => simp [against]
  | cons t s ih =>
    have a := sq_nonneg (minor r t)
    have b := against_nonneg r s
    rw [List.forall_mem_cons, ← ih, ← sq_zero (minor r t)]
    change sq (minor r t) + against r s = 0 ↔ _
    omega

theorem minors_zero (s : Profile) :
    minors s = 0 ↔ s.Pairwise (fun r t => minor r t = 0) := by
  induction s with
  | nil => simp [minors]
  | cons r s ih =>
    have a := against_nonneg r s
    have b := minors_nonneg s
    rw [minors,List.pairwise_cons, ← ih, ← against_zero]
    omega

theorem upper_eq_iff (s : Profile) :
    sq (D s) = P s * Q s ↔ s.Pairwise (fun r t => minor r t = 0) := by
  rw [← minors_zero, ← gram]
  omega

theorem pooled (s : Profile) : same s - P s - Q s = 2*D s := by
  induction s with
  | nil => simp [same,P,Q,D]
  | cons r s ih =>
    simp only [same,P,Q,D,sq,List.map_cons,List.sum_cons,Int.mul_add,
      Int.add_mul,Int.mul_comm r.2 r.1] at ih ⊢
    omega

theorem reversed (s : Profile) : opposite s - P s - Q s = -(2*D s) := by
  induction s with
  | nil => simp [opposite,P,Q,D]
  | cons r s ih =>
    simp only [opposite,P,Q,D,sq,List.map_cons,List.sum_cons,Int.mul_sub,
      Int.sub_mul,Int.mul_add,Int.mul_comm r.2 r.1] at ih ⊢
    omega

theorem reversal_difference (s : Profile) : same s - opposite s = 4*D s := by
  have a := pooled s
  have b := reversed s
  omega

end R2D.Paired
