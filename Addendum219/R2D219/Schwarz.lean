/-
R²D · Addendum 219 · What Does the Magic Angle Count?
Copyright (c) 2026 Josh E. Baker. All rights reserved.
-/
import R2D219.Profiles

/-!
# The upper bound for normalized agreement

Compare every pair of labels, keeping the two orders.  Equality requires
each two-label minor to vanish.  No positive denominator is needed for
the polynomial statements.  If both profiles are active, the equality
criterion expresses proportionality on the given catalogue.
-/

namespace R2D219.Schwarz
open R2D219.Profiles

variable {α : Type}

private theorem twice_prod_of_le (a b : Nat) (h : a ≤ b) :
    2 * (a*b) ≤ a*a + b*b ∧ (2 * (a*b) = a*a + b*b ↔ a = b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have hid : a*a + (a+d)*(a+d) = 2 * (a*(a+d)) + d*d := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.two_mul]
    ac_rfl
  rw [hid]
  have hz : d*d = 0 ↔ d = 0 := by simp [Nat.mul_eq_zero]
  omega

theorem twice_prod (a b : Nat) :
    2 * (a*b) ≤ a*a + b*b ∧ (2 * (a*b) = a*a + b*b ↔ a = b) := by
  rcases Nat.le_total a b with h | h
  · exact twice_prod_of_le a b h
  · rw [Nat.mul_comm a b, Nat.add_comm (a*a), eq_comm (a := a) (b := b)]
    exact twice_prod_of_le b a h

/-- Sum the elementary comparison for x wᵢ and y vᵢ. -/
theorem weighted_squares (is : List α) (v w : α → Nat) (x y : Nat) :
    2 * ((x*y) * agree is v w) ≤ (x*x)*agree is w w + (y*y)*agree is v v ∧
    (2 * ((x*y) * agree is v w) = (x*x)*agree is w w + (y*y)*agree is v v ↔
      ∀ i ∈ is, x*w i = y*v i) := by
  induction is with
  | nil => simp [agree]
  | cons i is ih =>
    have hp := twice_prod (x*w i) (y*v i)
    have h : (x*w i)*(y*v i) = x*y*(v i*w i) := by ac_rfl
    rw [h, Nat.mul_mul_mul_comm x (w i) x (w i),
      Nat.mul_mul_mul_comm y (v i) y (v i)] at hp
    simp only [agree_cons, Nat.mul_add, List.forall_mem_cons]
    rw [← hp.2, ← ih.2]
    omega

/-- Sum over both comparison lists. The two lists may even differ. -/
theorem paired_squares (is js : List α) (v w : α → Nat) :
    2 * (agree is v w * agree js v w) ≤
      agree is v v * agree js w w + agree is w w * agree js v v ∧
    (2 * (agree is v w * agree js v w) =
      agree is v v * agree js w w + agree is w w * agree js v v ↔
      ∀ i ∈ is, ∀ j ∈ js, v i*w j = w i*v j) := by
  induction is with
  | nil => simp [agree]
  | cons i is ih =>
    have hp := weighted_squares js v w (v i) (w i)
    simp only [agree_cons, Nat.add_mul, Nat.mul_add, List.forall_mem_cons]
    rw [← hp.2, ← ih.2]
    omega

theorem cauchy_schwarz (is : List α) (v w : α → Nat) :
    agree is v w ^ 2 ≤ agree is v v * agree is w w := by
  have h := (paired_squares is is v w).1
  rw [Nat.mul_comm (agree is w w)] at h
  rw [Nat.pow_two]
  omega

theorem cauchy_schwarz_eq_iff (is : List α) (v w : α → Nat) :
    agree is v w ^ 2 = agree is v v * agree is w w ↔
    ∀ i ∈ is, ∀ j ∈ is, v i*w j = w i*v j := by
  rw [← (paired_squares is is v w).2, Nat.mul_comm (agree is w w), Nat.pow_two]
  omega

/-- For a part and the whole, this is Bᵢ² ≤ Qᵢ T. -/
theorem projection_upper (is : List α) (vs : List (α → Nat)) (v : α → Nat) :
    agree is v (whole vs) ^ 2 ≤ agree is v v * agree is (whole vs) (whole vs) :=
  cauchy_schwarz is v (whole vs)

theorem projection_upper_eq_iff (is : List α) (vs : List (α → Nat)) (v : α → Nat) :
    agree is v (whole vs) ^ 2 = agree is v v * agree is (whole vs) (whole vs) ↔
    ∀ i ∈ is, ∀ j ∈ is, v i*whole vs j = whole vs i*v j :=
  cauchy_schwarz_eq_iff is v (whole vs)

end R2D219.Schwarz
