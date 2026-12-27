import Std

/-!
Finite version of the aggregation rule. With k labels and n positive
reference marks, the unnormalised score is k*k/n. We state identities
with denominators cleared. Common denominators are an option for finite
rational assignments. These are separate from the continuous argument.
-/
namespace R2D215.Refinement

/-- The square score respects exact replication of numerator and denominator. -/
theorem same_density (k n s : Nat) :
    (s*k) * (s*k) * n = (s*k*k) * (s*n) := by
  ac_rfl

/-- Suppose score(k,n) = k² h(n), with h represented by numerator
    H and denominator D. Splitting (n,n) into n copies of (1,1)
    forces n h(n) = h(1). -/
theorem replication_forces_weight (H D : Nat → Nat)
    (split : ∀ n, 0 < n → n * n * H n * D 1 = n * H 1 * D n)
    {n : Nat} (hn : 0 < n) :
    n * H n * D 1 = H 1 * D n := by
  apply Nat.mul_left_cancel hn
  simpa only [Nat.mul_assoc] using split n hn

/-- Cleared identity for a split into pieces with counts a,b and clock
    weights u,v. Rearranging gives the squared mismatch (a*v - b*u)^2. -/
theorem split_dispersion (a b u v : Nat) :
    (a*a*v + b*b*u)*(u+v) + (a*v)*(b*u) + (a*v)*(b*u) =
    (a+b)*(a+b)*u*v + (a*v)*(a*v) + (b*u)*(b*u) := by
  simp only [Nat.mul_add, Nat.add_mul]
  ac_rfl

theorem square_compare (x y : Nat) :
    x*y + x*y ≤ x*x + y*y ∧
    (x*y + x*y = x*x + y*y ↔ x = y) := by
  have aux : ∀ a b : Nat, a < b → a*b+a*b < a*a+b*b := by
    intro a b h
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt h
    rw [hc]
    have hp : 0 < (c+1)*(c+1) := Nat.mul_pos (by omega) (by omega)
    have he : a*(a+(c+1))+a*(a+(c+1))+(c+1)*(c+1) =
        a*a+(a+(c+1))*(a+(c+1)) := by
      simp only [Nat.mul_add, Nat.add_mul]
      ac_rfl
    simp only [Nat.add_assoc] at he ⊢
    omega
  rcases Nat.lt_trichotomy x y with h|h|h
  · have := aux x y h
    omega
  · subst y
    simp
  · have := aux y x h
    rw [Nat.mul_comm y x] at this
    omega

/-- Refining one cell increases the denominator of B. Equality is
    equivalent to equality of the two label densities for u,v > 0. -/
theorem refine_criterion (a b u v : Nat) :
    (a+b)*(a+b)*u*v ≤ (a*a*v + b*b*u)*(u+v) ∧
    ((a+b)*(a+b)*u*v = (a*a*v + b*b*u)*(u+v) ↔ a*v = b*u) := by
  have h := split_dispersion a b u v
  have h2 := square_compare (a*v) (b*u)
  omega

/-- Four clock classes (4,10,16,10), with 80 phase labels in each
    class uniformly allocated to the individual clock marks. -/
theorem four_cells :
    4*20*20 = 1600 ∧ 10*8*8 = 640 ∧ 16*5*5 = 400 ∧
    32 * (40 * (1600+640+400+640)) = 41 * (320*320) := by decide
end R2D215.Refinement
