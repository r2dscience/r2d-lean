import Mathlib.Tactic
/-!
# Additional counting identities for §§201.3 and 201.11
Smallest relative differences and identifiability from a receiving answer.
-/
namespace R2D201.Readings

open Finset

variable {V : Type} [Fintype V]

/-- Count each changed unordered pair once by placing the changed endpoint first. -/
def changed (x y : V → Bool) :=
  (univ.filter (fun i => x i ≠ y i)).card

def pairCost (x y : V → Bool) :=
  ((univ : Finset (V × V)).filter (fun p =>
     x p.1 ≠ y p.1 ∧ (x p.1 ^^ x p.2) ≠ (y p.1 ^^ y p.2))).card

theorem pair_cost (x y : V → Bool) :
    pairCost x y = changed x y * (Fintype.card V - changed x y) := by
  classical
  have hp : ((univ : Finset (V × V)).filter (fun p =>
     x p.1 ≠ y p.1 ∧ (x p.1 ^^ x p.2) ≠ (y p.1 ^^ y p.2))) =
      (univ.filter (fun i => x i ≠ y i)) ×ˢ (univ.filter (fun i => x i = y i)) := by
    ext ⟨i,j⟩
    simp only [mem_filter,mem_univ,true_and,mem_product]
    generalize x i = a, y i = b, x j = c, y j = d
    decide +revert
  have hc : (univ.filter (fun i => x i = y i)) =
      (univ \ univ.filter (fun i => x i ≠ y i)) := by
    ext; simp
  rw [pairCost,hp,card_product,hc,changed]
  have hd := card_sdiff_add_card_eq_card (subset_univ (univ.filter (fun i => x i ≠ y i)))
  rw [card_univ] at hd
  congr 1
  omega

theorem minimum {n h : ℕ} (lo : 0 < h) (hi : h < n) :
    n - 1 ≤ h * (n-h) ∧ (h * (n-h) = n-1 ↔ h = 1 ∨ n-h = 1) := by
  have e : h*(n-h) = n-1 + (h-1)*(n-h-1) := by
    have hp : 1 ≤ n-h := by omega
    have hn : h+(n-h) = n := by omega
    zify [lo,hi.le,hp, show 1 ≤ n by omega] at *
    nlinarith
  rw [e, Nat.add_eq_left, Nat.mul_eq_zero]
  omega

/-- The receiver determines an occupancy exactly on each nonempty
fiber on which its value is constant. -/
theorem determined_iff {W Z C : Type*} (read : W → Z) (occ : W → C) (z : Z) :
    (∃! u, ∃ w, read w = z ∧ occ w = u) ↔
    (∃ w, read w = z) ∧ ∀ v w, read v = z → read w = z → occ v = occ w := by
  constructor
  · rintro ⟨u,⟨w,hw,_⟩,hu⟩
    exact ⟨⟨w,hw⟩,fun v t hv ht =>
      (hu (occ v) ⟨v,hv,rfl⟩).trans (hu (occ t) ⟨t,ht,rfl⟩).symm⟩
  · rintro ⟨⟨w,hw⟩,h⟩
    refine ⟨occ w, ⟨w,hw,rfl⟩,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact h v w hv hw

end R2D201.Readings
