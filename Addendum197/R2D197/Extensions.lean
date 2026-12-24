import R2D197.Matching
import R2D197.Planar

/-!
# From positive extensions to the number of planar rankings

The algebra works for arbitrary integer marks. Their interpretation as
counts requires 0 ≤ p i, q i ≤ K, as in the manuscript. All four extension
multiplicities must be positive in every admissible comparison.
-/

namespace R2D197.Extensions

open Matching Sweep

variable {ι : Type*} (K : ℤ) (p q : ι → ℤ)

def ways (M u v : ℤ) (i : ι) :=
  (M+u) * p i + (M-u) * (K-p i) + (M+v) * q i + (M-v) * (K-q i)

def ordersOfCounts : Set (Finset (ι × ι)) :=
  {R | ∃ M u v : ℤ, valid M u v ∧ Function.Injective (ways K p q M u v) ∧
    ∀ i j, (i,j) ∈ R ↔ ways K p q M u v i < ways K p q M u v j}

def rational (x : ι → ℤ) (i : ι) := (x i : ℚ)

theorem baseline (u v : ℤ) : ∃ M, valid M u v :=
  ⟨|u| + |v| + 1, by
    have := le_abs_self u
    have := neg_le_abs u
    have := le_abs_self v
    have := neg_le_abs v
    unfold valid
    omega⟩

theorem order_iff (M u v : ℤ) (i j : ι) :
    ways K p q M u v i < ways K p q M u v j ↔
      score (rational p) (rational q) u v i < score (rational p) (rational q) u v j := by
  simp only [ways, expansion, score, rational]
  have eq : u * p i + v * q i < u * p j + v * q j ↔
      (u : ℚ) * p i + (v : ℚ) * q i < (u : ℚ) * p j + (v : ℚ) * q j := by
    exact_mod_cast Iff.rfl
  rw [← eq]
  omega

theorem orders_eq_scores :
    ordersOfCounts K p q = strictOrders (rational p) (rational q) := by
  ext R
  constructor
  · rintro ⟨M,u,v,_,inj,hr⟩
    exact ⟨u,v,Planar.transport_order inj hr (fun i j h =>
      (order_iff K p q M u v i j).mp ((hr i j).mp h))⟩
  · rintro ⟨u,v,inj,hr⟩
    obtain ⟨M,hM⟩ := baseline u v
    exact ⟨M,u,v,hM,Planar.transport_order inj hr (fun i j h =>
      (order_iff K p q M u v i j).mpr ((hr i j).mp h))⟩

theorem orders_eq_disk {c : ℝ} (hc : 0 < c) :
    ordersOfCounts K p q = Planar.diskOrders (rational p) (rational q) c :=
  (orders_eq_scores K p q).trans (Planar.strictOrders_eq_diskOrders _ _ hc)

theorem count_extension_orders [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (hp : Function.Injective p) :
    (ordersOfCounts K p q).ncard = 2 * (slopes (rational p) (rational q)).card := by
  rw [orders_eq_scores, count_strict_orders]
  intro i j h
  apply hp
  unfold rational at h
  exact_mod_cast h

end R2D197.Extensions
