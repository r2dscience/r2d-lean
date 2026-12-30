import Std

/-!
# R²D Addendum 247 · Invertible residue classes

A coprime step visits every residue, which supplies the inverse of each
unit class. This argument uses only counting and elementary gcd identities.
-/

namespace R2D247.Samples

/-- A list covering all entries of a list without repetitions is at least
as long as that list. Applied twice below to count residues. -/
theorem covering_length {xs ys : List Nat} (nd : xs.Nodup)
    (cover : ∀ a ∈ xs, a ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, hxs⟩ := List.nodup_cons.mp nd
    have mem := cover a (by simp)
    have aux : ∀ b ∈ xs, b ∈ ys.erase a := by
      intro b hb
      have hne : b ≠ a := fun e => ha (e ▸ hb)
      exact (List.mem_erase_of_ne hne).mpr (cover b (List.mem_cons.mpr (.inr hb)))
    have le := ih hxs aux
    rw [List.length_erase_of_mem mem] at le
    have pos : 0 < ys.length := List.length_pos_of_mem mem
    rw [List.length_cons]
    omega

/-- A one-to-one map of the residues 0,...,p−1 onto a subset of those
residues reaches every residue. -/
theorem covers_residues {p : Nat} {f : Nat → Nat}
    (bound : ∀ x < p, f x < p)
    (inj : ∀ i < p, ∀ j < p, f i = f j → i = j)
    (r : Nat) (hr : r < p) : ∃ x < p, f x = r := by
  let ys := (List.range p).map f
  have nd : ys.Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem
      (fun hi hj hne he => hne (inj _ (List.mem_range.mp hi) _
        (List.mem_range.mp hj) he)) List.nodup_range
  by_cases h : r ∈ ys
  · obtain ⟨x, hx, he⟩ := List.mem_map.mp h
    exact ⟨x, List.mem_range.mp hx, he⟩
  · have hs : ∀ a ∈ r :: ys, a ∈ List.range p := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact List.mem_range.mpr hr
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        exact List.mem_range.mpr (bound x (List.mem_range.mp hx))
    have absurd := covering_length (List.nodup_cons.mpr ⟨h, nd⟩) hs
    simp [ys] at absurd
    omega

/-- Equal residues give a divisible difference. -/
theorem dvd_difference {a b p : Nat} (h : a % p = b % p) : p ∣ a - b := by
  have h₁ := Nat.mod_add_div a p
  have h₂ := Nat.mod_add_div b p
  have he : a - b = p * (a / p) - p * (b / p) := by omega
  rw [he]
  exact Nat.dvd_sub (Nat.dvd_mul_right p _) (Nat.dvd_mul_right p _)

/-- An arithmetic progression of step m reaches every residue modulo p if
the step and modulus have greatest common divisor 1. -/
theorem progression_hits {m p r : Nat} (a : Nat)
    (cop : Nat.gcd p m = 1) (hr : r < p) : ∃ k < p, (a + m * k) % p = r := by
  have pos : 0 < p := by omega
  let f := fun k => (a + m * k) % p
  have le : ∀ i < p, ∀ j, f i = f j → i ≤ j := by
    intro i hi j he
    have hd : p ∣ m * (i - j) := by
      rw [Nat.mul_sub]
      have e : m * i - m * j = (a + m * i) - (a + m * j) := by omega
      rw [e]
      exact dvd_difference he
    have h := Nat.gcd_eq_left_iff_dvd.mpr hd
    rw [Nat.gcd_mul_right_right_of_gcd_eq_one cop] at h
    have div := Nat.gcd_eq_left_iff_dvd.mp h
    by_cases ij : i ≤ j
    · exact ij
    · have hp := Nat.le_of_dvd (by omega : 0 < i - j) div
      omega
  exact covers_residues (f := f) (fun _ _ => Nat.mod_lt _ pos)
    (fun i hi j hj h => Nat.le_antisymm (le i hi j h) (le j hj i h.symm)) r hr

/-- Every unit residue has a multiplicative inverse. -/
theorem inverse_mod {m p : Nat} (hp : 0 < p) (cop : Nat.gcd p m = 1) :
    ∃ k < p, m * k % p = 1 % p := by
  simpa only [Nat.zero_add] using progression_hits 0 cop (Nat.mod_lt 1 hp)

end R2D247.Samples
