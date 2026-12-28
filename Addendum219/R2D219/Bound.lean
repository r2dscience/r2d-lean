/-
Copyright (c) 2026 Josh E. Baker. All rights reserved.
R²D Addendum 219 — What Does the Magic Angle Count?
-/
import Std

/-!
# The simultaneous bound

One record `(Q, B)` per part.  Q counts agreements wholly within that part,
and B counts agreements whose first entry belongs to it.  Repeated records
in the list count separately.  The comparisons clear denominators throughout.
For a nonempty list of valid records, T = ∑ B and every Q are positive.
-/

namespace R2D219.Bound

/-- Count all agreements by the part containing their first entry. -/
def pairTotal (xs : List (Nat × Nat)) : Nat := (xs.map Prod.snd).sum

theorem pairTotal_cons (p : Nat × Nat) (xs : List (Nat × Nat)) :
    pairTotal (p :: xs) = p.2 + pairTotal xs := by
  simp [pairTotal]

theorem pairTotal_pos (xs : List (Nat × Nat)) (hne : xs ≠ [])
    (h : ∀ p ∈ xs, 0 < p.1 ∧ p.1 ≤ p.2) : 0 < pairTotal xs := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons p xs =>
    rw [pairTotal_cons]
    have hp := h p (by simp)
    omega

/-- Pointwise comparison B²/(QT) ≥ B/T after clearing Q and T. -/
theorem within_le_square (q b : Nat) (h : q ≤ b) : b * q ≤ b ^ 2 := by
  rw [Nat.pow_two]
  exact Nat.mul_le_mul_left b h

theorem within_eq_square_iff (q b : Nat) (hb : 0 < b) :
    b * q = b ^ 2 ↔ b = q := by
  rw [Nat.pow_two]
  exact ⟨fun he => (Nat.mul_left_cancel hb he).symm, fun he => by rw [he]⟩

/-- A common upper bound on each scaled B gives the bound on the sum.
If the sum saturates its bound, every term saturates its own bound. -/
theorem scaled_total_bound (xs : List (Nat × Nat)) (n t : Nat)
    (h : ∀ p ∈ xs, n * p.2 ≤ t) :
    n * pairTotal xs ≤ xs.length * t ∧
    (n * pairTotal xs = xs.length * t → ∀ p ∈ xs, n * p.2 = t) := by
  induction xs with
  | nil => simp [pairTotal]
  | cons p xs ih =>
    have hp := h p (by simp)
    obtain ⟨hle, heq⟩ := ih (fun r hr => h r (List.mem_cons_of_mem p hr))
    rw [pairTotal_cons, Nat.mul_add, List.length_cons, Nat.succ_mul]
    constructor
    · omega
    · intro hs r hr
      rcases List.mem_cons.mp hr with hfirst | hrest
      · subst r
        omega
      · exact heq (by omega) r hrest

/-- If no squared projection exceeds 1/n, all B equal their own Q,
and each part supplies exactly one nth of the total agreement. -/
theorem count_bound_eq_iff (xs : List (Nat × Nat))
    (h : ∀ p ∈ xs, 0 < p.1 ∧ p.1 ≤ p.2) :
    (∀ p ∈ xs, xs.length * p.2 ^ 2 ≤ pairTotal xs * p.1) ↔
    (∀ p ∈ xs, p.2 = p.1 ∧ xs.length * p.2 = pairTotal xs) := by
  constructor
  · intro hu
    have hbnd : ∀ p ∈ xs, xs.length * p.2 ≤ pairTotal xs := by
      intro p hp
      obtain ⟨hpos, hle⟩ := h p hp
      apply Nat.le_of_mul_le_mul_right _ (Nat.lt_of_lt_of_le hpos hle)
      rw [Nat.mul_assoc, ← Nat.pow_two]
      exact Nat.le_trans (hu p hp) (Nat.mul_le_mul_left _ hle)
    have heq := (scaled_total_bound xs xs.length (pairTotal xs) hbnd).2 rfl
    intro p hp
    have hb := heq p hp
    have hx := hu p hp
    rw [Nat.pow_two, ← Nat.mul_assoc, hb] at hx
    have ht := pairTotal_pos xs (List.ne_nil_of_mem hp) h
    exact ⟨Nat.le_antisymm (Nat.le_of_mul_le_mul_left hx ht) (h p hp).2, hb⟩
  · intro he p hp
    obtain ⟨hb, ht⟩ := he p hp
    rw [Nat.pow_two, ← Nat.mul_assoc, ht, hb]
    exact Nat.le_refl _

/-- Simultaneous equality, in the same record language. -/
theorem count_bound_all_eq_iff (xs : List (Nat × Nat))
    (h : ∀ p ∈ xs, 0 < p.1 ∧ p.1 ≤ p.2) :
    (∀ p ∈ xs, xs.length * p.2 ^ 2 = pairTotal xs * p.1) ↔
    (∀ p ∈ xs, p.2 = p.1 ∧ xs.length * p.2 = pairTotal xs) := by
  constructor
  · intro he
    exact (count_bound_eq_iff xs h).mp (fun p hp => Nat.le_of_eq (he p hp))
  · intro he p hp
    obtain ⟨hb, ht⟩ := he p hp
    rw [Nat.pow_two, ← Nat.mul_assoc, ht, hb]

/-- At least one part has squared projection at least 1/n. -/
theorem count_bound (xs : List (Nat × Nat)) (hne : xs ≠ [])
    (h : ∀ p ∈ xs, 0 < p.1 ∧ p.1 ≤ p.2) :
    ∃ p ∈ xs, pairTotal xs * p.1 ≤ xs.length * p.2 ^ 2 := by
  apply Decidable.byContradiction
  intro hn
  have hu : ∀ p ∈ xs, xs.length * p.2 ^ 2 ≤ pairTotal xs * p.1 := by
    intro p hp
    exact Nat.le_of_lt (Nat.lt_of_not_le (fun hh => hn ⟨p, hp, hh⟩))
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil xs hne
  have he := (count_bound_all_eq_iff xs h).mpr ((count_bound_eq_iff xs h).mp hu)
  exact hn ⟨p, hp, Nat.le_of_eq (he p hp).symm⟩

/-- Any failure of either equality condition forces a strict excess. -/
theorem count_bound_strict (xs : List (Nat × Nat))
    (h : ∀ p ∈ xs, 0 < p.1 ∧ p.1 ≤ p.2)
    (hfail : ¬ ∀ p ∈ xs, p.2 = p.1 ∧ xs.length * p.2 = pairTotal xs) :
    ∃ p ∈ xs, pairTotal xs * p.1 < xs.length * p.2 ^ 2 := by
  apply Decidable.byContradiction
  intro hn
  apply hfail
  apply (count_bound_eq_iff xs h).mp
  intro p hp
  exact Nat.not_lt.mp (fun hh => hn ⟨p, hp, hh⟩)

/-- Sharpness at the level of agreement records, with arbitrary common Q. -/
theorem equal_records_attain (n q : Nat) (hq : 0 < q) :
    let xs := List.replicate n (q, q)
    (∀ p ∈ xs, 0 < p.1 ∧ p.1 ≤ p.2) ∧
    (∀ p ∈ xs, xs.length * p.2 ^ 2 = pairTotal xs * p.1) := by
  dsimp
  have h : ∀ p ∈ List.replicate n (q,q), 0 < p.1 ∧ p.1 ≤ p.2 := by
    intro p hp
    rw [(List.mem_replicate.mp hp).2]
    exact ⟨hq, Nat.le_refl q⟩
  refine ⟨h, (count_bound_all_eq_iff _ h).mpr ?_⟩
  intro p hp
  rw [(List.mem_replicate.mp hp).2]
  simp [pairTotal, List.sum_replicate_nat]

end R2D219.Bound
