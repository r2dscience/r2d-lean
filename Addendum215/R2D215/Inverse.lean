import Std

/-!
# The finite inverse of the paired comparison

Use a common list of cells with clock counts n, angle counts g and
phase counts k. Set Xᵢ = nᵢgᵢ. A proposed phase catalogue satisfies
A kᵢ² = D Xᵢ, for positive integers A,D shared by all cells.
For positive clock entries and a positive angle total, this is the
cleared form of the normalized pairing rule. With N = ∑ nᵢ, G = ∑ gᵢ,
K = ∑ kᵢ, the corresponding factor is B = A K² / (D N G).

At a fixed occupied reference cell o, the root counts satisfy
rᵢ² = Xₒ Xᵢ. Their existence is necessary and sufficient for a finite
catalogue. The resulting normalized phase kᵢ/K = rᵢ/R and the factor
B = R² / (Xₒ N G), with R = ∑ rᵢ, are unique. All equations here
use natural numbers with denominators cleared. No rounding or limiting
argument enters these statements.
-/

namespace R2D215.Inverse

variable {α : Type} {xs : List α} {n g k l : α → Nat} {A D C F : Nat}

def total (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum

def Realizes (xs : List α) (n g k : α → Nat) (A D : Nat) : Prop :=
  0 < A ∧ 0 < D ∧ 0 < total xs k ∧
    ∀ i ∈ xs, A * (k i)^2 = D * (n i * g i)

def Square (x : Nat) : Prop := ∃ r : Nat, r^2 = x

/-- Cancellation used when the square is presented with a denominator. -/
private theorem dvd_of_square_dvd_square {d x : Nat} (hd : 0 < d)
    (h : d^2 ∣ x^2) : d ∣ x := by
  rw [Nat.pow_two, Nat.pow_two] at h
  have h₁ : (d*d).gcd (d*x) ∣ (x*d).gcd (x*x) := by
    apply Nat.dvd_gcd
    · rw [Nat.mul_comm x d]
      exact Nat.gcd_dvd_right _ _
    · exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) h
  rw [Nat.gcd_mul_left, Nat.gcd_mul_left] at h₁
  exact Nat.dvd_of_mul_dvd_mul_right (Nat.gcd_pos_of_pos_left x hd) h₁

/-- If a rational number has integral square, its magnitude is integral. -/
theorem clear_square {d x t : Nat} (hd : 0 < d) (h : x^2 = d^2 * t) :
    Square t := by
  have hx := dvd_of_square_dvd_square hd (show d^2 ∣ x^2 from ⟨t, h⟩)
  obtain ⟨r, hr⟩ := hx
  rw [hr, Nat.mul_pow] at h
  exact ⟨r, Nat.mul_left_cancel (Nat.pow_pos hd) h⟩

private theorem total_of_row {a b : Nat}
    (h : ∀ i ∈ xs, a * l i = b * k i) :
    a * total xs l = b * total xs k := by
  induction xs with
  | nil => simp [total]
  | cons i ys ih =>
    have hi := h i (by simp)
    have hy := ih (fun j hj => h j (by simp [hj]))
    simp only [total, List.map_cons, List.sum_cons, Nat.mul_add] at hy ⊢
    rw [hi, hy]

private theorem total_pos {i : α} (hi : i ∈ xs) (h : 0 < k i) :
    0 < total xs k := by
  induction xs with
  | nil => simp at hi
  | cons j ys ih =>
    simp only [total, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hi with h₁|h₂
    · subst j
      omega
    · have hy := ih h₂
      unfold total at hy
      omega

/-- The product of any two clock-angle counts must be a perfect square. -/
theorem pair_square (h : Realizes xs n g k A D)
    {i j : α} (hi : i ∈ xs) (hj : j ∈ xs) :
    Square ((n i * g i) * (n j * g j)) := by
  apply clear_square (x := A * (k i * k j)) h.2.1
  calc
    _ = A * (k i)^2 * (A * (k j)^2) := by
      rw [Nat.mul_pow, Nat.mul_pow, Nat.pow_two A]
      ac_rfl
    _ = _ := by
      rw [h.2.2.2 i hi, h.2.2.2 j hj, Nat.pow_two D]
      ac_rfl

/-- Every pair of candidate phase catalogues has proportional rows. -/
theorem cross_rows (h : Realizes xs n g k A D) (t : Realizes xs n g l C F)
    {i j : α} (hi : i ∈ xs) (hj : j ∈ xs) :
    k i * l j = l i * k j := by
  apply (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp
  apply Nat.mul_left_cancel (Nat.mul_pos h.1 t.1)
  calc
    _ = A * (k i)^2 * (C * (l j)^2) := by rw [Nat.mul_pow]; ac_rfl
    _ = C * (l i)^2 * (A * (k j)^2) := by
      rw [h.2.2.2 i hi, t.2.2.2 j hj, t.2.2.2 i hi, h.2.2.2 j hj]
      ac_rfl
    _ = _ := by rw [Nat.mul_pow]; ac_rfl

/-- The normalized phase is unique, including cells with zero angular count. -/
theorem normalized_unique (h : Realizes xs n g k A D)
    (t : Realizes xs n g l C F) {i : α} (hi : i ∈ xs) :
    k i * total xs l = l i * total xs k :=
  total_of_row (fun _ hj => cross_rows h t hi hj)

/-- Clearing the common clock and angle totals leaves a unique coefficient. -/
theorem coefficient_unique (h : Realizes xs n g k A D)
    (t : Realizes xs n g l C F) {o : α} (ho : o ∈ xs)
    (hp : 0 < n o * g o) :
    A * (total xs k)^2 * F = C * (total xs l)^2 * D := by
  have h₁ := h.2.2.2 o ho
  have h₂ := t.2.2.2 o ho
  apply Nat.mul_left_cancel hp
  calc
    _ = A * (total xs k)^2 * (F * (n o * g o)) := by ac_rfl
    _ = A * C * (l o * total xs k)^2 := by
      rw [← h₂, Nat.mul_pow]
      ac_rfl
    _ = C * (total xs l)^2 * (A * (k o)^2) := by
      rw [← normalized_unique h t ho, Nat.mul_pow]
      ac_rfl
    _ = _ := by rw [h₁]; ac_rfl

/-- A reference cell with positive product turns unscaled roots into a
    finite phase catalogue, with no divisibility assumption on individual cells. -/
theorem roots_realize {o : α} (ho : o ∈ xs) (hp : 0 < n o * g o)
    (roots : ∀ i ∈ xs, (l i)^2 = (n o * g o) * (n i * g i)) :
    Realizes xs n g l 1 (n o * g o) := by
  have hh := roots o ho
  rw [← Nat.pow_two] at hh
  have hlo : l o = n o * g o := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hh
  refine ⟨by decide, hp, total_pos ho (h := ?_), ?_⟩
  · rw [hlo]; exact hp
  · intro i hi
    rw [Nat.one_mul, roots i hi]

/-- Exact integer representability requires checking only one occupied row. -/
theorem finite_inverse_iff {o : α} (ho : o ∈ xs) (hp : 0 < n o * g o) :
    (∃ k A D, Realizes xs n g k A D) ↔
    ∀ i ∈ xs, Square ((n o * g o) * (n i * g i)) := by
  constructor
  · rintro ⟨k, A, D, h⟩ i hi
    exact pair_square h ho hi
  · intro h
    classical
    let r : α → Nat := fun i => if hi : i ∈ xs then Classical.choose (h i hi) else 0
    refine ⟨r, 1, n o * g o, roots_realize ho hp ?_⟩
    intro i hi
    simp only [r, dif_pos hi]
    exact Classical.choose_spec (h i hi)

/-- Recover the normalized phase profile and coefficient simultaneously. -/
theorem recover_phase_and_factor (h : Realizes xs n g k A D)
    {o : α} (ho : o ∈ xs) (hp : 0 < n o * g o)
    (roots : ∀ i ∈ xs, (l i)^2 = (n o * g o) * (n i * g i)) :
    0 < total xs l ∧
    (∀ i ∈ xs, k i * total xs l = l i * total xs k) ∧
    A * (total xs k)^2 * (n o * g o) = (total xs l)^2 * D := by
  have t := roots_realize ho hp roots
  exact ⟨t.2.2.1, fun _ hi => normalized_unique h t hi,
    by simpa only [Nat.one_mul] using coefficient_unique h t ho hp⟩

/-- In the four-cell example the occupied product is 80 everywhere.
    The root list is constant and the normalized factor is 32/41. -/
theorem four_cells_inverse :
    let xs : List (Nat × Nat × Nat) := [(1,4,20), (2,10,8), (3,16,5), (4,10,8)]
    let clock : Nat × Nat × Nat → Nat := fun i => i.2.1
    let angle : Nat × Nat × Nat → Nat := fun i => i.2.2
    let r : Nat × Nat × Nat → Nat := fun _ => 80
    Realizes xs clock angle r 1 80 ∧
    41 * (total xs r)^2 = 32 * (80 * total xs clock * total xs angle) ∧
    ∀ k A D, Realizes xs clock angle k A D →
      ∀ i ∈ xs, 4 * k i = total xs k := by
  intro xs clock angle r
  have t : Realizes xs clock angle r 1 80 := by
    refine ⟨by decide, by decide, by decide +revert, ?_⟩
    intro i hi
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> decide +revert
  refine ⟨t, ?_, ?_⟩
  · clear t
    decide +revert
  · intro k A D h i hi
    have e := normalized_unique h t hi
    change k i * 320 = 80 * total xs k at e
    omega

/-- With equal clock counts and angle counts 1 and 2, the real inverse
    has an irrational ratio. No finite phase catalogue gives these counts. -/
theorem two_cells_impossible :
    ¬ ∃ k A D, Realizes [(1,1), (1,2)] Prod.fst Prod.snd k A D := by
  rintro ⟨k, A, D, h⟩
  obtain ⟨q, hq⟩ := pair_square h (i := (1,1)) (j := (1,2)) (by simp) (by simp)
  change q^2 = 2 at hq
  by_cases hs : q < 2
  · have he : q = 0 ∨ q = 1 := by omega
    rcases he with rfl|rfl <;> contradiction
  · have he := Nat.mul_le_mul (Nat.le_of_not_lt hs) (Nat.le_of_not_lt hs)
    rw [Nat.pow_two] at hq
    omega

end R2D215.Inverse
