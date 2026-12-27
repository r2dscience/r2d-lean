import Std

/-!
# Finite pairing on a common clock

A list gives the number of phase labels in each of M equal-clock cells.
The ratio B is represented by its exact numerator and denominator, K² and M Q.
The algebra is independent of the identification of physical labels, clocks,
or a mechanical coefficient, and does not count ATP turnover.
-/

namespace R2D215.Pairing

def M (xs : List Nat) : Nat := xs.length

def K : List Nat → Nat
  | [] => 0
  | x :: xs => x + K xs

def Q : List Nat → Nat
  | [] => 0
  | x :: xs => x * x + Q xs

def Bterms (xs : List Nat) : Nat × Nat := (K xs ^ 2, M xs * Q xs)

/-- Ordered pairs, including self-pairs, from labels numbered 0 to k-1. -/
def pairs (k : Nat) : List (Nat × Nat) :=
  (List.range k).flatMap fun i => (List.range k).map fun j => (i, j)

private theorem length_rows (rows : List Nat) (k : Nat) :
    (rows.flatMap fun i => (List.range k).map fun j => (i,j)).length =
      rows.length * k := by
  induction rows with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
      ih, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem pair_count (k : Nat) : (pairs k).length = k ^ 2 := by
  rw [pairs, length_rows, List.length_range, Nat.pow_two]

/-- The row index remains part of the classification, even for equal row lengths. -/
theorem total_pairs (xs : List Nat) :
    ((xs.map pairs).map List.length).sum = Q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, pair_count, Nat.pow_two, ih, Q]

/-- Squared difference expressed without integer coercions. -/
def gap (x y : Nat) : Nat := (x - y)^2 + (y - x)^2

private theorem gap_identity_le (x y : Nat) (h : x ≤ y) :
    gap x y + 2 * x * y = x * x + y * y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [gap, Nat.sub_eq_zero_iff_le.mpr h, Nat.add_sub_cancel_left]
  simp only [Nat.pow_two, Nat.zero_mul, Nat.zero_add, Nat.mul_add, Nat.add_mul, Nat.two_mul]
  ac_rfl

theorem gap_identity (x y : Nat) :
    gap x y + 2 * x * y = x * x + y * y := by
  rcases Nat.le_total x y with h|h
  · exact gap_identity_le x y h
  · have e := gap_identity_le y x h
    rw [show gap x y = gap y x by unfold gap; exact Nat.add_comm _ _,
      show 2*x*y = 2*y*x by ac_rfl, e, Nat.add_comm]

theorem gap_zero (x y : Nat) : gap x y = 0 ↔ x = y := by
  constructor
  · intro h
    simp only [gap, Nat.pow_two] at h
    have a : (x-y)*(x-y) = 0 := by omega
    have b : (y-x)*(y-x) = 0 := by omega
    rw [Nat.mul_eq_zero] at a b
    omega
  · rintro rfl
    simp [gap]

def row (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => gap x y + row x ys

/-- Sum of squared differences over *unordered* pairs of distinct cells. -/
def dispersion : List Nat → Nat
  | [] => 0
  | x :: xs => row x xs + dispersion xs

private theorem row_identity (x : Nat) (xs : List Nat) :
    row x xs + 2*x*K xs = M xs*(x*x) + Q xs := by
  induction xs with
  | nil => simp [row, M, K, Q]
  | cons y ys ih =>
    rw [row, K, Q, show M (y::ys) = M ys+1 from rfl, Nat.mul_add, Nat.add_mul,
      Nat.one_mul]
    calc
      _ = (gap x y + 2*x*y) + (row x ys + 2*x*K ys) := by ac_rfl
      _ = _ := by rw [gap_identity, ih]; ac_rfl

theorem dispersion_identity (xs : List Nat) :
    M xs * Q xs = K xs ^ 2 + dispersion xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Q, K, dispersion, show M (x::xs) = M xs+1 from rfl]
    calc
      _ = x*x + M xs * Q xs + (M xs*(x*x) + Q xs) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
        ac_rfl
      _ = _ := by
        rw [ih, ← row_identity]
        simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.two_mul]
        ac_rfl

theorem count_bound (xs : List Nat) : K xs ^ 2 ≤ M xs * Q xs := by
  rw [dispersion_identity]
  omega

theorem denominator_positive (xs : List Nat) (hk : 0 < K xs) : 0 < M xs * Q xs := by
  have hk2 := Nat.mul_pos hk hk
  have hc := count_bound xs
  rw [Nat.pow_two] at hc
  omega

private theorem row_zero (x : Nat) (xs : List Nat) :
    row x xs = 0 ↔ ∀ y ∈ xs, x = y := by
  induction xs with
  | nil => simp [row]
  | cons y ys ih =>
    simp [row, gap_zero, ih]

theorem dispersion_zero (xs : List Nat) :
    dispersion xs = 0 ↔ xs.Pairwise Eq := by
  induction xs with
  | nil => simp [dispersion]
  | cons x xs ih =>
    simp [dispersion, List.pairwise_cons, row_zero, ih]

theorem equality_iff_uniform (xs : List Nat) :
    M xs * Q xs = K xs ^ 2 ↔ xs.Pairwise Eq := by
  rw [dispersion_identity, ← dispersion_zero]
  omega

theorem strict_iff_nonuniform (xs : List Nat) :
    K xs ^ 2 < M xs * Q xs ↔ ¬ xs.Pairwise Eq := by
  rw [dispersion_identity, ← dispersion_zero]
  omega

/-! ## Uniformly dividing every equal-clock cell -/

/-- A coarse cell contains s times its listed count. -/
def coarse (s : Nat) (xs : List Nat) := xs.map (s * ·)

/-- Each coarse cell is split into s equally populated subcells. -/
def splitCells (s : Nat) (xs : List Nat) :=
  xs.flatMap fun x => List.replicate s x

private theorem replicate_totals (s x : Nat) (ys : List Nat) :
    K (List.replicate s x ++ ys) = s*x + K ys ∧
    Q (List.replicate s x ++ ys) = s*(x*x) + Q ys := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.replicate_succ, List.cons_append, K, Q, ih.1, ih.2,
      Nat.succ_mul, Nat.succ_mul]
    constructor <;> ac_rfl

theorem coarse_totals (s : Nat) (xs : List Nat) :
    M (coarse s xs) = M xs ∧
    K (coarse s xs) = s * K xs ∧
    Q (coarse s xs) = s*s * Q xs := by
  induction xs with
  | nil => simp [coarse, M, K, Q]
  | cons x xs ih =>
    rw [show coarse s (x::xs) = (s*x) :: coarse s xs from rfl,
      K, Q, ih.2.1, ih.2.2, K, Q]
    simp only [M, coarse, List.length_cons, List.length_map, Nat.mul_add]
    exact ⟨trivial, trivial, by ac_rfl⟩

theorem split_totals (s : Nat) (xs : List Nat) :
    M (splitCells s xs) = s * M xs ∧
    K (splitCells s xs) = s * K xs ∧
    Q (splitCells s xs) = s * Q xs := by
  induction xs with
  | nil => simp [splitCells, M, K, Q]
  | cons x xs ih =>
    rw [show splitCells s (x::xs) = List.replicate s x ++ splitCells s xs from rfl,
      (replicate_totals _ _ _).1, (replicate_totals _ _ _).2, ih.2.1, ih.2.2, K, Q]
    refine ⟨?_, by rw [Nat.mul_add], by rw [Nat.mul_add]⟩
    have he := ih.1
    unfold M at *
    rw [List.length_append, List.length_replicate, he, List.length_cons, Nat.mul_succ,
        Nat.add_comm]

/-- Uniformly refining the clock while dividing counts equally preserves both
terms of B, hence the ratio whenever its denominator is positive. -/
theorem equal_split_invariance (s : Nat) (xs : List Nat) :
    Bterms (splitCells s xs) = Bterms (coarse s xs) := by
  obtain ⟨h1,h2,h3⟩ := split_totals s xs
  obtain ⟨g1,g2,g3⟩ := coarse_totals s xs
  rw [Bterms, Bterms, h1, h2, h3, g1, g2, g3]
  congr 1
  ac_rfl

/-- One positive ratio need not identify the profile, even up to reversal.
The profiles are the unnormalized example in Addendum 213 §13. -/
theorem same_terms_different_profiles :
    Bterms [1,5,6] = (144,186) ∧ Bterms [3,7,2] = (144,186) ∧
    [1,5,6] ≠ ([3,7,2] : List Nat) ∧
    [1,5,6] ≠ ([3,7,2] : List Nat).reverse := by decide


/-! ## General equal-duration refinement with arbitrary subcell populations -/

private theorem append_K (xs ys : List Nat) :
    K (xs ++ ys) = K xs + K ys := by
  induction xs with
  | nil => simp [K]
  | cons x xs ih => rw [List.cons_append, K, ih, K, Nat.add_assoc]

private theorem append_Q (xs ys : List Nat) :
    Q (xs ++ ys) = Q xs + Q ys := by
  induction xs with
  | nil => simp [Q]
  | cons x xs ih => rw [List.cons_append, Q, ih, Q, Nat.add_assoc]

/-- Grouping consecutive subcells into clock cells preserves the label count. -/
theorem regroup_K (blocks : List (List Nat)) :
    K blocks.flatten = K (blocks.map K) := by
  induction blocks with
  | nil => rfl
  | cons x xs ih => rw [List.flatten_cons, append_K, ih, List.map_cons, K]

private theorem regroup_M (s : Nat) (blocks : List (List Nat))
    (h : ∀ b ∈ blocks, M b = s) :
    M blocks.flatten = s * M (blocks.map K) := by
  induction blocks with
  | nil => simp [M]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    unfold M at *
    rw [List.flatten_cons, List.length_append, hx, hs, List.map_cons,
        List.length_cons, Nat.mul_succ, Nat.add_comm]

private theorem regroup_Q (s : Nat) (blocks : List (List Nat))
    (h : ∀ b ∈ blocks, M b = s) :
    s * Q blocks.flatten = Q (blocks.map K) + (blocks.map dispersion).sum := by
  induction blocks with
  | nil => simp [Q]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have hd := dispersion_identity x
    rw [hx, Nat.pow_two] at hd
    rw [List.flatten_cons, append_Q, Nat.mul_add, hd, hs, List.map_cons, Q,
        List.map_cons, List.sum_cons]
    ac_rfl

/-- The increase in the denominator is exactly the number of coarse cells
times the sum of the within-cell dispersions. -/
theorem refinement_identity (s : Nat) (blocks : List (List Nat))
    (h : ∀ b ∈ blocks, M b = s) :
    M blocks.flatten * Q blocks.flatten =
    M (blocks.map K) * Q (blocks.map K) +
    M (blocks.map K) * (blocks.map dispersion).sum := by
  rw [regroup_M s blocks h, ← Nat.mul_add, ← regroup_Q s blocks h]
  ac_rfl

/-- For positive total counts, refinement cannot increase B. This statement
uses denominators, since regroup_K already proves the numerators equal. -/
theorem refinement_monotone (s : Nat) (blocks : List (List Nat))
    (h : ∀ b ∈ blocks, M b = s) :
    M (blocks.map K) * Q (blocks.map K) ≤ M blocks.flatten * Q blocks.flatten := by
  rw [refinement_identity s blocks h]
  omega

private theorem total_dispersion_zero (blocks : List (List Nat)) :
    (blocks.map dispersion).sum = 0 ↔ ∀ b ∈ blocks, b.Pairwise Eq := by
  induction blocks with
  | nil => simp
  | cons x xs ih => simp [dispersion_zero, ih]

/-- The denominator is preserved exactly when every cell splits uniformly.
Different coarse cells may have different total phase counts. -/
theorem refinement_equality_iff (s : Nat) (blocks : List (List Nat))
    (h : ∀ b ∈ blocks, M b = s) :
    M blocks.flatten * Q blocks.flatten = M (blocks.map K) * Q (blocks.map K) ↔
    ∀ b ∈ blocks, b.Pairwise Eq := by
  rw [refinement_identity s blocks h, ← total_dispersion_zero]
  cases blocks with
  | nil => simp
  | cons b bs =>
    have hm : M ((b::bs).map K) ≠ 0 := by simp [M]
    have hz : ∀ m n : Nat, m + n = m ↔ n = 0 := by intros; omega
    rw [hz, Nat.mul_eq_zero]
    exact ⟨fun h => h.resolve_left hm, Or.inr⟩


/-! ## The two normalized shares from ordered cell comparisons -/

def plusRow (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => (x+y)^2 + plusRow x ys

def plusTotal : List Nat → List Nat → Nat
  | [], _ => 0
  | x::xs, ys => plusRow x ys + plusTotal xs ys

def minusTotal : List Nat → List Nat → Nat
  | [], _ => 0
  | x::xs, ys => row x ys + minusTotal xs ys

private theorem plus_row_total (x : Nat) (ys : List Nat) :
    plusRow x ys = M ys*(x*x)+Q ys+2*x*K ys := by
  induction ys with
  | nil => simp [plusRow, M, K, Q]
  | cons y ys ih =>
    rw [plusRow, ih, Q, K, show M (y::ys) = M ys+1 from rfl]
    simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.two_mul]
    ac_rfl

theorem plus_table (xs ys : List Nat) :
    plusTotal xs ys = M ys*Q xs + M xs*Q ys + 2*K xs*K ys := by
  induction xs with
  | nil => simp [plusTotal, M, Q, K]
  | cons x xs ih =>
    rw [plusTotal, plus_row_total, ih, K, Q, show M (x::xs) = M xs+1 from rfl]
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
    ac_rfl

theorem minus_table (xs ys : List Nat) :
    minusTotal xs ys + 2*K xs*K ys = M ys*Q xs + M xs*Q ys := by
  induction xs with
  | nil => simp [minusTotal, M, Q, K]
  | cons x xs ih =>
    rw [minusTotal, K, Nat.mul_add, Nat.add_mul]
    calc
      _ = (row x ys + 2*x*K ys) + (minusTotal xs ys + 2*K xs*K ys) := by ac_rfl
      _ = _ := by
        rw [row_identity, ih, Q, show M (x::xs) = M xs+1 from rfl]
        simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
        ac_rfl

/-- Total and difference give, after normalization, sum 1 and difference B.
No phase, orientation, or return rule follows from these two counts. -/
theorem two_shares (xs : List Nat) :
    plusTotal xs xs + minusTotal xs xs = 4*(M xs*Q xs) ∧
    plusTotal xs xs = minusTotal xs xs + 4*(K xs^2) := by
  have hp := plus_table xs xs
  have hm := minus_table xs xs
  rw [Nat.mul_assoc 2] at hp hm
  rw [Nat.pow_two]
  omega

theorem zero_smaller_iff_uniform (xs : List Nat) :
    minusTotal xs xs = 0 ↔ xs.Pairwise Eq := by
  have h1 := minus_table xs xs
  rw [Nat.mul_assoc 2] at h1
  have h2 := dispersion_identity xs
  rw [Nat.pow_two] at h2
  rw [← dispersion_zero]
  omega

end R2D215.Pairing
