import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# R²D 201.5. Recovery of a weighted signed cycle

Each column of X is a complete ±1 reading. Its weight counts compatible native
possibilities. The pair table H = X diag(w) Xᵀ does not depend on a global
choice of sign for any column. A cycle is indexed by its successor permutation.
Theorems below work over exact rational counts, including arbitrary positive
integer multiplicities after coercion.
-/

namespace R2D201.Inverse
open Matrix
open scoped BigOperators

variable {I Q : Type} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]

/-- One cycle, with distinct incoming and outgoing edges at every mark. -/
structure Cycle (I : Type) where
  s : Equiv.Perm I
  moves : ∀ i, s i ≠ i
  long : ∀ i, s (s i) ≠ i
  reaches : ∀ i j, ∃ k : ℕ, s^[k] i = j

/-- Unnormalized signed pair counts. -/
def table (X : Matrix I Q ℚ) (w : Q → ℚ) : Matrix I I ℚ :=
  X * diagonal w * Xᵀ

omit [Fintype I] [DecidableEq I] in
theorem table_apply (X : Matrix I Q ℚ) (w : Q → ℚ) (i j : I) :
    table X w i j = ∑ q, X i q * w q * X j q := by
  rw [table, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]

omit [Fintype I] [DecidableEq I] in
theorem table_diag (X : Matrix I Q ℚ) (w : Q → ℚ)
    (hx : ∀ i q, X i q ^ 2 = 1) (i : I) :
    table X w i i = ∑ q, w q := by
  rw [table_apply]
  apply Finset.sum_congr rfl
  intro q _
  calc
    _ = X i q ^ 2 * w q := by ring
    _ = _ := by rw [hx, one_mul]

omit [Fintype I] [DecidableEq I] in
theorem table_symm (X : Matrix I Q ℚ) (w : Q → ℚ) :
    (table X w)ᵀ = table X w := by
  simp [table, Matrix.transpose_mul, Matrix.mul_assoc]

omit [DecidableEq I] in
theorem table_transform (B : Matrix I I ℚ) (X : Matrix I Q ℚ) (w : Q → ℚ) :
    table (B * X) w = B * table X w * Bᵀ := by
  simp [table, Matrix.transpose_mul, Matrix.mul_assoc]

omit [Fintype I] [DecidableEq I] in
/-- The displayed pair table agrees with total count minus twice the count
of disagreements. -/
theorem table_from_pairs (X : Matrix I Q ℚ) (w : Q → ℚ)
    (hx : ∀ i q, X i q ^ 2 = 1) (i j : I) :
    table X w i j = (∑ q, w q) - 2 * ∑ q, if X i q = X j q then 0 else w q := by
  rw [table_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _
  have h : X i q ^ 2 = X j q ^ 2 := by rw [hx, hx]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he | he
  · rw [if_pos he, he]
    linear_combination w q * hx j q
  · have hn : X i q ≠ X j q := by
      intro hn
      have h0 := hx j q
      have h1 : X j q = 0 := by linarith
      norm_num [h1] at h0
    rw [if_neg hn, he]
    linear_combination -w q * hx j q

variable (c : Cycle I) (t : I → ℚ)

/-- Signed half-difference at the outgoing edge of each mark. -/
def incidence : Matrix I I ℚ :=
  Matrix.of fun i j => (if i = j then (1/2 : ℚ) else 0) -
    (if c.s i = j then t i / 2 else 0)

/-- A target fails when the two colors do not have the prescribed product. -/
def fails (X : Matrix I Q ℚ) (q : Q) (i : I) : Prop :=
  X i q ≠ t i * X (c.s i) q

instance (X : Matrix I Q ℚ) (q : Q) (i : I) :
    Decidable (fails c t X q i) := by unfold fails; infer_instance

/-- Weight of the complete readings failing the specified edge. -/
def mass (X : Matrix I Q ℚ) (w : Q → ℚ) (i : I) : ℚ :=
  ∑ q, if fails c t X q i then w q else 0

omit [Fintype Q] [DecidableEq Q] in
theorem incidence_mul (X : Matrix I Q ℚ) (i : I) (q : Q) :
    (incidence c t * X) i q = (X i q - t i * X (c.s i) q)/2 := by
  rw [Matrix.mul_apply]
  simp only [incidence, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

omit [Fintype Q] [DecidableEq Q] in
theorem square_incidence (X : Matrix I Q ℚ) (ht : ∀ i, t i ^ 2 = 1)
    (hx : ∀ i q, X i q ^ 2 = 1) (i : I) (q : Q) :
    (incidence c t * X) i q ^ 2 = if fails c t X q i then 1 else 0 := by
  rw [incidence_mul]
  unfold fails
  split_ifs with h
  · have h2 : X i q ^ 2 = (t i * X (c.s i) q)^2 := by rw [mul_pow, ht, hx, hx, one_mul]
    have he := (sq_eq_sq_iff_eq_or_eq_neg.mp h2).resolve_left h
    rw [he]
    convert hx i q using 1
    rw [he]
    ring
  · rw [not_ne_iff.mp h]
    ring

theorem table_mass (X : Matrix I Q ℚ) (w : Q → ℚ) (ht : ∀ i, t i ^ 2 = 1)
    (hx : ∀ i q, X i q ^ 2 = 1) (i : I) :
    table (incidence c t * X) w i i = mass c t X w i := by
  rw [table_apply, mass]
  apply Finset.sum_congr rfl
  intro q _
  calc
    _ = (incidence c t * X) i q ^ 2 * w q := by ring
    _ = _ := by rw [square_incidence c t X ht hx]; split <;> simp

theorem table_diagonal_of_unique (X : Matrix I Q ℚ) (w : Q → ℚ) (ht : ∀ i, t i ^ 2 = 1)
    (hx : ∀ i q, X i q ^ 2 = 1) (hu : ∀ q, ∃! i, fails c t X q i) :
    incidence c t * table X w * (incidence c t)ᵀ = diagonal (mass c t X w) := by
  rw [← table_transform]
  ext i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, table_mass c t X w ht hx]
  rw [Matrix.diagonal_apply_ne _ hij, table_apply]
  apply Finset.sum_eq_zero
  intro q _
  have zero : ∀ a, ¬ fails c t X q a → (incidence c t * X) a q = 0 := by
    intro a h
    rw [incidence_mul, not_ne_iff.mp h]
    ring
  by_cases hi : fails c t X q i
  · have hj : ¬ fails c t X q j := fun h => hij ((hu q).unique hi h)
    rw [zero j hj, mul_zero]
  · rw [zero i hi, zero_mul, zero_mul]

/-- The inverse of a product representing a positive diagonal can be read
in the original coordinates from that diagonal. -/
theorem sandwich (B H : Matrix I I ℚ) (v : I → ℚ)
    (hv : ∀ i, 0 < v i) (h : B * H * Bᵀ = diagonal v) :
    IsUnit B.det ∧ IsUnit H.det ∧ H⁻¹ = Bᵀ * diagonal (fun i => (v i)⁻¹) * B := by
  have hu : IsUnit ((B * H * Bᵀ).det) := by
    rw [h, Matrix.det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ => (hv i).ne')
  rw [Matrix.det_mul, Matrix.det_mul] at hu
  have hb := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu)
  have hh := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu)
  refine ⟨hb,hh,Matrix.inv_eq_left_inv ?_⟩
  have hbt : IsUnit Bᵀ.det := by rw [Matrix.det_transpose]; exact hb
  apply ((Matrix.isUnit_iff_isUnit_det Bᵀ).mpr hbt).mul_left_inj.mp
  calc
    _ = Bᵀ * diagonal (fun i => (v i)⁻¹) * (B * H * Bᵀ) := by simp only [Matrix.mul_assoc]
    _ = Bᵀ * 1 := by
      rw [h, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
      congr 1
      ext i j
      simp [Matrix.diagonal_apply, Matrix.one_apply, (hv i).ne']
    _ = _ := by simp

/-- The matrix of edge coefficients in the mark coordinates. -/
def response (a : I → ℚ) : Matrix I I ℚ :=
  (incidence c t)ᵀ * diagonal a * incidence c t

theorem response_apply (a : I → ℚ) (i j : I) :
    response c t a i j =
      (a i / 2 * incidence c t i j) -
      (t (c.s.symm i) * a (c.s.symm i) / 2 * incidence c t (c.s.symm i) j) := by
  rw [response, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  calc
    _ = ∑ k, ((if k = i then a k / 2 * incidence c t k j else 0) -
           (if k = c.s.symm i then t k * a k / 2 * incidence c t k j else 0)) := by
        apply Finset.sum_congr rfl
        intro k _
        have he : incidence c t k i =
            (if k = i then (1/2 : ℚ) else 0) -
            (if k = c.s.symm i then t k / 2 else 0) := by
          simp [incidence, c.s.apply_eq_iff_eq_symm_apply]
        rw [he]
        split_ifs <;> ring
    _ = _ := by simp [Finset.sum_sub_distrib]

theorem response_forward (a : I → ℚ) (i : I) :
    response c t a i (c.s i) = -(t i * a i)/4 := by
  have h : c.s.symm i ≠ c.s i := by
    intro e
    exact c.long i (by rw [← e, Equiv.apply_symm_apply])
  rw [response_apply]
  simp only [incidence, Matrix.of_apply, Equiv.apply_symm_apply,
    if_neg (c.moves i).symm, if_neg h, if_true]
  ring

theorem response_diagonal (a : I → ℚ) (ht : ∀ i, t i ^ 2 = 1) (i : I) :
    response c t a i i = a i / 4 + a (c.s.symm i) / 4 := by
  have h : c.s.symm i ≠ i := by
    intro e
    exact c.moves i (by simpa using (congrArg c.s e).symm)
  rw [response_apply]
  simp only [incidence, Matrix.of_apply, Equiv.apply_symm_apply,
    if_neg (c.moves i), if_neg h, if_true]
  linear_combination (a (c.s.symm i) / 4) * ht (c.s.symm i)

theorem response_zero (a : I → ℚ) (i j : I) (hij : i ≠ j)
    (hf : c.s i ≠ j) (hb : c.s.symm i ≠ j) :
    response c t a i j = 0 := by
  rw [response_apply]
  simp [incidence, hij, hf, hb]

theorem response_symmetric (a : I → ℚ) (i j : I) :
    response c t a i j = response c t a j i := by
  have h : (response c t a)ᵀ = response c t a := by
    simp [response, Matrix.transpose_mul, Matrix.mul_assoc]
  exact congrArg (fun m => m j i) h

/-- Pointwise formulation of nonzero cycle support and exact absolute row balance. -/
def Balanced (P : Matrix I I ℚ) : Prop :=
  (∀ i, P i (c.s i) ≠ 0) ∧
  (∀ i j, i ≠ j → c.s i ≠ j → c.s.symm i ≠ j → P i j = 0) ∧
  (∀ i, P i i = |P i (c.s i)| + |P i (c.s.symm i)|)

theorem response_abs (a : I → ℚ) (ht : ∀ i, t i ^ 2 = 1)
    (ha : ∀ i, 0 < a i) (i : I) :
    |response c t a i (c.s i)| = a i / 4 := by
  rw [response_forward, abs_div, abs_neg, abs_mul, abs_of_pos (ha i)]
  have ht' : |t i| = 1 := by
    exact (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mpr
      (sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using ht i))
  rw [ht']
  norm_num

theorem response_balanced (a : I → ℚ) (ht : ∀ i, t i ^ 2 = 1)
    (ha : ∀ i, 0 < a i) : Balanced c (response c t a) := by
  refine ⟨fun i => ?_, response_zero c t a, fun i => ?_⟩
  · apply abs_pos.mp
    rw [response_abs c t a ht ha]
    exact div_pos (ha i) (by norm_num)
  · rw [response_diagonal c t a ht, response_abs c t a ht ha,
      response_symmetric c t a i (c.s.symm i)]
    simpa using congrArg (fun z => a i / 4 + z) (response_abs c t a ht ha (c.s.symm i)).symm

/-- These two functions read the target and multiplicity using just P = H⁻¹. -/
def target (P : Matrix I I ℚ) (i : I) : ℚ := -P i (c.s i) / |P i (c.s i)|

def weight (P : Matrix I I ℚ) (i : I) : ℚ := (4 * |P i (c.s i)|)⁻¹

omit [Fintype I] [DecidableEq I] in
theorem target_sq (P : Matrix I I ℚ) (hp : Balanced c P) (i : I) :
    target c P i ^ 2 = 1 := by
  simp [target, div_pow, sq_abs, hp.1 i]

omit [Fintype I] [DecidableEq I] in
theorem weight_pos (P : Matrix I I ℚ) (hp : Balanced c P) (i : I) :
    0 < weight c P i :=
  inv_pos.mpr (mul_pos (by norm_num) (abs_pos.mpr (hp.1 i)))

theorem response_of_balanced (P : Matrix I I ℚ) (hp : Balanced c P) (hs : Pᵀ = P) :
    response c (target c P) (fun i => (weight c P i)⁻¹) = P := by
  let a := fun i => (weight c P i)⁻¹
  have he (i : I) : a i = 4 * |P i (c.s i)| := by simp [a,weight]
  have hf (i : I) : response c (target c P) a i (c.s i) = P i (c.s i) := by
    rw [response_forward, he]
    unfold target
    have hn := abs_pos.mpr (hp.1 i)
    field_simp
    exact Or.inl (mul_comm _ _)
  have sym (i j : I) : P i j = P j i := congrArg (fun m => m j i) hs
  change response c (target c P) a = P
  ext i j
  by_cases hij : i = j
  · subst j
    rw [response_diagonal _ _ _ (target_sq c P hp), hp.2.2 i,
      he, he, Equiv.apply_symm_apply, sym (c.s.symm i) i]
    ring
  by_cases f : c.s i = j
  · subst j; exact hf i
  by_cases b : c.s.symm i = j
  · subst j
    rw [response_symmetric, sym i (c.s.symm i)]
    simpa using hf (c.s.symm i)
  rw [response_zero _ _ _ i j hij f b, hp.2.1 i j hij f b]

theorem read_response (v : I → ℚ) (ht : ∀ i, t i ^ 2 = 1) (hv : ∀ i, 0 < v i) :
    target c (response c t (fun i => (v i)⁻¹)) = t ∧
    weight c (response c t (fun i => (v i)⁻¹)) = v := by
  have ha : ∀ i, 0 < (v i)⁻¹ := fun i => inv_pos.mpr (hv i)
  constructor
  · funext i
    rw [target, response_abs _ _ _ ht ha, response_forward]
    have hn := hv i
    field_simp
  · funext i
    rw [weight, response_abs _ _ _ ht ha]
    simp
    ring

/-- In a cycle the outgoing square differences telescope. If B y = e_j then
every difference except possibly j is zero, so that difference is zero too.
The j-th equation fixes the common square to one. -/
theorem inverse_sign (ht : ∀ i, t i ^ 2 = 1)
    (hb : IsUnit (incidence c t).det) (i j : I) :
    (incidence c t)⁻¹ i j ^ 2 = 1 := by
  let y := fun a => (incidence c t)⁻¹ a j
  have hy (a : I) : (y a - t a * y (c.s a)) / 2 = if a = j then 1 else 0 := by
    unfold y
    rw [← incidence_mul, Matrix.mul_nonsing_inv _ hb, Matrix.one_apply]
  have hz (a : I) (h : a ≠ j) : y a ^ 2 - y (c.s a) ^ 2 = 0 := by
    have e := hy a
    rw [if_neg h] at e
    have e' : y a = t a * y (c.s a) := by linarith
    rw [e', mul_pow, ht, one_mul, sub_self]
  have h0 : ∑ a, (y a ^ 2 - y (c.s a) ^ 2) = 0 := by
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp c.s (fun a => y a ^ 2)).symm
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun a _ h => hz a h)] at h0
  have hs (a : I) : y a ^ 2 = y (c.s a) ^ 2 := by
    by_cases h : a = j
    · subst a; exact sub_eq_zero.mp h0
    exact sub_eq_zero.mp (hz a h)
  have hj : y j ^ 2 = 1 := by
    have d := hy j
    rw [if_pos rfl] at d
    have e : y j ^ 2 = (t j * y (c.s j)) ^ 2 := by rw [mul_pow, ht, one_mul, hs j]
    have e' := (sq_eq_sq_iff_eq_or_eq_neg.mp e).resolve_left (by intro h; linarith)
    rw [show y j = 1 by linarith]
    norm_num
  obtain ⟨k,hk⟩ := c.reaches j i
  change y i ^ 2 = 1
  rw [← hk]
  clear hk
  induction k with
  | zero => exact hj
  | succ k ih => rw [Function.iterate_succ_apply', ← hs, ih]

omit [Fintype Q] [DecidableEq Q] in
/-- Nonsingular incidence excludes a word on which all answers agree with
their targets. -/
theorem some_failure [Nonempty I] (X : Matrix I Q ℚ) (hx : ∀ i q, X i q ^ 2 = 1)
    (hb : IsUnit (incidence c t).det) (q : Q) :
    ∃ i, fails c t X q i := by
  by_contra! h
  have h0 (i : I) : (incidence c t * X) i q = 0 := by
    rw [incidence_mul, not_ne_iff.mp (h i)]
    ring
  let i := Classical.arbitrary I
  have he : X i q = 0 := by
    have m : (incidence c t)⁻¹ * (incidence c t * X) = X := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hb, Matrix.one_mul]
    calc
      X i q = ((incidence c t)⁻¹ * (incidence c t * X)) i q :=
        congrArg (fun A => A i q) m.symm
      _ = 0 := by rw [Matrix.mul_apply]; simp [h0]
  have hh := hx i q
  norm_num [he] at hh

/-- The inverse representation implies the diagonal relation for the original
pair counts and the sum-of-weights identity. -/
theorem inverse_diagonal [Nonempty I] (X : Matrix I Q ℚ) (w : Q → ℚ)
    (hx : ∀ i q, X i q ^ 2 = 1) (ht : ∀ i, t i ^ 2 = 1)
    (v : I → ℚ) (hv : ∀ i, 0 < v i) (hh : IsUnit (table X w).det)
    (hp : (table X w)⁻¹ = response c t (fun i => (v i)⁻¹)) :
    IsUnit (incidence c t).det ∧
    incidence c t * table X w * (incidence c t)ᵀ = diagonal v ∧
    (∑ i, v i) = ∑ q, w q := by
  let B := incidence c t
  have hu : IsUnit ((table X w)⁻¹).det := Matrix.isUnit_nonsing_inv_det _ hh
  rw [hp, response, Matrix.det_mul] at hu
  have hb : IsUnit B.det := isUnit_of_mul_isUnit_right hu
  have hi : (diagonal (fun i => (v i)⁻¹))⁻¹ = diagonal v := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp [Matrix.diagonal_apply,Matrix.one_apply,(hv i).ne']
  have he : table X w = table B⁻¹ v := by
    have he' := congrArg Inv.inv hp
    rw [Matrix.nonsing_inv_nonsing_inv _ hh, response, Matrix.mul_inv_rev,
      Matrix.mul_inv_rev, hi, ← Matrix.transpose_nonsing_inv] at he'
    simpa [table, B, Matrix.mul_assoc] using he'
  refine ⟨hb, ?_, ?_⟩
  · rw [he, ← table_transform, show incidence c t * B⁻¹ = 1 from Matrix.mul_nonsing_inv _ hb]
    simp [table]
  · let i := Classical.arbitrary I
    rw [← table_diag B⁻¹ v (inverse_sign c t ht hb) i, ← he, table_diag X w hx]

omit [DecidableEq I] [DecidableEq Q] in
/-- Positive weights make exact total saturation force one failed target
for every permitted reading. -/
theorem saturated_unique (X : Matrix I Q ℚ) (w : Q → ℚ) (hw : ∀ q, 0 < w q)
    (hne : ∀ q, ∃ i, fails c t X q i)
    (h : (∑ i, mass c t X w i) = ∑ q, w q) :
    ∀ q, ∃! i, fails c t X q i := by
  let S (q : Q) := Finset.univ.filter (fails c t X q)
  have hS (q : Q) : 1 ≤ (S q).card := by
    obtain ⟨i, hi⟩ := hne q
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have hsum : (∑ q, w q) = ∑ q, (S q).card * w q := by
    rw [← h]
    unfold mass
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    simp [S, ← Finset.sum_filter]
  have hle (q : Q) (_ : q ∈ Finset.univ) : w q ≤ (S q).card * w q :=
    le_mul_of_one_le_left (hw q).le (by exact_mod_cast hS q)
  intro q
  have he := (Finset.sum_eq_sum_iff_of_le hle).mp hsum q (Finset.mem_univ _)
  have hcard : (S q).card = 1 := by
    have he' : ((S q).card : ℚ) = 1 := by
      apply mul_right_cancel₀ (hw q).ne'
      simpa using he.symm
    exact_mod_cast he'
  exact Finset.card_eq_one.mp hcard |>.elim fun i hi => by
    refine ⟨i, ?_, ?_⟩
    · have hmem : i ∈ S q := by rw [hi]; simp
      exact (Finset.mem_filter.mp hmem).2
    · intro j hj
      have hmem : j ∈ S q := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
      simpa [hi] using hmem

omit [DecidableEq I] [Fintype Q] [DecidableEq Q] in
/-- One exceptional edge in a column forces a negative product of targets. -/
theorem negative_product (X : Matrix I Q ℚ) (ht : ∀ i, t i ^ 2 = 1)
    (hx : ∀ i q, X i q ^ 2 = 1) (q : Q) (hu : ∃! i, fails c t X q i) :
    (∏ i, t i) = -1 := by
  obtain ⟨e, he, hy⟩ := hu
  have hsq : (∏ i, X i q) ^ 2 = 1 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one (fun i _ => hx i q)
  have hprod : (∏ i, t i) = ∏ i, X i q * (t i * X (c.s i) q) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Equiv.prod_comp c.s (fun i => X i q)]
    linear_combination -(∏ i, t i) * hsq
  rw [hprod, Finset.prod_eq_single_of_mem e (Finset.mem_univ _)]
  · have h : X e q ^ 2 = (t e * X (c.s e) q)^2 := by rw [mul_pow, ht, hx, hx, one_mul]
    have he' := (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left he
    rw [show t e * X (c.s e) q = -X e q by linarith]
    linear_combination -hx e q
  · intro i _ hi
    have he' : X i q = t i * X (c.s i) q :=
      not_ne_iff.mp fun h => hi (hy i h)
    rw [← he', ← sq, hx]

/-- Direction (1) to (3), with exact reconstruction of both sets of parameters. -/
theorem inverse_recovery (X : Matrix I Q ℚ) (w : Q → ℚ) (ht : ∀ i, t i ^ 2 = 1)
    (hx : ∀ i q, X i q ^ 2 = 1) (hu : ∀ q, ∃! i, fails c t X q i)
    (hv : ∀ i, 0 < mass c t X w i) :
    IsUnit (table X w).det ∧ Balanced c (table X w)⁻¹ ∧
    target c (table X w)⁻¹ = t ∧ weight c (table X w)⁻¹ = mass c t X w := by
  obtain ⟨_, hh, he⟩ := sandwich _ _ _ hv (table_diagonal_of_unique c t X w ht hx hu)
  rw [he]
  exact ⟨hh, response_balanced c t _ ht (fun i => inv_pos.mpr (hv i)),
    read_response c t _ ht hv⟩

/-- Direction (3) to (1). Both the one-failure constraint and the existence
of a positive-weight realization at every position follow from the table. -/
theorem inverse_converse [Nonempty I] (X : Matrix I Q ℚ) (w : Q → ℚ)
    (hx : ∀ i q, X i q ^ 2 = 1) (hw : ∀ q, 0 < w q)
    (hh : IsUnit (table X w).det) (hp : Balanced c (table X w)⁻¹) :
    (∀ q, ∃! i, fails c (target c (table X w)⁻¹) X q i) ∧
    mass c (target c (table X w)⁻¹) X w = weight c (table X w)⁻¹ := by
  let P := (table X w)⁻¹
  have hs : Pᵀ = P := by unfold P; rw [Matrix.transpose_nonsing_inv, table_symm]
  have ht := target_sq c P hp
  have he := response_of_balanced c P hp hs
  obtain ⟨hb,hd,hm⟩ := inverse_diagonal c _ X w hx ht _ (weight_pos c P hp) hh he.symm
  have hm' : mass c (target c P) X w = weight c P := by
    rw [← table_transform] at hd
    funext i
    rw [← table_mass c _ X w ht hx i, hd, Matrix.diagonal_apply_eq]
  rw [← hm'] at hm
  exact ⟨saturated_unique c _ X w hw (some_failure c _ X hx hb) hm,hm'⟩

/-- The signed-cycle and inverse-table tests in Theorem 201.5 are equivalent. -/
theorem signed_cycle_iff [Nonempty I] [Nonempty Q]
    (X : Matrix I Q ℚ) (w : Q → ℚ)
    (hx : ∀ i q, X i q ^ 2 = 1) (hw : ∀ q, 0 < w q) :
    (∃ t : I → ℚ, (∀ i, t i ^ 2 = 1) ∧ (∏ i, t i) = -1 ∧
      (∀ q, ∃! i, fails c t X q i) ∧ ∀ i, 0 < mass c t X w i) ↔
    IsUnit (table X w).det ∧ Balanced c (table X w)⁻¹ := by
  constructor
  · rintro ⟨t,ht,_,hu,hv⟩
    obtain ⟨hh,hp,_⟩ := inverse_recovery c t X w ht hx hu hv
    exact ⟨hh,hp⟩
  · rintro ⟨hh,hp⟩
    obtain ⟨hu,hm⟩ := inverse_converse c X w hx hw hh hp
    have ht := target_sq c _ hp
    let q := Classical.arbitrary Q
    exact ⟨_,ht,negative_product c _ X ht hx q (hu q),hu,
      fun i => by rw [hm]; exact weight_pos c _ hp i⟩

/-- Prescribed relative sign between the starting mark a and its k-th successor. -/
def prefixSign (a : I) : ℕ → ℚ
  | 0 => 1
  | k + 1 => prefixSign a k * t (c.s^[k] a)

omit [Fintype I] [DecidableEq I] in
theorem prefixSign_square (ht : ∀ i, t i ^ 2 = 1) (a : I) (k : ℕ) :
    prefixSign c t a k ^ 2 = 1 := by
  induction k with
  | zero => simp [prefixSign]
  | succ k ih => rw [prefixSign, mul_pow, ht, ih, one_mul]

omit [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q] in
/-- On an arc without an exception the ratio of the actual sign to the
prescribed sign is constant. -/
theorem propagate (X : Matrix I Q ℚ) (ht : ∀ i, t i ^ 2 = 1)
    (a : I) (q : Q) (r : ℚ) {m n : ℕ} (hmn : m ≤ n)
    (hm : X a q * X (c.s^[m] a) q = r * prefixSign c t a m)
    (hok : ∀ k, m ≤ k → k < n → ¬ fails c t X q (c.s^[k] a)) :
    X a q * X (c.s^[n] a) q = r * prefixSign c t a n := by
  induction n, hmn using Nat.le_induction with
  | base => exact hm
  | succ n hn ih =>
    have h := ih (fun k hk he => hok k hk (by omega))
    have he : X (c.s^[n] a) q = t (c.s^[n] a) * X (c.s (c.s^[n] a)) q :=
      not_ne_iff.mp (hok n hn (by omega))
    rw [prefixSign, Function.iterate_succ_apply', ← mul_assoc r, ← h, he]
    linear_combination -X a q * X (c.s (c.s^[n] a)) q * ht (c.s^[n] a)

omit [Fintype I] in
theorem before_first (a j : I) {m k : ℕ} (hm : m < k)
    (hk : k < Nat.find (c.reaches a j)) : c.s^[m] a ≠ c.s^[k] a := by
  intro h
  let n := Nat.find (c.reaches a j)
  have hkn : k < n := hk
  have he : c.s^[n - k + m] a = j := by
    rw [Function.iterate_add_apply, h, ← Function.iterate_add_apply, Nat.sub_add_cancel hkn.le]
    exact Nat.find_spec (c.reaches a j)
  have hbad : n ≤ n - k + m := Nat.find_min' (c.reaches a j) he
  omega

omit [Fintype I] [Fintype Q] [DecidableEq Q] in
/-- If i is reached before j, then an exceptional a-to-i answer entails an
exceptional a-to-j answer. The two disjoint arcs cannot both contain the
unique failed target. -/
theorem arc_exclusion (X : Matrix I Q ℚ) (ht : ∀ i, t i ^ 2 = 1)
    (hx : ∀ i q, X i q ^ 2 = 1) (hu : ∀ q, ∃! i, fails c t X q i)
    (a i j : I) (hmn : Nat.find (c.reaches a i) ≤ Nat.find (c.reaches a j)) :
    ∃ u v : ℚ, u^2 = 1 ∧ v^2 = 1 ∧
      ∀ q, X a q * X i q ≠ u ∨ X a q * X j q ≠ v := by
  let m := Nat.find (c.reaches a i)
  let n := Nat.find (c.reaches a j)
  have hi : c.s^[m] a = i := Nat.find_spec (c.reaches a i)
  have hj : c.s^[n] a = j := Nat.find_spec (c.reaches a j)
  refine ⟨-prefixSign c t a m,prefixSign c t a n,?_,prefixSign_square c t ht a n,?_⟩
  · rw [neg_sq, prefixSign_square c t ht]
  intro q
  by_cases hiq : X a q * X i q = -prefixSign c t a m
  · right
    have hbad : ∃ k, k < m ∧ fails c t X q (c.s^[k] a) := by
      by_contra! ho
      have h := propagate c t X ht a q 1 (Nat.zero_le m)
        (by simpa [prefixSign,sq] using hx a q) (fun k _ hk => ho k hk)
      rw [hi, hiq, one_mul] at h
      have h0 : prefixSign c t a m = 0 := by linarith
      have hh := prefixSign_square c t ht a m
      norm_num [h0] at hh
    obtain ⟨k,hk,hkf⟩ := hbad
    have h0 : X a q * X (c.s^[m] a) q = -1 * prefixSign c t a m := by
      rw [hi,hiq,neg_one_mul]
    have hok : ∀ l, m ≤ l → l < n → ¬ fails c t X q (c.s^[l] a) := by
      intro l hl hln hf
      exact before_first c a j (lt_of_lt_of_le hk hl) hln ((hu q).unique hkf hf)
    have h := propagate c t X ht a q (-1) (show m ≤ n from hmn) h0 hok
    rw [hj,neg_one_mul] at h
    intro hq
    have hz : prefixSign c t a n = 0 := by linarith
    have hh := prefixSign_square c t ht a n
    norm_num [hz] at hh
  · exact Or.inl hiq

omit [Fintype I] [Fintype Q] [DecidableEq Q] in
/-- Every triple omits a relative reading. Direction (1) to the support
condition of (2) in Theorem 201.5. -/
theorem triple_missing (X : Matrix I Q ℚ) (ht : ∀ i, t i ^ 2 = 1)
    (hx : ∀ i q, X i q ^ 2 = 1) (hu : ∀ q, ∃! i, fails c t X q i) (a i j : I) :
    ∃ u v : ℚ, u^2 = 1 ∧ v^2 = 1 ∧
      ∀ q, X a q * X i q ≠ u ∨ X a q * X j q ≠ v := by
  rcases le_total (Nat.find (c.reaches a i)) (Nat.find (c.reaches a j)) with h | h
  · exact arc_exclusion c t X ht hx hu a i j h
  obtain ⟨v,u,hv,hu',hm⟩ := arc_exclusion c t X ht hx hu a j i h
  exact ⟨u,v,hu',hv, fun q => (hm q).symm⟩


/-- The off-diagonal support plus the absolute row-sum test can be used in
place of the two-neighbor formulation. -/
theorem balanced_iff (P : Matrix I I ℚ) (hs : Pᵀ = P) :
    Balanced c P ↔
    (∀ i j, i ≠ j → (P i j ≠ 0 ↔ c.s i = j ∨ c.s.symm i = j)) ∧
    ∀ i, P i i = ∑ j ∈ Finset.univ.erase i, |P i j| := by
  have hprev (i : I) : i ≠ c.s.symm i := by
    intro e
    exact c.moves i (by simpa using congrArg c.s e)
  have hdiff (i : I) : c.s i ≠ c.s.symm i := by
    intro e
    exact c.long i (by simpa using congrArg c.s e)
  have hsum (hz : ∀ i j, i ≠ j → c.s i ≠ j → c.s.symm i ≠ j → P i j = 0)
      (i : I) : ∑ j ∈ Finset.univ.erase i, |P i j| = |P i (c.s i)| + |P i (c.s.symm i)| := by
    have hsub : ({c.s i, c.s.symm i} : Finset I) ⊆ Finset.univ.erase i := by
      intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact Finset.mem_erase.mpr ⟨c.moves _, Finset.mem_univ _⟩
      exact Finset.mem_erase.mpr ⟨(hprev _).symm, Finset.mem_univ _⟩
    rw [← Finset.sum_subset hsub]
    · simp [hdiff]
    intro a ha hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [hz i a (Finset.mem_erase.mp ha).1.symm (Ne.symm hn.1) (Ne.symm hn.2), abs_zero]
  constructor
  · rintro ⟨hf,hz,hd⟩
    refine ⟨?_,fun i => (hd i).trans (hsum hz i).symm⟩
    intro i j hij
    constructor
    · intro hp
      by_cases h : c.s i = j
      · exact Or.inl h
      exact Or.inr (Classical.byContradiction fun h' => hp (hz i j hij h h'))
    · rintro (rfl|rfl)
      · exact hf _
      have he : P i (c.s.symm i) = P (c.s.symm i) i :=
        congrArg (fun M => M (c.s.symm i) i) hs
      rw [he]
      simpa using hf (c.s.symm i)
  · rintro ⟨he,hd⟩
    have hz (i j : I) (hij : i ≠ j) (hf : c.s i ≠ j) (hb : c.s.symm i ≠ j) : P i j = 0 :=
      not_ne_iff.mp fun h => ((he i j hij).mp h).elim hf hb
    exact ⟨fun i => (he i (c.s i) (c.moves i).symm).mpr (Or.inl rfl),hz,
      fun i => (hd i).trans (hsum hz i)⟩

omit [Fintype I] [DecidableEq I] in
/-- Every binary triple count is determined by the three pair counts. -/
theorem triple_weight (X : Matrix I Q ℚ) (w : Q → ℚ)
    (hx : ∀ i q, X i q ^ 2 = 1) (a i j : I) (u v : ℚ) (hu : u^2 = 1) (hv : v^2 = 1) :
    (∑ q, if X a q * X i q = u ∧ X a q * X j q = v then w q else 0) =
      ((∑ q, w q) + u * table X w a i + v * table X w a j + u * v * table X w i j)/4 := by
  rw [eq_div_iff (by norm_num : (4 : ℚ) ≠ 0)]
  simp only [table_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  have aux (b : I) (z : ℚ) (hz : z^2=1) :
      1 + z * (X a q * X b q) = if X a q * X b q = z then 2 else 0 := by
    split_ifs with h
    · rw [h]; linear_combination hz
    · have he : (X a q * X b q)^2 = z^2 := by rw [mul_pow,hx,hx,hz,one_mul]
      rw [(sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left h]
      linear_combination -hz
  calc
    _ = w q * (1 + u * (X a q * X i q)) * (1 + v * (X a q * X j q)) := by
      rw [aux i u hu,aux j v hv]
      by_cases h : X a q * X i q = u <;> by_cases k : X a q * X j q = v <;>
        simp [h,k]
      ring
    _ = _ := by linear_combination (w q * u * v * X i q * X j q) * hx a q

end R2D201.Inverse
