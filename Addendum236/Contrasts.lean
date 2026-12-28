/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
Finite normalization of the signed angular contrasts.
The arguments of a test are the two output counts.  A row adds one
mark in every available way, multiplying by the prescribed entry.
Everything is over the integers, before division by a common denominator.
-/
namespace R2D.Addendum236.Contrasts

abbrev Test := Nat → Nat → Int

structure Table where
  a : Int
  b : Int
  c : Int
  d : Int

def front (f : Test) : Test := fun i j => f (i+1) j
def back (f : Test) : Test := fun i j => f i (j+1)

def row (M : Table) : Nat → Nat → Test → Int
  | 0, 0, f => f 0 0
  | 0, s+1, f => M.c * row M 0 s (front f) + M.d * row M 0 s (back f)
  | r+1, s, f => M.a * row M r s (front f) + M.b * row M r s (back f)

/-- The two inputs may be processed in either order. -/
theorem back_step (M : Table) (r s : Nat) (f : Test) :
    row M r (s+1) f = M.c * row M r s (front f) + M.d * row M r s (back f) := by
  induction r generalizing f with
  | zero => simp only [row]
  | succ r ih =>
    rw [row, ih, ih, row, row]
    simp only [Int.mul_add, front, back]
    ac_rfl

theorem linear (M : Table) (r s : Nat) (u v : Int) (f g : Test) :
    row M r s (fun i j => u * f i j + v * g i j) =
    u * row M r s f + v * row M r s g := by
  induction r generalizing f g with
  | zero =>
    induction s generalizing f g with
    | zero => simp only [row]
    | succ s ih =>
      rw [row, row, row]
      rw [show front (fun i j => u * f i j + v * g i j) =
        (fun i j => u * front f i j + v * front g i j) from rfl,
          show back (fun i j => u * f i j + v * g i j) =
        (fun i j => u * back f i j + v * back g i j) from rfl, ih, ih]
      simp only [Int.mul_add]
      ac_rfl
  | succ r ih =>
    rw [row, row, row]
    rw [show front (fun i j => u * f i j + v * g i j) =
      (fun i j => u * front f i j + v * front g i j) from rfl,
        show back (fun i j => u * f i j + v * g i j) =
      (fun i j => u * back f i j + v * back g i j) from rfl, ih, ih]
    simp only [Int.mul_add]
    ac_rfl

theorem scale (M : Table) (r s : Nat) (u : Int) (f : Test) :
    row M r s (fun i j => u * f i j) = u * row M r s f := by
  simpa only [Int.zero_mul, Int.add_zero] using linear M r s u 0 f f

theorem row_congr (M : Table) (r s : Nat) (f g : Test)
    (h : ∀ i j, i+j=r+s → f i j = g i j) : row M r s f = row M r s g := by
  induction r generalizing f g with
  | zero =>
    induction s generalizing f g with
    | zero => rw [row, row, h 0 0 rfl]
    | succ s ih =>
      rw [row, row, ih (front f) (front g) (by
        intro i j e; exact h _ _ (by omega)), ih (back f) (back g) (by
        intro i j e; exact h _ _ (by omega))]
  | succ r ih =>
    rw [row, row, ih (front f) (front g) (by
      intro i j e; exact h _ _ (by omega)), ih (back f) (back g) (by
      intro i j e; exact h _ _ (by omega))]

/-- Homogeneous forward and conjugate comparisons. -/
def direct (A B : Int) : Table := ⟨B,-A,1,1⟩
def reverse (A B : Int) : Table := ⟨1,A,-1,B⟩
def through (M : Table) (f : Test) : Test := fun r s => row M r s f

theorem compose (A B : Int) (r s : Nat) (f : Test) :
    row (direct A B) r s (through (reverse A B) f) = (A+B)^(r+s) * f r s := by
  have p : ∀ f, front (through (reverse A B) f) = (fun i j =>
      1 * through (reverse A B) (front f) i j +
      A * through (reverse A B) (back f) i j) := by
    intro f; funext i j; exact row.eq_3 _ _ _ _
  have q : ∀ f, back (through (reverse A B) f) = (fun i j =>
      (-1) * through (reverse A B) (front f) i j +
      B * through (reverse A B) (back f) i j) := by
    intro f; funext i j; exact back_step _ _ _ _
  induction r generalizing f with
  | zero =>
    induction s generalizing f with
    | zero => simp [row, through]
    | succ s ih =>
      rw [row, p, q, linear, linear, ih, ih]
      simp only [direct, Int.one_mul, Int.neg_mul, Nat.zero_add, Int.pow_succ, back]
      simp only [Int.mul_assoc, Int.mul_add, Int.add_mul, Int.mul_left_comm, Int.mul_comm]
      omega
  | succ r ih =>
    rw [row, p, q, linear, linear, ih, ih]
    simp only [direct, Int.one_mul, Int.neg_mul, Nat.succ_add, Int.pow_succ, front,
        Int.mul_add, Int.mul_neg]
    simp only [Int.add_mul, Int.mul_add]
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega

/-- Sum over the n+1 oriented labels. -/
def sweep : Nat → (Nat → Int) → Int
  | 0, f => f 0
  | n+1, f => sweep n f + f (n+1)

def probe (t : Nat) : Test := fun _ j => if j = t then 1 else 0

theorem sweep_probe (n k : Nat) (c : Nat → Int) :
    sweep n (fun j => c j * probe j 0 k) = if k ≤ n then c k else 0 := by
  induction n with
  | zero => by_cases h : k = 0 <;> simp [sweep, probe, h]
  | succ n ih =>
    rw [sweep, ih]
    simp only [probe]
    by_cases e : k = n+1
    · simp [e, Nat.not_succ_le_self]
    · have g : k ≤ n+1 ↔ k ≤ n := by omega
      simp [g,e]

theorem row_sweep (M : Table) (r s n : Nat) (c : Nat → Int) :
    row M r s (fun i k => sweep n (fun j => c j * probe j i k)) =
      sweep n (fun j => c j * row M r s (probe j)) := by
  induction n with
  | zero => exact scale _ _ _ _ _
  | succ n ih =>
    have h := linear M r s 1 (c (n+1))
      (fun i k => sweep n (fun j => c j * probe j i k)) (probe (n+1))
    rw [ih] at h
    simpa only [Int.one_mul,sweep] using h

/-- The forward signed count and the returning signed count. -/
def F (A B : Int) (l j : Nat) : Int :=
  row (direct A B) l l (probe j)

def G (A B : Int) (l j : Nat) : Int :=
  row (reverse A B) (l+l-j) j (probe l)

def mass (A B : Int) (l j : Nat) := F A B l j * G A B l j

/-- All orders, including both poles. The denominator is the full
supply of ordered pairs from the two lists of l choices. -/
theorem normalize (A B : Int) (l : Nat) :
    sweep (l+l) (mass A B l) = (A+B)^(l+l) := by
  have h : sweep (l+l) (mass A B l) =
      sweep (l+l) (fun j => G A B l j * row (direct A B) l l (probe j)) := by
    apply congrArg (sweep (l+l))
    funext j
    exact Int.mul_comm _ _
  rw [h, ←row_sweep]
  have k := row_congr (direct A B) l l
      (fun i k => sweep (l+l) (fun j => G A B l j * probe j i k))
      (through (reverse A B) (probe l)) (by
    intro i j e
    change sweep (l+l) (fun t => G A B l t * probe t 0 j) = _
    rw [sweep_probe, if_pos (by omega)]
    unfold G through
    rw [show l+l-j=i from by omega])
  rw [k,compose]
  simp [probe]

/-- Sum over all binary words of length n grouped by their two counts. -/
def words : Nat → Test → Int
  | 0, f => f 0 0
  | n+1, f => words n (front f) + words n (back f)

theorem words_linear (n : Nat) (u v : Int) (f g : Test) :
    words n (fun i j => u * f i j + v * g i j) = u * words n f + v * words n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [words, words, words, show front (fun i j => u*f i j + v*g i j) =
       (fun i j => u*front f i j + v*front g i j) from rfl,
       show back (fun i j => u*f i j + v*g i j) =
       (fun i j => u*back f i j + v*back g i j) from rfl, ih, ih]
    simp only [Int.mul_add]
    omega

def transpose (M : Table) : Table := ⟨M.a,M.c,M.b,M.d⟩
def joined (M : Table) (n : Nat) (f g : Test) :=
  words n (fun i j => f i j * row M i j g)

theorem joined_step (M : Table) (n : Nat) (f g : Test) :
    joined M (n+1) f g =
      (M.a * joined M n (front f) (front g) + M.b * joined M n (front f) (back g)) +
      (M.c * joined M n (back f) (front g) + M.d * joined M n (back f) (back g)) := by
  unfold joined
  rw [words, ←words_linear, ←words_linear]
  congr 1
  · apply congrArg (words n)
    funext i j
    simp only [front, row, Int.mul_add, Int.mul_left_comm, Int.mul_assoc, Int.mul_comm]
  · apply congrArg (words n)
    funext i j
    simp only [back, back_step, Int.mul_add, Int.mul_left_comm, Int.mul_assoc, Int.mul_comm]

theorem transpose_words (M : Table) (n : Nat) (f g : Test) :
    joined M n f g = joined (transpose M) n g f := by
  induction n generalizing f g with
  | zero => simp [joined, words, row, Int.mul_comm]
  | succ n ih =>
    rw [joined_step, joined_step, ih, ih, ih, ih]
    simp only [transpose]
    omega

theorem words_congr (n : Nat) (f g : Test)
    (h : ∀ i j, i + j = n → f i j = g i j) : words n f = words n g := by
  induction n generalizing f g with
  | zero => exact h 0 0 rfl
  | succ n ih =>
    rw [words, words, ih (front f) (front g) (by
       intro i j e; exact h _ _ (by omega)), ih (back f) (back g) (by
       intro i j e; exact h _ _ (by omega))]

/-- Binomial coefficient, defined by counting binary words. -/
def count (n j : Nat) := words n (probe j)

theorem select (n k : Nat) (g : Test) :
    words n (fun i j => probe k i j * g i j) = count n k * g (n-k) k := by
  have h := words_linear n (g (n-k) k) 0 (probe k) (probe k)
  simp only [Int.zero_mul, Int.add_zero] at h
  rw [count, Int.mul_comm, ←h]
  apply words_congr
  intro i j e
  by_cases b : j=k
  · subst j
    rw [show n-k=i from by omega]
    exact Int.mul_comm _ _
  · simp [probe,b]

theorem reciprocity (A B : Int) (l j : Nat) :
    count (l+l) j * G A B l j =
    count (l+l) l * row (transpose (reverse A B)) l l (probe j) := by
  have t := transpose_words (reverse A B) (l+l) (probe j) (probe l)
  unfold joined at t
  rw [select (l+l) j (fun i k => row (reverse A B) i k (probe l)),
    select (l+l) l (fun i k => row (transpose (reverse A B)) i k (probe j))] at t
  simpa only [G, Nat.add_sub_cancel] using t

theorem front_scale (a : Int) (f : Test) :
    front (fun i j => a^j * f i j) = (fun i j => a^j * front f i j) := rfl

theorem back_scale (a : Int) (f : Test) :
    back (fun i j => a^j * f i j) = (fun i j => a * (a^j * back f i j)) := by
  funext i j
  simp only [back, Int.pow_succ]
  ac_rfl

theorem square_ratio (A B : Int) (r s : Nat) (f : Test) :
    B^r * row (transpose (reverse A B)) r s (fun i j => A^j * f i j) =
    A^s * row (direct A B) r s (fun i j => B^j * f i j) := by
  induction r generalizing f with
  | zero =>
    induction s generalizing f with
    | zero => simp [row]
    | succ s ih =>
      rw [row, row, front_scale, front_scale, back_scale, back_scale]
      rw [scale (transpose (reverse A B)) 0 s A,
        scale (direct A B) 0 s B]
      have h := ih (front f)
      have k := ih (back f)
      simp only [transpose, reverse, direct, Int.pow_zero, Int.one_mul] at h k
      simp only [transpose, reverse, direct, Int.pow_succ, Int.pow_zero,
        Int.one_mul, Int.mul_add]
      rw [h,k]

      ac_rfl
  | succ r ih =>
    rw [row, row, front_scale, front_scale, back_scale, back_scale]
    rw [scale (transpose (reverse A B)) r s A, scale (direct A B) r s B]
    simp only [transpose, reverse, direct, Int.pow_succ, Int.one_mul, Int.mul_add,
      Int.neg_mul, Int.mul_neg]
    have h := ih (front f)
    have k := ih (back f)
    simp only [transpose, reverse, direct] at h k
    rw [Int.mul_right_comm, h, Int.mul_right_comm (B^r) B, Int.mul_left_comm (B^r) A, k]
    congr 1
    · ac_rfl
    · congr 1; ac_rfl

def flipped (f : Test) : Test := fun i j => (-1)^i * f j i

theorem front_flip (f : Test) :
    front (flipped f) = (fun i j => (-1) * flipped (back f) i j) := by
  funext i j
  simp only [front, flipped, back, Int.pow_succ]
  ac_rfl

theorem flip_row (A B : Int) (r s : Nat) (f : Test) :
    row (transpose (reverse A B)) r s f =
    (-1)^s * row (direct A B) s r (flipped f) := by
  have right : ∀ f, back (flipped f) = flipped (front f) := fun _ => rfl
  induction r generalizing f with
  | zero =>
    induction s generalizing f with
    | zero => simp [row, flipped]
    | succ s ih =>
      rw [row, row, ih, ih, right, front_flip, scale]
      simp only [transpose, reverse, direct, Int.pow_succ, Int.neg_mul, Int.mul_neg,
        Int.mul_add, Int.neg_neg, Int.one_mul, Int.mul_one, Int.mul_comm, Int.mul_left_comm,
        Int.mul_assoc]
      omega
  | succ r ih =>
    rw [row, back_step, ih, ih, right, front_flip, scale]
    simp only [transpose, reverse, direct, Int.neg_mul, Int.mul_neg,
      Int.mul_add, Int.neg_neg, Int.one_mul, Int.mul_one]
    omega

theorem opposite_order (A B : Int) (l j : Nat) (hj : j ≤ l+l) :
    count (l+l) j * G A B l j =
    count (l+l) l * ((-1)^l * ((-1)^j * F A B l (l+l-j))) := by
  rw [reciprocity, flip_row]
  have p := row_congr (direct A B) l l (flipped (probe j))
        (fun i k => (-1)^j * probe (l+l-j) i k) (by
      intro i k e
      by_cases hi : i = j
      · simp [flipped,probe,hi,show k=l+l-j from by omega]
      · simp [flipped,probe,hi,show k≠l+l-j from by omega])
  rw [p, scale]
  rfl

/-- The Pascal rule for the input multiplicities. -/
theorem count_pascal (n j : Nat) :
    count (n+1) (j+1) = count n (j+1) + count n j := by
  unfold count
  rw [words]
  congr 1
  · apply congrArg (words n); funext i k; simp [back, probe]

theorem count_left (n : Nat) : count n 0 = 1 := by
  have z : ∀ t, words t (fun _ _ => 0) = 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      change words t (fun _ _ => 0) + words t (fun _ _ => 0) = 0
      rw [ih]; decide
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold count at *
    rw [words]
    have m : back (probe 0) = (fun _ _ => 0) := by
      funext i j
      simp [back,probe]
    rw [m,z,Int.add_zero]
    exact ih

theorem count_nonneg (n j : Nat) : 0 ≤ count n j := by
  induction n generalizing j with
  | zero => simp [count,words,probe]; split <;> omega
  | succ n ih =>
    cases j with
    | zero => rw [count_left]; decide
    | succ j => rw [count_pascal]; exact Int.add_nonneg (ih _) (ih _)

theorem count_pos (n j : Nat) (h : j ≤ n) : 0 < count n j := by
  induction n generalizing j with
  | zero => rw [show j=0 from by omega, count_left]; decide
  | succ n ih =>
    cases j with
    | zero => rw [count_left]; decide
    | succ j =>
      rw [count_pascal]
      have a := count_nonneg n (j+1)
      have b := ih j (by omega)
      omega

theorem probe_scale (a : Int) (k : Nat) :
    (fun i j => a^j * probe k i j) = (fun i j => a^k * probe k i j) := by
  funext i j
  by_cases h : j=k <;> simp [h,probe]

theorem square_mass (A B : Int) (l j : Nat) :
    count (l+l) j * B^l * A^j * mass A B l j =
    count (l+l) l * A^l * B^j * (F A B l j * F A B l j) := by
  have k := square_ratio A B l l (probe j)
  rw [probe_scale A, probe_scale B, scale, scale] at k
  unfold mass F
  calc
    _ = (count (l+l) j * G A B l j) *
          (B^l * (A^j * row (direct A B) l l (probe j))) := by ac_rfl
    _ = count (l+l) l * (B^l *
          (A^j * row (transpose (reverse A B)) l l (probe j))) *
          row (direct A B) l l (probe j) := by rw [reciprocity]; ac_rfl
    _ = _ := by rw [k]; ac_rfl

theorem interior_nonneg (A B : Int) (l j : Nat) (ha : 0 < A) (hb : 0 < B)
    (hj : j ≤ l+l) : 0 ≤ mass A B l j := by
  have h : 0 < count (l+l) j * B^l * A^j :=
    Int.mul_pos (Int.mul_pos (count_pos _ _ hj) (Int.pow_pos hb)) (Int.pow_pos ha)
  apply Int.le_of_mul_le_mul_left _ h
  rw [Int.mul_zero, square_mass]
  apply Int.mul_nonneg
  · exact Int.le_of_lt (Int.mul_pos (Int.mul_pos (count_pos _ _ (by omega))
      (Int.pow_pos ha)) (Int.pow_pos hb))
  · cases Int.le_total 0 (F A B l j) with
    | inl w => exact Int.mul_nonneg w w
    | inr w => exact Int.mul_nonneg_of_nonpos_of_nonpos w w



/-- At the first pole the first l slots can only take the front mark.
At the other pole those slots can only take the back mark. -/
theorem first_support (B : Int) (r s : Nat) (f : Test)
    (h : ∀ i j, j ≤ s → f i j = 0) :
    row (direct 0 B) r s f = 0 := by
  induction r generalizing f with
  | zero =>
    induction s generalizing f with
    | zero => rw [row, h 0 0 (by omega)]
    | succ s ih =>
      rw [row, ih (front f) (by intro i j e; exact h _ _ (by omega)),
        ih (back f) (by intro i j e; exact h _ _ (by omega))]
      simp
  | succ r ih =>
    rw [row, ih (front f) (by intro i j e; exact h _ _ e)]
    simp [direct]

theorem second_support (A : Int) (r s : Nat) (f : Test)
    (h : ∀ i j, r ≤ j → f i j = 0) :
    row (direct A 0) r s f = 0 := by
  induction r generalizing f with
  | zero =>
    induction s generalizing f with
    | zero => rw [row, h 0 0 (by omega)]
    | succ s ih =>
      rw [row, ih (front f) (by intro i j e; exact h _ _ e),
        ih (back f) (by intro i j e; exact h _ _ (by omega))]
      simp
  | succ r ih =>
    rw [row, ih (back f) (by intro i j e; exact h _ _ (by omega))]
    simp [direct]

theorem sign_pair (l : Nat) (x : Int) : (-1)^l * ((-1)^l * x) = x := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Int.pow_succ]
    simp only [Int.mul_neg, Int.mul_one, Int.neg_mul, Int.neg_neg, ih]

theorem center_square (A B : Int) (l : Nat) :
    mass A B l l = F A B l l * F A B l l := by
  have h := opposite_order A B l l (by omega)
  rw [sign_pair, Nat.add_sub_cancel] at h
  have p := count_pos (l+l) l (by omega)
  rw [mass, Int.eq_of_mul_eq_mul_left (by omega) h]

theorem missing_order (A B : Int) (l j : Nat) (hj : j ≤ l+l)
    (h : F A B l (l+l-j) = 0) : mass A B l j = 0 := by
  have g := opposite_order A B l j hj
  rw [h, Int.mul_zero, Int.mul_zero, Int.mul_zero] at g
  have p := count_pos (l+l) j hj
  have m : G A B l j = 0 := (Int.mul_eq_zero.mp g).resolve_left (by omega)
  rw [mass,m,Int.mul_zero]

theorem polar_support (A B : Int) (l j : Nat) (hj : j ≤ l+l)
    (off : j ≠ l) (pole : A = 0 ∨ B = 0) : mass A B l j = 0 := by
  rcases pole with ha|hb
  · subst A
    by_cases h : l < j
    · have v : F 0 B l j = 0 :=
        first_support B l l (probe j) (by intro i k e; simp [probe, show k≠j by omega])
      rw [mass,v,Int.zero_mul]
    · exact missing_order _ _ _ _ hj (first_support B l l (probe (l+l-j))
        (by intro i k e; simp [probe, show k≠l+l-j by omega]))
  · subst B
    by_cases h : j < l
    · have v : F A 0 l j = 0 :=
        second_support A l l (probe j) (by intro i k e; simp [probe, show k≠j by omega])
      rw [mass,v,Int.zero_mul]
    · exact missing_order _ _ _ _ hj (second_support A l l (probe (l+l-j))
        (by intro i k e; simp [probe, show k≠l+l-j by omega]))

theorem mass_nonneg (A B : Int) (l j : Nat) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hj : j ≤ l+l) : 0 ≤ mass A B l j := by
  by_cases eq : j = l
  · subst j
    rw [center_square]
    cases Int.le_total 0 (F A B l l) with
    | inl w => exact Int.mul_nonneg w w
    | inr w => exact Int.mul_nonneg_of_nonpos_of_nonpos w w
  · by_cases pole : A = 0 ∨ B = 0
    · rw [polar_support A B l j hj eq pole]
      decide
    · exact interior_nonneg A B l j (by omega) (by omega) hj

theorem abs_sign (n : Nat) : ((-1:Int)^n).natAbs = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ, Int.natAbs_mul, ih]; decide

/-- Equivalently, each share times binom(2l,j) is the absolute product
of opposite orders times the central binomial count, before division
by the common factor (A+B)^(2l). -/
theorem opposite_mass (A B : Int) (l j : Nat) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hj : j ≤ l+l) :
    count (l+l) j * mass A B l j =
    count (l+l) l * ((F A B l j * F A B l (l+l-j)).natAbs : Int) := by
  have m := mass_nonneg A B l j ha hb hj
  have h := congrArg Int.natAbs (congrArg (fun x => F A B l j * x)
      (opposite_order A B l j hj))
  change (F A B l j * (count (l+l) j * G A B l j)).natAbs = _ at h
  rw [Int.mul_left_comm, Int.natAbs_mul] at h
  simp only [Int.natAbs_mul, abs_sign, Nat.one_mul] at h
  have g := congrArg (fun n : Nat => (n : Int)) h
  simp only [Int.natCast_mul, Int.natAbs_of_nonneg (count_nonneg _ _)] at g
  rw [←Int.natAbs_of_nonneg m]
  simp only [mass, Int.natAbs_mul, Int.natCast_mul]
  rw [g]
  ac_rfl

/-- Explicitly expand the forward comparison over the two independent
binary counts. The back mark in the first group contributes the sign. -/
theorem two_counts (A B : Int) (r s : Nat) (f : Test) :
    row (direct A B) r s f =
      words r (fun i j => B^i * (-A)^j * words s (fun u v => f (i+u) (j+v))) := by
  induction r generalizing f with
  | zero =>
    simp only [words, Int.pow_zero, Int.one_mul, Nat.zero_add]
    induction s generalizing f with
    | zero => rw [row]; rfl
    | succ s ih =>
      rw [row,words,ih,ih]
      simp [direct]
  | succ r ih =>
    rw [row,words,ih,ih,←words_linear]
    have add (a b : Test) : words r a + words r b = words r (fun i j => a i j + b i j) := by
      simpa only [Int.one_mul] using (words_linear r 1 1 a b).symm
    rw [add]
    apply congrArg (words r)
    funext i j
    simp only [front, back, Int.pow_succ, direct, Nat.succ_add]
    ac_rfl

theorem word_expansion (n : Nat) (f : Test) :
    words n f = sweep n (fun k => count n k * f (n-k) k) := by
  have a : ∀ (m : Nat) (g : Test), words m g = row (direct 0 0) 0 m g := by
    intro m
    induction m with
    | zero => intro g; rw [words,row]
    | succ m ih =>
      intro g
      rw [words, row, ih, ih]
      simp [direct]
  unfold count
  rw [a]
  simp only [a]
  have h := row_sweep (direct 0 0) 0 n n (fun k => f (n-k) k)
  rw [show (fun k => row (direct 0 0) 0 n (probe k) * f (n-k) k) =
    (fun k => f (n-k) k * row (direct 0 0) 0 n (probe k)) by
      funext k; exact Int.mul_comm _ _, ←h]
  apply row_congr
  intro i j e
  change f i j = sweep n (fun k => f (n-k) k * probe k 0 j)
  rw [sweep_probe, if_pos (by omega), show n-j=i from by omega]

theorem words_comm (n : Nat) (f : Test) :
    words n f = words n (fun i j => f j i) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [words,words,ih (front f),ih (back f),Int.add_comm]
    rfl

theorem count_complement (n k : Nat) (h : k ≤ n) :
    count n (n-k) = count n k := by
  unfold count
  rw [words_comm]
  apply words_congr
  intro i j e
  simp [probe, show i=n-k ↔ j=k from by omega]

theorem sweep_congr (n : Nat) (f g : Nat → Int)
    (h : ∀ k, k ≤ n → f k = g k) : sweep n f = sweep n g := by
  induction n with
  | zero => exact h 0 (by omega)
  | succ n ih => rw [sweep,sweep,ih (by intro k e; exact h _ (by omega)), h _ (by omega)]

/-- The coefficient of degree j in (B − A z)^l (1 + z)^l. -/
theorem forward_expansion (A B : Int) (l j : Nat) :
    F A B l j = sweep l (fun k => count l k *
      (B^(l-k) * (-A)^k * (if k ≤ j then count l (j-k) else 0))) := by
  rw [F,two_counts,word_expansion]
  apply sweep_congr
  intro k _
  by_cases h : k ≤ j
  · rw [if_pos h]
    have r : (fun u v => probe j (l-k+u) (k+v)) = probe (j-k) := by
      funext u v
      simp [probe,show k+v=j ↔ v=j-k from by omega]
    rw [r]
    rfl
  · rw [if_neg h]
    have r : (fun u v => probe j (l-k+u) (k+v)) = (fun _ _ => 0) := by
      funext u v
      simp [probe,show k+v≠j from by omega]
    have z := words_linear l 0 0 (probe 0) (probe 0)
    simp only [Int.zero_mul,Int.add_zero] at z
    rw [r,z]

/-- Axial Legendre contrast in the integer Bernstein numerator. -/
theorem axial_expansion (A B : Int) (l : Nat) :
    F A B l l = sweep l (fun k => count l k * count l k * B^(l-k) * (-A)^k) := by
  rw [forward_expansion]
  apply sweep_congr
  intro k h
  rw [if_pos h, count_complement l k h]
  ac_rfl

/-- Opposite angular orders carry the same share. -/
theorem equal_opposites (A B : Int) (l j : Nat) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hj : j ≤ l+l) :
    mass A B l (l+l-j) = mass A B l j := by
  have h := opposite_mass A B l (l+l-j) ha hb (by omega)
  rw [count_complement _ _ hj, show l+l-(l+l-j)=j from by omega,
      Int.mul_comm (F A B l (l+l-j)) (F A B l j), ←opposite_mass A B l j ha hb hj] at h
  have t := count_pos _ _ hj
  exact Int.eq_of_mul_eq_mul_left (by omega) h

end R2D.Addendum236.Contrasts
