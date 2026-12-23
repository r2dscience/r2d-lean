import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Signed comparisons for Addendum 189

We enumerate all sign lists by the two possible first signs. The result is
stated without division. A scale sends a natural count k to the value of k
units, for example k ↦ k * c on the reals. The final results specialize this proof to real scores and exponents.
-/

namespace R2D189.Signs

/-- Sum the terminal scores over the full binary tree of depth n,
starting at imbalance x. The two subtrees correspond to +1 and -1. -/
def total {A : Type} [Add A] (g : Int → A) : Nat → Int → A
  | 0, x => g x
  | n + 1, x => total g n (x + 1) + total g n (x - 1)

/-- Each sign list has unit weight. -/
theorem total_one (n : Nat) (x : Int) :
    total (fun _ => (1 : Nat)) n x = 2 ^ n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [total, ih, ih, Nat.pow_succ, Nat.mul_two]

/-- The square of the imbalance, measured in natural units. -/
def sq (x : Int) := x.natAbs * x.natAbs

theorem sq_reflect (x : Int) : sq (-x) = sq x := by
  simp only [sq, Int.natAbs_neg]

/-- Summing the two possible next steps cancels the linear terms. -/
theorem sq_step (x : Int) : sq (x + 1) + sq (x - 1) = 2 * (sq x + 1) := by
  apply Int.ofNat_inj.mp
  rw [Int.natCast_add, Int.natCast_mul, Int.natCast_add]
  unfold sq
  rw [Int.natAbs_mul_self, Int.natAbs_mul_self, Int.natAbs_mul_self]
  simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub,
    Int.one_mul, Int.mul_one]
  omega

/-- Starting at x, the mean square at depth n is x² + n. -/
theorem total_sq (n : Nat) (x : Int) :
    total sq n x = 2 ^ n * (sq x + n) := by
  induction n generalizing x with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih, ih, ← Nat.mul_add, Nat.pow_succ, Nat.mul_assoc]
    exact congrArg (fun y => 2 ^ n * y) (by have := sq_step x; omega)

section
variable {A : Type} [Add A]

/-- The sum is insensitive to values outside the reachable interval. -/
theorem total_congr {g h : Int → A} (n : Nat) (x : Int)
    (agree : ∀ z : Int, x - n ≤ z → z ≤ x + n → g z = h z) :
    total g n x = total h n x := by
  induction n generalizing x with
  | zero => exact agree x (by omega) (by omega)
  | succ n ih =>
    rw [total, total, ih (x + 1) (fun z l r => agree z (by omega) (by omega)),
      ih (x - 1) (fun z l r => agree z (by omega) (by omega))]

/-- Reflection exchanges the two branches. -/
theorem total_reflect (comm : ∀ a b : A, a + b = b + a)
    {g : Int → A} (even : ∀ z, g (-z) = g z) (n : Nat) (x : Int) :
    total g n (-x) = total g n x := by
  induction n generalizing x with
  | zero => exact even x
  | succ n ih =>
    rw [total, total, show -x + 1 = -(x - 1) by omega,
      show -x - 1 = -(x + 1) by omega, ih, ih, comm]

/-- A single path reaches the upper extreme. All other terminal values
cancel if agreement is known below it. -/
theorem right_edge (cancel : ∀ a b c : A, a + c = b + c → a = b)
    {g h : Int → A} (n : Nat) (x : Int)
    (agree : ∀ z : Int, x - n ≤ z → z < x + n → g z = h z)
    (same : total g n x = total h n x) :
    g (x + n) = h (x + n) := by
  induction n generalizing x with
  | zero => simpa [total] using same
  | succ n ih =>
    have low := total_congr (g := g) (h := h) n (x - 1)
      (fun z l r => agree z (by omega) (by omega))
    rw [total, total, low] at same
    rw [show x + (↑(n+1 : Nat) : Int) = x + 1 + n by omega]
    exact ih (x + 1) (fun z l r => agree z (by omega) (by omega))
      (cancel _ _ _ same)

/-- The collection of zero-origin totals determines every even score. -/
theorem totals_determine_even
    (comm : ∀ a b : A, a + b = b + a)
    (cancel : ∀ a b c : A, a + c = b + c → a = b)
    (halve : ∀ a b : A, a + a = b + b → a = b)
    {g h : Int → A} (eg : ∀ z, g (-z) = g z) (eh : ∀ z, h (-z) = h z)
    (same : ∀ n, total g n 0 = total h n 0) : g = h := by
  have bands (n : Nat) : ∀ z : Int, - (n : Int) ≤ z → z ≤ n → g z = h z := by
    induction n with
    | zero =>
      intro z l r
      rw [show z = 0 by omega]
      exact same 0
    | succ n ih =>
      have step := same (n + 1)
      rw [total, total, show (0 : Int) - 1 = -(0 + 1) by omega,
        total_reflect comm eg, total_reflect comm eh] at step
      have top := right_edge cancel n (0 + 1)
        (fun z l r => ih z (by omega) (by omega)) (halve _ _ step)
      intro z l r
      by_cases hi : z = 0 + 1 + (n : Int)
      · exact hi.symm ▸ top
      by_cases lo : z = -(0 + 1 + (n : Int))
      · rw [lo, eg, eh, top]
      exact ih z (by omega) (by omega)
  funext z
  exact bands z.natAbs z (by omega) (by omega)

/-- Applying an additive calibration after counting gives the same result
as applying it at every terminal imbalance before summation. -/
theorem total_scale (scale : Nat → A)
    (add : ∀ m k, scale (m + k) = scale m + scale k)
    (g : Int → Nat) (n : Nat) (x : Int) :
    total (fun z => scale (g z)) n x = scale (total g n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [total, total, ih, ih, add]

/-- The full-product law with its zero-depth normalization. -/
def Preserves (scale : Nat → A) (g : Int → A) : Prop :=
  ∀ n : Nat, total g n 0 = scale (2 ^ n * n)

/-- Existence for every additive scale, including k ↦ k * c. -/
theorem square_preserves (scale : Nat → A)
    (add : ∀ m k, scale (m + k) = scale m + scale k) :
    Preserves scale (fun z => scale (sq z)) := by
  intro n
  rw [total_scale scale add, total_sq, show sq 0 = 0 by rfl, Nat.zero_add]

/-- The signed comparison theorem. The three algebraic hypotheses hold
for real scores. The value at depth zero fixes g(0), depth one fixes g(1). -/
theorem preserves_iff_square
    (comm : ∀ a b : A, a + b = b + a)
    (cancel : ∀ a b c : A, a + c = b + c → a = b)
    (halve : ∀ a b : A, a + a = b + b → a = b)
    (scale : Nat → A) (add : ∀ m k, scale (m + k) = scale m + scale k)
    (g : Int → A) (even : ∀ z, g (-z) = g z) :
    Preserves scale g ↔ g = fun z => scale (sq z) := by
  constructor
  · intro law
    exact totals_determine_even comm cancel halve even
      (fun z => congrArg scale (sq_reflect z))
      (fun n => (law n).trans (square_preserves scale add n).symm)
  · rintro rfl
    exact square_preserves scale add

end

/-- Without the mean preservation law an even, calibrated score can be linear. -/
theorem absolute_sharpness :
    Int.natAbs 0 = 0 ∧ Int.natAbs 1 = 1 ∧
    (∀ z : Int, (-z).natAbs = z.natAbs) ∧
    total Int.natAbs 2 0 = 4 ∧ total sq 2 0 = 8 ∧
    ¬ Preserves id Int.natAbs := by
  refine ⟨rfl, rfl, Int.natAbs_neg, rfl, rfl, ?_⟩
  intro h
  have bad : (4 : Nat) = 8 := h 2
  contradiction

/-- Number of lists with a specified visible total. -/
def multiplicity (n : Nat) (z : Int) : Nat :=
  total (fun s => if s = z then 1 else 0) n 0

/-- Two reversed lists have the same zero total. -/
theorem two_sign_classes :
    multiplicity 2 (-2) = 1 ∧ multiplicity 2 0 = 2 ∧ multiplicity 2 2 = 1 ∧
    (∀ z, z ≠ -2 → z ≠ 0 → z ≠ 2 → multiplicity 2 z = 0) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro z hn hz hp
  change (if (2 : Int) = z then 1 else 0) + (if (0 : Int) = z then 1 else 0) +
    ((if (0 : Int) = z then 1 else 0) + (if (-2 : Int) = z then 1 else 0)) = (0 : Nat)
  simp [Ne.symm hn, Ne.symm hz, Ne.symm hp]

/-- At depth two each nonempty class has size 1 or 2, so this binary
logarithm is exact on the support. -/
def visibleBits (z : Int) : Nat := Nat.log2 (4 / multiplicity 2 z)

/-- In units of one quarter bit, the visible reading has value six and
the mean square has value eight. They cannot be equated. -/
theorem two_sign_entropy_gap :
    visibleBits (-2) = 2 ∧ visibleBits 0 = 1 ∧ visibleBits 2 = 2 ∧
    total visibleBits 2 0 = 6 ∧ total sq 2 0 = 8 ∧
    total visibleBits 2 0 < total sq 2 0 := by
  have hn : visibleBits (-2) = 2 := Nat.log2_two_pow (n := 2)
  have hz : visibleBits 0 = 1 := Nat.log2_two_pow (n := 1)
  have hp : visibleBits 2 = 2 := Nat.log2_two_pow (n := 2)
  have sum : total visibleBits 2 0 = 6 := by
    change visibleBits 2 + visibleBits 0 + (visibleBits 0 + visibleBits (-2)) = 6
    rw [hp, hz, hn]
  exact ⟨hn, hz, hp, sum, rfl, by rw [sum]; exact (by decide : (6 : Nat) < 8)⟩

/-- A concrete instance of the general theorem, with the unit valued at c. -/
theorem nat_preserves_iff (c : Nat) (g : Int → Nat)
    (even : ∀ z, g (-z) = g z) :
    (∀ n, total g n 0 = c * (2 ^ n * n)) ↔
    g = fun z => c * sq z := by
  exact preserves_iff_square Nat.add_comm
    (fun a b d e => by omega) (fun a b e => by omega)
    (fun k => c * k) (Nat.mul_add c) g even


/-- The real-valued signed comparison theorem, in the normalization
where g(0) = 0 is the case n = 0. No positivity is needed for the equivalence. -/
theorem real_preserves_iff (c : ℝ) (g : Int → ℝ) (even : ∀ z, g (-z) = g z) :
    (∀ n : Nat, total g n 0 = c * (2 ^ n * n)) ↔
    g = fun z : ℤ => c * (z : ℝ) ^ 2 := by
  have law := preserves_iff_square (A := ℝ) add_comm
    (fun _ _ _ e => add_right_cancel e)
    (fun a b e => by
      rw [← two_mul, ← two_mul] at e
      exact mul_left_cancel₀ two_ne_zero e)
    (fun k => c * k) (fun m k => by simp only [Nat.cast_add, mul_add]) g even
  unfold Preserves at law
  simpa only [sq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_two,
    Int.cast_natAbs, Int.cast_abs, sq_abs] using law

/-- Let r and s be the radii of one reading and two independent copies.
If the q-power score doubles and the squared radius doubles, then q = 2. -/
theorem doubled_radius_exponent {r s q : ℝ} (hr : 0 < r) (hs : 0 < s)
    (score : s ^ q = 2 * r ^ q) (pythagoras : s ^ 2 = 2 * r ^ 2) :
    q = 2 := by
  have rat : (s / r) ^ (2 : ℝ) = 2 := by
    rw [Real.rpow_two, div_pow, pythagoras, mul_div_cancel_right₀ _ (pow_ne_zero _ hr.ne')]
  have ne : s / r ≠ 1 := by
    intro eq
    rw [eq, Real.one_rpow] at rat
    norm_num at rat
  apply (Real.rpow_right_inj (div_pos hs hr) ne).mp
  rw [rat, Real.div_rpow hs.le hr.le, score, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hr q).ne']

end R2D189.Signs
