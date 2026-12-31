import R2D.Basic

/-!
# Addendum 259 — Two quadratic characters at seven

The arithmetic input here is a pair of explicit residue tables. We prove the
character laws, compute every prime-power coefficient at 7, and identify it
with an observed sign under the common update. Formal series are functions
on the natural numbers. No analytic convergence or global reciprocity law
is needed to check their local identities.
-/

namespace R2D.Addendum259.Local

/-- Values on representatives 0 through 7. -/
def table8 : Nat → Int
  | 1 | 7 => 1
  | 3 | 5 => -1
  | _ => 0

/-- Values on representatives 0 through 11. -/
def table12 : Nat → Int
  | 1 | 11 => 1
  | 5 | 7 => -1
  | _ => 0

def chi8 (n : Nat) : Int := table8 (n % 8)
def chi12 (n : Nat) : Int := table12 (n % 12)

theorem periodic (n : Nat) :
    chi8 (n + 8) = chi8 n ∧ chi12 (n + 12) = chi12 n := by
  simp [chi8, chi12]

theorem chi8_mul (m n : Nat) : chi8 (m * n) = chi8 m * chi8 n := by
  have h : ∀ a b : Fin 8, table8 ((a.val * b.val) % 8) =
      table8 a.val * table8 b.val := by decide
  unfold chi8
  rw [Nat.mul_mod]
  exact h ⟨m % 8, Nat.mod_lt _ (by decide)⟩ ⟨n % 8, Nat.mod_lt _ (by decide)⟩

theorem chi12_mul (m n : Nat) : chi12 (m * n) = chi12 m * chi12 n := by
  have h : ∀ a b : Fin 12, table12 ((a.val * b.val) % 12) =
      table12 a.val * table12 b.val := by decide
  unfold chi12
  rw [Nat.mul_mod]
  exact h ⟨m % 12, Nat.mod_lt _ (by decide)⟩ ⟨n % 12, Nat.mod_lt _ (by decide)⟩

theorem chi8_units (n : Nat) : chi8 n ≠ 0 ↔ Nat.gcd 8 n = 1 := by
  have h : ∀ a : Fin 8, table8 a.val ≠ 0 ↔ Nat.gcd a.val 8 = 1 := by decide
  rw [Nat.gcd_rec]
  exact h ⟨n % 8, Nat.mod_lt _ (by decide)⟩

theorem chi12_units (n : Nat) : chi12 n ≠ 0 ↔ Nat.gcd 12 n = 1 := by
  have h : ∀ a : Fin 12, table12 a.val ≠ 0 ↔ Nat.gcd a.val 12 = 1 := by decide
  rw [Nat.gcd_rec]
  exact h ⟨n % 12, Nat.mod_lt _ (by decide)⟩

theorem quadratic (n : Nat) :
    (chi8 n)^2 = (if Nat.gcd 8 n = 1 then 1 else 0) ∧
    (chi12 n)^2 = (if Nat.gcd 12 n = 1 then 1 else 0) := by
  have f : ∀ a : Fin 8,
      (table8 a.val)^2 = (if Nat.gcd a.val 8 = 1 then 1 else 0) := by decide
  have g : ∀ a : Fin 12,
      (table12 a.val)^2 = (if Nat.gcd a.val 12 = 1 then 1 else 0) := by decide
  rw [Nat.gcd_rec 8 n, Nat.gcd_rec 12 n]
  exact ⟨f ⟨n % 8, Nat.mod_lt _ (by decide)⟩,
         g ⟨n % 12, Nat.mod_lt _ (by decide)⟩⟩

/-- An obstruction to induction from a proper divisor of the modulus.
    Even restricting to units, every smaller divisor identifies distinct values. -/
def SeparatesProperDivisors (q : Nat) (χ : Nat → Int) : Prop :=
  ∀ d : Nat, d ∣ q → d < q → ∃ a b : Nat,
    Nat.gcd q a = 1 ∧ Nat.gcd q b = 1 ∧ a % d = b % d ∧ χ a ≠ χ b

theorem primitive8 : SeparatesProperDivisors 8 chi8 := by
  have h : ∀ d : Fin 8, d.val ∣ 8 → 1 % d.val = 5 % d.val := by decide
  intro d hd lt
  exact ⟨1, 5, by decide, by decide, h ⟨d, lt⟩ hd, by decide⟩

theorem primitive12 : SeparatesProperDivisors 12 chi12 := by
  have h : ∀ d : Fin 12, d.val ∣ 12 → 1 % d.val = 5 % d.val ∨
      1 % d.val = 7 % d.val := by decide
  intro d hd lt
  rcases h ⟨d, lt⟩ hd with e | e
  · exact ⟨1, 5, by decide, by decide, e, by decide⟩
  · exact ⟨1, 7, by decide, by decide, e, by decide⟩

theorem value_at_seven : chi8 7 = 1 ∧ chi12 7 = -1 := by decide

/-- Fixed-root counts over the base field, using all seven residues. -/
def rootsAtSeven (a : Nat) : List (Fin 7) :=
  (List.finRange 7).filter fun z => z.val * z.val % 7 == a % 7

theorem base_roots : rootsAtSeven 2 = [3,4] ∧ rootsAtSeven 3 = [] := by decide

theorem root_traces :
    chi8 7 = (rootsAtSeven 2).length - (1 : Int) ∧
    chi12 7 = (rootsAtSeven 3).length - (1 : Int) := by decide

theorem char_power (χ : Nat → Int) (one : χ 1 = 1)
    (mul : ∀ m n, χ (m * n) = χ m * χ n) (p n : Nat) :
    χ (p^n) = (χ p)^n := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [Nat.pow_succ, mul, ih, Int.pow_succ]

theorem seven_powers (n : Nat) :
    chi8 (7^n) = (1 : Int)^n ∧ chi12 (7^n) = (-1 : Int)^n := by
  rw [char_power chi8 (by decide) chi8_mul, char_power chi12 (by decide) chi12_mul,
      value_at_seven.1, value_at_seven.2]
  exact ⟨rfl, rfl⟩

/-- Arbitrary starting states contribute just their initial signs. -/
theorem signals (s : State) (n : Nat) :
    sign (row (iter step n s)) = sign (row s) * chi8 (7^n) ∧
    sign (col (iter step n s)) = sign (col s) * chi12 (7^n) := by
  have flip : ∀ b, sign (!b) = sign b * (-1) := by decide
  induction n with
  | zero =>
    change sign (row s) = sign (row s) * 1 ∧ sign (col s) = sign (col s) * 1
    simp
  | succ n ih =>
    have fixed (x : State) : row (step x) = row x := rfl
    have switched (x : State) : col (step x) = !(col x) := rfl
    rw [iter, fixed, switched, flip, ih.1, ih.2, Nat.pow_succ, chi8_mul, chi12_mul,
        value_at_seven.1, value_at_seven.2, Int.mul_one, Int.mul_assoc]
    exact ⟨rfl, rfl⟩

theorem signal_coefficients (n : Nat) :
    sign (row (iter step n A)) = chi8 (7^n) ∧
    sign (col (iter step n A)) = chi12 (7^n) := by
  simpa [A, sign, row, col] using signals A n

/-- Coefficient n of the Cauchy product. The recursion peels off
    a(0)b(n), then shifts a and decreases the requested degree. -/
def convolution (a b : Nat → Int) : Nat → Int
  | 0 => a 0 * b 0
  | n+1 => a 0 * b (n+1) + convolution (fun k => a (k+1)) b n

def unitSeries : Nat → Int
  | 0 => 1
  | _+1 => 0

/-- Coefficients of 1 − wT. -/
def denominator (w : Int) : Nat → Int
  | 0 => 1
  | 1 => -w
  | _+2 => 0

theorem zero_product (a : Nat → Int) (n : Nat) :
    convolution (fun _ => 0) a n = 0 := by
  induction n with
  | zero => simp [convolution]
  | succ n ih => simp [convolution, ih]

theorem product_step (w : Int) (a : Nat → Int) (n : Nat) :
    convolution (denominator w) a (n+1) = a (n+1) - w * a n := by
  have h : convolution (fun k => denominator w (k+1)) a n = (-w) * a n := by
    cases n with
    | zero => rfl
    | succ n =>
      change (-w) * a (n+1) + convolution (fun _ => 0) a n = _
      rw [zero_product, Int.add_zero]
  rw [convolution, h, Int.neg_mul, Int.sub_eq_add_neg]
  simp [denominator]

/-- Existence and uniqueness of the reciprocal, simultaneously in all degrees. -/
theorem inverse_iff (w : Int) (a : Nat → Int) :
    convolution (denominator w) a = unitSeries ↔ ∀ n : Nat, a n = w^n := by
  constructor
  · intro inv n
    induction n with
    | zero =>
      have h := congrFun inv 0
      simpa [convolution, denominator, unitSeries] using h
    | succ n ih =>
      have h := congrFun inv (n+1)
      rw [product_step, unitSeries, Int.sub_eq_zero] at h
      rw [h, ih, Int.pow_succ, Int.mul_comm]
  · intro coeff
    funext n
    cases n with
    | zero => simp [convolution, denominator, coeff, unitSeries]
    | succ n =>
      rw [product_step, coeff, coeff, Int.pow_succ, Int.mul_comm, Int.sub_self, unitSeries]

theorem reciprocal_unique (w : Int) (a b : Nat → Int)
    (ha : convolution (denominator w) a = unitSeries)
    (hb : convolution (denominator w) b = unitSeries) : a = b := by
  funext n
  exact ((inverse_iff w a).mp ha n).trans (((inverse_iff w b).mp hb n).symm)

/-- At seven, the two character series are the reciprocals of 1−T and 1+T. -/
theorem local_factors :
    convolution (denominator 1) (fun n => chi8 (7^n)) = unitSeries ∧
    convolution (denominator (-1)) (fun n => chi12 (7^n)) = unitSeries :=
  ⟨(inverse_iff _ _).mpr (fun n => (seven_powers n).1),
   (inverse_iff _ _).mpr (fun n => (seven_powers n).2)⟩

/-- The two signals in the figure are those same reciprocal series. -/
theorem observed_factors :
    convolution (denominator 1) (fun n => sign (row (iter step n A))) = unitSeries ∧
    convolution (denominator (-1)) (fun n => sign (col (iter step n A))) = unitSeries :=
  ⟨(inverse_iff _ _).mpr (fun n => (signal_coefficients n).1.trans (seven_powers n).1),
   (inverse_iff _ _).mpr (fun n => (signal_coefficients n).2.trans (seven_powers n).2)⟩

end R2D.Addendum259.Local
