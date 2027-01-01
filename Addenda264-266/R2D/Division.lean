import Std

/-!
# Addendum 266. Exact polynomial division at one

Lists contain integer coefficients in ascending powers, with zeros allowed
at the end. A length bound of d+1 therefore represents degree at most d.
The expansion parameter is 1−y. This sign choice preserves all vanishing
conditions at one and gives the desired divisor without a correction sign.
-/

namespace R2D.Division

def eval (p : List Int) (y : Int) : Int :=
  p.foldr (fun a t => a + y*t) 0

theorem eval_cons (a : Int) (p : List Int) (y : Int) :
    eval (a :: p) y = a + y * eval p y := rfl

/-- Synthetic division by 1−y. Each quotient coefficient is the negative
sum of the input coefficients strictly above its index. -/
def quotient : List Int → List Int
  | [] => []
  | [_] => []
  | _ :: b :: t => (-eval (b :: t) 1) :: quotient (b :: t)

theorem quotient_length (p : List Int) :
    (quotient p).length = p.length - 1 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => rfl
    | cons b t =>
      rw [quotient, List.length_cons, ih]
      simp

private theorem step (a b r y : Int) :
    a + y * (b + (1-y)*r) = (a + 1*b) + (1-y) * (-b + y*r) := by
  rw [Int.one_mul, Int.mul_add, Int.mul_add (1-y), Int.mul_neg, Int.sub_mul 1 y b,
      Int.one_mul, Int.mul_left_comm y (1-y) r]
  omega

/-- The remainder is computed by evaluation, with no divisibility hypothesis. -/
theorem divide_once (p : List Int) (y : Int) :
    eval p y = eval p 1 + (1-y) * eval (quotient p) y := by
  induction p with
  | nil => simp [eval, quotient]
  | cons a p ih =>
    cases p with
    | nil => simp [eval, quotient]
    | cons b t =>
      rw [eval_cons, ih, eval_cons a, quotient, eval_cons]
      exact step _ _ _ _

/-- The kth expansion coefficient in powers of 1−y is the kth iterated
remainder at 1, starting with the polynomial's value there. -/
def coeff (p : List Int) : Nat → Int
  | 0 => eval p 1
  | k+1 => coeff (quotient p) k

/-- Verification of the expansion coefficients independently of vanishing.
The list of remainders reconstructs the input at every integer argument. -/
theorem expansion (N : Nat) (p : List Int) (len : p.length ≤ N) (y : Int) :
    eval p y = eval ((List.range N).map (coeff p)) (1-y) := by
  induction N generalizing p with
  | zero =>
    have e : p = [] := List.length_eq_zero_iff.mp (by omega)
    subst p
    rfl
  | succ n ih =>
    have hq : (quotient p).length ≤ n := by rw [quotient_length]; omega
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, eval_cons]
    change eval p y = eval p 1 + (1-y) * eval ((List.range n).map (coeff (quotient p))) (1-y)
    rw [← ih (quotient p) hq]
    exact divide_once p y

theorem remove_factors (n : Nat) (p : List Int)
    (vanish : ∀ k < n, coeff p k = 0) :
    ∃ q : List Int, q.length ≤ p.length - n ∧
      ∀ y : Int, eval p y = (1-y)^n * eval q y := by
  induction n generalizing p with
  | zero => exact ⟨p, by simp, by simp⟩
  | succ n ih =>
    have first : eval p 1 = 0 := vanish 0 (by omega)
    have rest : ∀ k < n, coeff (quotient p) k = 0 := by
      intro k hk
      exact vanish (k+1) (by omega)
    obtain ⟨q, len, eq⟩ := ih (quotient p) rest
    refine ⟨q, ?_, ?_⟩
    · rw [quotient_length] at len
      omega
    · intro y
      rw [divide_once p y, first, Int.zero_add, eq y, Int.pow_succ', Int.mul_assoc]

/-- The pressure numerator of degree at most 3n gives an integer row of
degree at most 2n once its first n coefficients at one vanish. -/
theorem pressure_division (n : Nat) (p : List Int) (len : p.length ≤ 3*n + 1)
    (vanish : ∀ k < n, coeff p k = 0) :
    ∃ q : List Int, q.length ≤ 2*n + 1 ∧
      ∀ y : Int, eval p y = (1-y)^n * eval q y := by
  obtain ⟨q, hq, eq⟩ := remove_factors n p vanish
  exact ⟨q, by omega, eq⟩

end R2D.Division
