import Std

/-! Addendum 266. Coefficients are stored in ascending order. No divisions
in a polynomial ring are trusted. A certificate multiplies the proposed
row by (1-y)^n and compares every integer coefficient with the transform
of the supplied rooted-density polynomials. -/
namespace R2D.Arithmetic
abbrev Poly := List Int

def eval (y : Int) : Poly → Int
  | [] => 0
  | a::p => a + y * eval y p

def minus : Poly → Poly → Poly
  | p, [] => p
  | [], b::q => (-b) :: minus [] q
  | a::p, b::q => (a-b) :: minus p q

def scale (c : Int) (p : Poly) : Poly := p.map (c * ·)

def clearRow : Nat → Poly → Poly
  | 0, p => p
  | n+1, p => let q := clearRow n p; minus q (0::q)

theorem eval_minus (y : Int) (p q : Poly) :
    eval y (minus p q) = eval y p - eval y q := by
  induction q generalizing p with
  | nil => simp [minus,eval]
  | cons b q ih =>
    cases p with
    | nil =>
      simp only [minus,eval,ih,Int.mul_sub,Int.mul_zero]
      omega
    | cons a p =>
      simp only [minus, eval, ih, Int.mul_sub]
      omega

theorem eval_scale (y c : Int) (p : Poly) :
    eval y (scale c p) = c * eval y p := by
  induction p with
  | nil => simp [scale,eval]
  | cons a p ih =>
    change c*a+y*eval y (scale c p)=c*(a+y*eval y p)
    rw [ih,Int.mul_add,Int.mul_left_comm y c]

theorem eval_clear (y : Int) (n : Nat) (p : Poly) :
    eval y (clearRow n p) = (1-y)^n * eval y p := by
  induction n with
  | zero => simp [clearRow]
  | succ n ih =>
    simp only [clearRow,eval_minus,eval,ih,Int.zero_add]
    rw [Int.pow_succ, Int.mul_comm ((1-y)^n) (1-y), Int.mul_assoc (1-y) ((1-y)^n), Int.sub_mul, Int.one_mul]

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

/-- Integer binomial coefficient by the factorial formula. -/
def binom (n k : Nat) : Int :=
  if k ≤ n then Int.ofNat (fact n / (fact k * fact (n-k))) else 0

/-- Subtract the density contributions starting at order m. -/
def transformAux (n : Nat) : Nat → List Poly → Poly → Poly
  | _, [], p => p
  | m, d::ds, p =>
    transformAux n (m+1) ds (minus p (scale (binom (2*n) (n-m)) d))

def transform (n : Nat) (d : List Poly) : Poly :=
  transformAux n 1 (d.take n) [binom (2*n-1) (n-1)]

def densitySum (y : Int) (n : Nat) : Nat → List Poly → Int
  | _, [] => 0
  | m, d::ds =>
    binom (2*n) (n-m) * eval y d + densitySum y n (m+1) ds

theorem eval_transformAux (n m : Nat) (ds : List Poly) (p : Poly) (y : Int) :
    eval y (transformAux n m ds p) = eval y p - densitySum y n m ds := by
  induction ds generalizing m p with
  | nil => simp [transformAux, densitySum]
  | cons d ds ih =>
    rw [transformAux, ih, eval_minus, eval_scale, densitySum]
    omega

/-- A list equality of integer coefficients certifies the cleared
moment equation at every integer argument. The row length is checked separately. -/
theorem certified (d : List Poly) (p : Poly) (n : Nat)
    (h : transform n d = clearRow n p) (y : Int) :
    (1-y)^n * eval y p =
      binom (2*n-1) (n-1) - densitySum y n 1 (d.take n) := by
  rw [← eval_clear, ← h]
  unfold transform
  rw [eval_transformAux]
  simp [eval]

/-- The polynomial numerator and its quotient have the same number of
coefficients up to n additional entries, provided the quotient is nonempty. -/
theorem length_minus (p q : Poly) :
    (minus p q).length = max p.length q.length := by
  induction q generalizing p with
  | nil => simp [minus]
  | cons b q ih =>
    cases p <;> simp only [minus,List.length_cons,List.length_nil,ih] <;> omega

theorem length_clear (n : Nat) (p : Poly) :
    (clearRow n p).length = p.length + n := by
  induction n with
  | zero => simp [clearRow]
  | succ n ih =>
    simp only [clearRow, length_minus, ih, List.length_cons]
    omega

end R2D.Arithmetic
