/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
One finite triangle gives the polynomial in a count t and the
coefficient recursion of its continuous reading. The parameters p and
s scale the unchanged and changed factors. In the discrete comparison
s = p - q, with p/q the squared decay per count.
-/
namespace R2D.Addendum237.Channels

def choose : Nat → Nat → Int
  | _, 0 => 1
  | 0, _+1 => 0
  | t+1, i+1 => choose t (i+1) + choose t i

theorem pascal (t i : Nat) :
    choose (t+1) (i+1) = choose t (i+1) + choose t i := by
  rw [choose]

/-- Mark one of the selected positions, or mark the position first. -/
theorem distinguished (t i : Nat) :
    ((t:Int)+1) * choose t i = ((i:Int)+1) * choose (t+1) (i+1) := by
  induction t generalizing i with
  | zero =>
    cases i <;> simp [choose]
  | succ t ih =>
    cases i with
    | zero =>
      have e := ih 0
      rw [choose] at e
      simp only [pascal, choose, Int.natCast_add, Int.natCast_one, Int.zero_add,
        Int.natCast_zero, Int.one_mul, Int.mul_one] at e ⊢
      omega
    | succ i =>
      have e := ih i
      have f := ih (i+1)
      rw [pascal t i] at e
      rw [pascal t (i+1)] at f
      rw [pascal (t+1) (i+1), pascal t (i+1), pascal t i]
      simp only [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.mul_add,
        Int.one_mul] at e f ⊢
      omega

theorem forward (t i : Nat) (d : Int) :
    ((t:Int)+d) * choose t i =
    ((i:Int)+1) * choose t (i+1) + (d+i) * choose t i := by
  have h := distinguished t i
  rw [pascal] at h
  simp only [Int.add_mul,Int.mul_add,Int.one_mul] at h ⊢
  omega

theorem backward (t i : Nat) :
    (t:Int) * (choose (t-1) i - choose t i) = -(i * choose t i) := by
  cases i with
  | zero => simp [choose]
  | succ i =>
    cases t with
    | zero => simp [choose]
    | succ t =>
      have h := distinguished t i
      rw [pascal] at h
      rw [Nat.add_sub_cancel, pascal]
      simp only [Int.natCast_add, Int.natCast_one, Int.mul_sub, Int.add_mul,
        Int.one_mul, Int.mul_add] at h ⊢
      omega

/-- Coefficient of the i-th binomial in the order k solution. -/
def coeff (p s : Int) : Nat → Nat → Nat → Int
  | 0, _, 0 => 1
  | 0, _, _+1 => 0
  | k+1, d, 0 => p*d*coeff p s k (d+1) 0
  | k+1, d, i+1 => s*((k:Int)+1)*coeff p s k (d+1) i

theorem no_tail (p s : Int) (k d i : Nat) (h : k < i) : coeff p s k d i = 0 := by
  induction k generalizing i d with
  | zero => cases i with
    | zero => omega
    | succ i => rfl
  | succ k ih => cases i with
    | zero => omega
    | succ i => rw [coeff, ih (d+1) i (by omega), Int.mul_zero]

theorem coefficient_rule (p s : Int) (k d i : Nat) :
    p*((d:Int)+i)*coeff p s k d (i+1) =
    s*((k:Int)-i)*coeff p s k d i := by
  induction k generalizing i d with
  | zero => cases i <;> simp [coeff]
  | succ k ih =>
    cases i with
    | zero =>
      rw [coeff,coeff]
      simp only [Int.natCast_zero, Int.natCast_add, Int.natCast_one,
        Int.sub_zero, Int.add_zero]
      ac_rfl
    | succ i =>
      simp only [coeff]
      rw [show (d:Int)+↑(i+1) = ↑(d+1:Nat)+(i:Int) by omega,
          show ((↑(k+1:Nat)):Int)-↑(i+1) = (k:Int)-i by omega]
      rw [← Int.mul_assoc, Int.mul_comm _ (s*((k:Int)+1)), Int.mul_assoc, ih]
      ac_rfl

/-- The continuous expansion uses the divided powers X^i/i!. -/
theorem laguerre_rule (k d i : Nat) :
    ((i:Int)+d)*coeff 1 (-1) k d (i+1) +
    ((k:Int)-i)*coeff 1 (-1) k d i = 0 := by
  have h := coefficient_rule 1 (-1) k d i
  rw [Int.one_mul, Int.neg_mul, Int.one_mul, Int.neg_mul, Int.add_comm] at h
  omega

def D (p q : Int) (d : Nat) (f : Nat → Int) (t : Nat) : Int :=
  p*(((t:Int)+d)*(f (t+1)-f t)) + q*((t:Int)*(f (t-1)-f t))

theorem binomial_step (p q : Int) (d t i : Nat) :
    D p q d (fun u => choose u (i+1)) t =
    p*((d:Int)+i)*choose t i + (p-q)*((i:Int)+1)*choose t (i+1) := by
  unfold D
  dsimp only
  rw [backward, pascal, show choose t (i+1) + choose t i - choose t (i+1) = choose t i by omega, forward]
  rw [Int.natCast_add, Int.natCast_one, Int.mul_add p, Int.mul_neg,
      Int.sub_mul p q, Int.sub_mul, Int.mul_assoc p, Int.mul_assoc p, Int.mul_assoc q]
  omega

theorem linear_step (p q : Int) (d t : Nat) (f g : Nat → Int) (c : Int) :
    D p q d (fun u => f u + c*g u) t = D p q d f t + c*D p q d g t := by
  unfold D
  rw [show f (t+1)+c*g (t+1)-(f t+c*g t) = f (t+1)-f t+c*(g (t+1)-g t) by
        rw [Int.mul_sub]; omega,
      show f (t-1)+c*g (t-1)-(f t+c*g t) = f (t-1)-f t+c*(g (t-1)-g t) by
        rw [Int.mul_sub]; omega]
  simp only [Int.mul_add, Int.mul_assoc]
  ac_rfl

def part (p q : Int) (k d : Nat) : Nat → Nat → Int
  | 0, _ => coeff p (p-q) k d 0
  | i+1, t => part p q k d i t + coeff p (p-q) k d (i+1)*choose t (i+1)

/-- The last binomial of a truncated sum is the only residual term. -/
theorem partial_rule (p q : Int) (k d t i : Nat) :
    D p q d (part p q k d i) t +
       (p-q)*((k:Int)-i)*coeff p (p-q) k d i*choose t i =
    (p-q)*k*part p q k d i t := by
  induction i with
  | zero => simp [D, part, choose]
  | succ i ih =>
    have cf := coefficient_rule p (p-q) k d i
    let c := coeff p (p-q) k d (i+1)
    have link : c * (p*((d:Int)+i)*choose t i) =
        (p-q)*((k:Int)-i)*coeff p (p-q) k d i*choose t i := by
      rw [← cf]
      dsimp [c]
      ac_rfl
    rw [show part p q k d (i+1) =
        fun u => part p q k d i u + c*choose u (i+1) by rfl]
    rw [linear_step p q d t _ (fun u => choose u (i+1)), binomial_step,
        Int.mul_add c, link, Int.mul_add ((p-q)*k)]
    have tail : c*((p-q)*((i:Int)+1)*choose t (i+1)) +
           (p-q)*((k:Int)-↑(i+1))*c*choose t (i+1) =
           (p-q)*k*(c*choose t (i+1)) := by
      rw [Int.natCast_add, Int.natCast_one, Int.mul_sub (p-q), Int.sub_mul _ _ c,
          Int.sub_mul _ _ (choose t (i+1))]
      have l : c*((p-q)*((i:Int)+1)*choose t (i+1)) =
           (p-q)*((i:Int)+1)*c*choose t (i+1) := by ac_rfl
      rw [l, ← Int.mul_assoc ((p-q)*k) c]
      omega
    dsimp only [c] at *
    omega

/-- Exact eigen-equation at every count, including t=0.
    Set s=p-q and take 0 < p < q for the decaying branch. -/
theorem all_orders (p q : Int) (k d t : Nat) :
    D p q d (part p q k d k) t = (p-q)*k*part p q k d k t := by
  simpa using partial_rule p q k d t k

theorem constant_term (p s : Int) (k d : Nat) (hp : p ≠ 0) (hd : 0 < d) :
    coeff p s k d 0 ≠ 0 := by
  induction k generalizing d with
  | zero => simp [coeff]
  | succ k ih =>
    have h := ih (d+1) (by omega)
    rw [coeff, Ne, Int.mul_eq_zero, Int.mul_eq_zero]
    omega

theorem zero_row (p q : Int) (k d i : Nat) :
    part p q k d i 0 = coeff p (p-q) k d 0 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [part,choose,ih]

theorem state_nonzero (p q : Int) (k d : Nat) (hp : p ≠ 0) (hd : 0 < d) :
    part p q k d k 0 ≠ 0 := by
  rw [zero_row]
  exact constant_term _ _ _ _ hp hd

end R2D.Addendum237.Channels
