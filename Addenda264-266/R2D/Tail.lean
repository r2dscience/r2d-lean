import Std

/-!
# Addendum 266. Finite tail estimate

All displayed inequalities are free of division and subtraction. The
explicit laws below are those needed of nonnegative scalars. They allow
the proof to be stated in Lean Std without a real analysis dependency.
The existence of the moments and their pointwise majorant is an input.
No assumption of summability or of a tail estimate is made.
-/

namespace R2D.Tail

/-- Elementary laws used for nonnegative quantities. The natural scale
`num` gives ordinary repeated units. Only positive natural factors are
cancelled in inequalities. -/
structure Laws (K : Type) [LE K] [Add K] [Mul K] where
  num : Nat → K
  add_num : ∀ i j, num (i+j) = num i + num j
  mul_num : ∀ i j, num (i*j) = num i * num j
  zero_add : ∀ x, num 0 + x = x
  one_mul : ∀ x, num 1 * x = x
  add_assoc : ∀ x y z : K, (x+y)+z = x+(y+z)
  mul_assoc : ∀ x y z : K, (x*y)*z = x*(y*z)
  mul_comm : ∀ x y : K, x*y = y*x
  mul_add : ∀ x y z : K, x*(y+z) = x*y + x*z
  nonneg : ∀ x, num 0 ≤ x
  order_refl : ∀ x : K, x ≤ x
  order_trans : ∀ {x y z : K}, x ≤ y → y ≤ z → x ≤ z
  num_mono : ∀ {m n : Nat}, m ≤ n → num m ≤ num n
  add_mono : ∀ {x y u v : K}, x ≤ y → u ≤ v → x+u ≤ y+v
  mul_mono : ∀ {x y u v : K}, x ≤ y → u ≤ v → x*u ≤ y*v
  square_le : ∀ {x y : K}, x*x ≤ y*y → x ≤ y
  cancel_le : ∀ {n : Nat} {x y : K}, 0 < n → num n * x ≤ num n * y → x ≤ y

/-- Exact polynomial identity behind the one-step estimate, with n = k+1. -/
theorem integer_gap (k : Nat) :
    (k+1) * ((2*(k+1)) * (2*(k+1))) =
      k * ((2*(k+1)+1) * (2*(k+1)+1)) + (3*k+4) := by
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_comm,
    Nat.mul_assoc, Nat.mul_left_comm]
  have hx : k * (k * (2*2)) = k*(k*2) + k*(k*2) := by
    rw [show 2*2 = 2+2 by rfl, Nat.mul_add, Nat.mul_add]
  omega

section Estimate

variable {K : Type} [LE K] [Add K] [Mul K] (A : Laws K)

/-- The inverse-root relation is required only at positive indices. -/
def InvRoot (R : Nat → K) : Prop :=
  ∀ j, 0 < j → A.num j * (R j * R j) = A.num 1

theorem clear_root_square (R : Nat → K) (roots : InvRoot A R)
    (j k r : Nat) (hj : 0 < j) :
    A.num (j*k) * ((A.num r * R j) * (A.num r * R j)) = A.num (k*(r*r)) := by
  letI : Std.Associative (α := K) (· * ·) := ⟨A.mul_assoc⟩
  letI : Std.Commutative (α := K) (· * ·) := ⟨A.mul_comm⟩
  simp only [A.mul_num]
  calc
    _ = (A.num j * (R j * R j)) * (A.num k * (A.num r * A.num r)) := by ac_rfl
    _ = _ := by rw [roots j hj, A.one_mul]

/-- Compare r/√j and t/√k entirely by an integer comparison. -/
theorem compare_roots (R : Nat → K) (roots : InvRoot A R)
    (j k r t : Nat) (hj : 0 < j) (hk : 0 < k) (h : k*(r*r) ≤ j*(t*t)) :
    A.num r * R j ≤ A.num t * R k := by
  apply A.square_le
  apply A.cancel_le (Nat.mul_pos hj hk)
  rw [clear_root_square A R roots j k r hj, Nat.mul_comm j k,
    clear_root_square A R roots k j t hk]
  exact A.num_mono h

theorem root_decreases (R : Nat → K) (roots : InvRoot A R)
    (k : Nat) (hk : 0 < k) : R (k+1) ≤ R k := by
  have h := compare_roots A R roots (k+1) k 1 1 (by omega) hk (by simp)
  rwa [A.one_mul, A.one_mul] at h


/-- For n = k+1, a contribution c ≤ M/(2n) with M ≤ 1/√(n+1)
satisfies c + 1/√n ≤ 1/√(n−1). -/
theorem one_step (R : Nat → K) (roots : InvRoot A R) (k : Nat) (hk : 0 < k)
    (M c : K) (mom : M ≤ R (k+2)) (term : A.num (2*(k+1)) * c ≤ M) :
    c + R (k+1) ≤ R k := by
  letI : Trans (α := K) (β := K) (γ := K) LE.le LE.le LE.le := ⟨A.order_trans⟩
  apply A.cancel_le (show 0 < 2*(k+1) by omega)
  rw [A.mul_add]
  calc
    _ ≤ R (k+1) + A.num (2*(k+1)) * R (k+1) :=
      A.add_mono (A.order_trans term (A.order_trans mom
        (root_decreases A R roots (k+1) (by omega)))) (A.order_refl _)
    _ = A.num (2*(k+1)+1) * R (k+1) := by
      rw [Nat.add_comm (2*(k+1)) 1, A.add_num, A.mul_comm (A.num 1 + A.num (2*(k+1))) (R (k+1)), A.mul_add,
        A.mul_comm (R (k+1)) (A.num 1), A.one_mul, A.mul_comm]
    _ ≤ _ := compare_roots A R roots (k+1) k _ _ (by omega) hk (by
      rw [integer_gap]; exact Nat.le_add_right _ _)

/-- Powers of a nonnegative scalar. -/
def powers (s : K) : Nat → K
  | 0 => A.num 1
  | n+1 => s * powers s n

theorem power_le (s : K) (hs : s ≤ A.num 1) (p q : Nat) :
    powers A s (p+q) ≤ powers A s p := by
  induction q with
  | zero => exact A.order_refl _
  | succ q ih =>
    rw [Nat.add_succ, powers]
    calc
      _ ≤ A.num 1 * powers A s p := A.mul_mono hs ih
      _ = _ := A.one_mul _

/-- Sum of s^n c_n for n = N+1 through N+length. -/
def block (s : K) (c : Nat → K) (N : Nat) : Nat → K
  | 0 => A.num 0
  | len+1 => block s c N len + powers A s (N+len+1) * c (N+len+1)

/-- Finite partial-tail bound. Set B = N+length. The resulting inequality is
sum_{n=N+1}^B s^n c_n + s^(N+1) R(B) ≤ s^(N+1) R(N).
Only the moment bounds and term scalings inside this finite interval are used. -/
theorem finite_tail (R : Nat → K) (roots : InvRoot A R)
    (s : K) (hs : s ≤ A.num 1) (M c : Nat → K)
    (N len : Nat) (hN : 0 < N)
    (mom : ∀ n, N < n → n ≤ N + len → M n ≤ R (n+1))
    (term : ∀ n, N < n → n ≤ N + len → A.num (2*n) * c n ≤ M n) :
    block A s c N len + powers A s (N+1) * R (N+len) ≤ powers A s (N+1) * R N := by
  letI : Trans (α := K) (β := K) (γ := K) LE.le LE.le LE.le := ⟨A.order_trans⟩
  induction len with
  | zero =>
    rw [block, A.zero_add, Nat.add_zero]
    exact A.order_refl _
  | succ k ih =>
    have bound := one_step A R roots (N+k) (by omega)
      (M (N+k+1)) (c (N+k+1)) (mom _ (by omega) (by omega))
      (term _ (by omega) (by omega))
    have pw := power_le A s hs (N+1) k
    rw [show N+1+k = N+k+1 by omega] at pw
    rw [block, Nat.add_succ, A.add_assoc]
    apply A.order_trans _ (ih (fun n hn h => mom n hn (by omega))
      (fun n hn h => term n hn (by omega)))
    apply A.add_mono (A.order_refl _)
    calc
      _ ≤ powers A s (N+1) * c (N+k+1) + powers A s (N+1) * R (N+k+1) :=
        A.add_mono (A.mul_mono pw (A.order_refl _)) (A.order_refl _)
      _ = powers A s (N+1) * (c (N+k+1) + R (N+k+1)) := (A.mul_add _ _ _).symm
      _ ≤ _ := A.mul_mono (A.order_refl _) bound

end Estimate
end R2D.Tail
