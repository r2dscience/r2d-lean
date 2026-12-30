import Std

/-!
# Addendum 256 — What Forces Equal Replacement Intervals?

Ranks are predecessor counts. The formal lower endpoint has rank zero.
Only the law for composing *returns* is supplied. The multiplication law
for their ranks is proved. No analysis or infinitary cardinal arithmetic
is needed for the one-reference theorem or the finite certificate.
-/

namespace R2D.Addendum256

/-- Composition in predecessor coordinates, extended to the zero endpoint. -/
structure Scale where
  op : Nat → Nat → Nat
  zero : ∀ u, op u 0 = 0
  unit : ∀ u, op u 1 = u
  comm : ∀ u v, op u v = op v u
  assoc : ∀ u v w, op (op u v) w = op u (op v w)

namespace Scale
variable (S : Scale)

/-- Step j is the block from endpoint j to endpoint j+1. -/
def Survives : Prop := ∀ u j, S.op u j + u ≤ S.op u (j+1)
def Uniform : Prop := ∀ u j, S.op u (j+1) = S.op u j + u

theorem uniform_iff_product : S.Uniform ↔ ∀ u v, S.op u v = u * v := by
  constructor
  · intro h u v
    induction v with
    | zero => simp [S.zero]
    | succ v ih => rw [h u v, ih, Nat.mul_succ]
  · intro h u v
    rw [h, h, Nat.mul_succ]

def count (t : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => S.op (count t k) t

@[simp] theorem count_zero (t : Nat) : S.count t 0 = 1 := rfl
@[simp] theorem count_one (t : Nat) : S.count t 1 = t := by
  change S.op 1 t = t
  rw [S.comm, S.unit]

theorem split_count (t p q : Nat) :
    S.count t (p+q) = S.op (S.count t p) (S.count t q) := by
  induction q with
  | zero => simp [S.unit]
  | succ q ih =>
    rw [← Nat.add_assoc, count, ih, S.assoc]
    rfl

theorem product_lower (hs : S.Survives) (u v : Nat) : u*v ≤ S.op u v := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [Nat.mul_succ]
    exact Nat.le_trans (Nat.add_le_add_right ih u) (hs u v)

def excess (u v : Nat) : Nat := S.op u v - u*v

theorem op_decompose (hs : S.Survives) (u v : Nat) :
    S.op u v = u*v + S.excess u v := (Nat.add_sub_of_le (S.product_lower hs u v)).symm

theorem excess_comm (u v : Nat) : S.excess u v = S.excess v u := by
  unfold excess
  rw [S.comm, Nat.mul_comm u]

theorem excess_step (hs : S.Survives) (u j : Nat) :
    S.excess u j ≤ S.excess u (j+1) := by
  unfold excess
  have h := hs u j
  rw [Nat.mul_succ]
  omega

theorem excess_right (hs : S.Survives) {v w : Nat} (u : Nat) (h : v ≤ w) :
    S.excess u v ≤ S.excess u w := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (S.excess_step hs _ _)

theorem excess_mono (hs : S.Survives) {u v x y : Nat} (a : u ≤ x) (b : v ≤ y) :
    S.excess u v ≤ S.excess x y := by
  calc
    _ ≤ S.excess u y := S.excess_right hs u b
    _ = S.excess y u := S.excess_comm u y
    _ ≤ S.excess y x := S.excess_right hs y a
    _ = _ := S.excess_comm y x

theorem count_lower (hs : S.Survives) (t k : Nat) : t^k ≤ S.count t k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, count]
    exact Nat.le_trans (Nat.mul_le_mul_right t ih) (S.product_lower hs _ _)

theorem count_excess (hs : S.Survives) {t u v p q : Nat} (hu : u ≤ t^p) (hv : v ≤ t^q) :
    t^(p+q) + S.excess u v ≤ S.count t (p+q) := by
  have hp := S.count_lower hs t p
  have hq := S.count_lower hs t q
  rw [S.split_count, S.op_decompose hs, Nat.pow_add]
  exact Nat.add_le_add (Nat.mul_le_mul hp hq)
    (S.excess_mono hs (Nat.le_trans hu hp) (Nat.le_trans hv hq))

/-- Repeat length-m blocks and retain any remainder. -/
theorem block_lower (hs : S.Survives) (t m l r : Nat) :
    (S.count t m)^l * t^r ≤ S.count t (m*l+r) := by
  have h : (S.count t m)^l ≤ S.count t (m*l) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.pow_succ, Nat.mul_succ, S.split_count]
      exact Nat.le_trans (Nat.mul_le_mul_right _ ih) (S.product_lower hs _ _)
  rw [S.split_count]
  exact Nat.le_trans (Nat.mul_le_mul h (S.count_lower hs _ _)) (S.product_lower hs _ _)

/-- Even one extra outcome propagates exponentially at every probe. -/
theorem repeated_excess (hs : S.Survives) {t u v p q : Nat} (hu : u ≤ t^p) (hv : v ≤ t^q)
    (l r : Nat) :
    (t^(p+q) + S.excess u v)^l * t^r ≤ S.count t ((p+q)*l+r) := by
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (S.count_excess hs hu hv) l))
    (S.block_lower hs _ _ _ _)

/-- A successful probe bounds all smaller excesses, including untested pairs. -/
theorem certify_product (hs : S.Survives) {t u v p q k : Nat} (ht : 0 < t)
    (hu : u ≤ t^p) (hv : v ≤ t^q) (hk : p+q ≤ k) (he : S.count t k = t^k) :
    S.op u v = u*v := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h := S.repeated_excess hs hu hv 1 r
  rw [Nat.mul_one, he, Nat.pow_add t (p+q), Nat.pow_one, Nat.add_mul] at h
  have z : S.excess u v = 0 := by
    apply Classical.byContradiction
    intro hne
    have hp := Nat.mul_pos (Nat.pos_of_ne_zero hne) (Nat.pow_pos (n := r) ht)
    omega
  rw [S.op_decompose hs, z, Nat.add_zero]

theorem certify_interval (hs : S.Survives) {t u j p q k : Nat} (ht : 0 < t)
    (hu : u ≤ t^p) (hj : j+1 ≤ t^q) (hk : p+q ≤ k) (he : S.count t k = t^k) :
    S.op u (j+1) = S.op u j + u := by
  rw [S.certify_product hs ht hu hj hk he,
    S.certify_product hs ht hu (Nat.le_of_succ_le hj) hk he, Nat.mul_succ]

/-- Exact recovery along arbitrarily late repetitions of a single return. -/
def Recoverable (t : Nat) : Prop := ∀ m, ∃ k, m ≤ k ∧ S.count t k = t^k

theorem one_reference (hs : S.Survives) {t : Nat} (ht : 1 < t) :
    S.Uniform ↔ S.Recoverable t := by
  constructor
  · intro h m
    refine ⟨m, Nat.le_refl _, ?_⟩
    induction m with
    | zero => simp
    | succ m ih =>
      rw [count, S.uniform_iff_product.mp h, ih, Nat.pow_succ]
  · intro h
    apply S.uniform_iff_product.mpr
    intro u v
    obtain ⟨k, hk, he⟩ := h (u+v)
    exact S.certify_product hs (by omega : 0 < t)
      (Nat.le_of_lt (Nat.lt_pow_self (n := u) ht))
      (Nat.le_of_lt (Nat.lt_pow_self (n := v) ht)) hk he

def BinaryExchange : Prop := ∀ k, S.count 2 (k+1) = S.count 2 k + S.count 2 k

theorem binary_exchange_iff (hs : S.Survives) : S.BinaryExchange ↔ S.Uniform := by
  constructor
  · intro h
    apply (S.one_reference hs (t := 2) (by decide)).mpr
    intro m
    refine ⟨m, Nat.le_refl _, ?_⟩
    induction m with
    | zero => simp
    | succ m ih => rw [h, ih, Nat.pow_succ, Nat.mul_two]
  · intro h k
    rw [count, S.uniform_iff_product.mp h, Nat.mul_two]


/-- A strict positive rescaling preserves and reflects all rank comparisons. -/
def Ordered : Prop := ∀ u, 0 < u → ∀ a b, S.op u a < S.op u b ↔ a < b

/-- Explicit interface to the density argument in the text. The ratios
of powers of two and three distinguish a natural rank from a fraction. -/
def PowerCutsSeparate : Prop :=
  ∀ u v w : Nat, 0 < u →
    (∀ j k : Nat, (2^j < 3^k * v ↔ 2^j * u < 3^k * w)) → w = u*v

theorem power_transport {b : Nat} (h : ∀ n, S.op n b = n*b) (u i : Nat) :
    S.op u (b^i) = b^i * u := by
  induction i with
  | zero => simp [S.unit]
  | succ i ih =>
    rw [Nat.pow_succ, ← h (b^i), ← S.assoc, h, ih, Nat.mul_right_comm, h]

/-- Route without local survival, using the stated arithmetic separation lemma. -/
theorem binary_ternary (ho : S.Ordered) (h₂ : ∀ n, S.op n 2 = n*2)
    (h₃ : ∀ n, S.op n 3 = n*3) (dense : PowerCutsSeparate) : S.Uniform := by
  apply S.uniform_iff_product.mpr
  intro u v
  cases u with
  | zero => rw [S.comm, S.zero, Nat.zero_mul]
  | succ u =>
    apply dense _ _ _ (Nat.succ_pos u)
    intro j k
    have cmp := (ho (u+1) (Nat.succ_pos u) (2^j) (S.op v (3^k))).symm
    rw [← S.assoc, S.power_transport h₂, S.power_transport h₃,
      S.power_transport h₃] at cmp
    exact cmp

end Scale

/-- Odd returns, in predecessor coordinates. -/
def oddOp (u v : Nat) := u * v + (u-1)*(v-1)

theorem odd_comm (u v : Nat) : oddOp u v = oddOp v u := by
  unfold oddOp
  rw [Nat.mul_comm u v, Nat.mul_comm (u-1) (v-1)]

theorem odd_succ (x y : Nat) : oddOp (x+1) (y+1) = x*y + x*y + x + y + 1 := by
  unfold oddOp
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.add_sub_cancel]
  ac_rfl

theorem odd_encoding (x y : Nat) :
    2 * oddOp (x+1) (y+1) - 1 = (2*x+1) * (2*y+1) := by
  rw [odd_succ]
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
  rw [Nat.mul_left_comm x 2 y]
  omega

theorem odd_assoc (u v w : Nat) : oddOp (oddOp u v) w = oddOp u (oddOp v w) := by
  cases u with
  | zero => simp [oddOp]
  | succ x =>
    cases v with
    | zero => simp [oddOp]
    | succ y =>
      cases w with
      | zero => simp [oddOp]
      | succ z =>
        rw [odd_succ, odd_succ, odd_succ y z, odd_succ]
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
        ac_rfl

def oddScale : Scale where
  op := oddOp
  zero := by intro u; simp [oddOp]
  unit := by intro u; simp [oddOp]
  comm := odd_comm
  assoc := odd_assoc

theorem odd_later_step (u j : Nat) : oddOp u (j+2) = oddOp u (j+1) + u + (u-1) := by
  unfold oddOp
  rw [Nat.add_sub_cancel, show j+2-1=j+1 by omega, Nat.mul_succ u (j+1), Nat.mul_succ (u-1) j]
  omega

theorem odd_survives : oddScale.Survives := by
  intro u j
  change oddOp u j + u ≤ oddOp u (j+1)
  cases j with
  | zero => simp [oddOp]
  | succ j =>
    rw [odd_later_step]
    omega

theorem odd_failure : ¬ oddScale.Uniform := by
  intro h
  have e := oddScale.uniform_iff_product.mp h 2 2
  exact (by decide : oddScale.op 2 2 ≠ 2*2) e

theorem odd_powers (k : Nat) : 2 * oddScale.count 2 k = 3^k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hp := Nat.pow_pos (n := k) (by decide : 0 < 3)
    change 2 * oddOp (oddScale.count 2 k) 2 = 3^(k+1) + 1
    rw [Nat.pow_succ]
    unfold oddOp
    simp only [show 2-1 = 1 by decide, Nat.mul_one]
    omega

end R2D.Addendum256
