/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
Ordering and calibration in additive coordinates. The order and addition
laws are hypotheses on a coordinate domain, as are the Archimedean and
division properties below. The argument requires neither a real-number
library nor an implementation of the logarithm.
-/
namespace R2D229.Calibration

structure Scale (V : Type) where
  zero : V
  add : V → V → V
  lt : V → V → Prop
  right_zero : ∀ x, add x zero = x
  comm : ∀ x y, add x y = add y x
  assoc : ∀ x y z, add (add x y) z = add x (add y z)
  tri : ∀ x y, lt x y ∨ x = y ∨ lt y x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  asymm : ∀ {x y}, lt x y → lt y x → False
  translate : ∀ x y z, lt (add x y) (add x z) ↔ lt y z
  difference : ∀ x y, lt x y → ∃ d, lt zero d ∧ y = add x d

variable {H V : Type} (s : Scale V)

def rep : Nat → V → V
  | 0, _ => s.zero
  | n+1, a => s.add (rep n a) a

def Archimedean : Prop :=
  ∀ d z, s.lt s.zero d → ∃ k : Nat, 0 < k ∧ s.lt z (rep s k d)

def Divisible : Prop :=
  ∀ p : Nat, 0 < p → ∀ x, ∃ a, rep s p a = x

theorem one_rep (a : V) : rep s 1 a = a := by
  rw [rep, rep, s.comm, s.right_zero]

theorem rep_zero (m : Nat) : rep s m s.zero = s.zero := by
  induction m with
  | zero => rfl
  | succ m ih => rw [rep, ih, s.right_zero]

theorem add_reps (m n : Nat) (a : V) :
    rep s (m+n) a = s.add (rep s m a) (rep s n a) := by
  induction n with
  | zero => rw [Nat.add_zero, rep, s.right_zero]
  | succ n ih => rw [Nat.add_succ, rep, ih, s.assoc, rep]

theorem mul_reps (m n : Nat) (a : V) :
    rep s (m*n) a = rep s m (rep s n a) := by
  induction m with
  | zero => rw [Nat.zero_mul, rep, rep]
  | succ m ih => rw [Nat.succ_mul, add_reps, ih, rep]

theorem rep_sum (m : Nat) (a b : V) :
    rep s m (s.add a b) = s.add (rep s m a) (rep s m b) := by
  induction m with
  | zero => rw [rep, rep, rep, s.right_zero]
  | succ m ih =>
    rw [rep, ih, rep, rep, s.assoc, s.assoc, ← s.assoc (rep s m b),
      s.comm (rep s m b) a, s.assoc a]

theorem rep_lt {m : Nat} (hm : 0 < m) {a b : V} (h : s.lt a b) :
    s.lt (rep s m a) (rep s m b) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa [one_rep] using h
    | succ n =>
      have h' := ih (Nat.succ_pos n)
      rw [rep, rep]
      have r := (s.translate b _ _).mpr h'
      rw [s.comm b _, s.comm b _] at r
      exact s.trans ((s.translate _ _ _).mpr h) r

theorem rep_inj {m : Nat} (hm : 0 < m) {a b : V}
    (e : rep s m a = rep s m b) : a = b := by
  rcases s.tri a b with lt | eq | gt
  · have bad := rep_lt s hm lt
    rw [e] at bad
    exact False.elim (s.asymm bad bad)
  · exact eq
  · have bad := rep_lt s hm gt
    rw [e] at bad
    exact False.elim (s.asymm bad bad)

theorem positive_rate {p : Nat} (hp : 0 < p) {a : V}
    (pos : s.lt s.zero (rep s p a)) : s.lt s.zero a := by
  rcases s.tri s.zero a with lt | eq | gt
  · exact lt
  · rw [← eq, rep_zero] at pos
    exact False.elim (s.asymm pos pos)
  · have bad := rep_lt s hp gt
    rw [rep_zero] at bad
    exact False.elim (s.asymm bad pos)

theorem ordered_multiples {a : V} (ha : s.lt s.zero a) {m n : Nat} (h : m < n) :
    s.lt (rep s m a) (rep s n a) := by
  have pos := rep_lt s (by omega : 0 < n-m) ha
  rw [rep_zero] at pos
  have e := (s.translate (rep s m a) _ _).mpr pos
  rwa [s.right_zero, ← add_reps, show m + (n-m) = n by omega] at e

-- No larger average increment can belong to the first passage.
theorem exclude_larger (arch : Archimedean s) {p q : Nat} (hq : 0 < q)
    {u v : V} (ordered : ∀ m n : Nat, 0 < m → 0 < n →
      m*p < n*q → s.lt (rep s m u) (rep s n v)) :
    ¬ s.lt (rep s p v) (rep s q u) := by
  intro gap
  obtain ⟨d, hd, delta⟩ := s.difference _ _ gap
  obtain ⟨k, hk, high⟩ := arch d v hd
  have less : k*q*p < (k*p+1)*q := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_right_comm k q p]
    omega
  have low := ordered (k*q) (k*p+1) (Nat.mul_pos hk hq)
    (Nat.succ_pos _) less
  rw [mul_reps, rep, mul_reps, delta, rep_sum, s.translate] at low
  exact s.asymm low high

def Repeats (N : H → Nat) (L : H → V) : Prop :=
  ∀ x : H, ∀ m : Nat, 0 < m → ∃ y : H, N y = m * N x ∧ L y = rep s m (L x)

theorem repeats_of_join (N : H → Nat) (L : H → V) (join : H → H → H)
    (addN : ∀ x y, N (join x y) = N x + N y)
    (addL : ∀ x y, L (join x y) = s.add (L x) (L y)) : Repeats s N L := by
  intro x m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : 0 < m
    · obtain ⟨y, hn, hl⟩ := ih h
      exact ⟨join y x, by rw [addN, hn, Nat.succ_mul], by rw [addL, hl, rep]⟩
    · have e : m = 0 := by omega
      exact ⟨x, by rw [e, Nat.one_mul], by rw [e, one_rep]⟩

theorem order_iff_calibration (arch : Archimedean s) (divides : Divisible s)
    (N : H → Nat) (L : H → V) (anchor : H)
    (positive : ∀ x, 0 < N x) (repeatable : Repeats s N L) :
    (∀ x y, N x < N y → s.lt (L x) (L y)) ↔
      ∃ a, s.lt s.zero a ∧ ∀ x, L x = rep s (N x) a := by
  constructor
  · intro order
    have compare (x y : H) (m n : Nat) (hm : 0 < m) (hn : 0 < n)
        (less : m*N x < n*N y) : s.lt (rep s m (L x)) (rep s n (L y)) := by
      obtain ⟨u, nu, lu⟩ := repeatable x m hm
      obtain ⟨v, nv, lv⟩ := repeatable y n hn
      rw [← lu, ← lv]
      exact order u v (by rwa [nu, nv])
    have larger (x y : H) :=
      exclude_larger s arch (positive y) (compare x y)
    have cross (x y : H) : rep s (N x) (L y) = rep s (N y) (L x) := by
      rcases s.tri (rep s (N x) (L y)) (rep s (N y) (L x)) with lt | eq | gt
      · exact False.elim (larger x y lt)
      · exact eq
      · exact False.elim (larger y x gt)
    have pos : s.lt s.zero (L anchor) := by
      have step := compare anchor anchor 1 2 (by decide) (by decide)
        (by have := positive anchor; omega)
      apply (s.translate (L anchor) _ _).mp
      rw [s.right_zero]
      rwa [show rep s 2 (L anchor) = s.add (rep s 1 (L anchor)) (L anchor) by rfl, one_rep] at step
    obtain ⟨a, ha⟩ := divides _ (positive anchor) (L anchor)
    refine ⟨a, positive_rate s (positive anchor) (by rwa [ha]), ?_⟩
    intro x
    apply rep_inj s (positive anchor)
    rw [cross anchor x, ← ha, ← mul_reps, ← mul_reps, Nat.mul_comm]
  · rintro ⟨a, pos, eq⟩ x y lt
    rw [eq, eq y]
    exact ordered_multiples s pos lt

-- The two-factor example separates exact counting from strict ordering.
theorem three_odd (b : Nat) : 3^b % 2 = 1 := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.pow_succ]; omega

theorem product_unique {a b c d : Nat} (e : 2^a * 3^b = 2^c * 3^d) :
    a = c ∧ b = d := by
  induction a generalizing c with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul] at e
    cases c with
    | zero =>
      rw [Nat.pow_zero, Nat.one_mul] at e
      have u := Nat.pow_lt_pow_iff_right (by decide : 1 < 3) (n := b) (m := d)
      have v := Nat.pow_lt_pow_iff_right (by decide : 1 < 3) (n := d) (m := b)
      omega
    | succ c =>
      rw [Nat.pow_succ, Nat.mul_comm (2^c) 2, Nat.mul_assoc] at e
      have := three_odd b
      omega
  | succ a ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2^a) 2, Nat.mul_assoc] at e
    cases c with
    | zero =>
      rw [Nat.pow_zero, Nat.one_mul] at e
      have := three_odd d
      omega
    | succ c =>
      rw [Nat.pow_succ, Nat.mul_comm (2^c) 2, Nat.mul_assoc 2 (2^c)] at e
      obtain ⟨ac, bd⟩ := ih (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) e)
      exact ⟨congrArg Nat.succ ac, bd⟩

theorem exact_without_order :
    (∀ a b c d : Nat, 2^a * 3^b = 2^c * 3^d → a+b = c+d) ∧
    (∃ a b c d : Nat, a+b < c+d ∧ 2^a * 3^b > 2^c * 3^d) := by
  constructor
  · intro a b c d e
    obtain ⟨ac, bd⟩ := product_unique e
    rw [ac, bd]
  · exact ⟨0, 2, 3, 0, by decide⟩

end R2D229.Calibration
