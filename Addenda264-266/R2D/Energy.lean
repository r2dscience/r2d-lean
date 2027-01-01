import R2D.A265

/-!
# 265. The additive representation

The target of the logarithm is an arbitrary additive abelian group with
integer scaling. The hypotheses record the laws of the target and the
logarithm, so the proof is independent of a real analysis library. The
logarithm may be changed without changing the counting argument.
-/

namespace R2D.A265

open Count Ratio

/-- An additive scale for positive rational weights. `times k u` means
the integer multiple k of u. The first four laws give the abelian group,
the next four the integer action, and the final two the logarithm. -/
structure LogScale (A : Type) [Add A] [Zero A] [Neg A] where
  times : Int → A → A
  log : Ratio → A
  assoc : ∀ a b c : A, (a + b) + c = a + (b + c)
  comm : ∀ a b : A, a + b = b + a
  zero : ∀ a : A, a + 0 = a
  neg : ∀ a : A, a + -a = 0
  times_sum : ∀ (m : Int) (a b : A), times m (a + b) = times m a + times m b
  add_times : ∀ (m n : Int) (a : A), times (m + n) a = times m a + times n a
  mul_times : ∀ (m n : Int) (a : A), times (m * n) a = times m (times n a)
  one_times : ∀ a : A, times 1 a = a
  respects : ∀ {u v}, Same u v → log u = log v
  product : ∀ u v, log (u.mul v) = log u + log v

namespace LogScale

variable {A : Type} [Add A] [Zero A] [Neg A] (L : LogScale A)

include L in
/-- Idempotent addition in a group can hold only at zero. -/
theorem idempotent_zero (u : A) (h : u + u = u) : u = 0 := by
  calc
    u = u + (u + -u) := by rw [L.neg, L.zero]
    _ = (u + u) + -u := (L.assoc u u (-u)).symm
    _ = 0 := by rw [h, L.neg]

theorem times_zero (u : A) : L.times 0 u = 0 := by
  apply L.idempotent_zero
  rw [← L.add_times, Int.zero_add]

theorem log_one : L.log one = 0 := by
  apply L.idempotent_zero
  rw [← L.product]
  exact L.respects (unit_left _)

/-- Derive the logarithm of a natural power from multiplicativity. -/
theorem log_power (u : Ratio) (n : Nat) :
    L.log (u.power n) = L.times (n : Int) (L.log u) := by
  induction n with
  | zero =>
    have h : Same (u.power 0) one := by simp [Same, power, one]
    rw [L.respects h, L.log_one, Int.ofNat_zero, L.times_zero]
  | succ n ih =>
    have h : Same (u.power (n+1)) ((u.power n).mul u) := by
      simp only [Same, power, mul, Nat.pow_succ]
    rw [L.respects h, L.product, ih, Int.ofNat_succ, L.add_times, L.one_times]

theorem collect (u v : A) (x y : Int) :
    L.times (-2 * x) u + L.times (y - 6 * x) v =
    L.times y v + L.times (-2 * x) (u + L.times 3 v) := by
  have h : y - 6 * x = y + -2 * x * 3 := by omega
  rw [h, L.add_times, L.mul_times (-2*x) 3, L.times_sum]
  rw [← L.assoc, L.comm (L.times (-2*x) u), L.assoc]

/-- The additive Ising identity from positive counts. For the partition
s (marked) and t (unmarked), let N be its site count, M its edge count.
Four times the log relative count is the sum of
  (bondSum − M) times log b
and
  −2 (spinSum − N) times log (a b³).
The normalization is the all-unmarked configuration. -/
theorem ising {V : Type} (G : Geometry V) (c : Count V) (loc : c.Local G)
    (a b : Ratio) (ha : ∀ i, Same (c.site i) a)
    (hb : ∀ i j, G.edge i j = true → Same (c.cross i j []) b)
    (s t : List V) (hs : (s ++ t).Nodup)
    (hd : ∀ i, i ∈ s → degreeIn G i (s ++ t) = 6) :
    L.times 4 (L.log (c.relative s)) =
      L.times (bondSum G s t - edgeCount G (s ++ t)) (L.log b) +
      L.times (-2 * (spinSum s t - (s ++ t).length)) (L.log (a.mul (b.power 3))) := by
  have hsubset : s.Nodup := hs.sublist (List.sublist_append_left s t)
  have h := c.uniform_factorization loc a b ha hb s hsubset
  have hcoeff := spin_coefficients G s t hd
  rw [L.respects h, L.product, L.log_power, L.log_power, L.times_sum,
      ← L.mul_times, ← L.mul_times, hcoeff.1, hcoeff.2, L.product, L.log_power]
  exact L.collect _ _ _ _

end LogScale
end R2D.A265
