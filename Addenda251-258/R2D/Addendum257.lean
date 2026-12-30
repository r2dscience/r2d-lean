import Std

/-!
# Addendum 257 — The Enclosing Origin of the Arithmetic Reference

This file separates order-theoretic endpoint recovery, actual counts on
rational grids, and the finite error bound for clipped log readings.
All carrier assumptions are local hypotheses of theorems.
-/

namespace R2D.Addendum257

/-- The positive scale operations needed for the argument. No zero belongs here. -/
structure Axis (A : Type) [LE A] [Mul A] [Div A] : Prop where
  comm : ∀ a b : A, a * b = b * a
  assoc : ∀ a b c : A, a * b * c = a * (b * c)
  cancel : ∀ a b c : A, a * c = b * c → a = b
  undo : ∀ a b : A, a / b * b = a
  anti : ∀ a b : A, a ≤ b → b ≤ a → a = b
  flip : ∀ a b c : A, a ≤ b → c / b ≤ c / a

section
variable {A : Type} [LE A] [Mul A] [Div A]

def Infimum (P : A → Prop) (l : A) : Prop :=
  (∀ q, P q → l ≤ q) ∧ ∀ b, (∀ q, P q → b ≤ q) → b ≤ l

def Supremum (P : A → Prop) (u : A) : Prop :=
  (∀ q, P q → q ≤ u) ∧ ∀ b, (∀ q, P q → q ≤ b) → u ≤ b

variable (G : Axis A)
include G

theorem reflection_involutive (a b : A) : a / (a / b) = b := by
  apply G.cancel _ _ (a / b)
  rw [G.undo, G.comm b, G.undo]

theorem reflected_first (x y q : A) : x * (y/x/q) = y/q := by
  apply G.cancel _ _ q
  rw [G.assoc, G.undo, G.comm x, G.undo, G.undo]

theorem reflected_second (x y q : A) : y/(y/x/q) = x*q := by
  apply G.cancel _ _ (y/x/q)
  rw [G.undo, G.comm x, G.assoc, reflected_first G, G.comm q, G.undo]

/-- A lower endpoint and an upper endpoint must be each other's reflection.
Neither connectedness of the success set nor attainment is needed. -/
theorem endpoint_product {P : A → Prop} {l u r : A}
    (closed : ∀ q, P q → P (r/q)) (hl : Infimum P l) (hu : Supremum P u) :
    l * u = r := by
  have hup : u ≤ r/l := by
    apply hu.2
    intro q hq
    have b := G.flip _ _ r (hl.1 _ (closed q hq))
    rw [reflection_involutive G] at b
    exact b
  have hlo : r/u ≤ l := by
    apply hl.2
    intro q hq
    have b := G.flip _ _ r (hu.1 _ (closed q hq))
    rw [reflection_involutive G] at b
    exact b
  have h := G.flip _ _ r hlo
  rw [reflection_involutive G] at h
  rw [G.anti _ _ hup h, G.comm, G.undo]

/-- Derive the reflection law from one symmetric report on the two states. -/
theorem recover_ratio (P : A → A → Prop) (symm : ∀ a b, P a b → P b a)
    {x y l u : A} (hl : Infimum (fun q => P (x*q) (y/q)) l)
    (hu : Supremum (fun q => P (x*q) (y/q)) u) : l * u = y/x := by
  refine endpoint_product G ?_ hl hu
  intro q h
  change P (x*(y/x/q)) (y/(y/x/q))
  rw [reflected_first G, reflected_second G]
  exact symm _ _ h

theorem balance_factor (x y q : A) : x*q = y/q ↔ q*q = y/x := by
  constructor
  · intro h
    apply G.cancel _ _ x
    rw [G.comm _ x, ← G.assoc, h, G.undo, G.undo]
  · intro h
    apply G.cancel _ _ q
    rw [G.assoc, h, G.comm x, G.undo, G.undo]

theorem common_rescale (x y c : A) : (y*c)/(x*c) = y/x := by
  apply G.cancel _ _ (x*c)
  rw [G.undo, ← G.assoc, G.undo]

theorem balance_square {x y q : A} (h : x*q = y/q) : (x*q)*(x*q) = x*y := by
  have t := (balance_factor G _ _ _).mp h
  rw [G.assoc, ← G.assoc q x, G.comm q x, G.assoc x q q, t, G.comm x (y/x), G.undo]

theorem inverse_region (P : A → Prop) (r q : A)
    (symm : ∀ a, P a → P (r/a)) : P q ↔ P (r/q) := by
  constructor
  · exact symm _
  · intro h
    have h' := symm _ h
    rwa [reflection_involutive G] at h'

/-- A single marked exchange on the multiplicative orbit fixes the reflection,
including the equation characterizing any fixed point. -/
theorem marked_exchange (S : A → A) (rev : ∀ x q, S (x*q) = S x / q)
    {a b : A} (pair : S a = b) (x : A) :
    S x = (a*b)/x ∧ S (S x) = x ∧ (S x = x ↔ x*x = a*b) := by
  have form (z : A) : S z = (a*b)/z := by
    have h := rev a (z/a)
    rw [G.comm a, G.undo, pair] at h
    apply G.cancel _ _ z
    rw [G.undo, h]
    calc
      _ = b/(z/a) * (z/a*a) := by rw [G.undo]
      _ = a*b := by rw [← G.assoc, G.undo, G.comm]
  refine ⟨form x, ?_, ?_⟩
  · rw [form (S x), form x, reflection_involutive G]
  · rw [form x]
    constructor
    · intro eq
      have hx := G.undo (a*b) x
      rwa [eq] at hx
    · intro eq
      apply G.cancel _ _ x
      rw [G.undo, eq]


end

/-- Count positions strictly inside a natural endpoint interval. -/
def openCount (lo hi : Nat) : Nat :=
  (List.range hi).countP (fun j => decide (lo < j))

theorem count_formula (lo hi : Nat) : openCount lo hi = hi - 1 - lo := by
  unfold openCount
  induction hi with
  | zero => simp
  | succ hi ih =>
    rw [List.range_succ, List.countP_append, ih]
    by_cases h : lo < hi <;> simp [h] <;> omega

/-- For 1 < q < k, forward returns have m < j < k*m. -/
def forward (k m : Nat) := openCount m (k*m)

/-- The reverse comparison 1 < m/j < k is j < m and m < k*j. -/
def reverse (k m : Nat) :=
  (List.range m).countP (fun j => decide (m < k*j))

theorem reverse_formula {k : Nat} (hk : 1 < k) (m : Nat) :
    reverse k m = m - 1 - m/k := by
  have h : reverse k m = openCount (m/k) m := by
    apply List.countP_congr
    intro j _
    simp only [decide_eq_true_eq, Nat.div_lt_iff_lt_mul (show 0 < k by omega), Nat.mul_comm j k]
  rw [h, count_formula]

theorem reverse_lower {k m : Nat} (hk : 1 < k) : m ≤ 2 * (reverse k m + 1) := by
  have t := Nat.div_le_div_left (a := m) (show 2 ≤ k by omega) (by decide : 0 < 2)
  rw [reverse_formula hk]
  omega

theorem count_identity {k m : Nat} (hk : 1 < k) (hm : 0 < m) :
    forward k m + m % k + 1 = k * reverse k m + k := by
  have h := Nat.mul_lt_mul_of_pos_right hk hm
  rw [Nat.one_mul] at h
  have d := Nat.div_lt_self hm hk
  have hsub : reverse k m + 1 + m/k = m := by
    rw [reverse_formula hk]
    omega
  have ht := congrArg (fun a => k*a) hsub
  simp only [Nat.mul_add, Nat.mul_one] at ht
  have hr := Nat.mod_add_div m k
  unfold forward
  rw [count_formula]
  omega

/-- Exact endpoint error for all positive m. -/
theorem counts_close {k m : Nat} (hk : 1 < k) (hm : 0 < m) :
    k * reverse k m ≤ forward k m ∧ forward k m < k * reverse k m + k := by
  have h := count_identity hk hm
  have r := Nat.mod_lt m (show 0 < k by omega)
  omega

/-- Cross-multiplied limit. For accuracy 1/e, the threshold 2(ek+1)
guarantees a positive denominator and error strictly below 1/e. -/
theorem directed_limit {k : Nat} (hk : 1 < k) (e : Nat) (he : 0 < e) :
    ∀ m, 2*(e*k+1) ≤ m → 0 < reverse k m ∧ k * reverse k m ≤ forward k m ∧
      e * (forward k m - k * reverse k m) < reverse k m := by
  intro m hm
  have h := counts_close hk (show 0 < m by omega)
  have h' := Nat.mul_lt_mul_of_pos_left
    (show forward k m - k * reverse k m < k by omega) he
  have low := reverse_lower (m := m) hk
  omega

/-- Finite log-error bound on any integer grid. All log readings and
error bounds may be rescaled together. -/
theorem clipped_loss (t u a b lo hi : Int)
    (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi) :
    let d := (min 0 (t+u) + a) - (min 0 (t-u) + b) - u;
    -(↑(t.natAbs) + hi - lo) ≤ d ∧ d ≤ ↑(t.natAbs) + hi - lo := by
  simp only [Int.min_def]
  split <;> split <;> omega

/-- Reversal of shifts forces a reflection about the marked midpoint. -/
theorem marked_reversal (S : Int → Int) (h : ∀ x y, S (x+y) = S x - y)
    {a b : Int} (pair : S a = b) (x : Int) :
    S x = a+b-x ∧ S (S x) = x ∧ (S x = x ↔ 2*x = a+b) := by
  have H (z : Int) : S z = a+b-z := by
    have h' := h a (z-a)
    rw [pair, show a+(z-a) = z by omega] at h'
    omega
  rw [H (S x), H x]
  omega

end R2D.Addendum257
