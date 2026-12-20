import R2DPartI.Realization

/-!
# A conditional uniqueness theorem for counting compatible continuations

Fix a complete comparison with one native alternative at its base.
The input n counts compatible extensions. The answer F n counts units.
This is a restricted candidate model. Cardinality alone determines the
answer, an empty family contributes zero, a single extension contributes
one, counts are integral and monotone, and independent choices multiply.
The sole size bound is F 2 ≤ 2. No assumption about actual repetition
frequencies is built into recursive replacement here.
-/
set_option autoImplicit false
namespace R2D.PartI.CountRules

structure Rule (F : ℕ → ℕ) : Prop where
  empty : F 0 = 0
  unit : F 1 = 1
  mono : Monotone F
  product : ∀ n m, F (n*m) = F n * F m
  binary : F 2 ≤ 2

def once (n : ℕ) : ℕ := if n = 0 then 0 else 1

variable {F : ℕ → ℕ}

theorem once_rule : Rule once := by
  refine ⟨rfl,rfl,?_,?_,by decide⟩
  · intro a b h
    unfold once
    split <;> split <;> omega
  · intro n m
    by_cases hn : n = 0 <;> by_cases hm : m = 0 <;> simp [once,hn,hm]

theorem every_rule : Rule id :=
  ⟨rfl,rfl,monotone_id,fun _ _ => rfl,le_rfl⟩

theorem Rule.positive (h : Rule F) {n : ℕ} (hn : 0 < n) : 0 < F n :=
  calc
    0 < 1 := by decide
    _ = F 1 := h.unit.symm
    _ ≤ F n := h.mono hn

theorem Rule.power (h : Rule F) (n k : ℕ) : F (n^k) = (F n)^k := by
  induction k with
  | zero => simp [h.unit]
  | succ k ih => rw [pow_succ, h.product, ih, pow_succ]

/-- Binary indifference propagates to every nonempty extension family. -/
theorem binary_once (h : Rule F) (two : F 2 = 1) : F = once := by
  funext n
  by_cases z : n = 0
  · subst n
    exact h.empty
  have le := h.mono (Nat.lt_two_pow_self (n := n)).le
  rw [h.power, two, one_pow] at le
  exact le_antisymm (by simpa [once,z]) (by simpa [once,z] using h.positive (Nat.pos_of_ne_zero z))

/-- An elementary estimate to amplify a strict integral difference. -/
private theorem grows (a k : ℕ) : (a+k) * a^k ≤ a * (a+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ← mul_assoc a ((a+1)^k)]
    refine le_trans ?_ (Nat.mul_le_mul_right (a+1) ih)
    have e : (a + (k+1)) * a ≤ (a+k) * (a+1) := by nlinarith
    convert Nat.mul_le_mul_right (a^k) e using 1 <;> ring

private theorem doubles {a b : ℕ} (ha : 0 < a) (lt : a < b) :
    2 * a ^ a ≤ b ^ a := by
  refine le_trans ?_ (Nat.pow_le_pow_left lt a)
  apply Nat.le_of_mul_le_mul_left _ ha
  convert grows a a using 1
  ring

/-- Comparing with adjacent powers of two bounds both ratios at
every independent product depth by a strict factor of two. -/
private theorem compare_powers (h : Rule F) (two : F 2 = 2)
    {n : ℕ} (hn : 0 < n) (k : ℕ) :
    n^k < 2 * (F n)^k ∧ (F n)^k < 2 * n^k := by
  have p : 0 < n^k := pow_pos hn k
  have q := Nat.log2_self_le p.ne'
  have r := Nat.lt_log2_self (n := n^k)
  have fq := h.mono q
  have fr := h.mono r.le
  rw [h.power, two, h.power] at fq
  rw [h.power, h.power, two] at fr
  rw [pow_succ, mul_comm] at r fr
  refine ⟨lt_of_lt_of_le r (Nat.mul_le_mul_left 2 fq), ?_⟩
  -- At equality with the lower power of two, F is fixed by the product law.
  by_cases eq : n^k = 2^(n^k).log2
  · have exactPower := congrArg F eq
    rw [h.power, h.power, two] at exactPower
    omega
  · omega

theorem binary_every (h : Rule F) (two : F 2 = 2) : F = id := by
  funext n
  change F n = n
  by_cases z : n = 0
  · exact z ▸ h.empty
  have p := Nat.pos_of_ne_zero z
  rcases lt_trichotomy (F n) n with lt | e | gt
  · exact False.elim (not_le_of_gt (compare_powers h two p (F n)).1 (doubles (h.positive p) lt))
  · exact e
  · exact False.elim (not_le_of_gt (compare_powers h two p n).2 (doubles p gt))

/-- Exactly two rules; those rules already disagree on two choices. -/
theorem classification : Rule F ↔ F = once ∨ F = id := by
  constructor
  · intro h
    have p := h.positive (show 0 < 2 by decide)
    have q := h.binary
    rcases (show F 2 = 1 ∨ F 2 = 2 by omega) with u|v
    · exact Or.inl (binary_once h u)
    · exact Or.inr (binary_every h v)
  · rintro (rfl|rfl)
    · exact once_rule
    · exact every_rule

/-- A single test at any nontrivial arity selects the rule. -/
theorem split_iff (h : Rule F) {m : ℕ} (hm : 1 < m) :
    (F m = 1 ↔ F = once) ∧ (F m = m ↔ F = id) := by
  have z : m ≠ 0 := by omega
  have ne : once ≠ (id : ℕ → ℕ) := fun e =>
    (by have t := congrFun e 2; exact (by decide : once 2 ≠ id 2) t)
  rcases classification.mp h with rfl | rfl
  · simp [once, z, ne, hm.ne]
  · simp [ne.symm, hm.ne']

/-- Without the binary bound, even the square satisfies the other rules. -/
theorem square :
    let f := fun n : ℕ => n*n
    f 0 = 0 ∧ f 1 = 1 ∧ Monotone f ∧ (∀ a b, f (a*b) = f a*f b) ∧ 2 < f 2 := by
  exact ⟨rfl,rfl,fun _ _ h => Nat.mul_le_mul h h,fun _ _ => by dsimp; ring,by decide⟩

/-- Capping a count at two drops the independent-product property. -/
theorem cap :
    let f := fun n : ℕ => min n 2
    f 0 = 0 ∧ f 1 = 1 ∧ Monotone f ∧ f 2 ≤ 2 ∧ f (2*2) ≠ f 2 * f 2 := by
  exact ⟨rfl,rfl,fun _ _ h => min_le_min h le_rfl,by decide,by decide⟩

end R2D.PartI.CountRules
