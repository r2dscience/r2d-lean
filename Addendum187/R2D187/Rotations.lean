import Mathlib.Data.Nat.Totient
import Mathlib.Data.Fintype.BigOperators

/-!
# Addendum 187, §187.2. Periods and relative rotations

A reduced turn is represented by its numerator modulo the denominator.
For instance, at denominator five the signed numerators −1 and −2 are
represented by 4 and 3. Index 0 is the first attachment.
-/

namespace R2D187

/-- One relative rotation. The satellite applications use denominators at least two. -/
abbrev Rotation (q : ℕ) := {r : Fin q // Nat.Coprime r.val q}

/-- Counting reduced residues gives the totient without assuming the denominator is prime. -/
theorem card_rotation (q : ℕ) : Fintype.card (Rotation q) = Nat.totient q := by
  let e : Rotation q ≃ {m : ℕ // m < q ∧ q.Coprime m} :=
    { toFun := fun r => ⟨r.val.val, r.val.isLt, r.property.symm⟩
      invFun := fun m => ⟨⟨m.val, m.property.1⟩, m.property.2.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.totient_eq_card_lt_and_coprime, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr e

/-- The turn 1/q, including the sole choice at q = 2. -/
def unitRotation {q : ℕ} (h : 2 ≤ q) : Rotation q :=
  ⟨⟨1, h⟩, Nat.coprime_one_left q⟩

/-- A pair of choices given by 1/q and −1/q. -/
def signRotation {q : ℕ} (h : 2 < q) (s : Bool) : Rotation q :=
  if s then ⟨⟨q - 1, by omega⟩, (Nat.coprime_self_sub_left (by omega)).2 (Nat.coprime_one_left q)⟩
  else unitRotation h.le

/-- The two signs remain distinct for every denominator above two. -/
theorem signRotation_injective {q : ℕ} (h : 2 < q) : Function.Injective (signRotation h) := by
  intro s t hst
  have e := congrArg (fun r : Rotation q => r.val.val) hst
  cases s <;> cases t <;> first | rfl | (simp [signRotation, unitRotation] at e; omega)

/-- The period after k attachments, starting from period one. -/
def period (q : ℕ → ℕ) (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, q i

/-- Multiplying by the next denominator is the period update. -/
theorem period_succ (q : ℕ → ℕ) (k : ℕ) :
    period q (k + 1) = period q k * q k :=
  Finset.prod_range_succ q k

/-- Equation (187.2), first identity, from the component period update. -/
theorem period_product {q P : ℕ → ℕ} (base : P 0 = 1)
    (step : ∀ k, P (k + 1) = q k * P k) (k : ℕ) :
    P k = period q k := by
  induction k with
  | zero => simpa [period] using base
  | succ k ih => rw [step, period_succ, ih, Nat.mul_comm]

/-- Equation (187.2), second identity. At index i one chooses relative
    to the previously selected parent. -/
theorem card_rotation_prefix (q : ℕ → ℕ) (k : ℕ) :
    Fintype.card ((i : Fin k) → Rotation (q i.val)) =
      ∏ i ∈ Finset.range k, Nat.totient (q i) := by
  rw [Fintype.card_pi]
  simp_rw [card_rotation]
  exact Fin.prod_univ_eq_prod_range (fun i => Nat.totient (q i)) k

/-- Consecutive periods recover the corresponding denominator. -/
theorem period_quotient {q : ℕ → ℕ} (h : ∀ i, 2 ≤ q i) (k : ℕ) :
    period q (k + 1) / period q k = q k := by
  have hp : 0 < period q k :=
    Finset.prod_pos fun i _ => lt_of_lt_of_le (by decide : 0 < 2) (h i)
  rw [period_succ, Nat.mul_div_cancel_left _ hp]

/-- Two valid schedules with the same complete period record are identical. -/
theorem period_injective {q q' : ℕ → ℕ} (h : ∀ i, 2 ≤ q i) (h' : ∀ i, 2 ≤ q' i)
    (heq : period q = period q') : q = q' := by
  funext k
  calc
    q k = period q (k + 1) / period q k := (period_quotient h k).symm
    _ = period q' (k + 1) / period q' k := by rw [heq]
    _ = q' k := period_quotient h' k

/-- The action of one parent return on the cyclically ordered labels. -/
def advance {q : ℕ} (r : Rotation q) (x : Fin q) : Fin q :=
  ⟨(x.val + r.val.val) % q, Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩

/-- The k-th label in the orbit of x. -/
theorem advance_iterate {q : ℕ} (r : Rotation q) (x : Fin q) (k : ℕ) :
    ((advance r)^[k] x).val = (x.val + k * r.val.val) % q := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (((advance r)^[k] x).val + r.val.val) % q = _
    rw [ih, Nat.mod_add_mod, Nat.succ_mul, Nat.add_assoc]

/-- A label returns exactly at multiples of the denominator. -/
theorem advance_return_iff {q : ℕ} (r : Rotation q) (x : Fin q) (k : ℕ) :
    (advance r)^[k] x = x ↔ q ∣ k := by
  rw [Fin.ext_iff, advance_iterate, ← r.property.symm.dvd_mul_right, ← Nat.modEq_zero_iff_dvd]
  have aux : (x.val + 0) % q = x.val := by rw [Nat.add_zero, Nat.mod_eq_of_lt x.isLt]
  constructor
  · intro he
    apply Nat.ModEq.add_left_cancel' x.val
    exact he.trans aux.symm
  · intro he
    exact Eq.trans (he.add_left x.val) aux

/-- In particular the first positive return is q for every allowed numerator. -/
theorem advance_minimal_period {q : ℕ} (r : Rotation q) (x : Fin q) :
    Function.minimalPeriod (advance r) x = q := by
  apply Nat.dvd_antisymm
  · exact Function.IsPeriodicPt.minimalPeriod_dvd
      ((advance_return_iff r x q).mpr (dvd_refl q))
  · exact (advance_return_iff r x _).mp (Function.isPeriodicPt_minimalPeriod (advance r) x)

end R2D187
