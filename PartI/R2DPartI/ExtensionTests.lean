import R2DPartI.Occupied

/-!
# Minimal extension comparisons for a fixed occurrence record

Take two nonempty native classes, with the same repetition profile
throughout the experiment. Each repetition pairs with all extensions of
its own native alternative. First take productive restriction to be absent.
At the constant profile the condition below is exact P1. At other positive
profiles it is precisely the joint P1 and P2 prediction for occupied slots.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace R2D.PartI.ExtensionTests

variable {X Y : Type} [Fintype X] [Fintype Y]

def slots (w a : X → ℕ) := ∑ x, w x * a x

/-- Raw cross products make this a count test, with no log convention at zero. -/
def Agrees (w : X → ℕ) (v : Y → ℕ) (a : X → ℕ) (b : Y → ℕ) : Prop :=
  slots w a * (∑ y, b y) = slots v b * (∑ x, a x)

def one (_x : X) : ℕ := 1
def extra (z x : X) : ℕ := 1 + if x = z then 1 else 0

def Common (w : X → ℕ) (v : Y → ℕ) : Prop :=
  ∃ n : ℕ, (∀ x, w x = n) ∧ (∀ y, v y = n)

/-- Only one alternative at a time receives one extra extension.
One reference in each class can be left untouched. -/
def Checks (w : X → ℕ) (v : Y → ℕ) (x₀ : X) (y₀ : Y) : Prop :=
  Agrees w v one one ∧
  (∀ x, x ≠ x₀ → Agrees w v (extra x) one) ∧
  (∀ y, y ≠ y₀ → Agrees w v one (extra y))

variable (w : X → ℕ) (v : Y → ℕ)

theorem base : Agrees w v one one ↔
    (∑ x, w x) * Fintype.card Y = (∑ y, v y) * Fintype.card X := by
  simp [Agrees, slots, one]

theorem added (z : X) : slots w (extra z) = (∑ x, w x) + w z := by
  simp [slots, extra, mul_add, sum_add_distrib]

theorem response (h : Agrees w v one one) (z : X) :
    Agrees w v (extra z) one ↔ w z * Fintype.card Y = ∑ y, v y := by
  have eb : ∑ x, extra z x = Fintype.card X + 1 := by
    simp [extra, sum_add_distrib]
  rw [Agrees, added, eb]
  have q := (base w v).mp h
  simp only [one, slots, mul_one, sum_const, card_univ, smul_eq_mul, add_mul, mul_add, q,
    Nat.add_right_inj]

theorem one_side (x₀ : X) (h : Agrees w v one one)
    (step : ∀ x, x ≠ x₀ → Agrees w v (extra x) one) :
    ∀ x, w x * Fintype.card Y = ∑ y, v y := by
  have rest : ∀ x, x ≠ x₀ → w x * Fintype.card Y = ∑ y, v y :=
    fun x hx => (response w v h x).mp (step x hx)
  have totals : (∑ x, w x * Fintype.card Y) = ∑ _ : X, (∑ y, v y) := by
    rw [← sum_mul, (base w v).mp h, sum_const, card_univ, smul_eq_mul, mul_comm]
  have tail : (∑ x ∈ univ.erase x₀, w x * Fintype.card Y) =
      ∑ _ ∈ univ.erase x₀, (∑ y, v y) :=
    sum_congr rfl fun x hx => rest x (mem_erase.mp hx).1
  intro x
  by_cases hz : x = x₀
  · subst x
    rw [← add_sum_erase _ _ (mem_univ x₀), ← add_sum_erase _ (fun _ : X => ∑ y, v y)
      (mem_univ x₀), tail] at totals
    exact Nat.add_right_cancel totals
  · exact rest x hz

theorem checks_iff (x₀ : X) (y₀ : Y) : Checks w v x₀ y₀ ↔ Common w v := by
  have hx : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨x₀⟩
  have hy : 0 < Fintype.card Y := Fintype.card_pos_iff.mpr ⟨y₀⟩
  constructor
  · rintro ⟨h,s,t⟩
    have fw := one_side w v x₀ h s
    have fv := one_side v w y₀ (Eq.symm h) (fun y hy' => Eq.symm (t y hy'))
    have flat : ∀ x, w x = w x₀ := fun x =>
      Nat.eq_of_mul_eq_mul_right hy ((fw x).trans (fw x₀).symm)
    refine ⟨w x₀, flat, fun y => Nat.eq_of_mul_eq_mul_right hx ?_⟩
    rw [fv, show (∑ x, w x) = ∑ _ : X, w x₀ from sum_congr rfl (fun x _ => flat x)]
    simp [mul_comm]
  · rintro ⟨n,hw,hv⟩
    have allTests (a : X → ℕ) (b : Y → ℕ) : Agrees w v a b := by
      simp only [Agrees, slots, hw, hv, ← mul_sum]
      ring
    exact ⟨allTests _ _, fun _ _ => allTests _ _, fun _ _ => allTests _ _⟩

/-- This is a necessity statement only with freedom to vary the admitted
profiles while keeping the occurrence weights fixed. -/
theorem universal_iff (x₀ : X) (y₀ : Y) :
    (∀ (a : X → ℕ) (b : Y → ℕ), (∀ x, 0 < a x) → (∀ y, 0 < b y) → Agrees w v a b)
      ↔ Common w v := by
  constructor
  · intro allTests
    have oX (x : X) : 0 < one x := by simp [one]
    have oY (y : Y) : 0 < one y := by simp [one]
    apply (checks_iff w v x₀ y₀).mp
    exact ⟨allTests _ _ oX oY, fun x _ => allTests _ _ (fun _ => by simp [extra]) oY,
      fun y _ => allTests _ _ oX (fun _ => by simp [extra])⟩
  · rintro ⟨n,hw,hv⟩ a b _ _
    simp only [Agrees, slots, hw, hv, ← mul_sum]
    ring

theorem count_tests (x₀ : X) (y₀ : Y) :
    1 + (univ.erase x₀).card + (univ.erase y₀).card + 1 =
      Fintype.card X + Fintype.card Y := by
  have hx : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨x₀⟩
  have hy : 0 < Fintype.card Y := Fintype.card_pos_iff.mpr ⟨y₀⟩
  rw [card_erase_of_mem (mem_univ _), card_erase_of_mem (mem_univ _), card_univ, card_univ]
  omega


open Occupied Realization

/-- After calibration this raw test works also for a productive restriction.
The uniform profile measures P1. The other profile measures P2 under P1. -/
theorem occupancy_iff (i : ClassData X) (k : ClassData Y)
    {S T : Type} [Fintype S] [Fintype T] (ei : S ≃ Pairs i) (ek : T ≃ Pairs k)
    (hi : Positive i) (hk : Positive k) {dR : ℝ}
    (calibration : dR = Real.log (q i) - Real.log (q k))
    (p1 : Agrees i.reps k.reps one one) :
    BiasedOccupancy (Real.log ((Fintype.card T : ℝ) / Fintype.card S))
      (Real.log ((nu k : ℝ) / nu i)) (asymmetry (Readings.deltaP (K i) (K k)) dR)
    ↔ Agrees i.reps k.reps i.admitted k.admitted := by
  rw [p2_iff i k ei ek hi hk calibration]
  change gamma k = gamma i ↔ joint i * kept k = joint k * kept i
  have baseeq : nu i * Fintype.card Y = nu k * Fintype.card X :=
    (base i.reps k.reps).mp p1
  have eq : (nu i : ℝ) * Fintype.card Y = (nu k : ℝ) * Fintype.card X :=
    by exact_mod_cast baseeq
  have pi : 0 < (nu i : ℝ) := Nat.cast_pos.mpr hi.occurrences
  have pk : 0 < (nu k : ℝ) := Nat.cast_pos.mpr hk.occurrences
  have xi : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr hi.native
  have ai : 0 < (kept i : ℝ) := Nat.cast_pos.mpr hi.remaining
  have ak : 0 < (kept k : ℝ) := Nat.cast_pos.mpr hk.remaining
  rw [gamma, gamma, div_div_div_eq, div_div_div_eq,
    div_eq_div_iff (mul_pos pk ak).ne' (mul_pos pi ai).ne']
  calc
    _ ↔ ((joint k : ℝ) * kept i) * (nu i * (Fintype.card Y : ℝ)) =
         ((joint i : ℝ) * kept k) * (nu k * (Fintype.card X : ℝ)) := by
           constructor <;> intro h <;> convert h using 1 <;> ring
    _ ↔ _ := by
      rw [eq, mul_left_inj' (mul_pos pk xi).ne', eq_comm]
      norm_cast

end R2D.PartI.ExtensionTests
