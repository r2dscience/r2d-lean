import Mathlib.Algebra.Group.Int.Units
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel

/-!
# Recursive comparison with one occupied reference

The algebra applies to any additive abelian group G. The examples use finite
cyclic groups. We assume exact relative comparisons, and keep every occupied
role labeled. No topology or physical law is asserted in this file.
-/

namespace R2D195

variable {G : Type*} [AddCommGroup G]

/-- Delay applied to the first mark to bring it to the second. -/
def offset (a b : G) : G := b - a

theorem delay_test (a b t : G) : a + t = b ↔ t = offset a b := by
  unfold offset
  rw [add_comm, eq_sub_iff_add_eq]

theorem unique_delay (a b : G) : ∃! t, a + t = b :=
  ⟨offset a b, (delay_test _ _ _).mpr rfl, fun _ h => (delay_test _ _ _).mp h⟩

/-- The full collection of yes/no delay tests distinguishes all offsets. -/
theorem same_tests (a b c d : G) :
    (∀ t : G, a + t = b ↔ c + t = d) ↔ offset a b = offset c d := by
  constructor
  · intro h
    exact (delay_test _ _ _).mp ((h (offset a b)).mp ((delay_test _ _ _).mpr rfl))
  · intro h t
    rw [delay_test, delay_test, h]

theorem shift_invariant (a b t : G) :
    offset (a+t) (b+t) = offset a b := by unfold offset; abel

theorem same_offset (a b c d : G) :
    offset a b = offset c d ↔ ∃ t, c = a + t ∧ d = b + t := by
  constructor
  · intro h
    refine ⟨c - a, by abel, ?_⟩
    calc
      d = offset c d + c := by unfold offset; abel
      _ = offset a b + c := by rw [h]
      _ = b + (c - a) := by unfold offset; abel
  · rintro ⟨t, rfl, rfl⟩
    exact (shift_invariant _ _ _).symm

/-- Each offset has exactly one pair for each choice of first mark. -/
def pairFiber (d : G) : G ≃ {p : G × G // offset p.1 p.2 = d} where
  toFun a := ⟨(a, a+d), by change offset a (a+d) = d; unfold offset; abel⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext rfl ((delay_test _ _ _).mpr p.property.symm)

theorem pair_count [Fintype G] [DecidableEq G] (d : G) :
    Fintype.card {p : G × G // offset p.1 p.2 = d} = Fintype.card G :=
  (Fintype.card_congr (pairFiber d)).symm

/-- For three roles, moving through a common intermediate reference adds delays. -/
theorem compose (a b c : G) :
    offset a b + offset b c = offset a c := by unfold offset; abel

theorem common_reference (a b r : G) :
    offset (offset r a) (offset r b) = offset a b := by unfold offset; abel

/-- Coherent transport depending only on the relative delay is additive. -/
theorem transport_additive {H : Type*} [AddCommGroup H] (T : G → H)
    (h : ∀ a b c, T (offset a b) + T (offset b c) = T (offset a c)) (u v : G) :
    T (u+v) = T u + T v := by
  have eq := h 0 u (u+v)
  have e : offset u (u+v) = v := by unfold offset; abel
  rw [e] at eq
  simpa [offset] using eq.symm

variable {ι : Type*}

/-- A complete comparison table can be reconstructed from one row. -/
theorem recover_table (D : ι → ι → G) (r : ι)
    (h : ∀ i j k, D i j + D j k = D i k) (i j : ι) :
    offset (D r i) (D r j) = D i j :=
  ((delay_test _ _ _).mp (h r i j)).symm

/-- Complete relative comparisons identify a profile up to one common shift. -/
theorem same_profile (r : ι) (x y : ι → G) :
    (∀ i j, offset (x i) (x j) = offset (y i) (y j)) ↔
      ∃ t, ∀ i, y i = x i + t := by
  constructor
  · intro h
    refine ⟨y r - x r, fun i => ?_⟩
    calc
      y i = offset (y r) (y i) + y r := by unfold offset; abel
      _ = offset (x r) (x i) + y r := by rw [h]
      _ = x i + (y r - x r) := by unfold offset; abel
  · rintro ⟨t, h⟩ i j
    rw [h i, h j, shift_invariant]

/-- Fixing the original table leaves exactly G possible profiles against a new reference. -/
def profileFiber (r : ι) (x : ι → G) :
    G ≃ {y : ι → G // ∀ i j, offset (x i) (x j) = offset (y i) (y j)} where
  toFun t := ⟨fun i => x i + t, (same_profile r _ _).mpr ⟨t, fun _ => rfl⟩⟩
  invFun y := y.val r - x r
  left_inv t := by change x r + t - x r = t; abel
  right_inv y := by
    apply Subtype.ext
    funext i
    change x i + (y.val r - x r) = y.val i
    obtain ⟨t, ht⟩ := (same_profile r x y.val).mp y.property
    rw [ht i, ht r]
    abel

theorem profile_count [Fintype ι] [DecidableEq ι] [Fintype G] [DecidableEq G]
    (r : ι) (x : ι → G) :
    Fintype.card {y : ι → G // ∀ i j, offset (x i) (x j) = offset (y i) (y j)} =
      Fintype.card G :=
  (Fintype.card_congr (profileFiber r x)).symm

/-- At an antipodal pair translation by half a turn exchanges the inputs.
There is no single marked output equivariant under translations and symmetric
under exchange. This obstruction only assumes the two stated symmetries. -/
theorem no_symmetric_selector (u : G) (hne : u ≠ 0) (htwo : u + u = 0) :
    ¬∃ f : G → G → G, (∀ a b, f a b = f b a) ∧
      (∀ a b t, f (a+t) (b+t) = f a b + t) := by
  rintro ⟨f, symm, shifts⟩
  have h := shifts 0 u u
  rw [zero_add, htwo, symm u 0] at h
  exact hne (add_left_cancel (h.symm.trans (add_zero (f 0 u)).symm))

/-- Integer arithmetic only. The degree-product premise has to be proved separately. -/
theorem unit_winding {k d : ℤ} (h : k * d = 1) :
    (k = 1 ∧ d = 1) ∨ (k = -1 ∧ d = -1) :=
  Int.mul_eq_one_iff_eq_one_or_neg_one.mp h

/-- A common integral divisor of two consecutive winding numbers must be a unit. -/
theorem consecutive_windings {k d e r : ℤ} (h : k * d = r) (h' : k * e = r + 1) :
    k = 1 ∨ k = -1 := by
  have eq : k * (e - d) = 1 := by
    rw [mul_sub, h', h]
    abel
  exact Int.eq_one_or_neg_one_of_mul_eq_one eq

/-- Congruence modulo m is divisibility of the difference by m.
One integer multiplier separates all marks on every finite cyclic clock
of size at least two exactly when its absolute value is one. -/
theorem every_clock (k : ℤ) :
    (∀ m : ℤ, 2 ≤ m → ∀ a b : ℤ, m ∣ k * a - k * b → m ∣ a - b) ↔
      k = 1 ∨ k = -1 := by
  constructor
  · intro h
    have exclude (m : ℤ) (hm : 2 ≤ m) (div : m ∣ k) : False := by
      have hdiv : m ∣ k * 1 - k * 0 := by simpa using div
      have hone : m ∣ (1 : ℤ) := by simpa using h m hm 1 0 hdiv
      obtain ⟨d, hd⟩ := hone
      have hu := Int.eq_one_or_neg_one_of_mul_eq_one hd.symm
      omega
    have zero : k ≠ 0 := by
      intro hz
      exact exclude 2 (by decide) (by rw [hz]; exact dvd_zero _)
    have pos : ¬ 2 ≤ k := fun hp => exclude k hp (dvd_refl _)
    have neg : ¬ 2 ≤ -k := fun hn => exclude (-k) hn ⟨-1, by simp⟩
    omega
  · rintro (rfl | rfl) m _ a b h
    · simpa using h
    · obtain ⟨d, hd⟩ := h
      refine ⟨-d, ?_⟩
      rw [mul_neg, ← hd, neg_one_mul, neg_one_mul]
      abel

end R2D195
