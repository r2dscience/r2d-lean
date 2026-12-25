import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Addendum 204. Quadratic counts from two decompositions

The variables are marks in additive commutative groups. Only the count is
real valued. The change of coordinates is given by additive maps U and V.
No vector space structure on the marks or prior quadratic form is assumed.
-/

namespace R2D204.Quadratic

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- Change in a first difference after a further change of origin. -/
def mixed (f : A → ℝ) (a h j : A) : ℝ :=
  f (a + h + j) - f (a + h) - f (a + j) + f a

/-- Every second difference agrees with its value at the origin. -/
def Stationary (f : A → ℝ) : Prop :=
  ∀ a h j, mixed f a h j = mixed f 0 h j

/-- The same total is recovered in two decompositions. -/
def Compatible (f : A → ℝ) (g : B → ℝ) (U V : A →+ B) : Prop :=
  ∀ p q, f (p + q) + g (U p + V q) = f p + g (U p) + f q + g (V q)

/-- Every original pair of marks has a presentation in the new coordinates. -/
def Covers (U V : A →+ B) : Prop :=
  ∀ a b, ∃ p q, p + q = a ∧ U p + V q = b

variable {f : A → ℝ} {g : B → ℝ} {U V : A →+ B}

/-- Taking differences uses four applications of the total-count identity. -/
theorem mixed_cancel (hc : Compatible f g U V) (p q h j : A) :
    mixed f (p + q) h j + mixed g (U p + V q) (U h) (V j) = 0 := by
  have h₁ := hc (p + h) (q + j)
  have h₂ := hc (p + h) q
  have h₃ := hc p (q + j)
  have h₄ := hc p q
  rw [map_add, map_add,
      show p + h + (q + j) = p + q + h + j by abel,
      show U p + U h + (V q + V j) = U p + V q + U h + V j by abel] at h₁
  rw [map_add, show p + h + q = p + q + h by abel,
      show U p + U h + V q = U p + V q + U h by abel] at h₂
  rw [map_add, ← add_assoc p q j, ← add_assoc (U p) (V q) (V j)] at h₃
  unfold mixed
  linarith only [h₁, h₂, h₃, h₄]

theorem mixed_cancel_any (hc : Compatible f g U V) (hs : Covers U V)
    (a : A) (b : B) (h j : A) :
    mixed f a h j + mixed g b (U h) (V j) = 0 := by
  obtain ⟨p, q, rfl, rfl⟩ := hs a b
  exact mixed_cancel hc p q h j

theorem first_stationary (hc : Compatible f g U V) (hs : Covers U V) :
    Stationary f := by
  intro a h j
  exact add_right_cancel ((mixed_cancel_any hc hs a 0 h j).trans
    (mixed_cancel_any hc hs 0 0 h j).symm)

theorem second_stationary (hc : Compatible f g U V) (hs : Covers U V)
    (hu : Function.Surjective U) (hv : Function.Surjective V) : Stationary g := by
  intro b k l
  obtain ⟨h, rfl⟩ := hu k
  obtain ⟨j, rfl⟩ := hv l
  exact add_left_cancel ((mixed_cancel_any hc hs 0 b h j).trans
    (mixed_cancel_any hc hs 0 0 h j).symm)

/-- Half the count gained in comparing the joint mark with the separate marks. -/
noncomputable def polar (f : A → ℝ) (x y : A) : ℝ :=
  (f (x + y) - f x - f y) / 2

theorem polar_symm (f : A → ℝ) (x y : A) : polar f x y = polar f y x := by
  unfold polar
  rw [add_comm x y]
  ring

theorem polar_add_left (h : Stationary f) (h₀ : f 0 = 0) (x y z : A) :
    polar f (x + y) z = polar f x z + polar f y z := by
  have eq := h x y z
  simp only [mixed, zero_add, h₀] at eq
  unfold polar
  linarith only [eq]

theorem polar_add_right (h : Stationary f) (h₀ : f 0 = 0) (x y z : A) :
    polar f x (y + z) = polar f x y + polar f x z := by
  rw [polar_symm f x (y + z), polar_add_left h h₀, polar_symm f y x, polar_symm f z x]

/-- The polarization is an additive homomorphism in each argument. -/
noncomputable def pairing (h : Stationary f) (h₀ : f 0 = 0) : A →+ A →+ ℝ where
  toFun x :=
    { toFun := polar f x
      map_zero' := by simp [polar, h₀]
      map_add' := polar_add_right h h₀ x }
  map_zero' := by
    ext x
    change polar f 0 x = 0
    simp [polar, h₀]
  map_add' := by
    intro x y
    ext z
    exact polar_add_left h h₀ x y z

/-- Residual count term that reverses sign with the mark. -/
noncomputable def oddPart (f : A → ℝ) (x : A) : ℝ := (f x - f (-x)) / 2

theorem count_decomposition (h : Stationary f) (h₀ : f 0 = 0) (x : A) :
    f x = polar f x x + oddPart f x := by
  have eq := h (-x) x x
  simp only [mixed, zero_add, neg_add_cancel, h₀] at eq
  unfold polar oddPart
  linarith only [eq]

theorem oddPart_add (h : Stationary f) (h₀ : f 0 = 0) (x y : A) :
    oddPart f (x + y) = oddPart f x + oddPart f y := by
  have eq := count_decomposition h h₀ (x + y)
  rw [polar_add_left h h₀, polar_add_right h h₀, polar_add_right h h₀,
      polar_symm f y x] at eq
  have eq' : 2 * polar f x y = f (x + y) - f x - f y := by unfold polar; ring
  linarith only [eq, eq', count_decomposition h h₀ x, count_decomposition h h₀ y]

/-- The numerical part of the return through the second decomposition. -/
def Splits (f : A → ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ T R : A →+ A, (∀ a, T a + R a = a) ∧
    (∀ a, f (T a) = r ^ 2 * f a) ∧
    (∀ a, f (R a) = (1 - r) ^ 2 * f a)

theorem oddPart_scale (T : A →+ A) {k : ℝ}
    (hs : ∀ a, f (T a) = k * f a) (x : A) :
    oddPart f (T x) = k * oddPart f x := by
  unfold oddPart
  rw [← map_neg, hs, hs]
  ring

theorem oddPart_zero (h : Stationary f) (h₀ : f 0 = 0) (hs : Splits f)
    (x : A) : oddPart f x = 0 := by
  obtain ⟨r, hr₀, hr₁, T, R, ht, hT, hR⟩ := hs
  have eq := oddPart_add h h₀ (T x) (R x)
  rw [ht x, oddPart_scale T hT, oddPart_scale R hR] at eq
  have hp : 0 < 2 * r * (1 - r) :=
    mul_pos (mul_pos (by norm_num) hr₀) (sub_pos.mpr hr₁)
  have hz : 2 * r * (1 - r) * oddPart f x = 0 := by linarith only [eq]
  exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt hp)

/-- The original measure itself is the diagonal of its symmetric pairing. -/
theorem count_as_polar (h : Stationary f) (h₀ : f 0 = 0)
    (hs : Splits f) (x : A) : polar f x x = f x := by
  have eq := count_decomposition h h₀ x
  rw [oddPart_zero h h₀ hs x, add_zero] at eq
  exact eq.symm

/-- No scalar multiplication on the domain is needed for this conclusion. -/
def QuadraticCount (f : A → ℝ) : Prop :=
  ∃ P : A →+ A →+ ℝ, (∀ x y, P x y = P y x) ∧ ∀ x, P x x = f x

theorem quadratic_of_split (h : Stationary f) (h₀ : f 0 = 0)
    (hs : Splits f) : QuadraticCount f :=
  ⟨pairing h h₀, polar_symm f, count_as_polar h h₀ hs⟩

/-- Both count measures are forced to be quadratic by the same two charts. -/
theorem both_quadratic (hc : Compatible f g U V) (hs : Covers U V)
    (hu : Function.Surjective U) (hv : Function.Surjective V)
    (hf : f 0 = 0) (hg : g 0 = 0) (sf : Splits f) (sg : Splits g) :
    QuadraticCount f ∧ QuadraticCount g :=
  ⟨quadratic_of_split (first_stationary hc hs) hf sf,
   quadratic_of_split (second_stationary hc hs hu hv) hg sg⟩

theorem quadratic_even (hq : QuadraticCount f) (x : A) : f (-x) = f x := by
  obtain ⟨P, hsym, hd⟩ := hq
  rw [← hd, ← hd, map_neg, hsym (-x), map_neg, neg_neg]

theorem quadratic_integer (hq : QuadraticCount f) (n : ℤ) (x : A) :
    f (n • x) = (n : ℝ) ^ 2 * f x := by
  obtain ⟨P, hsym, hd⟩ := hq
  rw [← hd, ← hd, map_zsmul, hsym (n • x), map_zsmul, zsmul_eq_mul,
      zsmul_eq_mul]
  ring

theorem parallelogram (hq : QuadraticCount f) (x y : A) :
    f (x + y) + f (x - y) = 2 * (f x + f y) := by
  obtain ⟨P, _, hd⟩ := hq
  simp only [← hd, map_add, map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply]
  ring

theorem recover_pairing {P : A →+ A →+ ℝ}
    (hsym : ∀ x y, P x y = P y x) (hd : ∀ x, P x x = f x) (x y : A) :
    P x y = (f (x + y) - f (x - y)) / 4 := by
  simp only [← hd, map_add, map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply]
  rw [hsym y x]
  ring

end R2D204.Quadratic
